import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceManifold
import Canon.Other.Proofs.Lemmas.Manifold.CollapsedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Model
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Profile

/-!
# The capped surface

The extended sheet map has one as regular value, its level is the surface with the boundary
collapsed to a point, so a closed surface of the same genus with connected complement, and the map
has no lift, as it turns once along the new core.

## Main results

* `Canon.Sutured.IsCappedExterior.exists_piece`
* `Canon.Sutured.IsCappedExterior.isSurfaceOfType_level`
* `Canon.Sutured.IsCappedExterior.isConnected_compl_level`
* `Canon.Sutured.IsCappedExterior.not_exists_lift`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.IsCappedExterior

variable {K : Knot} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {o : ManifoldOrientation (𝓡 3) M} {σ : Circle × ℂ → M} {ψ : SphereThree → M}
  {Φ : M → ℂ} {H : M → ℝ} (hC : IsCappedExterior F τ E φ o σ ψ Φ H)
include hC

/-- One is a regular value. -/
theorem regular {y : M} (hy : Φ y = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (Φ z).im) y ≠ 0 := by
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (Φ z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hC.contMDiff_map
  intro h0
  by_cases h1 : H y < 1
  · obtain ⟨⟨u, v⟩, hv, rfl⟩ := hC.exists_newTube_of_height_lt h1
    have hu : u = 1 := Subtype.ext ((hC.map_newTube u v hv).symm.trans hy)
    subst hu
    set c : ℝ → M := fun t => σ (Circle.exp t, v)
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 :=
      ((hC.gluing.newTube_isLocalDiffeomorph ()).contMDiff.comp
        (contMDiff_circleExp.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have hc0 : c 0 = σ ((1 : Circle), v) := by simp [c]
    have hsin : HasDerivAt (fun t => (Φ (c t)).im) 1 0 := by
      rw [show (fun t => (Φ (c t)).im) = Real.sin from funext fun t => by
        simp [c, hC.map_newTube _ v hv, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]]
      simpa using Real.hasDerivAt_sin 0
    have h := (((him _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hcd.hasMFDerivAt).mfderiv
    rw [hc0, h0] at h
    have h2 := hsin.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [show (fun t => (Φ (c t)).im) = (fun z => (Φ z).im) ∘ c from rfl, h] at h2
    have := DFunLike.congr_fun h2 (1 : ℝ)
    change (0 : ℝ) = (1 : ℝ) • (1 : ℝ) at this
    simp at this
  obtain ⟨x, hx, rfl⟩ := (hC.mem_or y).resolve_right fun ⟨⟨u, v⟩, hp, e⟩ => h1 <| by
    rw [← e, hC.height_newTube u v (by linarith [show ‖v‖ < 1 from hp])]
    nlinarith [norm_nonneg v, show ‖v‖ < 1 from hp]
  have hpos : 0 < E.height x := by
    rw [hC.height_image x hx] at h1
    linarith
  have hev : (fun z => (φ z).im) =ᶠ[𝓝 x] (fun z => (Φ z).im) ∘ ψ := by
    filter_upwards [(isOpen_lt continuous_const E.continuous_height).mem_nhds hpos] with z hz
    exact congrArg Complex.im (hC.map_image z (le_of_lt hz)).symm
  refine hC.exterior.isSheet.regular x hx ((hC.map_image x hx).symm.trans hy) ?_
  rw [hev.mfderiv_eq, mfderiv_comp x ((him _).mdifferentiableAt (by simp))
    ((hC.gluing.isLocalDiffeomorphAt
      (hC.exterior.side_subset_compl_core hx)).mdifferentiableAt (by simp)), h0]
  exact ContinuousLinearMap.zero_comp _

theorem connectedSpace [T2Space M] : ConnectedSpace M := by
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [
      ← Module.finrank_eq_rank (R := ℝ) (M := EuclideanSpace ℝ (Fin (3 + 1)))]) 0 zero_le_one)
  exact hC.gluing.connectedSpace

/-- The manifold is a piece without edge whose height is the profile of the extended height, and
the extended map is a sheet of it. -/
theorem exists_piece [T2Space M] [CompactSpace M] :
    ∃ W : Piece M, W.height = capProfile ∘ H ∧ (∀ y, W.sign y = 0) ∧ W.filled = ∅ ∧
      W.IsSheet Φ := by
  have := hC.connectedSpace
  have hq : ∀ y, 1 / 4 ≤ capProfile (H y) := fun y =>
    quarter_le_capProfile (hC.neg_one_le_height y)
  have hne : ∀ y, capProfile (H y) ≠ 0 := fun y => by linarith [hq y]
  let W : Piece M :=
    { height := capProfile ∘ H
      sign := fun _ => 0
      filled := ∅
      isCompactSide := ⟨contDiff_capProfile.contMDiff.comp hC.contMDiff_height,
        fun y hy => absurd hy (hne y),
        (isClosed_le continuous_const
          (contDiff_capProfile.continuous.comp hC.contMDiff_height.continuous)).isCompact⟩
      contMDiff_sign := contMDiff_const
      transverse := fun y hy => absurd hy (hne y)
      isConnected := by
        rw [show {y | 0 ≤ (capProfile ∘ H) y} = univ from
          eq_univ_of_forall fun y => (by linarith [hq y] : (0 : ℝ) ≤ capProfile (H y))]
        exact isConnected_univ
      filled_subset := empty_subset _
      filled_components := fun y hy => absurd hy (notMem_empty y) }
  exact ⟨W, rfl, fun _ => rfl, rfl, ⟨hC.contMDiff_map, fun y _ => hC.norm_eq_one y,
    fun y _ hy => hC.regular hy, fun y hy => absurd hy (hne y),
    fun y hy => absurd hy (hne y), fun y hy => absurd hy (notMem_empty y)⟩⟩

/-- The level is the surface with its boundary collapsed, so a closed surface of the same
genus. -/
theorem isSurfaceOfType_level [T2Space M] {g : ℕ} (hg : F.HasGenus g) :
    IsSurfaceOfType g 0 {y | Φ y = 1} := by
  classical
  have hX := hC.exterior
  have hA := F.isSurfaceOfType_carrier K.2 hg
  have hτi := hX.isOpenEmbedding.injective
  have hK : range (fun z : Circle => τ (z, 0)) = K.1.image :=
    toSphereThree_injective.image_injective (by
      rw [← range_comp]
      exact hX.isSeifertFramedTube.1.range_core)
  have hcore : ∀ (p : Circle × ℂ), τ p ∈ K.1.image ↔ p.2 = 0 := fun p => by
    rw [← hK]
    exact ⟨fun ⟨z, h⟩ => (congrArg Prod.snd (hτi h)).symm, fun h => ⟨p.1, by rw [← h]⟩⟩
  have hcmem : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ K.1.image ↔
      toSphereThree p ∈ ⋃ _ : Unit, coreCircle (toSphereThree ∘ τ) := fun p => by
    rw [hX.iUnion_core_eq]
    exact (toSphereThree_injective.mem_set_image).symm
  let c : M := σ (1, 0)
  let f : F.carrier → M := fun p => if (p : EuclideanSpace ℝ (Fin 3)) ∈ K.1.image then c
    else ψ (toSphereThree p)
  have hray : ∀ (a : F.carrier) z w, τ (z, w) = a →
      w = (w.re : ℂ) ∧ 0 ≤ w.re := fun a z w h => by
    obtain ⟨h1, h2⟩ := (hX.mem_carrier_iff z w).1 (h ▸ a.2)
    exact ⟨Complex.ext rfl h1, h2⟩
  have hfτ : ∀ (a : F.carrier) z w, τ (z, w) = a → f a = σ (1, (w.re : ℂ) * z) := fun a z w h => by
    obtain ⟨hw, hw0⟩ := hray a z w h
    by_cases hz : w = 0
    · subst hz
      rw [show f a = c from if_pos (h ▸ (hcore (z, 0)).2 rfl)]
      simp [c]
    · simp only [f, ← h, if_neg (mt (hcore (z, w)).1 hz)]
      refine (hC.gluing.gluing () z w hz).trans (congrArg σ (Prod.ext ?_ ?_))
      · show Circle.exp w.arg = 1
        rw [hw, Complex.arg_ofReal_of_nonneg hw0, Circle.exp_zero]
      · show (‖w‖ : ℂ) * z = (w.re : ℂ) * z
        rw [hw, Complex.norm_real, Real.norm_of_nonneg hw0, Complex.ofReal_re]
  have hfne : ∀ a : F.carrier, (a : EuclideanSpace ℝ (Fin 3)) ∉ K.1.image →
      f a = ψ (toSphereThree a) := fun a ha => if_neg ha
  have hfc : ∀ a : F.carrier, f a = c ↔ (a : EuclideanSpace ℝ (Fin 3)) ∈ K.1.image := fun a => by
    refine ⟨fun h => by_contra fun ha => ?_, fun h => if_pos h⟩
    rw [hfne a ha] at h
    exact hC.gluing.map_notMem_core (mt (hcmem _).2 ha) () ⟨1, h.symm⟩
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun a => by
    by_cases ha : (a : EuclideanSpace ℝ (Fin 3)) ∈ K.1.image
    · obtain ⟨z, hz⟩ := hK.ge ha
      let e := hX.isOpenEmbedding.toOpenPartialHomeomorph τ
      have hnhds : range τ ∈ 𝓝 (a : EuclideanSpace ℝ (Fin 3)) :=
        hX.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hz⟩
      have hev : f =ᶠ[𝓝 a] fun b =>
          σ (1, ((e.symm b.1).2.re : ℂ) * ((e.symm b.1).1 : ℂ)) := by
        filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hnhds] with b hb
        obtain ⟨p, hp⟩ := hb
        have he : e.symm b.1 = p := by
          rw [← hp]
          exact hX.isOpenEmbedding.toOpenPartialHomeomorph_left_inv τ
        rw [he]
        exact hfτ b p.1 p.2 hp
      refine ContinuousAt.congr ?_ hev.symm
      have hes : ContinuousAt (fun b : F.carrier => e.symm b.1) a :=
        (e.continuousAt_symm (x := a.1) (by
          simp only [e]
          rw [hX.isOpenEmbedding.toOpenPartialHomeomorph_target]
          exact ⟨_, hz⟩)).comp continuousAt_subtype_val
      exact (hC.gluing.newTube_isOpenEmbedding ()).continuous.continuousAt.comp
        (continuousAt_const.prodMk
          (((Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.comp
            (continuousAt_snd.comp hes)).mul
              (continuous_subtype_val.continuousAt.comp (continuousAt_fst.comp hes))))
    · have hev : f =ᶠ[𝓝 a] fun b => ψ (toSphereThree b) := by
        have hcl : IsClosed K.1.image := hK ▸ (isCompact_range (hX.isOpenEmbedding.continuous.comp
          (continuous_id.prodMk continuous_const))).isClosed
        filter_upwards [continuousAt_subtype_val.preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds ha)] with b hb
        exact hfne b hb
      refine ContinuousAt.congr ?_ hev.symm
      exact ContinuousAt.comp (f := fun b : F.carrier => toSphereThree b.1) (x := a)
        ((hC.gluing.contMDiffOn.continuousOn).continuousAt
          (hC.gluing.isOpen_compl_core.mem_nhds (mt (hcmem _).2 ha)))
        (continuous_toSphereThree.comp continuous_subtype_val).continuousAt
  have hmem : ∀ a, f a ∈ {y | Φ y = 1} := fun a => by
    show Φ (f a) = 1
    by_cases ha : toSphereThree (a : EuclideanSpace ℝ (Fin 3)) ∈ E.side
    · have hnot : (a : EuclideanSpace ℝ (Fin 3)) ∉ K.1.image := fun h =>
        hX.side_subset_compl_core ha ((hcmem _).1 h)
      rw [hfne a hnot, hC.map_image _ ha]
      refine (hX.sheet_eq.ge ⟨a, ⟨a.2, fun ⟨q, hq, hqa⟩ => ?_⟩, rfl⟩).2
      exact hX.side_eq.le ha ⟨q, hq, congrArg toSphereThree hqa⟩
    · rw [hX.side_eq, notMem_compl_iff] at ha
      obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hwa⟩ := ha
      rw [mem_ball_zero_iff] at hw
      obtain ⟨hwr, hw0⟩ := hray a z w (toSphereThree_injective hwa)
      rw [hfτ a z w (toSphereThree_injective hwa), hC.map_newTube 1 _ ?_, Circle.coe_one]
      rw [norm_mul, Circle.norm_coe, mul_one, ← hwr]
      linarith
  let f' : C(F.carrier, {y | Φ y = 1}) := ⟨fun a => ⟨f a, hmem a⟩, hcont.subtype_mk _⟩
  have hsurj : Surjective f' := by
    rintro ⟨y, hy⟩
    suffices h : ∃ a, f a = y from h.imp fun a ha => Subtype.ext ha
    rcases hC.mem_or y with ⟨x, hx, rfl⟩ | ⟨⟨u, v⟩, hv, rfl⟩
    · have h1 : φ x = 1 := (hC.map_image x hx).symm.trans hy
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hX.sheet_eq.le (show x ∈ E.sheet φ from ⟨hx, h1⟩)
      exact ⟨⟨p, hp⟩, hfne _ fun h => hX.side_subset_compl_core hx ((hcmem _).1 h)⟩
    · have hu : u = 1 :=
        Subtype.ext ((hC.map_newTube u v (by linarith [show ‖v‖ < 1 from hv])).symm.trans hy)
      subst hu
      have hmemA : τ (Circle.exp v.arg, (‖v‖ : ℂ)) ∈ F.carrier :=
        (hX.mem_carrier_iff _ _).2 ⟨Complex.ofReal_im _, by simp⟩
      refine ⟨⟨_, hmemA⟩, (hfτ _ _ _ rfl).trans (congrArg σ (Prod.ext rfl ?_))⟩
      show ((‖v‖ : ℂ).re : ℂ) * _ = v
      rw [Complex.ofReal_re, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hmemι : ∀ p : Circle × unitInterval, τ (p.1, ((p.2 : ℝ) : ℂ)) ∈ F.carrier := fun p =>
    (hX.mem_carrier_iff _ _).2 ⟨Complex.ofReal_im _, by simpa using p.2.2.1⟩
  let ι : C(Circle × unitInterval, F.carrier) := ⟨fun p => ⟨_, hmemι p⟩,
    (hX.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk hmemι⟩
  have hι : Injective ι := fun p q h => by
    have := hτi (congrArg Subtype.val h)
    have h1 : p.1 = q.1 := congrArg (fun r : Circle × ℂ => r.1) this
    exact Prod.ext h1
      (Subtype.ext (Complex.ofReal_injective (congrArg (fun r : Circle × ℂ => r.2) this)))
  have hopen : IsOpen (ι '' {p | (p.2 : ℝ) < 1}) := by
    have hO : IsOpen (τ '' (univ ×ˢ ball (0 : ℂ) 1)) :=
      hX.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
    convert hO.preimage (continuous_subtype_val (p := (· ∈ F.carrier))) using 1
    ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨trivial, mem_ball_zero_iff.2 (by
        rw [Complex.norm_real, Real.norm_of_nonneg p.2.2.1]; exact hp)⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, he⟩
      obtain ⟨hwr, hw0⟩ := hray a z w he
      rw [mem_ball_zero_iff] at hw
      have hlt : w.re < 1 := (Complex.re_le_norm w).trans_lt hw
      exact ⟨(z, ⟨w.re, hw0, hlt.le⟩), hlt, Subtype.ext (by
        show τ (z, (w.re : ℂ)) = _
        rw [← hwr, he])⟩
  have hbd : manifoldBoundary 2 F.carrier = ι '' {p | (p.2 : ℝ) = 0} := Set.ext fun a => by
    rw [F.mem_manifoldBoundary_carrier_iff]
    constructor
    · intro h
      obtain ⟨z, hz⟩ := hK.ge h
      exact ⟨(z, 0), rfl, Subtype.ext (by simpa [ι] using hz)⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hcore _).2 (by simp [show (p.2 : ℝ) = 0 from hp])
  refine hA.collapse_boundary ι hι hopen hbd f' hsurj ⟨c, hC.map_newTube 1 0 (by simp)⟩
    (fun a => ?_) fun a b h => ?_
  · rw [F.mem_manifoldBoundary_carrier_iff, ← hfc]
    exact Subtype.ext_iff
  · have h' : f a = f b := congrArg Subtype.val h
    by_cases ha : (a : EuclideanSpace ℝ (Fin 3)) ∈ K.1.image
    · exact .inr (Subtype.ext ((hfc a).2 ha))
    by_cases hb : (b : EuclideanSpace ℝ (Fin 3)) ∈ K.1.image
    · exact .inr (Subtype.ext (h'.trans ((hfc b).2 hb)))
    rw [hfne a ha, hfne b hb] at h'
    exact .inl (Subtype.ext (toSphereThree_injective (hC.gluing.injOn
      (mt (hcmem _).2 ha) (mt (hcmem _).2 hb) h')))

/-- The complement of the level is connected. -/
theorem isConnected_compl_level [T2Space M] : IsConnected {y | Φ y = 1}ᶜ := by
  have hX := hC.exterior
  set A := ψ '' ({x | 0 < E.height x} \ E.sheet φ)
  set B := σ '' ((Circle.exp '' Ioo 0 (2 * π)) ×ˢ ball (0 : ℂ) 2)
  have hne : ∀ t ∈ Ioo (0 : ℝ) (2 * π), (Circle.exp t : ℂ) ≠ 1 := fun t ht h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Subtype.ext h : Circle.exp t = 1)
    have h1 : (0 : ℝ) < n ∧ (n : ℝ) < 1 :=
      ⟨by nlinarith [ht.1, Real.two_pi_pos], by nlinarith [ht.2, Real.two_pi_pos]⟩
    have h2 : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  have heq : {y | Φ y = 1}ᶜ = A ∪ B := by
    ext y
    constructor
    · intro (hy : Φ y ≠ 1)
      by_cases h1 : H y < 1
      · obtain ⟨⟨u, v⟩, hv, rfl⟩ := hC.exists_newTube_of_height_lt h1
        rw [hC.map_newTube u v hv] at hy
        refine .inr ⟨(u, v), ⟨⟨2 * π * sheetTurn u, ⟨?_, ?_⟩, Subtype.ext
          (exp_sheetTurn (Circle.norm_coe u) hy)⟩, mem_ball_zero_iff.2 hv⟩, rfl⟩
        · exact mul_pos Real.two_pi_pos (sheetTurn_mem_Ioo _).1
        · exact mul_lt_of_lt_one_right Real.two_pi_pos (sheetTurn_mem_Ioo _).2
      obtain ⟨x, hx, rfl⟩ := (hC.mem_or y).resolve_right fun ⟨⟨u, v⟩, hp, e⟩ => h1 <| by
        rw [← e, hC.height_newTube u v (by linarith [show ‖v‖ < 1 from hp])]
        nlinarith [norm_nonneg v, show ‖v‖ < 1 from hp]
      rw [hC.height_image x hx] at h1
      exact .inl ⟨x, ⟨show 0 < E.height x by linarith,
        fun h => hy ((hC.map_image x hx).trans h.2)⟩, rfl⟩
    · rintro (⟨x, ⟨hx, hs⟩, rfl⟩ | ⟨⟨u, v⟩, ⟨⟨t, ht, rfl⟩, hv⟩, rfl⟩)
      · have hx' : x ∈ E.side := show 0 ≤ E.height x from le_of_lt hx
        exact fun h => hs ⟨hx', (hC.map_image x hx').symm.trans h⟩
      · exact fun h => hne t ht ((hC.map_newTube _ v (mem_ball_zero_iff.1 hv)).symm.trans h)
  have hA : IsPreconnected A := hX.isPreconnected_compl_sheet.image _
    (hC.gluing.contMDiffOn.continuousOn.mono fun x hx =>
      hX.side_subset_compl_core (show 0 ≤ E.height x from le_of_lt hx.1))
  have hB : IsPreconnected B :=
    ((isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).prod
      (convex_ball (0 : ℂ) 2).isPreconnected).image _
      (hC.gluing.newTube_isOpenEmbedding ()).continuous.continuousOn
  have hpt : σ (Circle.exp π, ((3 / 2 : ℝ) : ℂ)) ∈ A ∩ B := by
    have hn : ‖((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by simp
    have hB' : σ (Circle.exp π, ((3 / 2 : ℝ) : ℂ)) ∈ B :=
      ⟨_, ⟨⟨π, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩,
        mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
    obtain ⟨x, hx, hxe⟩ := (hC.newTube_mem_image_side_iff _).2 (by linarith :
      (1 : ℝ) ≤ ‖((Circle.exp π, ((3 / 2 : ℝ) : ℂ)) : Circle × ℂ).2‖)
    refine ⟨⟨x, ⟨?_, fun hs => ?_⟩, hxe⟩, hB'⟩
    · show 0 < E.height x
      rw [← hC.height_image x hx, hxe, hC.height_newTube _ _ (by linarith), hn]
      norm_num
    · refine hne π ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ ?_
      rw [← hC.map_newTube _ ((3 / 2 : ℝ) : ℂ) (by linarith), ← hxe, hC.map_image x hx]
      exact hs.2
  rw [heq]
  exact ⟨⟨_, .inl hpt.1⟩, hA.union _ hpt.1 hpt.2 hB⟩

/-- The map has no lift: it turns once along the new core. -/
theorem not_exists_lift : ¬ ∃ θ : C(M, ℝ), ∀ y, (Circle.exp (θ y) : ℂ) = Φ y := by
  rintro ⟨θ, hθ⟩
  set γ : ℝ → M := fun t => σ (Circle.exp t, 0)
  have hγ : Continuous γ := (hC.gluing.newTube_isOpenEmbedding ()).continuous.comp
    (Circle.exp.continuous.prodMk continuous_const)
  have h : Circle.exp ∘ (fun t => θ (γ t) - θ (γ 0)) = Circle.exp ∘ id := funext fun t => by
    apply Subtype.ext
    simp only [comp_apply, id_eq, Circle.exp_sub, Circle.coe_div, hθ, γ,
      hC.map_newTube _ 0 (by simp), Circle.exp_zero, Circle.coe_one, div_one]
  have heq := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    ((θ.continuous.comp hγ).sub continuous_const) continuous_id h 0 (by simp)) (2 * π)
  simp only [γ, Pi.sub_apply, comp_apply, Circle.exp_two_pi, Circle.exp_zero, sub_self,
    id_eq] at heq
  linarith [Real.two_pi_pos]

end Canon.Sutured.IsCappedExterior

end
