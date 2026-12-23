/-
The peripheral structure from a cone manifold without cusps.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisComponents
import Canon.Lemmas.Topology.FundamentalShadowLink.EdgeLimit
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace
import Canon.Lemmas.Topology.FundamentalShadowLink.PeripheryOfAction

/-!
# The peripheral structure from a cone manifold without cusps

In a compact cone manifold on the space of a fundamental shadow link in which the meridians turn
once about their axes, the axes in the completion of the universal cover of the smooth part index
a peripheral structure, with the metric neighbourhoods of the components as neighbourhoods.

## Main results

* `FundamentalShadowLink.exists_periphery_of_coneManifold`.
-/

noncomputable section

open Set Topology Filter Metric Hyperbolic Hyperbolic.Branched
open Hyperbolic.Branched.LiftedSpace (range_coe extend)
open UniformSpace (Completion)

/-- An isometry of the line with a periodic point has a fixed point. -/
theorem Real.exists_fixedPoint_of_iterate {f : ℝ → ℝ} (hf : Isometry f) {t : ℝ} {n : ℕ}
    (hn : n ≠ 0) (h : f^[n] t = t) : ∃ s, f s = s := by
  have h0 : ∀ u, |f u - f 0| = |u| := fun u => by simpa [Real.dist_eq] using hf.dist_eq u 0
  have h1 : ∀ u, |f u - f 1| = |u - 1| := fun u => by simpa [Real.dist_eq] using hf.dist_eq u 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 ((h0 1).trans abs_one) with hs | hs
  · have key : ∀ u, f u = u + f 0 := fun u => by
      have e0 := (sq_abs (f u - f 0)).symm.trans (by rw [h0, sq_abs])
      have e1 := (sq_abs (f u - f 1)).symm.trans (by rw [h1, sq_abs])
      nlinarith
    have hiter : ∀ m : ℕ, f^[m] t = t + m * f 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', key, ih]; push_cast; ring
    have hc : f 0 = 0 := by
      have := hiter n
      rw [h, left_eq_add, mul_eq_zero] at this
      exact this.resolve_left (Nat.cast_ne_zero.2 hn)
    exact ⟨t, by rw [key, hc, add_zero]⟩
  · have key : ∀ u, f u = f 0 - u := fun u => by
      have e0 := (sq_abs (f u - f 0)).symm.trans (by rw [h0, sq_abs])
      have e1 := (sq_abs (f u - f 1)).symm.trans (by rw [h1, sq_abs])
      nlinarith
    exact ⟨f 0 / 2, by rw [key]; ring⟩

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g}

variable {a : ConnectedComponents D.link → ℝ} {Y : Type*} [MetricSpace Y] [CompactSpace Y]
  (e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y)

/-- The component of the link below a singular point. -/
theorem exists_component {E : Type*} [TopologicalSpace E] {π : E → Y} (h : IsLiftCover π)
    (hrange : range π = (singularSet e)ᶜ) {x : Completion (LiftedSpace h)}
    (hx : x ∈ Hyperbolic.Branched.singularSet h) :
    ((e.symm (LiftedSpace.proj x) : ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) ∈
      D.link := by
  have hx' : LiftedSpace.proj x ∈ singularSet e := by
    by_contra hne
    exact hx (by rw [range_coe, mem_preimage, hrange]; exact hne)
  obtain ⟨z, hz, hze⟩ := hx'
  rw [← hze, e.symm_apply_apply]
  exact hz

universe u

/-- **The peripheral structure of a compact cone manifold.** -/
theorem exists_periphery_of_coneManifold {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → D.Complement} (hp : IsCoveringMap p)
    (ha : ∀ c, a c ≠ 0) (h : IsLiftCover (smoothInclusion e ∘ p))
    (hrange : range (smoothInclusion e ∘ p) = (singularSet e)ᶜ)
    (hS : ∀ y ∈ singularSet e,
      ∃ C : AxisChart Y (singularSet e) y, MeridianFree C (smoothInclusion e ∘ p))
    (hle : deckTransformations p ≤ deckTransformations (smoothInclusion e ∘ p))
    (hmer : ∀ (L : D.PieceLift p) (σ : Equiv.Perm (Fin 4)),
      ∃ x, ∃ hx : x ∈ Hyperbolic.Branched.singularSet h,
        ConnectedComponents.mk (⟨_, exists_component e h hrange hx⟩ : D.link) =
            D.strand L.vertex (strandBetween (σ 2) (σ 3)) ∧
          IsTurn h x (Subgroup.inclusion hle (PieceLift.meridian hp L (σ 0) (σ 1))))
    (hsurj : ∀ x, ∀ hx : x ∈ Hyperbolic.Branched.singularSet h,
      ∃ (L : D.PieceLift p) (σ : Equiv.Perm (Fin 4)),
        ConnectedComponents.mk (⟨_, exists_component e h hrange hx⟩ : D.link) =
            D.strand L.vertex (strandBetween (σ 2) (σ 3)) ∧
          deckAction h (Subgroup.inclusion hle (PieceLift.meridian hp L (σ 0) (σ 1))) x = x)
    (hdist : ∀ (L : D.PieceLift p) (k l m : Fin 4), k ≠ l → k ≠ m → l ≠ m →
      PieceLift.meridian hp L k l ≠ PieceLift.meridian hp L k m ∧
        PieceLift.meridian hp L k l ≠ (PieceLift.meridian hp L k m)⁻¹)
    (hcross : ∀ (L : D.PieceLift p) (i m : Fin 4), i ≠ m →
      PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
          (D.gluing (L.vertex, i) m) ≠ PieceLift.meridian hp L i m ∧
        PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
          (D.gluing (L.vertex, i) m) ≠ (PieceLift.meridian hp L i m)⁻¹) :
    ∃ ι : Type u, Nonempty (D.Periphery hp ι) := by
  classical
  let X := Completion (LiftedSpace h)
  let S := Hyperbolic.Branched.singularSet h
  let incl : deckTransformations p →* deckTransformations (smoothInclusion e ∘ p) :=
    Subgroup.inclusion hle
  let ρ := (deckAction h).comp incl
  let _ : MulAction (deckTransformations p) X :=
    { smul := fun φ x => ρ φ x
      one_smul := fun x => by show ρ 1 x = x; rw [map_one]; rfl
      mul_smul := fun φ ψ x => by show ρ (φ * ψ) x = ρ φ (ρ ψ x); rw [map_mul]; rfl }
  have hstab : ∀ x (φ : deckTransformations p),
      φ ∈ MulAction.stabilizer (deckTransformations p) x ↔ ρ φ x = x := fun x φ => Iff.rfl
  have hincl : Function.Surjective incl := fun ψ => by
    refine ⟨⟨ψ.1, funext fun x => ?_⟩, rfl⟩
    exact (isOpenEmbedding_smoothInclusion e).injective (congrFun ψ.2 x)
  have hinj : Function.Injective incl := Subgroup.inclusion_injective hle
  have hproj : ∀ φ x, LiftedSpace.proj (ρ φ x) = LiftedSpace.proj (x : X) := fun φ x =>
    LiftedSpace.proj_deckIsometry _ _ x
  have hSmul : ∀ φ, ∀ x ∈ S, ρ φ x ∈ S := fun φ x hx hmem => hx <| by
    rw [range_coe, mem_preimage] at hmem ⊢
    rwa [hproj] at hmem
  set K := fun x : X => connectedComponentIn S x
  have hK : ∀ x ∈ S, ∀ y ∈ S, MulAction.stabilizer (deckTransformations p) x =
      MulAction.stabilizer (deckTransformations p) y ↔ K x = K y := fun x hx y hy => by
    obtain ⟨τ, hτ⟩ := exists_isTurn hrange hS hx
    constructor
    · intro hxy
      obtain ⟨τ', rfl⟩ := hincl τ
      have h1 : incl τ' ≠ 1 := fun e' => one_ne_zero (hτ.2 1 ((zpow_one _).trans e'))
      have hfx : deckAction h (incl τ') x = x := (hτ.1 _).2 (Subgroup.mem_zpowers _)
      have hfy : deckAction h (incl τ') y = y := (hstab y τ').1 (hxy ▸ (hstab x τ').2 hfx)
      exact ((fixedPoints_deckAction hrange hS hx h1 hfx).symm.trans
        (fixedPoints_deckAction hrange hS hy h1 hfy))
    · intro hxy
      ext φ
      rw [hstab, hstab]
      rcases eq_or_ne φ 1 with rfl | hφ
      · simp
      have hne : incl φ ≠ 1 := fun e' => hφ (hinj (e'.trans (map_one incl).symm))
      constructor
      · intro hfx
        have hy' : y ∈ K x := hxy ▸ mem_connectedComponentIn hy
        rwa [show K x = _ from (fixedPoints_deckAction hrange hS hx hne hfx).symm] at hy'
      · intro hfy
        have hx' : x ∈ K y := hxy ▸ mem_connectedComponentIn hx
        rwa [show K y = _ from (fixedPoints_deckAction hrange hS hy hne hfy).symm] at hx'
  have himage : ∀ φ, ∀ x ∈ S, (ρ φ) '' K x = K (ρ φ x) := fun φ x hx => by
    have hS' : (ρ φ).toHomeomorph '' S = S := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz => hSmul φ z hz) fun z hz => ?_
      refine ⟨ρ φ⁻¹ z, hSmul _ z hz, ?_⟩
      show ρ φ (ρ φ⁻¹ z) = z
      rw [map_inv]
      exact (ρ φ).apply_symm_apply z
    have := (ρ φ).toHomeomorph.image_connectedComponentIn hx
    rw [hS'] at this
    exact this
  have hlink : ∀ x, x ∈ S →
      ((e.symm (LiftedSpace.proj x) : ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) ∈ D.link :=
    fun x hx => exists_component e h hrange hx
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
    obtain ⟨L₀, -, -⟩ := PieceLift.exists_toMap_eq hp e₀
    obtain ⟨x, hx, -⟩ := hmer L₀ 1
    exact ⟨x, hx⟩
  let comp : X → ConnectedComponents D.link := fun x =>
    if hx : x ∈ S then ConnectedComponents.mk ⟨_, hlink x hx⟩
    else ConnectedComponents.mk ⟨_, hlink x₀ hx₀⟩
  have hcompeq : ∀ x (hx : x ∈ S), comp x = ConnectedComponents.mk ⟨_, hlink x hx⟩ :=
    fun x hx => dif_pos hx
  have hcompK : ∀ x ∈ S, ∀ y ∈ K x, comp y = comp x := fun x hx y hy => by
    have hsub := connectedComponentIn_subset S x
    let ψ : K x → D.link := fun z => ⟨_, hlink z.1 (hsub z.2)⟩
    have hψ : Continuous ψ := (continuous_subtype_val.comp (e.symm.continuous.comp
      (LiftedSpace.lipschitz_proj_completion.continuous.comp continuous_subtype_val))).subtype_mk _
    have : PreconnectedSpace (K x) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hc := (isPreconnected_range (ConnectedComponents.continuous_coe.comp hψ)).subsingleton
      (mem_range_self (⟨y, hy⟩ : K x)) (mem_range_self ⟨x, mem_connectedComponentIn hx⟩)
    rw [hcompeq y (hsub hy), hcompeq x hx]
    exact hc
  -- the neighbourhoods
  have hScl : IsClosed (singularSet e) := isOpen_compl_iff.1 (hrange ▸ h.isOpen_range)
  have hfin := D.finite_components
  obtain ⟨δ, hδ, hsep, -, hnear⟩ := exists_uniform_separation (h := h) hrange hS
    hScl.isCompact
  have hcusp : deformedLinkVolume.cusps D.link a = ∅ :=
    eq_empty_of_forall_notMem fun z ⟨_, h0⟩ => ha _ h0
  let ι : D.Space → Y := fun z => e ⟨z, by rw [hcusp]; exact notMem_empty z⟩
  have hι : Continuous ι := e.continuous.comp (continuous_id.subtype_mk _)
  let T : ConnectedComponents D.link → Set Y :=
    fun c => ι '' {z | ∃ hz : z ∈ D.link, ConnectedComponents.mk ⟨z, hz⟩ = c}
  have hTne : ∀ c, (T c).Nonempty := fun c => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨_, z, ⟨hz, rfl⟩, rfl⟩
  have hT : ∀ c, IsClosed (T c) := fun c => by
    have h1 : IsClosed {z | ∃ hz : z ∈ D.link, ConnectedComponents.mk ⟨z, hz⟩ = c} := by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      convert D.isClosed_link.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_connectedComponent (x := y)) using 1
      ext z
      simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_ofPred_eq,
        ConnectedComponents.coe_eq_coe']
    have : T c = e '' {z | ∃ hz : (z : D.Space) ∈ D.link,
        ConnectedComponents.mk ⟨(z : D.Space), hz⟩ = c} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.1, hz, rfl⟩
    rw [this, e.isClosed_image]
    exact h1.preimage continuous_subtype_val
  have hTdisj : Pairwise fun c c' => Disjoint (T c) (T c') := fun c c' hne => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩ ⟨z', ⟨hz', rfl⟩, hzz⟩
    obtain rfl : z' = z := congrArg Subtype.val (e.injective hzz)
    exact hne rfl
  obtain ⟨η, hη, hgap⟩ : ∃ η > 0, ∀ c c', c ≠ c' → ∀ y ∈ T c, η ≤ infDist y (T c') := by
    have : Fintype (ConnectedComponents D.link) := Fintype.ofFinite _
    have hpair : ∀ c c', c ≠ c' → ∃ r > 0, ∀ y ∈ T c, r ≤ infDist y (T c') := fun c c' hne => by
      obtain ⟨y₀, hy₀, hmin⟩ := (hT c).isCompact.exists_isMinOn (hTne c)
        (continuous_infDist_pt (T c')).continuousOn
      exact ⟨_, ((hT c').notMem_iff_infDist_pos (hTne c')).1
        (Set.disjoint_left.1 (hTdisj hne) hy₀), fun y hy => hmin hy⟩
    choose! r hr hrle using hpair
    refine ⟨(insert 1 ((Finset.univ.filter fun x : _ × _ => x.1 ≠ x.2).image
      fun x => r x.1 x.2)).min' (Finset.insert_nonempty _ _), ?_, fun c c' hne y hy => ?_⟩
    · refine (Finset.lt_min'_iff _ _).2 fun s hs => ?_
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact one_pos
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
        exact hr _ _ (Finset.mem_filter.1 hx).2
    · exact (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ (c, c'), hne⟩)))).trans (hrle c c' hne y hy)
  set ε := min δ η / 4 with hεdef
  have hε : 0 < ε := by positivity
  let nbhd := fun c => {z : D.Space | infDist (ι z) (T c) < ε}
  have hclnbhd : ∀ c, closure (nbhd c) ⊆ {z | infDist (ι z) (T c) ≤ ε} := fun c =>
    closure_minimal (fun z hz => le_of_lt (show infDist _ _ < ε from hz))
      (isClosed_le ((continuous_infDist_pt _).comp hι) continuous_const)
  -- a singular point near each point over a neighbourhood
  let cw : E → X := fun w => ((↑) : LiftedSpace h → X) w
  have hpt : ∀ w : E, ∃ x : X, ∀ c, (p w : D.Space) ∈ nbhd c →
      x ∈ S ∧ comp x = c ∧ dist (cw w) x < ε := fun w => by
    by_cases hw : ∃ c, (p w : D.Space) ∈ nbhd c
    · obtain ⟨c, hc⟩ := hw
      obtain ⟨y, hy, hyd⟩ := (infDist_lt_iff (hTne c)).1 hc
      obtain ⟨z, ⟨hz, hzc⟩, rfl⟩ := hy
      have hδε : ε ≤ δ := by linarith [min_le_left δ η]
      obtain ⟨x, hxy, hxd⟩ := hnear w (ι z) ⟨_, hz, rfl⟩
        (lt_of_lt_of_le hyd hδε)
      have hxS : x ∈ S := fun hmem => by
        rw [range_coe, mem_preimage, hxy, hrange] at hmem
        exact hmem ⟨_, hz, rfl⟩
      refine ⟨x, fun c' hc' => ?_⟩
      obtain rfl : c = c' := by
        by_contra hne
        have h1 := hgap c c' hne (ι z) ⟨z, ⟨hz, hzc⟩, rfl⟩
        have h2 := infDist_le_infDist_add_dist (x := ι z) (y := ι (p w).1) (s := T c')
        have h3 : infDist (ι (p w).1) (T c') < ε := hc'
        rw [dist_comm] at hyd
        linarith [min_le_right δ η]
      refine ⟨hxS, ?_, hxd.trans_lt hyd⟩
      rw [hcompeq x hxS, ← hzc]
      congr 1
      refine Subtype.ext ?_
      show ((e.symm (LiftedSpace.proj x)) : D.Space) = z
      rw [hxy, e.symm_apply_apply]
    · exact ⟨x₀, fun c hc => absurd ⟨c, hc⟩ hw⟩
  choose pt hpt using hpt
  refine Periphery.exists_of_action hp S comp (fun x hx => ?_) hSmul (fun φ x hx => ?_)
    (fun x hx y hy hxy => ?_) (fun x hx y hy φ hφ hfix hkeep => ?_)
    (fun x hx φ n hn hfix hkeep => ?_) (fun x hx => ?_) (fun L σ => ?_) (fun x hx => ?_) hdist hcross nbhd
    (fun c => {z | infDist (ι z) (T c) < ε / 2})
    (fun c => isOpen_lt ((continuous_infDist_pt _).comp hι) continuous_const)
    (fun c => isOpen_lt ((continuous_infDist_pt _).comp hι) continuous_const)
    (fun y => ?_) (fun c => ?_) (fun c c' hne => ?_) pt (fun c w hw => ?_) (fun c w hw => ?_)
    fun c φ w hw => ?_
  · obtain ⟨τ, hτ⟩ := exists_isTurn hrange hS hx
    obtain ⟨τ', rfl⟩ := hincl τ
    refine ⟨τ', ?_, fun n hn => hτ.2 n (by rw [← map_zpow, hn, map_one])⟩
    ext φ
    rw [hstab]
    refine (hτ.1 (incl φ)).trans ?_
    simp only [Subgroup.mem_zpowers_iff, ← map_zpow, hinj.eq_iff]
  · have hφx : ρ φ x ∈ S := hSmul φ x hx
    show comp (ρ φ x) = comp x
    rw [hcompeq _ hφx, hcompeq x hx]
    congr 1
    refine Subtype.ext ?_
    show ((e.symm (LiftedSpace.proj (ρ φ x))) : D.Space) = (e.symm (LiftedSpace.proj x)).1
    rw [hproj]
  · exact hcompK y hy x (((hK x hx y hy).1 hxy) ▸ mem_connectedComponentIn hx)
  · have hne : incl φ ≠ 1 := fun e' => hφ (hinj (e'.trans (map_one incl).symm))
    refine (hK x hx y hy).2 (component_eq_of_image_eq hrange hS hx hne hfix hy ?_).symm
    exact (himage φ y hy).trans ((hK _ (hSmul φ y hy) y hy).1 hkeep)
  · have hK' : ρ φ '' K x = K x :=
      (himage φ x hx).trans ((hK _ (hSmul φ x hx) x hx).1 hkeep)
    obtain ⟨dev, hdev⟩ := exists_dev h
    obtain ⟨γ, hγ, hrγ, hiso⟩ := exists_image_eq_range hrange hS hx hdev
    -- the slide read on the line
    choose s hs hsγ using fun t => (hrγ.symm.subset ⟨t, rfl⟩ : γ t ∈ extend dev '' K x)
    have hmaps : ∀ z ∈ K x, ρ φ z ∈ K x := fun z hz => hK' ▸ mem_image_of_mem _ hz
    choose f hf using fun t => (hrγ.subset (mem_image_of_mem _ (hmaps _ (hs t))) :
      extend dev (ρ φ (s t)) ∈ range γ)
    have hfiso : Isometry f := Isometry.of_dist_eq fun t t' => by
      rw [← hγ.dist_eq, hf, hf, hiso _ (hmaps _ (hs t)) _ (hmaps _ (hs t')), (ρ φ).dist_eq,
        ← hiso _ (hs t) _ (hs t'), hsγ, hsγ, hγ.dist_eq]
    have hsinj : ∀ {z}, z ∈ K x → ∀ {t}, γ t = extend dev z → s t = z := fun {z} hz {t} ht =>
      dist_eq_zero.1 (by rw [← hiso _ (hs t) _ hz, hsγ, ht, dist_self])
    have hst : ∀ t, s (f t) = ρ φ (s t) := fun t => hsinj (hmaps _ (hs t)) (hf t)
    have hiter : ∀ (m : ℕ) t, s (f^[m] t) = ρ (φ ^ m) (s t) := fun m => by
      induction m with
      | zero => intro t; simp
      | succ m ih =>
        intro t
        rw [Function.iterate_succ_apply', hst, ih, pow_succ', map_mul]
        rfl
    obtain ⟨t, ht⟩ := hrγ.subset (mem_image_of_mem _ (mem_connectedComponentIn hx))
    have htx : s t = x := hsinj (mem_connectedComponentIn hx) ht
    have hN : ρ (φ ^ n.natAbs) x = x := by
      rcases Int.natAbs_eq n with he | he
      · rw [← zpow_natCast, ← he]; exact hfix
      · have hfix' : ρ (φ ^ n) x = x := hfix
        rw [he, zpow_neg, zpow_natCast, map_inv] at hfix'
        conv_lhs => arg 2; rw [← hfix']
        exact (ρ (φ ^ n.natAbs)).apply_symm_apply x
    have hsfix : f^[n.natAbs] t = t := hγ.injective <| by
      rw [← hsγ (f^[n.natAbs] t), hiter, htx, hN, ← htx, hsγ]
    obtain ⟨u, hu⟩ := Real.exists_fixedPoint_of_iterate hfiso (Int.natAbs_ne_zero.2 hn) hsfix
    have hsu : ρ φ (s u) = s u := by rw [← hst, hu]
    have hstabeq := (hK (s u) (connectedComponentIn_subset _ _ (hs u)) x hx).2
      (connectedComponentIn_eq (hs u)).symm
    exact (hstab x φ).1 (hstabeq ▸ (hstab (s u) φ).2 hsu)
  · have hcpt : IsCompact (connectedComponentIn (singularSet e) (LiftedSpace.proj x)) := by
      have hy : LiftedSpace.proj x ∈ singularSet e := by
        by_contra hne
        exact hx (by rw [range_coe, mem_preimage, hrange]; exact hne)
      rw [connectedComponentIn_eq_image hy]
      exact (hScl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent).isCompact
    obtain ⟨φ, hφK, hφfix⟩ := exists_translation hrange hS hx hcpt
    obtain ⟨φ', rfl⟩ := hincl φ
    refine ⟨φ', (hK _ (hSmul φ' x hx) x hx).2 ((himage φ' x hx).symm.trans hφK), ?_⟩
    exact hφfix x (mem_connectedComponentIn hx)
  · obtain ⟨x, hx, hc, hturn⟩ := hmer L σ
    refine ⟨x, hx, (hcompeq x hx).trans hc, ?_⟩
    ext φ
    rw [hstab]
    refine (hturn.1 (incl φ)).trans ?_
    simp only [Subgroup.mem_zpowers_iff]
    show (∃ k : ℤ, incl (PieceLift.meridian hp L (σ 0) (σ 1)) ^ k = incl φ) ↔ _
    simp only [← map_zpow, hinj.eq_iff]
  · obtain ⟨L, σ, hc, hfix⟩ := hsurj x hx
    exact ⟨L, σ, (hcompeq x hx).trans hc, hfix⟩
  · show infDist (ι y.1) (T (ConnectedComponents.mk y)) < ε / 2
    rw [infDist_zero_of_mem (show ι y.1 ∈ T (ConnectedComponents.mk y) from ⟨y.1, ⟨y.2, rfl⟩, rfl⟩)]
    positivity
  · refine (closure_minimal (fun z hz => le_of_lt (show infDist _ _ < ε / 2 from hz))
      (isClosed_le ((continuous_infDist_pt _).comp hι) continuous_const)).trans fun z hz => ?_
    show infDist _ _ < ε
    linarith [show infDist (ι z) (T c) ≤ ε / 2 from hz]
  · refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h1 : infDist (ι z) (T c) < ε + ε / 2 := by
      linarith [show infDist (ι z) (T c) ≤ ε from hclnbhd c hz]
    obtain ⟨y, hy, hyd⟩ := (infDist_lt_iff (hTne c)).1 h1
    have h2 := hgap c c' hne y hy
    have h3 := infDist_le_infDist_add_dist (x := y) (y := ι z) (s := T c')
    rw [dist_comm] at hyd
    linarith [show infDist (ι z) (T c') ≤ ε from hclnbhd c' hz', min_le_right δ η]
  · exact ⟨(hpt w c hw).1, (hpt w c hw).2.1⟩
  · have hcont : Continuous cw := Completion.continuous_coe (LiftedSpace h)
    filter_upwards [((isOpen_lt ((continuous_infDist_pt _).comp hι) continuous_const).preimage
        (continuous_subtype_val.comp hp.continuous)).mem_nhds hw,
      hcont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)] with w' hw' hd
    obtain ⟨h1, -, h1d⟩ := hpt w c hw
    obtain ⟨h2, -, h2d⟩ := hpt w' c hw'
    refine (hK _ h2 _ h1).2 (hsep (pt w) h1 (pt w') h2 ?_)
    rw [mem_preimage, mem_ball] at hd
    rw [dist_comm] at h2d
    linarith [dist_triangle (pt w) (cw w) (pt w'),
      dist_triangle (cw w) (cw w') (pt w'),
      dist_comm (pt w) (cw w),
      dist_comm (cw w) (cw w'),
      dist_comm (cw w') (pt w'), min_le_left δ η]
  · have hw' : (p (φ.1 w) : D.Space) ∈ nbhd c := by
      rw [show p (φ.1 w) = p w from congrFun φ.2 w]; exact hw
    obtain ⟨h1, -, h1d⟩ := hpt w c hw
    obtain ⟨h2, -, h2d⟩ := hpt (φ.1 w) c hw'
    refine (hK _ (hSmul φ _ h1) _ h2).2 (hsep _ h2 _ (hSmul φ _ h1) ?_)
    have h3 : ρ φ (cw w) = (cw (φ.1 w)) :=
      LiftedSpace.deckIsometry_coe _ _ _
    have h4 := (ρ φ).dist_eq (cw w) (pt w)
    rw [h3] at h4
    linarith [dist_triangle (pt (φ.1 w)) (cw (φ.1 w)) (ρ φ (pt w)),
      dist_comm (cw (φ.1 w)) (pt (φ.1 w)), min_le_left δ η]

end FundamentalShadowLink
