import Canon.Other.Proofs.Lemmas.Manifold.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRims
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscUnion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.BoundedSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.HalfDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible

/-!
# The sides of a half disc in a taut piece

Beside the arc of a half disc of the sheet the disc reaches a core, or crosses the sutures twice,
or does neither. With the half disc such a side is a disc with rim in the edge; so one crossing is
impossible, and if there is none the rim bounds, in a taut piece, a disc of the edge which the
discs meet in an arc: a clean bigon at the rim of the sheet.

## Main results

* `Canon.Sutured.Frame.IsHalfDisc.exists_cleanBigon_or_sides`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {D : Set N} {s : ℝ} {f : ℂ → N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- A function extends from near a closed set so as to be positive on a set where it is so near
it. -/
private theorem exists_eq_near_pos [NormalSpace N] {K L : Set N} (hK : IsClosed K) {g : N → ℝ}
    (hg : Continuous g) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ L → 0 < g y) :
    ∃ e : N → ℝ, Continuous e ∧ (∀ x ∈ K, e =ᶠ[𝓝 x] g) ∧ ∀ y ∈ L, 0 < e y := by
  obtain ⟨V, hV, hKV, hVg⟩ := eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 h)
  obtain ⟨C, hC, hKC, hCV⟩ := normal_exists_closure_subset hK hV hKV
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed (isClosed_closure (s := C))
    hV.isClosed_compl (disjoint_left.2 fun y hy hy' => hy' (hCV hy))
  refine ⟨fun y => g y + χ y * (1 + |g y|), hg.add (χ.continuous.mul (continuous_const.add hg.abs)),
    fun x hx => ?_, fun y hy => ?_⟩
  · filter_upwards [hC.mem_nhds (hKC hx)] with y hy
    simp [show χ y = 0 from hχ0 (subset_closure hy)]
  · by_cases hyV : y ∈ V
    · nlinarith [hVg y hyV hy, (hχ y).1, abs_nonneg (g y)]
    · simp only [show χ y = 1 from hχ1 hyV, one_mul]
      linarith [neg_abs_le (g y)]

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A side of the arc off the cores and the half disc form a disc with rim in the edge. -/
private theorem IsHalfDisc.exists_capped (h : F.IsHalfDisc φ D s f) {S : Set N} (hSD : S ⊆ D)
    {p : ℂ → N} (hp : IsDiscMap p) (hpS : p '' closedBall 0 1 = S)
    (hps : p '' sphere 0 1 = S ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} ∪
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hcore : ∀ i, Disjoint S {y | F.core i y = 0}) :
    ∃ g : ℂ → N, IsDiscMap g ∧ g '' closedBall 0 1 = S ∪ f '' closedBall 0 1 ∧
      g '' sphere 0 1 = g '' closedBall 0 1 ∩ P.edge := by
  obtain ⟨g, hg, hgi, hgs⟩ := hp.exists_union h.isDiscMap
    (hps ▸ fun y hy => .inr hy)
    (fun y hy => h.inter_discSet.le ⟨hy.2, F.subset_discSet h.mem_discs (hSD (hpS ▸ hy.1))⟩)
  rw [hpS] at hgi
  refine ⟨g, hg, hgi, Subset.antisymm (fun y hy => ?_) fun y hy => ?_⟩
  · rw [hgi]
    rcases hgs.le hy with ⟨hy, hyU⟩ | hy
    · obtain ⟨hyS, hy0 | ⟨i, hi⟩⟩ := (hps.le hy).resolve_right hyU
      · exact ⟨.inl hyS, hy0⟩
      · exact absurd hi (disjoint_left.1 (hcore i) hyS)
    · exact ⟨.inr (h.inter_edge.ge hy).1, (h.inter_edge.ge hy).2⟩
  · rw [hgs]
    rw [hgi] at hy
    by_cases hyf : y ∈ f '' closedBall 0 1
    · exact .inr (h.inter_edge.le ⟨hyf, hy.2⟩)
    · refine .inl ⟨hps.ge (.inl ⟨hy.1.resolve_right hyf, .inl hy.2⟩), fun hU => hyf ?_⟩
      exact (h.inter_discSet.ge hU).1

omit [SigmaCompactSpace N] in
/-- A side of the arc off the cores does not cross the sutures just once. -/
private theorem IsHalfDisc.two_le_ncard_side (h : F.IsHalfDisc φ D s f) {S S' : Set N}
    (hu : S ∪ S' = D) (hi : S ∩ S' = f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) (hS' : IsClosed S')
    {p : ℂ → N} (hp : IsDiscMap p) (hpS : p '' closedBall 0 1 = S)
    (hps : p '' sphere 0 1 = S ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} ∪
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hcore : ∀ i, Disjoint S {y | F.core i y = 0}) {z : N} (hzS : z ∈ S) (hzs : z ∈ P.sutures) :
    2 ≤ (S ∩ P.sutures).ncard := by
  have hSD : S ⊆ D := hu ▸ subset_union_left
  obtain ⟨g, hg, hgi, hgs⟩ := h.exists_capped hSD hp hpS hps hcore
  have hzd := F.subset_discSet h.mem_discs (hSD hzS)
  have hzn : z ∉ S' := fun hz' =>
    disjoint_left.1 h.off_sutures (h.inter_discSet.ge (hi.le ⟨hzS, hz'⟩)).1 hzs
  have hnear : ∀ᶠ v in 𝓝 z, v ∈ discSet P F.core F.disc → v ∈ S := by
    filter_upwards [F.eventually_mem_of_mem_discs h.mem_discs (hSD hzS),
      hS'.isOpen_compl.mem_nhds hzn] with v hv hv' hvd
    exact (hu.ge (hv hvd)).resolve_right hv'
  obtain ⟨W, hW, hzW, hWU, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
      ((Complex.imCLM.contMDiff.comp F.contMDiff) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im)))
    (F.transverse_sutures z hzd hzs.1 hzs.2) (inter_mem hnear (F.eventually_mem_discSet_iff hzd))
  have hrim : ∀ v ∈ W, P.height v = 0 → (F.disc v).im = 0 → v ∈ g '' sphere 0 1 := by
    intro v hv hv0 hvd
    have hvS := (hWU hv).2.2
      ⟨hv0.ge, fun i hi => absurd hi (F.core_neg_of_mem_sutures hzs i).ne, hvd⟩
    exact hgs.ge ⟨hgi.ge (.inl ((hWU hv).1 hvS)), hv0⟩
  have hfreq : ∀ c : ℝ, c ≠ 0 → ∃ᶠ v in 𝓝[g '' sphere 0 1] z, 0 < c * P.sign v := by
    intro c hc
    refine frequently_nhdsWithin_iff.2 (mem_closure_iff_frequently.1 ?_)
    refine closure_mono (s := W ∩ (fun v => (P.height v, P.sign v, (F.disc v).im)) ⁻¹'
      ({0} ×ˢ {r : ℝ | 0 < c * r} ×ˢ ({0} : Set ℝ)))
      (t := {v | 0 < c * P.sign v ∧ v ∈ g '' sphere 0 1}) (fun v hv => ⟨hv.2.2.1,
        hrim v hv.1 hv.2.1 hv.2.2.2⟩) ((hbox _ ((convex_singleton _).prod
          (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)).prod
            (convex_singleton _)))).2 z hzW ?_)
    rw [closure_prod_eq, closure_prod_eq]
    refine ⟨subset_closure hzs.1, ?_, subset_closure (by simp [show F.disc z = 1 from hzd.2])⟩
    refine mem_closure_of_tendsto (f := fun r => r * c) (b := 𝓝[>] (0 : ℝ))
      (((continuous_id.mul continuous_const).tendsto' 0 (P.sign z)
        (by simp [hzs.2])).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    show 0 < c * (r * c)
    nlinarith [mul_pos hr (mul_self_pos.2 hc)]
  obtain ⟨y, hy, hyz, hys⟩ := hg.exists_second_zero P.continuous_sign.continuousOn
    (hgs.ge ⟨hgi.ge (.inl hzS), hzs.1⟩) (by simpa using hfreq 1 one_ne_zero)
    ((hfreq (-1) (by norm_num)).mono fun v hv => by linarith) hzs.2
  obtain ⟨hyT, hy0⟩ := hgs.le hy
  have hyS : y ∈ S := (hgi.le hyT).resolve_right fun hyf =>
    disjoint_left.1 h.off_sutures hyf ⟨hy0, hys⟩
  exact (one_lt_ncard (F.finite_discSet_inter_sutures.subset (inter_subset_inter_left _
    (hSD.trans (F.subset_discSet h.mem_discs))))).2 ⟨z, ⟨hzS, hzs⟩, y, ⟨hyS, hy0, hys⟩, hyz.symm⟩

/-- A side of the arc without cores and sutures gives a clean bigon at the rim of the sheet. -/
private theorem IsHalfDisc.exists_cleanBigon [SimplyConnectedSpace N]
    (h : F.IsHalfDisc φ D s f) (hφ : P.IsSheet φ) (hN : IsOrientableManifold 3 N)
    (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) {S S' : Set N}
    (hu : S ∪ S' = D) (hi : S ∩ S' = f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hS' : IsPreconnected (S' \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})) {t : ℝ}
    (ht : t = 1 ∨ t = -1)
    (hnear : ∀ a ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im},
      ∀ᶠ y in 𝓝 a, y ∈ D → (y ∈ S ↔ 0 ≤ t * (φ y).im))
    {p p' : ℂ → N} (hp : IsDiscMap p) (hpS : p '' closedBall 0 1 = S)
    (hps : p '' sphere 0 1 = S ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} ∪
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hp' : IsDiscMap p') (hpS' : p' '' closedBall 0 1 = S')
    (hpU' : p' '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} = f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hcore : ∀ i, Disjoint S {y | F.core i y = 0}) (hsut : Disjoint S P.sutures) :
    ∃ g : ℂ → N, IsDiscMap g ∧ g '' closedBall 0 1 ⊆ P.edge \ P.sutures ∧
      (∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
      g '' closedBall 0 1 ∩ discSet P F.core F.disc = g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
      MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}) := by
  classical
  have := Manifold.metrizableSpace (𝓡 3) N
  set U := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set K := f '' closedBall 0 1
  have hSD : S ⊆ D := hu ▸ subset_union_left
  have hS'D : S' ⊆ D := hu ▸ subset_union_right
  have hdisc := F.subset_discSet h.mem_discs
  have hSc : IsClosed S := hpS ▸ hp.isCompact_image.isClosed
  have hS'c : IsClosed S' := hpS' ▸ hp'.isCompact_image.isClosed
  have hKc : IsClosed K := h.isDiscMap.isCompact_image.isClosed
  have hUK : U ⊆ K := fun y hy => (h.inter_discSet.ge hy).1
  have hKS : ∀ y ∈ K, y ∈ discSet P F.core F.disc → y ∈ U :=
    fun y hy hyd => h.inter_discSet.le ⟨hy, hyd⟩
  have hUS : U ⊆ S := fun y hy => (hi.ge hy).1
  have hSneg : ∀ y ∈ S, ∀ i, F.core i y < 0 := fun y hy i =>
    ((hdisc (hSD hy)).1.2 i).lt_of_ne fun h0 => disjoint_left.1 (hcore i) hy h0
  have hs0 : s ≠ 0 := by rcases h.sign_eq with rfl | rfl <;> norm_num
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  have hφc := hφ.contMDiff.continuous
  have hdsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  -- near a point of the level it is where `Im φ` is zero on the piece
  have hone : ∀ x, φ x = 1 → ∀ᶠ v in 𝓝 x, 0 ≤ P.height v → (φ v).im = 0 → v ∈ P.sheet φ := by
    intro x hx
    filter_upwards [(Complex.continuous_re.comp hφc).continuousAt.eventually_const_lt
      (show (0 : ℝ) < (φ x).re by simp [hx])] with v hv hv0 him
    replace hv : 0 < (φ v).re := hv
    refine ⟨hv0, Complex.ext ?_ (by simpa using him)⟩
    have := (Complex.abs_re_eq_norm.2 him).trans (hφ.norm_eq_one v hv0)
    rw [abs_of_pos hv] at this
    simpa using this
  -- the two constraints
  obtain ⟨e, he, heS, hepos⟩ := exists_eq_near_pos (L := K \ U) hSc
    (g := fun y => s * (F.disc y).im) (continuous_const.mul hdsm.continuous) fun x hx => by
      by_cases hxK : x ∈ K
      · have hxU := hKS x hxK (hdisc (hSD hx))
        filter_upwards [h.eventually_mem_arc x hxU,
          F.eventually_mem_discSet_iff (hdisc (hSD hx))] with v hv hvd hvKU
        have hvs := h.subset_sheet hvKU.1
        refine ((hv hvs).1 hvKU.1).lt_of_ne fun h0 => hvKU.2 (hKS v hvKU.1 (hvd.2
          ⟨hvs.1, fun i hi => absurd hi (hSneg x hx i).ne,
            (mul_eq_zero.1 h0.symm).resolve_left hs0⟩))
      · filter_upwards [hKc.isOpen_compl.mem_nhds hxK] with v hv hvKU
        exact absurd hvKU.1 hv
  obtain ⟨e', he', heK, hepos'⟩ := exists_eq_near_pos (L := S \ U) hKc
    (g := fun y => t * (φ y).im) (continuous_const.mul (Complex.continuous_im.comp hφc))
    fun x hx => by
      by_cases hxS : x ∈ S
      · have hxU := hKS x hx (hdisc (hSD hxS))
        filter_upwards [hnear x hxU, hone x (h.subset_sheet hx).2, h.eventually_mem_arc x hxU]
          with v hv hv1 hva hvSU
        have hvd := hdisc (hSD hvSU.1)
        refine ((hv (hSD hvSU.1)).1 hvSU.1).lt_of_ne fun h0 => hvSU.2 (hKS v ?_ hvd)
        refine (hva (hv1 hvd.1.1 ((mul_eq_zero.1 h0.symm).resolve_left ht0))).2 ?_
        simp [show F.disc v = 1 from hvd.2]
      · filter_upwards [hSc.isOpen_compl.mem_nhds hxS] with v hv hvSU
        exact absurd hvSU.1 hv
  obtain ⟨g, hg, hgi, hgs⟩ := h.exists_capped hSD hp hpS hps hcore
  set T := g '' closedBall 0 1
  have hmemT : ∀ v, v ∈ T ↔ v ∈ S ∨ v ∈ K := fun v => Set.ext_iff.1 hgi v
  -- the disc and the two constraints near its points
  have hnK : ∀ x ∈ K, x ∉ U → ∀ᶠ v in 𝓝 x, 0 ≤ P.height v →
      0 < e v ∧ e' v = t * (φ v).im ∧ (v ∈ T ↔ (φ v).im = 0) := by
    intro x hx hxU
    have hxS : x ∉ S := fun hxS => hxU (hKS x hx (hdisc (hSD hxS)))
    filter_upwards [he.continuousAt.eventually_const_lt (hepos x ⟨hx, hxU⟩), heK x hx,
      hone x (h.subset_sheet hx).2, h.eventually_mem x hx hxU,
      hSc.isOpen_compl.mem_nhds hxS] with v h1 h2 h3 h4 h5 hv0
    refine ⟨h1, h2, (hmemT v).trans ⟨fun h' => ?_, fun h' => .inr (h4 (h3 hv0 h'))⟩⟩
    simp [show φ v = 1 from (h.subset_sheet (h'.resolve_left h5)).2]
  have hnS : ∀ x ∈ S, x ∉ U → ∀ᶠ v in 𝓝 x, 0 ≤ P.height v →
      0 < e' v ∧ e v = s * (F.disc v).im ∧ (v ∈ T ↔ (F.disc v).im = 0) := by
    intro x hx hxU
    have hxK : x ∉ K := fun hxK => hxU (hKS x hxK (hdisc (hSD hx)))
    filter_upwards [he'.continuousAt.eventually_const_lt (hepos' x ⟨hx, hxU⟩), heS x hx,
      F.eventually_mem_iff_of_core_neg h.mem_discs (hSD hx) (hSneg x hx),
      hS'c.isOpen_compl.mem_nhds (fun hx' => hxU (hi.le ⟨hx, hx'⟩)),
      hKc.isOpen_compl.mem_nhds hxK] with v h1 h2 h3 h4 h5 hv0
    exact ⟨h1, h2, (hmemT v).trans ⟨fun h' => (h3.1 (hSD (h'.resolve_right h5))).2,
      fun h' => .inl ((hu.ge (h3.2 ⟨hv0, h'⟩)).resolve_right h4)⟩⟩
  have hnU : ∀ x ∈ U, ∀ᶠ v in 𝓝 x, 0 ≤ P.height v →
      e v = s * (F.disc v).im ∧ e' v = t * (φ v).im ∧
      (v ∈ T ↔ (φ v).im = 0 ∧ 0 ≤ s * (F.disc v).im ∨ (F.disc v).im = 0 ∧ 0 ≤ t * (φ v).im) := by
    intro x hx
    filter_upwards [heS x (hUS hx), heK x (hUK hx), hnear x hx, h.eventually_mem_arc x hx,
      hone x (h.subset_sheet (hUK hx)).2,
      F.eventually_mem_iff_of_core_neg h.mem_discs (h.arc_subset hx) (hSneg x (hUS hx))]
      with v h1 h2 h3 h4 h5 h6 hv0
    refine ⟨h1, h2, (hmemT v).trans (or_comm.trans (or_congr ⟨fun h' => ?_, fun h' => ?_⟩
      ⟨fun h' => ⟨(h6.1 (hSD h')).2, (h3 (hSD h')).1 h'⟩,
        fun h' => (h3 (h6.2 ⟨hv0, h'.1⟩)).2 h'.2⟩))⟩
    · exact ⟨by simp [show φ v = 1 from (h.subset_sheet h').2], (h4 (h.subset_sheet h')).1 h'⟩
    · exact (h4 (h5 hv0 h'.1)).2 h'.2
  set A : Set N := {v | 0 < e v ∧ 0 < e' v}
  -- off the disc the quadrant is open and closed
  have hconst : ∀ B : Set N, B = A ∨ B = Aᶜ → ∀ᶠ v in 𝓝ˢ T, 0 ≤ P.height v → v ∉ T →
      ∀ᶠ w in 𝓝 v, 0 ≤ P.height w → (w ∈ B ↔ v ∈ B) := by
    intro B hB
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have hform : ∀ᶠ v in 𝓝 x, 0 ≤ P.height v →
        e v = 0 ∧ 0 ≤ e' v ∨ e' v = 0 ∧ 0 ≤ e v → v ∈ T := by
      rcases (hmemT x).1 hx with hxS | hxK
      · by_cases hxU : x ∈ U
        · filter_upwards [hnU x hxU] with v hv hv0 h'
          obtain ⟨h1, h2, h3⟩ := hv hv0
          rw [h1, h2, mul_eq_zero, or_iff_right hs0, mul_eq_zero, or_iff_right ht0] at h'
          exact h3.2 h'.symm
        · filter_upwards [hnS x hxS hxU] with v hv hv0 h'
          obtain ⟨h1, h2, h3⟩ := hv hv0
          exact h3.2 ((mul_eq_zero.1 (h2.symm.trans
            (h'.resolve_right fun h'' => h1.ne' h''.1).1)).resolve_left hs0)
      · by_cases hxU : x ∈ U
        · filter_upwards [hnU x hxU] with v hv hv0 h'
          obtain ⟨h1, h2, h3⟩ := hv hv0
          rw [h1, h2, mul_eq_zero, or_iff_right hs0, mul_eq_zero, or_iff_right ht0] at h'
          exact h3.2 h'.symm
        · filter_upwards [hnK x hxK hxU] with v hv hv0 h'
          obtain ⟨h1, h2, h3⟩ := hv hv0
          exact h3.2 ((mul_eq_zero.1 (h2.symm.trans
            (h'.resolve_left fun h'' => h1.ne' h''.1).1)).resolve_left ht0)
    filter_upwards [hform] with v hv hv0 hvT
    suffices hA : ∀ᶠ w in 𝓝 v, (w ∈ A ↔ v ∈ A) by
      refine hA.mono fun w hw _ => ?_
      rcases hB with rfl | rfl
      exacts [hw, not_congr hw]
    rcases lt_trichotomy (e v) 0 with h1 | h1 | h1
    · filter_upwards [he.continuousAt.eventually_lt_const h1] with w hw
      exact iff_of_false (fun h' => lt_asymm h'.1 hw) fun h' => lt_asymm h'.1 h1
    all_goals rcases lt_trichotomy (e' v) 0 with h2 | h2 | h2
    any_goals exact (he'.continuousAt.eventually_lt_const h2).mono fun w hw =>
      iff_of_false (fun h' => lt_asymm h'.2 hw) fun h' => lt_asymm h'.2 h2
    · exact absurd (hv hv0 (.inl ⟨h1, h2.ge⟩)) hvT
    · exact absurd (hv hv0 (.inl ⟨h1, h2.le⟩)) hvT
    · exact absurd (hv hv0 (.inr ⟨h2, h1.le⟩)) hvT
    · filter_upwards [he.continuousAt.eventually_const_lt h1,
        he'.continuousAt.eventually_const_lt h2] with w hw hw'
      exact iff_of_true ⟨hw, hw'⟩ ⟨h1, h2⟩
  -- the disc in the edge
  have hTside : ∀ y ∈ T, y ∈ P.side ∧ ∀ i, F.core i y < 0 := fun y hy =>
    ((hmemT y).1 hy).elim (fun hy => ⟨(hdisc (hSD hy)).1.1, hSneg y hy⟩)
      fun hy => ⟨(h.subset_sheet hy).1, h.core_neg y hy⟩
  have hgm : MapsTo g (sphere 0 1) (P.edge \ P.sutures) := fun w hw => by
    obtain ⟨hT, h0⟩ := hgs.le (mem_image_of_mem g hw)
    exact ⟨h0, fun hs => ((hmemT _).1 hT).elim (fun hS => disjoint_left.1 hsut hS hs)
      fun hK => disjoint_left.1 h.off_sutures hK hs⟩
  obtain ⟨q, hq, hqm, hqs⟩ := hP.exists_disc_edge hN hne hg.continuousOn
    (fun w hw => (hTside _ (mem_image_of_mem g hw)).1)
    (hg.injOn.mono sphere_subset_closedBall) hgm
  have hrim : q '' sphere 0 1 = T ∩ P.edge := hqs.trans hgs
  have hsides := hq.exists_side_of_rim (A := A) P.hasPlaneCharts_edge (fun w hw => (hqm hw).1)
    fun y hy => by
      obtain ⟨hyT, hy0⟩ := hrim.le hy
      have hr : ∀ v, P.height v = 0 → (v ∈ q '' sphere 0 1 ↔ v ∈ T) := fun v hv =>
        ⟨fun h' => (hrim.le h').1, fun h' => hrim.ge ⟨h', hv⟩⟩
      by_cases hyU : y ∈ U
      · refine exists_quadrant_sides P.isCompactSide.contMDiff hφ.contMDiff_im hdsm
          (h.transverse_edge y hyU hy0) hy0 (by simp [(h.subset_sheet (hUK hyU)).2])
          (by simp [show F.disc y = 1 from (hdisc (h.arc_subset hyU)).2]) ht0 hs0 ?_
        filter_upwards [hnU y hyU] with v hv hv0
        obtain ⟨h1, h2, h3⟩ := hv hv0.ge
        exact ⟨by rw [show v ∈ A ↔ 0 < e v ∧ 0 < e' v from Iff.rfl, h1, h2, and_comm],
          (hr v hv0).trans h3⟩
      rcases (hmemT y).1 hyT with hyS | hyK
      · refine exists_line_sides P.isCompactSide.contMDiff hdsm
          (F.transverse_edge y (hdisc (hSD hyS)) hy0) hs0 ?_
        filter_upwards [hnS y hyS hyU] with v hv hv0
        obtain ⟨h1, h2, h3⟩ := hv hv0.ge
        exact ⟨by rw [show v ∈ A ↔ 0 < e v ∧ 0 < e' v from Iff.rfl, h2, and_iff_left h1],
          (hr v hv0).trans h3⟩
      · refine exists_line_sides P.isCompactSide.contMDiff hφ.contMDiff_im
          (hφ.transverse y hy0 (h.subset_sheet hyK).2) ht0 ?_
        filter_upwards [hnK y hyK hyU] with v hv hv0
        obtain ⟨h1, h2, h3⟩ := hv hv0.ge
        exact ⟨by rw [show v ∈ A ↔ 0 < e v ∧ 0 < e' v from Iff.rfl, h2, and_iff_right h1],
          (hr v hv0).trans h3⟩
  -- near the arc the other side is outside the quadrant
  have hother : ∀ a ∈ U, ∀ᶠ v in 𝓝 a, v ∈ S' \ U → 0 ≤ P.height v ∧ v ∉ T ∧ v ∉ A := by
    intro a ha
    filter_upwards [heS a (hUS ha)] with v hv hvS'
    have hvd := hdisc (hS'D hvS'.1)
    refine ⟨hvd.1.1, fun hvT => hvS'.2 (((hmemT v).1 hvT).elim (fun hS => hi.le ⟨hS, hvS'.1⟩)
      fun hK => hKS v hK hvd), fun hA => hA.1.ne' ?_⟩
    rw [hv]
    simp [show F.disc v = 1 from hvd.2]
  obtain ⟨a, ha⟩ : U.Nonempty := ⟨f 1, mem_image_of_mem f ⟨by simp, by simp⟩⟩
  have hacc : a ∈ closure (S' \ U) := by
    obtain ⟨w, hw, rfl⟩ : a ∈ p' '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := hpU'.ge ha
    refine closure_mono ?_ (hp'.mem_closure_image_ball hw.1.le)
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hpS'.le (mem_image_of_mem p' (ball_subset_closedBall hv)), fun hvU => ?_⟩
    obtain ⟨v', hv', he⟩ := hpU'.ge hvU
    rw [hp'.injOn (mem_closedBall_zero_iff.2 hv'.1.le) (ball_subset_closedBall hv) he] at hv'
    exact (mem_ball_zero_iff.1 hv).ne hv'.1
  have hS'T : Disjoint (S' \ U) T := disjoint_left.2 fun v hv hvT => hv.2
    (((hmemT v).1 hvT).elim (fun hS => hi.le ⟨hS, hv.1⟩) fun hK => hKS v hK (hdisc (hS'D hv.1)))
  obtain ⟨B, hB, hside⟩ : ∃ B, (B = A ∨ B = Aᶜ) ∧ ∀ y ∈ q '' sphere 0 1, ∀ᶠ v in 𝓝 y,
      v ∈ P.edge → v ∉ q '' sphere 0 1 → (v ∈ q '' closedBall 0 1 ↔ v ∈ B) :=
    hsides.elim (fun h' => ⟨A, .inl rfl, h'⟩) fun h' => ⟨Aᶜ, .inr rfl, h'⟩
  obtain ⟨W, -, -, hTW, hWe, hWs, hWc, hWB, -, hWsub⟩ :=
    F.exists_boundedSide hE hg hTside hgs hq hqm hqs (hconst B hB) hside
  obtain ⟨v, hv, hvS'⟩ := mem_closure_iff_nhds.1 hacc _
    ((hother a ha).and (hWB a (hgi.ge (.inr (hUK ha)))))
  obtain ⟨hv0, hvT, hvA⟩ := hv.1 hvS'
  -- the part holds no disc
  have hdiscW : ∀ C ∈ F.discs, C ⊆ W → False := by
    rintro _ ⟨x, hx, rfl⟩ hCW
    obtain ⟨y, hy, hys⟩ := nonempty_of_ncard_ne_zero (two_pos.trans_le (F.two_le_crossings x hx
      fun i => disjoint_left.2 fun y hy hy0 => disjoint_left.1 (hWc i) (hCW hy)
        ⟨(connectedComponentIn_subset _ _ hy).1.1, Eq.ge hy0⟩)).ne'
    exact disjoint_left.1 hWs (hCW hy) hys
  have hS'W : ((S' \ U) ∩ W).Nonempty → S' \ U ⊆ W :=
    hWsub _ hS' (fun y hy => (hdisc (hS'D hy.1)).1.1) hS'T
  rcases hB with rfl | rfl
  · -- the part lies in the quadrant and the discs meet it in the side
    have hS'out : Disjoint (S' \ U) W := disjoint_left.2 fun y hy hyW =>
      hvA ((hv.2 hv0 hvT).1 (hS'W ⟨y, hy, hyW⟩ hvS'))
    have hWd : ∀ y ∈ W, y ∈ discSet P F.core F.disc → y ∈ S := fun y hy hyd => by
      by_cases hyD : y ∈ D
      · exact (hu.ge hyD).elim id fun hyS' => hUS (by_contra fun hyU =>
          disjoint_left.1 hS'out ⟨hyS', hyU⟩ hy)
      · refine (hdiscW _ (mem_image_of_mem _ hyd) (hWsub _ isPreconnected_connectedComponentIn
          (fun z hz => (connectedComponentIn_subset _ _ hz).1.1) (disjoint_left.2 fun z hz hzT =>
            hyD ?_) ⟨y, mem_connectedComponentIn hyd, hy⟩)).elim
        have hzD : z ∈ D := ((hmemT z).1 hzT).elim (fun hS => hSD hS) fun hK =>
          h.arc_subset (hKS z hK (connectedComponentIn_subset _ _ hz))
        rw [← F.eq_of_mem_discs h.mem_discs hzD, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hyd
    have hqW : q '' closedBall 0 1 ⊆ W := fun y hy => (hWe.ge hy).1
    -- turned so that the lower half circle goes along the half disc
    have hlow : ∀ w ∈ lowerArc, f w ∈ q '' sphere 0 1 := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_lowerArc_iff.1 hw
      obtain ⟨hK, h0⟩ := h.inter_edge.ge ⟨w, ⟨h1, h2⟩, rfl⟩
      exact hrim.ge ⟨(hmemT _).2 (.inr hK), h0⟩
    set α : ℂ → ℂ := fun w => invFunOn q (sphere 0 1) (f w)
    have hlb : lowerArc ⊆ closedBall (0 : ℂ) 1 := fun w hw =>
      mem_closedBall_zero_iff.2 (mem_lowerArc_iff.1 hw).1.le
    obtain ⟨R, hR, hRα⟩ := exists_homeomorph_extend_lowerArc (α := α)
      ((continuousOn_invFunOn (isCompact_sphere _ _)
        (hq.continuousOn.mono sphere_subset_closedBall)
        (hq.injOn.mono sphere_subset_closedBall)).comp (h.isDiscMap.continuousOn.mono hlb) hlow)
      (fun w hw w' hw' he => h.isDiscMap.injOn (hlb hw) (hlb hw') (by
        rw [← invFunOn_eq (hlow w hw), ← invFunOn_eq (hlow w' hw')]
        exact congrArg q he))
      fun w hw => mem_sphere_zero_iff_norm.1 (invFunOn_mem (hlow w hw))
    obtain ⟨-, -, hRb⟩ := image_ball_of_norm_eq hR
    have hmaps : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun w hw => by simpa [hR] using hw
    have hqR : ∀ w ∈ lowerArc, q (R w) = f w := fun w hw => by
      rw [hRα hw]
      exact invFunOn_eq (hlow w hw)
    refine ⟨q ∘ R, hq.comp ⟨R.continuous.continuousOn, R.injective.injOn⟩ hmaps, ?_, ?_, ?_, ?_⟩
    all_goals try rw [image_comp q R (closedBall 0 1), hRb]
    · exact image_subset_iff.2 hqm
    · exact fun y hy i => lt_of_not_ge fun hi =>
        disjoint_left.1 (hWc i) (hqW hy) ⟨(hWe.ge hy).2.ge, hi⟩
    · rw [image_comp]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, hz, rfl⟩, hzd⟩
        have hzS := hWd _ (hqW (mem_image_of_mem q hz)) hzd
        obtain ⟨w, hw, hwz⟩ := hrim.ge ⟨(hmemT _).2 (.inl hzS), (hqm hz).1⟩
        obtain ⟨w, rfl⟩ := R.surjective w
        refine ⟨R w, mem_image_of_mem R ?_, hwz⟩
        have h1 : ‖w‖ = 1 := by simpa [hR] using hw
        refine ⟨h1, not_lt.1 fun hlt => ?_⟩
        have hwl := mem_lowerArc_iff.2 ⟨h1, hlt.le⟩
        rw [hqR w hwl] at hwz
        obtain ⟨w', hw', he⟩ := hKS _ ⟨w, hlb hwl, rfl⟩ (hwz ▸ hzd)
        rw [h.isDiscMap.injOn (mem_closedBall_zero_iff.2 hw'.1.le) (hlb hwl) he] at hw'
        exact hlt.not_ge hw'.2
      · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.1.le
        refine ⟨mem_image_of_mem q (hmaps hwb), ?_⟩
        obtain ⟨hzT, h0⟩ := hrim.le ⟨R w, mem_sphere_zero_iff_norm.2 ((hR w).trans hw.1), rfl⟩
        rcases (hmemT _).1 hzT with hS | hK
        · exact hdisc (hSD hS)
        obtain ⟨w', hw', he⟩ := h.inter_edge.le ⟨hK, h0⟩
        rw [← hqR w' (mem_lowerArc_iff.2 hw')] at he
        obtain rfl : w' = w := R.injective (hq.injOn (hmaps (mem_closedBall_zero_iff.2 hw'.1.le))
          (hmaps hwb) he)
        rw [hqR w' (mem_lowerArc_iff.2 hw')]
        exact hdisc (h.arc_subset (mem_image_of_mem f hw))
    · intro w hw
      show φ (q (R w)) = 1
      rw [hqR w (mem_lowerArc_iff.2 hw)]
      exact (h.subset_sheet (mem_image_of_mem f (mem_closedBall_zero_iff.2 hw.1.le))).2
  · -- the part would hold the whole disc
    refine (hdiscW D h.mem_discs fun y hy => (hu.ge hy).elim
      (fun hS => hTW ((hmemT y).2 (.inl hS))) fun hS' => ?_).elim
    by_cases hyU : y ∈ U
    · exact hTW ((hmemT y).2 (.inl (hUS hyU)))
    · exact hS'W ⟨v, hvS', (hv.2 hv0 hvT).2 hvA⟩ ⟨hS', hyU⟩

/-- In a taut piece each side of the arc of a half disc reaches a core or crosses the sutures
twice, unless the edge has a clean bigon at the rim of the sheet. -/
theorem IsHalfDisc.exists_cleanBigon_or_sides [SimplyConnectedSpace N] (h : F.IsHalfDisc φ D s f)
    (hφ : P.IsSheet φ) (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) :
    (∃ g : ℂ → N, IsDiscMap g ∧ g '' closedBall 0 1 ⊆ P.edge \ P.sutures ∧
      (∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
      g '' closedBall 0 1 ∩ discSet P F.core F.disc = g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
      MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1})) ∨
    ∀ x ∈ D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im},
      (∃ i, (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
        {y | F.core i y = 0}).Nonempty) ∨
        2 ≤ (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
          P.sutures).ncard := by
  set U := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  refine or_iff_not_imp_left.2 fun hno => ?_
  obtain ⟨L, R, hS, hu, hi, hnear⟩ := h.exists_sides hφ
  obtain ⟨hLp, l, hl, hlL, hlU, hls⟩ := hS L (.inl rfl)
  obtain ⟨hRp, r, hr, hrR, hrU, hrs⟩ := hS R (.inr rfl)
  have hLc : IsClosed L := hlL ▸ hl.isCompact_image.isClosed
  have hRc : IsClosed R := hrR ▸ hr.isCompact_image.isClosed
  have key : ∀ {S S' : Set N} {p p' : ℂ → N} {t : ℝ}, S ∪ S' = D → S ∩ S' = U → IsClosed S' →
      IsPreconnected (S \ U) → IsPreconnected (S' \ U) → t = 1 ∨ t = -1 →
      (∀ a ∈ U, ∀ᶠ y in 𝓝 a, y ∈ D → (y ∈ S ↔ 0 ≤ t * (φ y).im)) →
      IsDiscMap p → p '' closedBall 0 1 = S →
      p '' sphere 0 1 = S ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} ∪ U →
      IsDiscMap p' → p' '' closedBall 0 1 = S' → p' '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} = U →
      ∀ x ∈ S \ U, (∃ i, (connectedComponentIn (D \ U) x ∩ {y | F.core i y = 0}).Nonempty) ∨
        2 ≤ (connectedComponentIn (D \ U) x ∩ P.sutures).ncard := by
    intro S S' p p' t hu hi hS'c hSp hS'p ht hn hp hpS hps hp' hpS' hpU' x hx
    have hSD : S ⊆ D := hu ▸ subset_union_left
    have hcomp : S \ U ⊆ connectedComponentIn (D \ U) x :=
      hSp.subset_connectedComponentIn hx fun y hy => ⟨hSD hy.1, hy.2⟩
    by_cases hc : ∀ i, Disjoint S {y | F.core i y = 0}
    · refine .inr ?_
      by_cases hs : Disjoint S P.sutures
      · exact absurd (h.exists_cleanBigon hφ hN hP hne hE hu hi hS'p ht hn hp hpS hps hp'
          hpS' hpU' hc hs) hno
      · obtain ⟨z, hzS, hzs⟩ := not_disjoint_iff.1 hs
        refine (h.two_le_ncard_side hu hi hS'c hp hpS hps hc hzS hzs).trans
          (ncard_le_ncard (fun y hy => ⟨hcomp ⟨hy.1, fun hyU =>
            disjoint_left.1 h.off_sutures (h.inter_discSet.ge hyU).1 hy.2⟩, hy.2⟩) ?_)
        exact F.finite_discSet_inter_sutures.subset (inter_subset_inter_left _
          ((connectedComponentIn_subset _ _).trans
            (sdiff_subset.trans (F.subset_discSet h.mem_discs))))
    · simp only [not_forall, not_disjoint_iff] at hc
      obtain ⟨i, y, hy, hy0⟩ := hc
      exact .inl ⟨i, y, hcomp ⟨hy, fun hyU =>
        (h.core_neg y (h.inter_discSet.ge hyU).1 i).ne hy0⟩, hy0⟩
  intro x hx
  rcases hu.ge hx.1 with hxL | hxR
  · exact key hu hi hRc hLp hRp (.inr rfl) (fun a ha => (hnear a ha).mono fun y hy hyD =>
      (hy hyD).1.trans (by simp)) hl hlL hls hr hrR hrU x ⟨hxL, hx.2⟩
  · exact key ((union_comm _ _).trans hu) ((inter_comm _ _).trans hi) hLc hRp hLp (.inl rfl)
      (fun a ha => (hnear a ha).mono fun y hy hyD => (hy hyD).2.trans (by simp))
      hr hrR hrs hl hlL hlU x ⟨hxR, hx.2⟩

end Canon.Sutured.Frame

end
