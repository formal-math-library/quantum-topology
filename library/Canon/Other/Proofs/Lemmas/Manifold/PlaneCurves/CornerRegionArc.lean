import Canon.Other.Proofs.Lemmas.Analysis.RegularArc
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.ArcTube
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.PlanarLevel

/-!
# An arc of zeros across a region with two sides

In a compact region of the plane cut out by `A ≤ 0 ≤ B` let a closed set be locally the zeros of
a regular function that crosses the two sides off their common points. Its component through a
point of the first side, if it meets the second one, is a smooth arc from the one side to the other
with the inside in the open region.

Route: the set is a line inside and the end of a line at a side, so an arc starts at the point. The
arc is open in the set, so it is the component, and so its far end is on the second side.

## Main results

* `Canon.PlaneCurves.exists_cornerRegion_arc`
-/

noncomputable section

open Complex Set Filter Function Topology
open scoped ContDiff

namespace Canon.PlaneCurves

/-- Coordinates about a point, scaled into a small set, have the whole plane as domain. -/
private theorem exists_centred_chart (c : OpenPartialHomeomorph ℂ (ℝ × ℝ)) {z : ℂ}
    (hz : z ∈ c.source) {W : Set ℂ} (hW : IsOpen W) (hzW : z ∈ W) :
    ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧ range ψ ⊆ W ∧ range ψ ⊆ c.source ∧
      ∀ w, ∃ a > 0, c (ψ w) = ((c z).1 + a * w.re, (c z).2 + a * w.im) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_inter_preimage_symm hW) (c z)
    ⟨c.map_source hz, show c.symm (c z) ∈ W by rwa [c.left_inv hz]⟩
  let L : ℂ ≃ₜ ℝ × ℝ := equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.smulOfNeZero (ε / 2) (half_pos hε).ne').trans (Homeomorph.addLeft (c z)))
  let u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hu : ∀ w : ℂ, L (u w) ∈ c.target ∩ c.symm ⁻¹' W := fun w => hball (by
    have hlt : ‖u w‖ < 1 := mem_ball_zero_iff.1 (u.map_source (mem_univ w))
    have hle : ‖equivRealProdCLM (u w)‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le ((abs_re_le_norm _).trans hlt.le) ((abs_im_le_norm _).trans hlt.le)
    rw [mem_ball_iff_norm]
    show ‖c z + (ε / 2) • equivRealProdCLM (u w) - c z‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    nlinarith)
  let T := (u.trans L.toOpenPartialHomeomorph).trans c.symm
  have hT : T.source = univ := eq_univ_of_forall fun w =>
    ⟨⟨mem_univ w, mem_univ (u w)⟩, (hu w).1⟩
  refine ⟨T, T.isOpenEmbedding hT, ?_, range_subset_iff.2 fun w => (hu w).2,
    range_subset_iff.2 fun w => c.map_target (hu w).1, fun w => ?_⟩
  · have h0 : u 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
    show c.symm (c z + (ε / 2) • equivRealProdCLM (u 0)) = z
    rw [h0, map_zero, smul_zero, add_zero, c.left_inv hz]
  · refine ⟨ε / 2 * (√(1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_⟩
    show c (c.symm (L (u w))) = _
    rw [c.right_inv (hu w).1]
    show c z + (ε / 2) • equivRealProdCLM ((√(1 + ‖w‖ ^ 2))⁻¹ • w) = _
    ext <;> simp [mul_assoc]

/-- Coordinates in which a function and a second one, where their differentials are independent,
have the signs of the real and of the imaginary part. -/
private theorem exists_side_chart {u q : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    {z : ℂ} (hu0 : u z = 0) (hq0 : q z = 0)
    (hs : Surjective (fderiv ℝ (fun y => (u y, q y)) z)) {W : Set ℂ} (hW : IsOpen W)
    (hzW : z ∈ W) :
    ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧ range ψ ⊆ W ∧
      ∀ w, (u (ψ w) = 0 ↔ w.re = 0) ∧ (0 ≤ q (ψ w) ↔ 0 ≤ w.im) := by
  obtain ⟨c, hz, -, hc, -, -⟩ := exists_smoothChart isOpen_univ (hu.prodMk hq).contDiffOn
    (mem_univ z) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (u y, q y)) z : ℂ →ₗ[ℝ] ℝ × ℝ))
      (by simp [Complex.finrank_real_complex])).2 hs, hs⟩
  obtain ⟨ψ, hψ, h0, hψW, hψc, hform⟩ := exists_centred_chart c hz hW hzW
  refine ⟨ψ, hψ, h0, hψW, fun w => ?_⟩
  obtain ⟨a, ha, he⟩ := hform w
  rw [hc hz, hc (hψc (mem_range_self w))] at he
  simp only [hu0, hq0, zero_add, Prod.mk.injEq] at he
  rw [show u (ψ w) = a * w.re from he.1, show q (ψ w) = a * w.im from he.2]
  exact ⟨mul_eq_zero.trans (or_iff_right ha.ne'), mul_nonneg_iff_of_pos_left ha⟩

/-- In the compact region `A ≤ 0 ≤ B` a regular curve of zeros of `u`, crossing the two sides
off the corners, has as component through a point with `A = 0`, when that meets `B = 0`, a
smooth arc from the one side to the other. -/
theorem exists_cornerRegion_arc {A B u : ℂ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hu : ContDiff ℝ ∞ u) (hc : IsCompact {w | A w ≤ 0 ∧ 0 ≤ B w}) {S : Set ℂ} (hS : IsClosed S)
    (hSΔ : S ⊆ {w | A w ≤ 0 ∧ 0 ≤ B w})
    (hiso : ∀ x ∈ S, ∀ᶠ z in 𝓝 x, A z ≤ 0 ∧ 0 ≤ B z → (u z = 0 ↔ z ∈ S))
    (hreg : ∀ x ∈ S, fderiv ℝ u x ≠ 0)
    (hsA : ∀ x ∈ S, A x = 0 → Surjective (fderiv ℝ (fun z => (u z, A z)) x))
    (hsB : ∀ x ∈ S, B x = 0 → Surjective (fderiv ℝ (fun z => (u z, B z)) x))
    (hcorner : ∀ x ∈ S, ¬ (A x = 0 ∧ B x = 0))
    {x₀ : ℂ} (hx₀ : x₀ ∈ S) (hA₀ : A x₀ = 0)
    (hedge : (connectedComponentIn S x₀ ∩ {w | B w = 0}).Nonempty) :
    ∃ Γ : ℝ → ℂ, ContDiff ℝ ∞ Γ ∧ InjOn Γ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, deriv Γ s ≠ 0) ∧
      Γ 0 = x₀ ∧ B (Γ 1) = 0 ∧ fderiv ℝ B (Γ 1) (deriv Γ 1) ≠ 0 ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, A (Γ s) < 0 ∧ 0 < B (Γ s)) ∧
      Γ '' Icc 0 1 = connectedComponentIn S x₀ := by
  set Ω : Set ℂ := {w | A w ≤ 0 ∧ 0 ≤ B w}
  have hu0 : ∀ z ∈ S, u z = 0 := fun z hz => ((hiso z hz).self_of_nhds (hSΔ hz)).2 hz
  have hnear : ∀ z ∈ S, ∃ W, IsOpen W ∧ z ∈ W ∧ ∀ y ∈ W, y ∈ Ω → (u y = 0 ↔ y ∈ S) := fun z hz =>
    (eventually_nhds_iff.1 (hiso z hz)).imp fun W h => ⟨h.2.1, h.2.2, h.1⟩
  -- at a side the set is the end of a line
  have hside : ∀ z ∈ S, A z = 0 ∨ B z = 0 → ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧
      (∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) ∧ ∀ w, 0 ≤ w.im → (ψ w ∈ S ↔ w.re = 0) := by
    intro z hz hor
    obtain ⟨W, hW, hzW, hWS⟩ := hnear z hz
    obtain ⟨hzA, hzB⟩ : A z ≤ 0 ∧ 0 ≤ B z := hSΔ hz
    rcases hor with h | h
    · have hpos : 0 < B z := hzB.lt_of_ne' fun h' => hcorner z hz ⟨h, h'⟩
      have hs : Surjective (fderiv ℝ (fun y => (u y, -A y)) z) := fun p => by
        obtain ⟨v, hv⟩ := hsA z hz h (p.1, -p.2)
        refine ⟨v, ?_⟩
        rw [((hu.differentiable (by simp)) z).fderiv_prodMk ((hA.differentiable (by simp)) z)] at hv
        rw [((hu.differentiable (by simp)) z).fderiv_prodMk ((hA.neg.differentiable (by simp)) z)]
        simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hv
        simp [fderiv_fun_neg, hv.1, hv.2]
      obtain ⟨ψ, hψ, h0, hψW, hform⟩ := exists_side_chart hu hA.neg (hu0 z hz) (by simp [h]) hs
        (hW.inter (isOpen_lt continuous_const hB.continuous)) ⟨hzW, hpos⟩
      have hΩ : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im := fun w =>
        ⟨fun h' => (hform w).2.1 (neg_nonneg.2 h'.1),
          fun h' => ⟨neg_nonneg.1 ((hform w).2.2 h'), (hψW (mem_range_self w)).2.le⟩⟩
      exact ⟨ψ, hψ, h0, hΩ, fun w hw =>
        (hWS _ (hψW (mem_range_self w)).1 ((hΩ w).2 hw)).symm.trans (hform w).1⟩
    · have hneg : A z < 0 := hzA.lt_of_ne fun h' => hcorner z hz ⟨h', h⟩
      obtain ⟨ψ, hψ, h0, hψW, hform⟩ := exists_side_chart hu hB (hu0 z hz) h (hsB z hz h)
        (hW.inter (isOpen_lt hA.continuous continuous_const)) ⟨hzW, hneg⟩
      have hΩ : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im := fun w =>
        ⟨fun h' => (hform w).2.1 h'.2,
          fun h' => ⟨(hψW (mem_range_self w)).2.le, (hform w).2.2 h'⟩⟩
      exact ⟨ψ, hψ, h0, hΩ, fun w hw =>
        (hWS _ (hψW (mem_range_self w)).1 ((hΩ w).2 hw)).symm.trans (hform w).1⟩
  have hfr : ∀ z ∈ S, A z = 0 ∨ B z = 0 → z ∈ frontier Ω := fun z hz hor => by
    obtain ⟨ψ, hψ, h0, hΩ, -⟩ := hside z hz hor
    exact h0 ▸ (mem_frontier_iff_of_chart hψ hΩ hc.isClosed 0).2 rfl
  have hopen : IsOpen {w | A w < 0 ∧ 0 < B w} :=
    (isOpen_lt hA.continuous continuous_const).inter (isOpen_lt continuous_const hB.continuous)
  have hlt : ∀ z ∈ S, z ∈ interior Ω → A z < 0 ∧ 0 < B z := fun z hz hi =>
    ⟨(hSΔ hz).1.lt_of_ne fun h => (hfr z hz (.inl h)).2 hi,
      (hSΔ hz).2.lt_of_ne' fun h => (hfr z hz (.inr h)).2 hi⟩
  have hor : ∀ z ∈ S, z ∈ frontier Ω → A z = 0 ∨ B z = 0 := fun z hz hzf => by
    by_contra! h
    exact hzf.2 (interior_maximal
      (fun w (hw : A w < 0 ∧ 0 < B w) => (⟨hw.1.le, hw.2.le⟩ : w ∈ Ω)) hopen
      ⟨(hSΔ hz).1.lt_of_ne h.1, (hSΔ hz).2.lt_of_ne' h.2⟩)
  have hin : ∀ z ∈ S, z ∈ interior Ω → ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧
      range ψ ⊆ Ω ∧ ∀ w, ψ w ∈ S ↔ w.re = 0 := fun z hz hzi => by
    obtain ⟨W, hW, hzW, hWS⟩ := hnear z hz
    obtain ⟨c, hzc, hc1, -⟩ := exists_smoothChart_re isOpen_univ hu.contDiffOn (mem_univ z)
      (hreg z hz)
    obtain ⟨ψ, hψ, h0, hψW, hψc, hform⟩ :=
      exists_centred_chart c hzc (hW.inter isOpen_interior) ⟨hzW, hzi⟩
    have hΩ : range ψ ⊆ Ω := fun y hy => interior_subset (hψW hy).2
    refine ⟨ψ, hψ, h0, hΩ, fun w => ?_⟩
    obtain ⟨a, ha, he⟩ := hform w
    have he1 := congrArg Prod.fst he
    rw [hc1 _ (hψc (mem_range_self w)), hc1 z hzc, hu0 z hz, zero_add] at he1
    rw [← hWS _ (hψW (mem_range_self w)).1 (hΩ (mem_range_self w)), he1]
    exact mul_eq_zero.trans (or_iff_right ha.ne')
  obtain ⟨e, hec, hei, he0, he1, he1S, heS, habs⟩ := exists_arc_of_charts hc hS hSΔ hin
    (fun z hz hzf => hside z hz (hor z hz hzf)) (hfr x₀ hx₀ (.inl hA₀)) hx₀
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 ∨ t = 0 ∨ t = 1 := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact .inr (.inl h.symm)
    rcases ht.2.eq_or_lt with h' | h'
    exacts [.inr (.inr h'), .inl ⟨h, h'⟩]
  have heA : MapsTo e (Icc 0 1) S := fun t ht => by
    rcases hends t ht with h | rfl | rfl
    exacts [(heS (mem_image_of_mem e h)).2, he0.symm ▸ hx₀, he1S]
  -- the arc is open in the set
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U, IsOpen U ∧ e t ∈ U ∧ U ∩ S ⊆ e '' Icc 0 1 := fun t ht => by
    by_cases hti : e t ∈ interior Ω
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := by
        rcases hends t ht with h | rfl | rfl
        exacts [h, absurd hti (he0.symm ▸ (hfr x₀ hx₀ (.inl hA₀)).2), absurd hti he1.2]
      obtain ⟨ψ, hψ, h0, hψΩ, hψS⟩ := hin _ (heA ht) hti
      refine ⟨range ψ, hψ.isOpen_range, ⟨0, h0⟩, ?_⟩
      rintro _ ⟨⟨w, rfl⟩, hw⟩
      refine image_mono Ioo_subset_Icc_self (habs (ψ '' {v | v.re = 0}) ((convex_hyperplane
        ⟨fun a b => add_re a b, fun a b => by simp⟩ 0).isPreconnected.image ψ
          hψ.continuous.continuousOn) ?_ ⟨e t, ⟨0, rfl, h0⟩, mem_image_of_mem e ht'⟩
        ⟨w, (hψS w).1 hw, rfl⟩)
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨interior_maximal hψΩ hψ.isOpen_range (mem_range_self v), (hψS v).2 hv⟩
    · have hte : t = 0 ∨ t = 1 := (hends t ht).resolve_left fun h =>
        hti (heS (mem_image_of_mem e h)).1
      obtain ⟨ψ, hψ, h0, hψΩ, hψS⟩ := hside _ (heA ht)
        (hor _ (heA ht) ⟨subset_closure (hSΔ (heA ht)), hti⟩)
      refine ⟨range ψ, hψ.isOpen_range, ⟨0, h0⟩, ?_⟩
      rintro _ ⟨⟨w, rfl⟩, hw⟩
      have him : 0 ≤ w.im := (hψΩ w).1 (hSΔ hw)
      have hre : w.re = 0 := (hψS w him).1 hw
      rcases him.eq_or_lt with him | him
      · rw [show w = 0 from Complex.ext hre him.symm, h0]
        exact mem_image_of_mem e ht
      -- just inside the arc is on the line
      obtain ⟨s, hs, hsψ⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, e s ∈ range ψ := by
        have : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
          rw [closure_Ioo (zero_ne_one' ℝ)]
          exact ht)
        exact ((eventually_mem_nhdsWithin).and (((hec t ht).mono Ioo_subset_Icc_self).eventually_mem
          (hψ.isOpen_range.mem_nhds ⟨0, h0⟩))).exists
      obtain ⟨v, hv⟩ := hsψ
      have hvi : ψ v ∈ interior Ω ∩ S := hv ▸ heS (mem_image_of_mem e hs)
      have hv0 : 0 < v.im := (mem_interior_iff_of_chart hψ hψΩ v).1 hvi.1
      refine image_mono Ioo_subset_Icc_self (habs (ψ '' ({y | y.re = 0} ∩ {y | 0 < y.im}))
        (((convex_hyperplane ⟨fun a b => add_re a b, fun a b => by simp⟩ 0).inter
          (convex_halfSpace_im_gt 0)).isPreconnected.image ψ hψ.continuous.continuousOn) ?_
        ⟨ψ v, ⟨v, ⟨(hψS v hv0.le).1 hvi.2, hv0⟩, rfl⟩, hv ▸ mem_image_of_mem e hs⟩
        ⟨w, ⟨hre, him⟩, rfl⟩)
      rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨(mem_interior_iff_of_chart hψ hψΩ y).2 hy', (hψS y (le_of_lt hy')).2 hy⟩
  have hEC : IsCompact (e '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hec
  have hcomp : e '' Icc 0 1 = connectedComponentIn S x₀ := by
    refine ((isPreconnected_Icc.image e hec).subset_connectedComponentIn ⟨0, hI.1, he0⟩
      heA.image_subset).antisymm fun y hy => by_contra fun hyE => ?_
    choose! U hU hmem hUS using hloc
    obtain ⟨z, hz, hzU, hzE⟩ := isPreconnected_connectedComponentIn (F := S) (x := x₀)
      (⋃ t ∈ Icc (0 : ℝ) 1, U t) (e '' Icc 0 1)ᶜ (isOpen_biUnion hU) hEC.isClosed.isOpen_compl
      (fun z hz => (em (z ∈ e '' Icc 0 1)).imp
        (fun ⟨t, ht, h⟩ => mem_biUnion ht (h ▸ hmem t ht)) id)
      ⟨x₀, mem_connectedComponentIn hx₀, mem_biUnion hI.1 (he0 ▸ hmem 0 hI.1)⟩ ⟨y, hy, hyE⟩
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hzU
    exact hzE (hUS t ht ⟨hzt, connectedComponentIn_subset _ _ hz⟩)
  -- so the far end is on the second side
  have hB1 : B (e 1) = 0 := by
    obtain ⟨y, hy, hy0⟩ := hedge
    rw [← hcomp] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rcases hends t ht with h | rfl | rfl
    · exact absurd hy0 (hlt _ (heA ht) (heS (mem_image_of_mem e h)).1).2.ne'
    · exact absurd ⟨hA₀, (he0 ▸ hy0 : B x₀ = 0)⟩ (hcorner x₀ hx₀)
    · exact hy0
  obtain ⟨γ, hγ, hγ0, hγs, hγe, hγi, hγim, hγd⟩ := exists_arc_parameter (A := {z | u z = 0}) hu
    hec hei (fun t ht => hu0 _ (heA ht)) (fun z hz => hz)
    (fun t ht => ⟨hreg _ (heA ht), Eventually.of_forall fun z hz => hz⟩)
    fun t ht => ⟨u, univ, isOpen_univ, mem_univ _, hu.contDiffOn,
      by rw [inter_univ, univ_inter]; rfl, hreg _ (heA ht)⟩
  let ℓ : ℝ → ℝ := fun s => 2 * s - 1
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ℓ s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by simp only [ℓ]; linarith [hs.1], by simp only [ℓ]; linarith [hs.2]⟩
  have hℓ : ∀ s, HasDerivAt ℓ 2 s := fun s => by
    simpa [ℓ] using ((hasDerivAt_id' s).const_mul 2).sub_const 1
  have hderiv : ∀ s, deriv (γ ∘ ℓ) s = (2 : ℝ) • deriv γ (ℓ s) := fun s =>
    (((hγ.differentiable (by simp)) (ℓ s)).hasDerivAt.scomp s (hℓ s)).deriv
  have himage : (γ ∘ ℓ) '' Icc 0 1 = e '' Icc 0 1 := by
    rw [image_comp, ← hγim]
    refine congrArg (γ '' ·) (Subset.antisymm (image_subset_iff.2 hmaps) fun r hr =>
      ⟨(r + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by simp only [ℓ]; ring⟩)
  have hend : (γ ∘ ℓ) 0 = e 0 ∧ (γ ∘ ℓ) 1 = e 1 := by
    simp only [comp_apply, ℓ]
    norm_num [hγs, hγe]
  have hinj : InjOn (γ ∘ ℓ) (Icc 0 1) := fun s hs r hr h => by
    have := hγi (hmaps s hs) (hmaps r hr) h
    simp only [ℓ] at this
    linarith
  refine ⟨γ ∘ ℓ, hγ.comp (by fun_prop), hinj, fun s hs => ?_, hend.1.trans he0,
    hend.2.symm ▸ hB1, ?_, fun s hs => ?_, himage.trans hcomp⟩
  · rw [hderiv]
    exact smul_ne_zero two_ne_zero (hγd _ (hmaps s hs))
  · rw [hderiv, hend.2, map_smul]
    refine smul_ne_zero two_ne_zero fun h0 => hγd _ (hmaps 1 hI.2) ?_
    have hu1 : fderiv ℝ u (e 1) (deriv γ (ℓ 1)) = 0 := by
      have h := ((hu.differentiable (by simp)) (γ (ℓ 1))).hasFDerivAt.comp_hasDerivAt (ℓ 1)
        ((hγ.differentiable (by simp)) (ℓ 1)).hasDerivAt
      rw [show γ (ℓ 1) = e 1 from hend.2, show u ∘ γ = fun _ => (0 : ℝ) from funext hγ0] at h
      exact h.unique (hasDerivAt_const _ _)
    have hs := hsB _ (heA hI.2) hB1
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (u y, B y)) (e 1) : ℂ →ₗ[ℝ] ℝ × ℝ))
      (by simp [Complex.finrank_real_complex])).2 hs ?_
    show fderiv ℝ (fun y => (u y, B y)) (e 1) _ = fderiv ℝ (fun y => (u y, B y)) (e 1) 0
    rw [map_zero, ((hu.differentiable (by simp)) (e 1)).fderiv_prodMk
      ((hB.differentiable (by simp)) (e 1))]
    exact Prod.ext hu1 h0
  · obtain ⟨t, ht, hte⟩ : (γ ∘ ℓ) s ∈ e '' Icc 0 1 :=
      himage.subset (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      rcases hends t ht with h | rfl | rfl
      · exact h
      · exact absurd (hinj hI.1 (Ioo_subset_Icc_self hs) (hend.1.trans hte)) hs.1.ne
      · exact absurd (hinj hI.2 (Ioo_subset_Icc_self hs) (hend.2.trans hte)) hs.2.ne'
    exact hte ▸ hlt _ (heA ht) (heS (mem_image_of_mem e ht')).1

end Canon.PlaneCurves

end
