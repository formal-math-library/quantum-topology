/-
The preimage of an arc between two regular values of a map to the circle.
-/
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Manifold3.ThurstonNorm.Proofs.ForwardField
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# The band over an arc

The preimage of an arc between two regular values of a smooth map to the circle of a compact
3-manifold, regular also on the boundary, is a 3-manifold with boundary, whose boundary is made of
the fibres over the ends of the arc and of the part of the boundary of the 3-manifold over the
arc.  Over an end the band is a product of the fibre and a half-open interval, so it has a corner
along the boundary of that fibre.

## Main results

* `Circle.exists_endChart`: the product of a band over an end of its arc.
* `Circle.isTopologicalManifoldWithBoundary_band`
* `Circle.mem_manifoldBoundary_band_iff`
-/

open Set Topology MappingTorusB Real
open scoped unitInterval Manifold ContDiff

namespace Circle

/-- The image of an open set of numbers of turns is open. -/
theorem isOpen_image_exp_two_pi {s : Set ℝ} (hs : IsOpen s) :
    IsOpen ((fun t : ℝ => Circle.exp (2 * π * t)) '' s) :=
  (isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap) s hs

/-- Near an end of an arc shorter than the circle the arc is a half-open interval. -/
theorem exists_step {a b c : ℝ} (hab : a < b) (hb : b < a + 1) (hc : c = a ∨ c = b)
    {U : Set Circle} (hU : IsOpen U) (hcU : Circle.exp (2 * π * c) ∈ U) :
    ∃ d : ℝ, d ≠ 0 ∧ |d| ≤ 1 / 4 ∧ ∀ t ∈ Icc (-1 : ℝ) 1, Circle.exp (2 * π * (c + t * d)) ∈ U ∧
      (Circle.exp (2 * π * (c + t * d)) ∈ (fun u : ℝ => Circle.exp (2 * π * u)) '' Icc a b ↔
        0 ≤ t) := by
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1
    (hU.preimage (by fun_prop : Continuous fun u : ℝ => Circle.exp (2 * π * u))) c hcU
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε, 0 < ε ∧ ε < η ∧ ε ≤ 1 / 4 ∧ ε ≤ b - a ∧
      ε < a + 1 - b :=
    ⟨min (min (η / 2) (1 / 4)) (min (b - a) ((a + 1 - b) / 2)),
      lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith) (by linarith)),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  have hin : ∀ d : ℝ, |d| = ε → ∀ t ∈ Icc (-1 : ℝ) 1, Circle.exp (2 * π * (c + t * d)) ∈ U :=
    fun d hd t ht => hηU (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hd]
      nlinarith [abs_le.2 ht, abs_nonneg t])
  have key : ∀ {t u : ℝ}, Circle.exp (2 * π * u) = Circle.exp (2 * π * t) → ∃ n : ℤ, t = u + n :=
    exp_two_pi_mul_eq_iff.1
  rcases hc with rfl | rfl
  · refine ⟨ε, hε.ne', by rwa [abs_of_pos hε], fun t ht =>
      ⟨hin ε (abs_of_pos hε) t ht, ⟨fun ⟨u, hu, he⟩ => ?_, fun h => ?_⟩⟩⟩
    · obtain ⟨n, hn⟩ := key he
      by_contra hneg
      push Not at hneg
      have h1 : (n : ℝ) < 0 := by nlinarith [hu.1, mul_neg_of_neg_of_pos hneg hε]
      have h2 : (-1 : ℝ) < n := by nlinarith [hu.2, ht.1]
      have : n < 0 := by exact_mod_cast h1
      have : -1 < n := by exact_mod_cast h2
      omega
    · exact ⟨c + t * ε, ⟨by nlinarith, by nlinarith [ht.2]⟩, rfl⟩
  · refine ⟨-ε, neg_ne_zero.2 hε.ne', by rwa [abs_neg, abs_of_pos hε], fun t ht =>
      ⟨hin (-ε) (by rw [abs_neg, abs_of_pos hε]) t ht, ⟨fun ⟨u, hu, he⟩ => ?_, fun h => ?_⟩⟩⟩
    · obtain ⟨n, hn⟩ := key he
      by_contra hneg
      push Not at hneg
      have h1 : (0 : ℝ) < n := by nlinarith [hu.2, mul_neg_of_neg_of_pos hneg hε]
      have h2 : (n : ℝ) < 1 := by nlinarith [hu.1, ht.1]
      have : 0 < n := by exact_mod_cast h1
      have : n < 1 := by exact_mod_cast h2
      omega
    · exact ⟨c + t * -ε, ⟨by nlinarith [ht.2], by nlinarith⟩, rfl⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {F : C(N, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ}

include hF in
/-- **The product of a band over an end of its arc.**  Near a point over an end of the arc the band
is the product of the fibre over that end and the interval, the point lying at height zero. -/
theorem exists_endChart (hab : a < b) (hb : b < a + 1) {c : ℝ} (hc : c = a ∨ c = b)
    (hreg : ∀ x, F x = Circle.exp (2 * π * c) → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)
    (y : ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)))
    (hy : F y = Circle.exp (2 * π * c)) :
    ∃ φ : OpenPartialHomeomorph ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
        (↥(F ⁻¹' {Circle.exp (2 * π * c)}) × I), y ∈ φ.source ∧ (φ y).2 = 0 := by
  obtain ⟨U, h, hU, hcU, hh⟩ := exists_homeomorph_prod_of_regular hF _ hreg
  obtain ⟨d, hd0, hd, hstep⟩ := exists_step hab hb hc hU hcU
  set B := ↥(F ⁻¹' {Circle.exp (2 * π * c)})
  have hmemI : ∀ t : I, (t : ℝ) ∈ Icc (-1 : ℝ) 1 := fun t => ⟨by linarith [t.2.1], t.2.2⟩
  let w : B × I → ↥U × B := fun p =>
    (⟨Circle.exp (2 * π * (c + p.2 * d)), (hstep _ (hmemI p.2)).1⟩, p.1)
  have hsym : ∀ v : ↥U × B, F (h.symm v) = v.1 := fun v =>
    (hh (h.symm v)).symm.trans (by rw [h.apply_symm_apply])
  let G : B × I → ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) := fun p =>
    ⟨h.symm (w p), by
      rw [mem_preimage, hsym (w p)]
      exact (hstep _ (hmemI p.2)).2.2 p.2.2.1⟩
  have hGc : Continuous G :=
    (continuous_subtype_val.comp (h.symm.continuous.comp
      ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_fst))).subtype_mk _
  -- short times are told apart
  have hexp : ∀ {s t : ℝ}, |s - t| ≤ 2 →
      Circle.exp (2 * π * (c + s * d)) = Circle.exp (2 * π * (c + t * d)) → s = t := by
    intro s t hst he
    obtain ⟨n, hn⟩ := exp_two_pi_mul_eq_iff.1 he
    have h1 : |(n : ℝ)| ≤ 1 / 2 := by
      rw [show (n : ℝ) = (t - s) * d by linarith, abs_mul, abs_sub_comm]
      nlinarith [abs_nonneg d, abs_nonneg (s - t)]
    have h2 : n = 0 := by
      have : |(n : ℝ)| < 1 := by linarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    subst h2
    exact mul_right_cancel₀ hd0 (by push_cast at hn; linarith)
  have hGi : Function.Injective G := fun p q hpq => by
    have h0 : (G p).1 = (G q).1 := by rw [hpq]
    have h1 : w p = w q := h.symm.injective (Subtype.ext h0)
    refine Prod.ext (congrArg (fun v : ↥U × B => v.2) h1) (Subtype.ext (hexp ?_
      (congrArg (fun v : ↥U × B => (v.1 : Circle)) h1)))
    rw [abs_le]
    constructor <;> linarith [p.2.2.1, p.2.2.2, q.2.2.1, q.2.2.2]
  have : CompactSpace B :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage F.continuous).isCompact
  let T : TopologicalSpace.Opens (B × I) :=
    ⟨{p | p.2 < 1}, isOpen_lt continuous_snd continuous_const⟩
  let O : Set Circle := (fun t : ℝ => Circle.exp (2 * π * (c + t * d))) '' Ioo (-1) 1
  have hO : IsOpen O := by
    have := isOpen_image_exp_two_pi (((Homeomorph.mulRight₀ d hd0).trans
      (Homeomorph.addLeft c)).isOpenMap (Ioo (-1) 1) isOpen_Ioo)
    rwa [image_image] at this
  have hrange : range (G ∘ ((↑) : T → B × I)) =
      (fun z : ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) => F z) ⁻¹' O := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ⟨(p.1.2 : ℝ), ⟨?_, p.2⟩, ?_⟩) fun z hz => ?_
    · linarith [p.1.2.2.1]
    · exact (hsym (w p.1)).symm
    · obtain ⟨t, ht, hte⟩ := hz
      have hst := hstep t (Ioo_subset_Icc_self ht)
      have hte' : Circle.exp (2 * π * (c + t * d)) = F z := hte
      have hzU : F z ∈ U := hte' ▸ hst.1
      have h0 : 0 ≤ t := hst.2.1 (hte'.symm ▸ z.2)
      refine ⟨⟨((h ⟨z, hzU⟩).2, ⟨t, h0, ht.2.le⟩), ht.2⟩, Subtype.ext ?_⟩
      show ((h.symm (w _) : ↥(F ⁻¹' U)) : N) = z
      rw [show w ((h ⟨z, hzU⟩).2, ⟨t, h0, ht.2.le⟩) = h ⟨z, hzU⟩ from
        Prod.ext (Subtype.ext (hte'.trans (hh ⟨z, hzU⟩).symm)) rfl, h.symm_apply_apply]
  have hopen : IsOpenEmbedding (G ∘ ((↑) : T → B × I)) :=
    ⟨(hGc.isClosedEmbedding hGi).isEmbedding.comp IsEmbedding.subtypeVal,
      hrange ▸ (hO.preimage (F.continuous.comp continuous_subtype_val))⟩
  have hyO : y ∈ range (G ∘ ((↑) : T → B × I)) :=
    hrange ▸ ⟨0, ⟨by norm_num, one_pos⟩, by simp [hy]⟩
  obtain ⟨p, hp⟩ := hyO
  have : Nonempty T := ⟨p⟩
  refine ⟨(hopen.toOpenPartialHomeomorph _).symm.trans (T.openPartialHomeomorphSubtypeCoe this),
    by simp [← hp], ?_⟩
  rw [OpenPartialHomeomorph.trans_apply, ← hp, hopen.toOpenPartialHomeomorph_left_inv]
  show p.1.2 = 0
  refine Subtype.ext (hexp (t := 0) ?_ ?_)
  · rw [sub_zero, abs_of_nonneg p.1.2.2.1]
    linarith [p.1.2.2.2]
  · have h1 : F y = Circle.exp (2 * π * (c + p.1.2 * d)) := hp ▸ hsym (w p.1)
    simpa using h1.symm.trans hy

include hF in
/-- Each point of a band has a chart in the half-space which sends it to the bounding plane exactly
when it lies over an end of the arc or on the boundary of the manifold. -/
theorem exists_bandChart (hab : a < b) (hb : b < a + 1)
    (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)
    (y : ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))) :
    ∃ e : OpenPartialHomeomorph ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
        (EuclideanHalfSpace 3), y ∈ e.source ∧ ((e y).val 0 = 0 ↔
          F y = Circle.exp (2 * π * a) ∨ F y = Circle.exp (2 * π * b) ∨
            (y : N) ∈ Canon.manifoldBoundary 3 N) := by
  by_cases hend : ∃ c, (c = a ∨ c = b) ∧ F y = Circle.exp (2 * π * c)
  · obtain ⟨c, hc, hy⟩ := hend
    obtain ⟨φ, hφ, hφ0⟩ := exists_endChart hF hab hb hc (hreg c hc) y hy
    obtain ⟨ψ, hψ, -⟩ :=
      (isSmoothTwoSidedSurface_fibre hF _ (hreg c hc)).exists_surfaceChart (φ y).1
    obtain ⟨χ, hχ⟩ := TopManifold.exists_halfSpaceChart_unitInterval (φ y).2
    have hχ0 : (χ (φ y).2).1 0 = 0 :=
      (TopManifold.mem_boundary_iff_of_mem_source χ hχ).1
        (by rw [TopManifold.boundary_unitInterval, hφ0]; exact .inl rfl)
    obtain ⟨Θ, hΘ, hΘ0⟩ := TopManifold.exists_chart_prod_of_halfSpace_charts ψ hψ χ hχ
    refine ⟨φ.trans Θ, ⟨hφ, hΘ⟩, iff_of_true (hΘ0.2 (.inr hχ0)) ?_⟩
    rcases hc with rfl | rfl
    exacts [.inl hy, .inr (.inl hy)]
  · push Not at hend
    let V : TopologicalSpace.Opens ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :=
      ⟨_, (isOpen_image_exp_two_pi (isOpen_Ioo (a := a) (b := b))).preimage
        (F.continuous.comp continuous_subtype_val)⟩
    have hV : IsOpenEmbedding fun z : V => (z.1 : N) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      rw [show range (fun z : V => (z.1 : N)) =
          F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b) from
        Subset.antisymm (range_subset_iff.2 fun z => z.2) fun x hx =>
          ⟨⟨⟨x, image_mono Ioo_subset_Icc_self hx⟩, hx⟩, rfl⟩]
      exact (isOpen_image_exp_two_pi isOpen_Ioo).preimage F.continuous
    obtain ⟨t, ht, hty⟩ := id y.2
    have hty' : Circle.exp (2 * π * t) = F y := hty
    have hyV : y ∈ V := ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hend a (.inl rfl) (h ▸ hty'.symm),
      lt_of_le_of_ne ht.2 fun h => hend b (.inr rfl) (h ▸ hty'.symm)⟩, hty⟩
    have : Nonempty V := ⟨⟨y, hyV⟩⟩
    let ι := (V.openPartialHomeomorphSubtypeCoe this).symm.trans (hV.toOpenPartialHomeomorph _)
    have hinv : (V.openPartialHomeomorphSubtypeCoe this).symm y = ⟨y, hyV⟩ :=
      V.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _ (x := (⟨y, hyV⟩ : V))
    have hι : ι y = y := by simp [ι, hinv]
    refine ⟨ι.trans (chartAt (EuclideanHalfSpace 3) (y : N)), ?_, ?_⟩
    · simp [ι, hinv, hyV]
    · rw [OpenPartialHomeomorph.trans_apply, hι,
        or_iff_right (hend a (.inl rfl)), or_iff_right (hend b (.inr rfl)),
        Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
          (chartAt (EuclideanHalfSpace 3) (y : N)) (mem_chart_source _ (y : N)),
        Canon.mem_manifoldBoundary_halfSpace_iff]

include hF in
/-- The band over an arc between regular values is a 3-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_band (hab : a < b) (hb : b < a + 1)
    (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0) :
    Canon.IsTopologicalManifoldWithBoundary 3
      ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :=
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  ⟨inferInstance, inferInstance, fun y =>
    let ⟨e, he, _⟩ := exists_bandChart hF hab hb hreg y
    ⟨e, he⟩⟩

include hF in
/-- **The boundary of a band** is made of the fibres over the ends of the arc and of the boundary
of the manifold over the arc. -/
theorem mem_manifoldBoundary_band_iff (hab : a < b) (hb : b < a + 1)
    (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)
    (y : ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))) :
    y ∈ Canon.manifoldBoundary 3 ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) ↔
      F y = Circle.exp (2 * π * a) ∨ F y = Circle.exp (2 * π * b) ∨
        (y : N) ∈ Canon.manifoldBoundary 3 N := by
  obtain ⟨e, he, he0⟩ := exists_bandChart hF hab hb hreg y
  rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e he,
    Canon.mem_manifoldBoundary_halfSpace_iff, he0]

end Circle
