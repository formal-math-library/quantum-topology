/-
Twist annuli whose core has infinite order in homology.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FloerTheory.NegativeDefinite.Keep.Filling
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookLogarithm
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LoopPush
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageLogarithm
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeStretch

/-!
# Twist annuli with a core of infinite order

If the first homology of a closed three-manifold with an open book is infinite, some twist annulus
of the page has a core of infinite order in it.  The loops dual to strips that cut the page into a
disc are cores of annuli.  If all their classes had finite order, each map to the circle would have
a logarithm along them, hence on the page, hence on the manifold.

## Main results

* `RefinedNotions.OpenBookClass.exists_isTwistAnnulus`: the annulus.
-/

open Set Function Filter Topology FurtherProofs.ContactClass AlgebraicTopology ContinuousLog
open FarFloer.Contact FloerTheory.NegativeDefinite SingularHomology
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type} [TopologicalSpace M]

/-- A map to the circle has a logarithm along a loop whose class has finite order. -/
theorem exists_lift_of_isOfFinAddOrder {F : M → ℂ} {α : integralH1 M →+ ℤ} (hα : IsWindingHom F α)
    {c : C(Circle, M)} (hc : IsOfFinAddOrder (integralH1.map c windingOne)) :
    ∃ g : C(Circle, ℝ), ∀ u, F (c u) = Complex.exp (2 * π * g u * Complex.I) := by
  have h0 : α.comp (integralH1.map c).toAddMonoidHom = 0 := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨k, rfl⟩ := exists_zsmul_windingOne x
    obtain ⟨m, hm, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hc
    have h1 := congrArg α h
    rw [map_nsmul, map_zero, smul_eq_zero_iff_right hm.ne'] at h1
    rw [map_zsmul]
    exact (congrArg (k • ·) h1).trans (smul_zero k)
  have h1 : IsWindingHom (fun u => F (c u)) (α.comp (integralH1.map c).toAddMonoidHom) :=
    hα.comp_continuousMap c
  rw [h0] at h1
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  exact exists_real_lift_of_isWindingHom_zero h1

/-- A map to the circle with a logarithm has class zero. -/
theorem eq_zero_of_hasLogOn {F : M → ℂ} {α : integralH1 M →+ ℤ} (hα : IsWindingHom F α)
    (hF : HasLogOn F univ) : α = 0 := by
  obtain ⟨φ, hφ, hφF⟩ := hF
  have h0 : IsWindingHom F (0 : integralH1 M →+ ℤ) := ⟨hα.1, hα.2.1, fun σ θ hσ hθ => by
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (s := univ) isPreconnected_univ
      (φ := fun s => (2 * π * θ s * Complex.I : ℂ)) (ψ := fun s => φ (σ s)) (by fun_prop)
      (hφ.comp σ.continuous.continuousOn (mapsTo_univ _ _))
      (fun s _ => (hθ s).symm.trans (hφF _ (mem_univ _))) (x₀ := stdSimplex.vertex 0) (mem_univ _)
    have h1 := hm (stdSimplex.vertex 0) (mem_univ _)
    have h2 := hm (stdSimplex.vertex 1) (mem_univ _)
    rw [hσ] at h1
    have h3 : ((θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) : ℝ) : ℂ) * (2 * π * Complex.I) =
        0 := by
      push_cast
      linear_combination h2 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_right Complex.two_pi_I_ne_zero
    exact Int.cast_zero.trans (Complex.ofReal_eq_zero.1 h4).symm⟩
  have hne : ∀ z, F z ≠ 0 := fun z h => by
    have h1 := hα.2.1 z
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact sub_eq_zero.1 ((isWindingHom_div hα h0).eq_zero_of_forall_eq fun x y => by
    rw [div_self (hne x), div_self (hne y)])

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ}

/-- The loops of the strips of a page, moved by a diffeomorphism that keeps the pages, as loops in
the surface. -/
theorem exists_isReachingLoop {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] {j : P → M} (hj : IsClosedPage L ρ j)
    (hlift : ∀ g : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (j ∘ g) → ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g)
    {κ : Type*} {F : κ → ℝ × ℝ → M} {i : κ} {γ : ℝ → M} (hγ : IsPageLoop ρ L F i γ)
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : ∀ x ∈ L.carrier, Φ x = x)
    (hΦρ : ∀ x ∉ L.carrier, ρ (Φ x) = ρ x) :
    ∃ g : ℝ → P, IsReachingLoop g ∧ ∀ u, j (g u) = Φ (γ u) := by
  have hoff : ∀ x ∉ L.carrier, Φ x ∉ L.carrier := fun x hx h => hx ((Φ.injective (hΦ _ h)) ▸ h)
  choose g hg using fun u => hj.range_eq.ge (Or.inr ((hΦρ _ (hγ.mem_page u).2).trans
    (hγ.mem_page u).1))
  have hjg : j ∘ g = Φ ∘ γ := funext hg
  have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g := hlift g (hjg ▸ Φ.contMDiff.comp hγ.contMDiff)
  have hbd : ∀ p, p ∈ (𝓡∂ 2).boundary P ↔ j p ∈ L.carrier := fun p => by
    rw [hj.boundary_eq, mem_preimage]
  refine ⟨g, ⟨⟨hgs, fun u => ?_, fun u h => ?_, fun u v h => ?_, fun u => ?_⟩, fun p hp => ?_⟩, hg⟩
  · exact hj.isEmbedding.injective (by rw [hg, hg, hγ.periodic])
  · have h1 := mfderiv_comp u (hj.contMDiff.mdifferentiable (by simp) (g u))
      (hgs.mdifferentiable (by simp) u)
    have h2 := mfderiv_comp u (Φ.contMDiff.mdifferentiable (by simp) (γ u))
      (hγ.contMDiff.mdifferentiable (by simp) u)
    rw [hjg, h2, h, ContinuousLinearMap.comp_zero] at h1
    refine hγ.mfderiv_ne_zero u ((Φ.mfderivToContinuousLinearEquiv (by simp) (γ u)).injective ?_)
    exact (DFunLike.congr_fun h1 (1 : ℝ)).trans (map_zero _).symm
  · exact hγ.eq_add_int u v (Φ.injective ((hg u).symm.trans ((congrArg j h).trans (hg v))))
  · by_contra h
    have h1 : g u ∈ (𝓡∂ 2).boundary P := by
      rw [← ModelWithCorners.compl_interior]
      exact h
    rw [hbd, hg] at h1
    exact hoff _ (hγ.mem_page u).2 h1
  · by_cases hpB : p ∈ (𝓡∂ 2).boundary P
    · exact ⟨{p}, isPreconnected_singleton, rfl, ⟨p, rfl, hpB⟩, disjoint_singleton_left.2 hp⟩
    · rw [hbd] at hpB
      have h0 : Φ (Φ.symm (j p)) = j p := Φ.apply_symm_apply _
      have h1 : Φ.symm (j p) ∉ L.carrier := fun h => hpB (h0 ▸ (hΦ _ h).symm ▸ h)
      obtain ⟨C, hC, hpC, ⟨y, hyC, hyL⟩, hCs⟩ := hγ.exists_reaching (Φ.symm (j p))
        (by rw [← hΦρ _ h1, h0]; exact (hj.range_eq.le (mem_range_self p)).resolve_left hpB) h1
        fun ⟨u, hu⟩ => hp ⟨u, hj.isEmbedding.injective (by rw [hg, hu, h0])⟩
      have hsub : Φ '' C ⊆ range j := by
        rintro _ ⟨x, hx, rfl⟩
        rw [hj.range_eq]
        by_cases hxL : x ∈ L.carrier
        · exact Or.inl (by rwa [hΦ _ hxL])
        · exact Or.inr ((hΦρ _ hxL).trans ((hCs hx).1.resolve_left hxL))
      obtain ⟨z, hz⟩ := hj.range_eq.ge (Or.inl hyL)
      refine ⟨j ⁻¹' (Φ '' C), ?_, ⟨_, hpC, h0⟩, ⟨z, ⟨y, hyC, (hΦ _ hyL).trans hz.symm⟩, ?_⟩, ?_⟩
      · rw [← hj.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
        exact hC.image _ Φ.continuous.continuousOn
      · rwa [hbd, hz]
      · rw [Set.disjoint_left]
        rintro _ ⟨x, hx, he⟩ ⟨u, rfl⟩
        rw [hg] at he
        exact (hCs hx).2 ⟨u, (Φ.injective he).symm⟩

/-- If the loops of the strips, moved by a homeomorphism `E` of the closed page, have classes of
finite order in the manifold, its maps to the circle have class zero. -/
theorem eq_zero_of_isOfFinAddOrder [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hn : 0 < n)
    (h : IsTurnedBook o T ρ H) {d : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {Q : ℂ → M}
    {a : Fin d × Bool → ℝ → ℂ} (hF : IsStripSystem ρ T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) ρ Q a fun i σ => F i ((σ + 1) / 2, 0)) {γ : Fin d → ℝ → M}
    (hγ : ∀ i, IsPageLoop ρ L F i (γ i)) {E E' : M → M}
    (hE : ContinuousOn E (L.carrier ∪ {q | ρ q = -1}))
    (hE' : ContinuousOn E' (L.carrier ∪ {q | ρ q = -1}))
    (hES : MapsTo E' (L.carrier ∪ {q | ρ q = -1}) (L.carrier ∪ {q | ρ q = -1}))
    (hEE : ∀ y ∈ L.carrier ∪ {q | ρ q = -1}, E (E' y) = y) {c : Fin d → C(Circle, M)}
    (hc : ∀ i, (∀ s : ℝ, c i (Circle.exp (2 * π * s)) = E (γ i s)) ∨
      ∀ s : ℝ, c i (Circle.exp (2 * π * s)) = E (γ i (-s)))
    (hfin : ∀ i, IsOfFinAddOrder (integralH1.map (c i) windingOne)) {f : M → ℂ}
    {α : integralH1 M →+ ℤ} (hα : IsWindingHom f α) : α = 0 := by
  have h0 : ∀ x, f x ≠ 0 := fun x hx => by
    have h1 := hα.2.1 x
    rw [hx, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨φ, hφ, hφf⟩ := hasLogOn_page o hn (fun x hx => ⟨h.contMDiffAt_angle x hx,
    h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩) h.angle_tube hF hQ hγ (f := f ∘ E)
    (hα.1.comp_continuousOn hE) (fun x _ => h0 _) fun i => by
      obtain ⟨l, hl⟩ := exists_lift_of_isOfFinAddOrder hα (hfin i)
      have hper : ∀ σ s : ℝ, |σ| = 1 → Circle.exp (2 * π * (σ * (s + 1))) =
          Circle.exp (2 * π * (σ * s)) := fun σ s hσ => by
        rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
        · rw [one_mul, one_mul, mul_add, mul_one, Circle.exp_add_two_pi]
        · rw [show 2 * π * (-1 * (s + 1)) = 2 * π * (-1 * s) - 2 * π by ring,
            Circle.exp_sub_two_pi]
      rcases hc i with h1 | h1
      · refine ⟨fun s => 2 * π * l (Circle.exp (2 * π * (1 * s))) * Complex.I, by fun_prop,
          fun s => by simp only [hper 1 s (by simp)], fun s => ?_⟩
        rw [← hl, one_mul, h1]
        rfl
      · refine ⟨fun s => 2 * π * l (Circle.exp (2 * π * (-1 * s))) * Complex.I, by fun_prop,
          fun s => by simp only [hper (-1) s (by simp)], fun s => ?_⟩
        rw [← hl, h1, neg_one_mul, neg_neg]
        rfl
  refine eq_zero_of_hasLogOn hα (hasLogOn_univ hn h hα.1 h0 ⟨φ ∘ E', hφ.comp hE' hES,
    fun y hy => ?_⟩)
  rw [comp_apply, ← hφf _ (hES hy), comp_apply, hEE y hy]

/-- In bounded time a point passes the page finitely often. -/
theorem finite_orbit [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : IsTurnedBook o T ρ H) (q : M) (R : ℝ) :
    {x | x ∉ L.carrier ∧ ρ x = -1 ∧ ∃ t, |t| ≤ R ∧ H t q = x}.Finite := by
  rcases eq_empty_or_nonempty {x | x ∉ L.carrier ∧ ρ x = -1 ∧ ∃ t, |t| ≤ R ∧ H t q = x} with h0 | h0
  · rw [h0]
    exact finite_empty
  · obtain ⟨_, h1, h2, t₀, ht₀, rfl⟩ := h0
    have hq : q ∉ L.carrier := fun hq => h1 (by rwa [h.turn_of_mem _ hq])
    refine ((finite_Icc (-⌈R⌉) ⌈R⌉).image fun k : ℤ => H (t₀ + k * (2 * π)) q).subset ?_
    rintro _ ⟨-, h3, t, ht, rfl⟩
    rw [h.angle_turn _ hq] at h2 h3
    have hρ : ρ q ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_angle q hq]; exact one_ne_zero)
    have h4 := mul_right_cancel₀ hρ (h3.trans h2.symm)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective h4)
    have h5 : |(k : ℝ)| * (2 * π) ≤ 2 * R := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, show (k : ℝ) * (2 * π) = t - t₀ by rw [hk]; ring]
      linarith [abs_sub t t₀]
    have h6 : |(k : ℝ)| ≤ ⌈R⌉ := le_trans (by
      nlinarith [Real.pi_gt_three, abs_nonneg (k : ℝ)]) (Int.le_ceil R)
    exact ⟨k, by exact_mod_cast abs_le.1 h6, by rw [hk]⟩

/-- The closed tube about a knot is closed. -/
theorem isClosed_closedTube [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) :
    IsClosed {x | ∃ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 ∧ T 0 (t, w) = x} := by
  have h1 : {x | ∃ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 ∧ T 0 (t, w) = x} =
      T 0 '' (Icc 0 (2 * π) ×ˢ Metric.closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨t, w, hw, rfl⟩
      obtain ⟨s, hs, he⟩ := (show Periodic (fun t => T 0 (t, w)) (2 * π) from
        fun t => T.periodic 0 t w).exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨(s, w), ⟨Ico_subset_Icc_self hs, mem_closedBall_zero_iff.2 hw⟩, he.symm⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨t, w, mem_closedBall_zero_iff.1 hw, rfl⟩
  rw [h1]
  exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous 0)).isClosed

/-- **A twist annulus with a core of infinite order.** -/
theorem exists_isTwistAnnulus [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {o : Manifold.Orientation (𝓡 3) M}
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : IsTurnedBook o T ρ H) (hM : Infinite (integralH1 M)) (q : M)
    (R : ℝ) :
    ∃ (A : ℂ → M) (c : C(Circle, M)), IsTwistAnnulus o K ρ A ∧
      (∀ z ∈ ring, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → A z ≠ T 0 (t, w)) ∧
      (∀ z ∈ ring, ∀ t : ℝ, |t| ≤ R → A z ≠ H t q) ∧ (∀ u : Circle, c u = A (3 / 2 * u)) ∧
      ¬ IsOfFinAddOrder (integralH1.map c windingOne) := by
  have hsm := fun x hx => (⟨h.contMDiffAt_angle x hx, h.norm_angle x hx,
    h.mfderiv_angle_ne_zero hx⟩ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
  obtain ⟨d, F, δ, Q, a, hF, hQ, -⟩ :=
    exists_arcBasis one_pos h.preservesOrientation hsm h.angle_tube
  choose γ hγ using exists_isPageLoop o one_pos hsm h.angle_tube hF hQ
  obtain ⟨Φ, hΦ, hΦρ, hΦT⟩ := exists_tubeStretch h (Γ := ⋃ i, range (γ i))
    (isCompact_iUnion fun i => (hγ i).periodic.compact_of_continuous one_ne_zero
      (hγ i).contMDiff.continuous).isClosed (by
        rw [disjoint_iUnion_left]
        rintro i
        rw [Set.disjoint_left]
        rintro _ ⟨u, rfl⟩
        exact ((hγ i).mem_page u).2)
  obtain ⟨P, _, _, _, _, _, _, oP, j, hj, hjs, hjd, hrange, hbd, -, hlift⟩ :=
    exists_pageSurface o one_pos hsm h.angle_tube
  have hJ : IsClosedPage K ρ j := ⟨hj, hjs, hjd, hrange, hbd⟩
  choose g hg hgγ using fun i => exists_isReachingLoop hJ
    (fun g hg => contMDiffOn_univ.1 (hlift hg.contMDiffOn)) (hγ i) hΦ hΦρ
  set C := j ⁻¹' {x | ∃ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 ∧ T 0 (t, w) = x} with hCdef
  set Z := j ⁻¹' {x | x ∉ K.carrier ∧ ρ x = -1 ∧ ∃ t, |t| ≤ R ∧ H t q = x} with hZdef
  have hC : IsClosed C := (isClosed_closedTube T).preimage hj.continuous
  have hZ : Z.Finite := (finite_orbit h q R).preimage hj.injective.injOn
  have hB : (𝓡∂ 2).boundary P ⊆ C := fun x hx => by
    rw [hbd] at hx
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    refine ⟨t, 0, by simp, ?_⟩
    rw [T.core, ← ht, Subsingleton.elim i 0]
  have hgC : ∀ i u, g i u ∉ C := by
    rintro i u ⟨t, w, hw, he⟩
    exact hΦT (γ i u) (mem_iUnion.2 ⟨i, u, rfl⟩) t w hw ((hgγ i u).symm.trans he.symm)
  obtain ⟨D, hDC, hDZ⟩ :=
    exists_diffeomorph_forall_notMem oP (fun i => (hg i).toIsLoop) hC hB hgC hZ
  choose A hA hAC hAg using fun i => exists_isTwistAnnulus_of_loop h hJ oP
    ((hg i).comp_diffeomorph D fun x hx => hDC x (hB hx)) (hC.union hZ.isClosed) fun u hu =>
      hu.elim (fun h1 => hgC i u (D.injective (hDC _ h1) ▸ h1)) (hDZ i u)
  have hring : ∀ u : Circle, (3 / 2 * u : ℂ) ∈ ring := fun u => by
    have h1 : ‖(3 / 2 * u : ℂ)‖ = 3 / 2 := by
      rw [norm_mul, Circle.norm_coe, mul_one]
      norm_num
    rw [ring, mem_ofPred_eq, h1]
    norm_num
  let c : Fin d → C(Circle, M) := fun i => ⟨fun u => A i (3 / 2 * u),
    (hA i).contMDiffOn.continuousOn.comp_continuous (by fun_prop) hring⟩
  suffices hex : ∃ i, ¬ IsOfFinAddOrder (integralH1.map (c i) windingOne) by
    obtain ⟨i, hi⟩ := hex
    have hpage : ∀ z ∈ ring, ∀ p, j p = A i z → p ∉ C ∪ Z := fun z hz p he hp =>
      hAC i z hz p hp he.symm
    have hmem : ∀ z ∈ ring, ∃ p, j p = A i z := fun z hz =>
      hrange.ge (Or.inr ((hA i).mapsTo hz).1)
    refine ⟨A i, c i, hA i, fun z hz t w hw he => ?_, fun z hz t ht he => ?_, fun u => rfl, hi⟩
    · obtain ⟨p, hp⟩ := hmem z hz
      exact hpage z hz p hp (Or.inl ⟨t, w, hw, he.symm.trans hp.symm⟩)
    · obtain ⟨p, hp⟩ := hmem z hz
      refine hpage z hz p hp (Or.inr ?_)
      rw [hZdef, mem_preimage, hp]
      exact ⟨((hA i).mapsTo hz).2, ((hA i).mapsTo hz).1, t, ht, he.symm⟩
  by_contra! hfin
  obtain ⟨t, ht⟩ : ∃ t : integralH1 M, ¬ IsOfFinAddOrder t := by
    by_contra! h1
    have h2 : AddGroup.FG (integralH1 M) := Module.Finite.iff_addGroup_fg.1 <| by
      convert Manifold.finite_homology_one_of_compact (𝓡 3) (M := M)
      exact Subsingleton.elim _ _
    exact hM.not_finite (AddCommGroup.finite_of_fg_isAddTorsion _ h1)
  obtain ⟨f, α, -, hα, hαt⟩ := Manifold.exists_isWindingHom_apply_ne_zero (𝓡 3) ht
  have hinv : ∀ p, invFun j (j p) = p := leftInverse_invFun hj.injective
  have hjinv : ∀ x ∈ K.carrier ∪ {q | ρ q = -1}, j (invFun j x) = x := fun x hx =>
    invFun_eq (hrange.ge hx)
  have hinvc : ContinuousOn (invFun j) (K.carrier ∪ {q | ρ q = -1}) :=
    hj.isInducing.continuousOn_iff.2 (continuousOn_id.congr hjinv)
  have hΦS : MapsTo Φ (K.carrier ∪ {q | ρ q = -1}) (K.carrier ∪ {q | ρ q = -1}) := fun x hx => by
    by_cases h1 : x ∈ K.carrier
    · exact Or.inl ((hΦ x h1).symm ▸ h1)
    · exact Or.inr ((hΦρ x h1).trans (hx.resolve_left h1))
  have hΦS' : MapsTo Φ.symm (K.carrier ∪ {q | ρ q = -1}) (K.carrier ∪ {q | ρ q = -1}) := by
    intro x hx
    have h0 := Φ.apply_symm_apply x
    by_cases h1 : Φ.symm x ∈ K.carrier
    · exact Or.inl h1
    · refine Or.inr ((hΦρ _ h1).symm.trans ?_)
      rw [h0]
      exact hx.resolve_left fun h2 => h1 (by rwa [Φ.injective (h0.trans (hΦ _ h2).symm)])
  refine hαt (DFunLike.congr_fun (eq_zero_of_isOfFinAddOrder one_pos h hF hQ hγ
    (E := fun x => j (D (invFun j (Φ x)))) (E' := fun y => Φ.symm (j (D.symm (invFun j y))))
    ?_ ?_ ?_ ?_ (fun i => ?_) hfin hα) t)
  · exact hj.continuous.comp_continuousOn (D.continuous.comp_continuousOn
      (hinvc.comp Φ.continuous.continuousOn hΦS))
  · exact Φ.symm.continuous.comp_continuousOn (hj.continuous.comp_continuousOn
      (D.symm.continuous.comp_continuousOn hinvc))
  · exact fun x hx => hΦS' (hrange.le (mem_range_self _))
  · intro y hy
    simp only [Diffeomorph.apply_symm_apply, hinv, hjinv y hy]
  · simp only [← hgγ, hinv]
    exact hAg i

end RefinedNotions.OpenBookClass
