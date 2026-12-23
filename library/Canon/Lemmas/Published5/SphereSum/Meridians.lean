/-
Meridians of sums along spheres.
-/
import Canon.Lemmas.Published5.SphereSum.CarriedMeridian
import Canon.Lemmas.Published5.SphereSum.Balls
import Canon.Lemmas.Published5.SphereSum.Classes

/-!
# Meridians of sums

Every edge of a connected sum of two triples has a meridian that comes from one of the two triples,
and the classes have the same value on it.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric Module
open scoped Manifold ContDiff

namespace Published5.IsSphereSum

open RibbonGraphB AlgebraicTopology

section Meridians

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The part of the first manifold outside its closed ball does not meet the second. -/
theorem ne_of_isGluing {i₁ : EuclideanSpace ℝ (Fin 3) → M₁} {i₂ : EuclideanSpace ℝ (Fin 3) → M₂}
    {j₁ : M₁ → M} {j₂ : M₂ → M} (h : IsGluing o₁ o₂ o i₁ i₂ j₁ j₂) {x : M₁} {y : M₂}
    (hx : x ∉ i₁ '' closedBall 0 1) (hy : y ∉ i₂ '' ball 0 1) : j₁ x ≠ j₂ y := by
  obtain ⟨b₁, b₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hx0 : x ≠ i₁ 0 := fun h => hx ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
  have hy0 : y ≠ i₂ 0 := fun h => hy ⟨0, mem_ball_self one_pos, h.symm⟩
  intro hxy
  obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := h8.subset ⟨mem_image_of_mem j₁ hx0, y, hy0, hxy.symm⟩
  obtain rfl := h2 (fun h => ha (b₁.2.1 h)) hx0 hax
  have ha' : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 a ≠ 0 := by
    simpa [EuclideanGeometry.inversion_eq_center'] using ha
  rw [h9 a ha] at hxy
  refine hy ⟨_, ?_, h4 (fun h => ha' (b₂.2.1 h)) hy0 hxy⟩
  have h10 : 1 < ‖a‖ := by
    by_contra! h
    exact hx ⟨a, mem_closedBall_zero_iff.2 h, rfl⟩
  have h11 := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) a 1
  rw [dist_zero_right] at h11
  rw [mem_ball_zero_iff, h11, one_pow, dist_zero_right]
  exact (div_lt_one (one_pos.trans h10)).2 h10

open RibbonGraphB.InManifold in
/-- An edge of the sum with an inner point outside the closed first ball has a meridian which comes
from the first graph, and the two classes have the same value on it. -/
theorem exists_isMeridian_of_isGluing [T2Space M₁] {i₁ : EuclideanSpace ℝ (Fin 3) → M₁}
    {i₂ : EuclideanSpace ℝ (Fin 3) → M₂} {j₁ : M₁ → M} {j₂ : M₂ → M}
    (hg : IsGluing o₁ o₂ o i₁ i₂ j₁ j₂) {X : Option C} {p v : EuclideanSpace ℝ (Fin 3)}
    {T₁ : InManifold C o₁} (hc : IsArc i₁ T₁.figure X p v)
    {F : Set (Σ x : M₂, TangentSpace I₂ x × TangentSpace I₂ x × C) ×
      Set ((unitSquare → M₂) × Arrow C)} {P : Drawing C o}
    (hT : P.graph.figure =
      outside I T₁.figure (i₁ '' ball 0 1) j₁ ⊔ outside I F (i₂ '' ball 0 1) j₂)
    {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {w : singularCohomologyB ℤ ↥(P.graph.support)ᶜ G 1}
    (ha : AgreeOutside (i₁ '' ball 0 1) j₁ w₁ w) (ρ : Fin P.diagram.graph.ribbons) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (hsO : P.chart (P.diagram.strand ρ s) ∈ j₁ '' (i₁ '' closedBall 0 1)ᶜ) :
    ∃ (μ : C(Circle, ↥(P.graph.support)ᶜ)) (e₁ : Set M₁) (μ₁ : C(Circle, ↥(T₁.support)ᶜ)),
      P.graph.IsMeridian (P.edge ρ) μ ∧ T₁.IsEdge e₁ (P.diagram.colouring.ribbon ρ) ∧
        T₁.IsMeridian e₁ μ₁ ∧
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ₁) w₁ =
          singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w := by
  have hO : IsOpen (i₁ '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall _ _).image hg.1.1.contMDiff.continuous).isClosed.isOpen_compl
  have h0 : ∀ x ∈ (i₁ '' closedBall 0 1)ᶜ, x ≠ i₁ 0 := fun x hx h =>
    hx ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
  have hb : ∀ x ∈ (i₁ '' closedBall 0 1)ᶜ, x ∉ i₁ '' ball 0 1 := fun x hx h =>
    hx (image_mono ball_subset_closedBall h)
  have hstr := congrArg Prod.fst hT
  have hcou := congrArg Prod.snd hT
  have hsupp : ∀ x ∈ (i₁ '' closedBall 0 1)ᶜ, x ∈ T₁.support → j₁ x ∈ P.graph.support := by
    intro x hx hxT
    rw [T₁.support_eq_figure] at hxT
    rw [P.graph.support_eq_figure]
    rcases hxT with ⟨z, hz, rfl⟩ | h
    · exact Or.inl ⟨_, hstr.superset (Or.inl ⟨z, ⟨hz, hb _ hx⟩, rfl⟩), rfl⟩
    · obtain ⟨c, hc', y, rfl⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨_, hcou.superset (Or.inl ⟨c, ⟨hc',
        (hc.2 c hc').mono_right (image_subset_range _ _)⟩, rfl⟩), y, rfl⟩)
  have hfrom : ∀ z ∈ P.graph.strands, z.1 ∈ j₁ '' (i₁ '' closedBall 0 1)ᶜ →
      ∃ z₁ ∈ T₁.strands, z₁.1 ∈ (i₁ '' closedBall 0 1)ᶜ ∧
        z = ⟨j₁ z₁.1, mfderiv I₁ I j₁ z₁.1 z₁.2.1, mfderiv I₁ I j₁ z₁.1 z₁.2.2.1, z₁.2.2.2⟩ := by
    rintro z hz ⟨x, hx, hxz⟩
    rcases hstr.subset hz with ⟨z₁, ⟨hz₁, hz₁'⟩, rfl⟩ | ⟨z₁, ⟨-, hz₁'⟩, rfl⟩
    · refine ⟨z₁, hz₁, ?_, rfl⟩
      rwa [← hg.2.2.2.1 (h0 x hx) (fun h => hz₁' ⟨0, mem_ball_self one_pos, h.symm⟩) hxz]
    · exact absurd hxz (ne_of_isGluing hg hx hz₁')
  obtain ⟨μ, e₁, μ₁, h1, h2, h3, h4⟩ := exists_isMeridian_of_embedding P hO
    (fun x => hg.2.2.1 ⟨x, h0 x x.2⟩) (hg.2.2.2.1.mono h0)
    (fun x hx => hg.2.2.2.2.2.2.1 x (h0 x hx)) hsupp hfrom ρ hs hsO
  exact ⟨μ, e₁, μ₁, h1, h2, h3, evalLoop_eq_of_agreeOutside ha μ₁ μ (fun t => hb _ (h4 t).1)
    fun t => (h4 t).2⟩

open RibbonGraphB.InManifold in
/-- Every edge of a sum has an inner point outside one of the two closed balls. -/
theorem exists_inner_point {i₁ : EuclideanSpace ℝ (Fin 3) → M₁}
    {i₂ : EuclideanSpace ℝ (Fin 3) → M₂} {j₁ : M₁ → M} {j₂ : M₂ → M}
    (hg : IsGluing o₁ o₂ o i₁ i₂ j₁ j₂) {X : Option C} {p p' v : EuclideanSpace ℝ (Fin 3)}
    {F₁ : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((unitSquare → M₁) × Arrow C)} (h₁ : IsArc i₁ F₁ X p v)
    {F₂ : Set (Σ x : M₂, TangentSpace I₂ x × TangentSpace I₂ x × C) ×
      Set ((unitSquare → M₂) × Arrow C)} (h₂ : IsArc i₂ F₂ X p' v) {P : Drawing C o}
    (hT : P.graph.figure = outside I F₁ (i₁ '' ball 0 1) j₁ ⊔ outside I F₂ (i₂ '' ball 0 1) j₂)
    (ρ : Fin P.diagram.graph.ribbons) :
    ∃ s ∈ Ioo (0 : ℝ) 1, P.chart (P.diagram.strand ρ s) ∈
      j₁ '' (i₁ '' closedBall 0 1)ᶜ ∪ j₂ '' (i₂ '' closedBall 0 1)ᶜ := by
  obtain ⟨s, hs, hsF⟩ := exists_notMem_of_finite P ρ ((((finite_ends p).image i₁).image j₁).union
    (((finite_ends p').image i₂).image j₂))
  refine ⟨s, hs, ?_⟩
  obtain ⟨z, hz, hzs, -⟩ :=
    (P.isEdge ρ).exists_mem_strands ⟨_, ⟨s, Ioo_subset_Icc_self hs, rfl⟩, rfl⟩
  rw [← hzs] at hsF ⊢
  rcases (congrArg Prod.fst hT).subset hz with ⟨z₁, ⟨hz₁, hz₁'⟩, rfl⟩ | ⟨z₁, ⟨hz₁, hz₁'⟩, rfl⟩
  · exact Or.inl ⟨z₁.1, h₁.notMem_closedBall hg.1.2.1 hz₁ hz₁' fun h =>
      hsF (Or.inl ⟨_, h, rfl⟩), rfl⟩
  · exact Or.inr ⟨z₁.1, h₂.notMem_closedBall hg.2.1.2.1 hz₁ hz₁' fun h =>
      hsF (Or.inr ⟨_, h, rfl⟩), rfl⟩

end Meridians

end Published5.IsSphereSum
