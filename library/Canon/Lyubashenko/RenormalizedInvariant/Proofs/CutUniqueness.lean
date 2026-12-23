/-
Values of cuts of a surgery presentation do not depend on the cuts.
-/
import Canon.Lyubashenko.RenormalizedInvariant.Proofs

/-!
# Cut values are unique

`Lyubashenko.IsCutValueAt` lets every colouring of the link have a cut of its own.  In the setting
of the source, a unimodular finite ribbon category, this is harmless: a surgery presentation has
one cut value, whichever cuts and whichever projective edge are taken.

## Main results

* `Lyubashenko.isCutValueAt_unique`: two cut values of a presentation are equal.
* `Lyubashenko.existsUnique_isCutValueAt`: there is exactly one.
-/

open CategoryTheory MonoidalCategory Set
open Canon TensorCat Lyubashenko.Bichrome
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace Lyubashenko

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- **Cut values are unique.** A presentation of a manifold with a graph that has an edge of
projective colour has at most one cut value, over all cuts of all colourings and all edges. -/
theorem isCutValueAt_unique (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (h : CGP.IsSurgeryPresentation Tb φ G κ T) (hT : ∃ e ∈ T.strands, Projective e.2.2.2)
    {V V' : C} {x x' : k} (hx : IsCutValueAt k θ hF Λ t G κ V x)
    (hx' : IsCutValueAt k θ hF Λ t G κ V' x') : x = x' := by
  obtain ⟨e, he, hP⟩ := hT
  obtain ⟨R⟩ := h.rest.exists_realisation
  obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1
    (S := insert V (insert V' (range G.colouring.ribbon)))
    (((finite_range _).insert V').insert V)
  simp only [mem_insert_iff, mem_range, not_or, not_exists] at hρ
  obtain ⟨hρV, hρV', hρG⟩ := hρ
  obtain ⟨-, m, ε, hm, hε, hΛ⟩ := hx.2.1
  rw [cutValue_eq_graphValue hC h1 hθ hu hF hm hε hΛ hx.1 h R he hP hx hρV fun r _ => hρG r,
    cutValue_eq_graphValue hC h1 hθ hu hF hm hε hΛ hx.1 h R he hP hx' hρV' fun r _ => hρG r]

/-- **Exactly one cut value.** Every edge of projective colour gives the one cut value of the
presentation, for a nonzero two-sided integral and a modified trace. -/
theorem existsUnique_isCutValueAt (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hΛ : IsNonzeroIntegral hF Λ) (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (h : CGP.IsSurgeryPresentation Tb φ G κ T) (hT : ∃ e ∈ T.strands, Projective e.2.2.2) :
    ∃! x : k, ∀ e ∈ T.strands, Projective e.2.2.2 → IsCutValueAt k θ hF Λ t G κ e.2.2.2 x := by
  have key : ∀ e ∈ T.strands, Projective e.2.2.2 →
      ∃ x, IsCutValueAt k θ hF Λ t G κ e.2.2.2 x := fun e he hP => by
    obtain ⟨r, hr, hcol⟩ := exists_ribbon_of_mem_strands h he
    obtain ⟨x, hx⟩ := exists_isCutValueAt k hθ hF Λ t h.2.1 (fun a => (h.2.2.1 a).1) hr
      (show isProjective C (G.colouring.ribbon r) from hcol.symm ▸ hP) hΛ ht
    exact ⟨x, hcol ▸ hx⟩
  obtain ⟨e, he, hP⟩ := id hT
  obtain ⟨x, hx⟩ := key e he hP
  refine ⟨x, fun e' he' hP' => ?_, fun y hy =>
    isCutValueAt_unique hC h1 hθ hu hF h hT (hy e he hP) hx⟩
  obtain ⟨x', hx'⟩ := key e' he' hP'
  rwa [isCutValueAt_unique hC h1 hθ hu hF h hT hx hx']

end Lyubashenko

end
