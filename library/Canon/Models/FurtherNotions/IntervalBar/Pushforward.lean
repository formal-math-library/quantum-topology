import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActiveFactorisation
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# The two-sided bar construction is unique up to equivalence

Two coCartesian pushforwards of one diagram along one homotopy of the base have equivalent ends, and
a diagram that is equivalent to the end of a coCartesian pushforward is the end of one as well.  So
a simplicial object is a two-sided bar construction exactly when it is equivalent to a given one.

## Main results

* `ComparisonTheorems.IntervalModules.IsBarConstruction.iff_areNaturallyEquivalent`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial InfinityCat
  ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

/-- The inverse of an isomorphism at the start moves to the other side. -/
theorem areNaturallyEquivalent_inv_comp_iff {X Y Z : SSet.{u}} (f : X ⟶ Y) [IsIso f] (g : X ⟶ Z)
    (h : Y ⟶ Z) : AreNaturallyEquivalent (inv f ≫ g) h ↔ AreNaturallyEquivalent g (f ≫ h) :=
  ⟨fun H => by simpa using H.comp_left f, fun H => by simpa using H.comp_left (inv f)⟩

/-- An isomorphism at the end does not matter for natural equivalences. -/
theorem areNaturallyEquivalent_comp_isIso_iff {X Y Z : SSet.{u}} (f g : X ⟶ Y) (h : Y ⟶ Z)
    [IsIso h] : AreNaturallyEquivalent (f ≫ h) (g ≫ h) ↔ AreNaturallyEquivalent f g :=
  ⟨fun H => by simpa using H.comp_right (inv h), fun H => H.comp_right h⟩

/-- The end of a coCartesian pushforward can be replaced by an equivalent diagram. -/
theorem exists_coCartesian_homotopy_of_areNaturallyEquivalent {K V B : SSet.{u}} [Quasicategory B]
    {q : V ⟶ B} (hq : IsCoCartesianFibration q) {b : B _⦋0⦌} {d d' : K ⟶ (fibre q b : SSet.{u})}
    {G : K ⊗ Δ[1] ⟶ V}
    (hG : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    (h₁ : ι₁ ≫ G = d ≫ (fibre q b).ι) (e : AreNaturallyEquivalent d d') :
    ∃ G' : K ⊗ Δ[1] ⟶ V,
      (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G'))) ∧
        G' ≫ q = G ≫ q ∧ ι₀ ≫ G' = ι₀ ≫ G ∧ ι₁ ≫ G' = d' ≫ (fibre q b).ι := by
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨W, hW₀, hW₁, hW⟩ := e
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over (q := q) G (W ≫ (fibre q b).ι)
    (by rw [h₁, ← hW₀, Category.assoc]) (K ◁ stdSimplex.σ (1 : Fin 2) ≫ G ≫ q)
    (by rw [← Category.assoc, CompositeAlgebra.whiskerLeft_δ_two_σ_one, Category.id_comp])
    (by
      rw [← Category.assoc, CompositeAlgebra.whiskerLeft_δ_zero_σ_one, Category.assoc,
        ← Category.assoc ι₁, h₁, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
        comp_const, comp_const])
  have face : ∀ (k : K _⦋0⦌) (i : Fin 3),
      V.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun k i => by
    rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, fun k => ?_, ?_, ?_, ?_⟩
  · rw [← face]
    refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
    · rw [face, hσ₂]
      exact hG k
    · rw [face, hσ₀]
      obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := (hW k).map (fibre q b).ι
      have := isCoCartesianEdge_of_isInvertibleEdge hq.1 _
        (SSet.isInvertibleEdge_of_left_right _ s t)
      rwa [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc] at this
  · rw [Category.assoc, hσ, ← Category.assoc (K ◁ _), CompositeAlgebra.whiskerLeft_δ_one_σ_one,
      Category.id_comp]
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  · rw [← hW₁, Category.assoc, ← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    exact SSet.stdSimplex.ext _ _ fun _ => rfl

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {E : assocRL.{u}.1 ⟶ V}
  {S S' : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})}

/-- The two-sided bar construction is unique up to natural equivalence, and every simplicial object
that is naturally equivalent to it is one. -/
theorem IsBarConstruction.iff_areNaturallyEquivalent (h : IsBarConstruction q E S) :
    IsBarConstruction q E S' ↔ AreNaturallyEquivalent S S' := by
  refine ⟨fun h' => h.areNaturallyEquivalent h' ?_, fun e => ?_⟩
  · have := h.1.isCoCartesianFibration.1
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
    obtain ⟨hq, hE, G, h₀, h₁, hG⟩ := h
    obtain ⟨G', hG', hq', h₀', h₁'⟩ := exists_coCartesian_homotopy_of_areNaturallyEquivalent
      hq.isCoCartesianFibration (fun k => (hG k).1) h₁ e
    refine ⟨hq, hE, G', h₀'.trans h₀, h₁', fun k => ⟨hG' k, ?_⟩⟩
    obtain ⟨n, hn⟩ := (hG k).2
    refine ⟨n, Eq.trans ?_ hn⟩
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hq']

end ComparisonTheorems.IntervalModules
