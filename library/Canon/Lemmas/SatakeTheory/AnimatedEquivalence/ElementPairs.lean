import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ProductValues

/-!
# Elements of a diagram with a map to their first algebra

For a diagram `X` of simplicial sets on polynomial algebras and a polynomial algebra `a`, the pairs
of an element of `X` and a map from `a` to its first algebra are weakly equivalent to `X a`.  If `X`
takes sums to products, they are also the `a`-points of the algebra that the elements generate.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diagramPointsTotalMap`: the points of the
  algebra of the elements.
* `SatakeTheory.AnimatedEquivalence.pairsToValue` and
  `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_pairsToValue`: the values of the diagram.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat DerivedGeometry CobordismProgram

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k]

variable {Y : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}}

/-- **The algebra of the elements of a product-preserving diagram** has, at every polynomial
algebra, the pairs of an element and a map to its first algebra as points, up to weak
equivalence. -/
theorem isWeakEquivalence_diagramPointsTotalMap
    (hY : IsProductPreservingAlgebra k (spacesOfFunctor Y)) (a : PolynomialAlgebraCat k) :
    IsWeakEquivalence
      (diagramPointsTotalMap (elementsChain (Y ⋙ ObjectProperty.ι _)) a) := by
  rw [← singleValuesMap_ι]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_singleValuesι
    (isFinitary_coproductPoints a) fun c =>
      isWeakEquivalence_diagColumnIncl _ _ c (isWeakEquivalence_toFamilyValues hY))

variable (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) (a : PolynomialAlgebraCat k)

/-- The pairs of an element and a map to its first algebra, as a bar construction. -/
def pairsToBar : diagramPointsTotal (elementsChain X) a ⟶
    Bisimplicial.diag.obj (coefficientBar X (coyoneda.obj (op a))) where
  app n := ↾fun (d : Σ σ : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n,
      (a ⟶ σ.1.1.obj 0)) =>
    (⟨⟨d.1.1.1, d.2⟩, d.1.2⟩ : BarSimplex X (coyoneda.obj (op a)) n.unop.len n)
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    obtain ⟨⟨⟨C, z⟩, x⟩, v⟩ := d
    exact barSimplex_ext (P := X) (Φ := coyoneda.obj (op a)) (c := pullChain θ C)
      (congrArg (v ≫ ·) (Category.comp_id (firstMap θ C))) rfl

instance isIso_pairsToBar : IsIso (pairsToBar X a) := by
  have : ∀ n, IsIso ((pairsToBar X a).app n) := fun n => by
    refine (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun (s : BarSimplex X (coyoneda.obj (op a)) n.unop.len n) =>
        (⟨⟨⟨s.1.1, PUnit.unit⟩, s.2⟩, s.1.2⟩ :
          Σ σ : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n, (a ⟶ σ.1.1.obj 0)),
        fun s => rfl, fun s => rfl⟩)
  exact NatIso.isIso_of_isIso_app _

/-- The pairs evaluate to the values of the diagram. -/
def pairsToValue : diagramPointsTotal (elementsChain X) a ⟶ X.obj (op a) :=
  pairsToBar X a ≫ Bisimplicial.diag.map (barEvaluation X a) ≫
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl :
      Bisimplicial.diag.obj ((Functor.const _).obj (X.obj (op a))) ≅ X.obj (op a)).hom

/-- **The pairs of an element and a map to its first algebra are the values**, up to weak
equivalence. -/
theorem isWeakEquivalence_pairsToValue : IsWeakEquivalence (pairsToValue X a) :=
  (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_diag_barEvaluation X a).comp (isWeakEquivalence_of_isIso _))

end SatakeTheory.AnimatedEquivalence

end
