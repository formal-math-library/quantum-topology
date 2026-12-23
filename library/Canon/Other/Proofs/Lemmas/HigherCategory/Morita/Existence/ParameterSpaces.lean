import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ValueProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FamilyProduct

/-!
# Spaces of composite algebras at parameters which are products

The spaces of composite algebras at a parameter whose values form an `E_n`-monoidal quasicategory
are Kan complexes. If they are moreover products of the values at another one, then the space at
the first is a product of spaces at the second, so it is an `(n + 1)`-uple Segal space when that
one is.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The spaces of composite algebras at a parameter with an `E_n`-monoidal diagram are Kan
complexes. -/
theorem kanComplex_moritaSpace_obj {j : J} (E : EnMonoidalQuasicategory.{u} n)
    (hE : E.diagram = F.obj j) (hj : HasStableFamilies F j) (v : (MultiSimplex (n + 1))ᵒᵖ) :
    SSet.KanComplex ((moritaSpace F).obj (j, v)) := by
  obtain ⟨e⟩ := nonempty_moritaSpace_iso_moritaUple E hE fun s hs ↦ hj s hs
  have : SSet.KanComplex (E.moritaUple.obj v) := kanComplex_moritaUple E v.unop
  have : IsFibrant (E.moritaUple.obj v) := this
  exact isFibrant_of_fibration (e.app v).hom

variable {a b : J} {I : Type} [Finite I] (f : I → (a ⟶ b))
  (hF : ∀ j k, SSet.Quasicategory ((F.obj j).obj k))
  (hf : ∀ k, SSet.IsCategoricalEquivalence_o (Pi.lift fun i ↦ (F.map (f i)).app k))
  (ha : HasStableFamilies F a) (hb : HasStableFamilies F b)

include hF hf ha hb

/-- The comparison with the product stays a weak equivalence if the indices are moved along
isomorphisms. -/
theorem isWeakEquivalence_moritaSpace_lift_of_isIso (v : (MultiSimplex (n + 1))ᵒᵖ)
    {w : I → (MultiSimplex (n + 1))ᵒᵖ} (g : ∀ i, v ⟶ w i) (hg : ∀ i, IsIso (g i)) :
    IsWeakEquivalence (Pi.lift fun i ↦ (moritaSpace F).map
      (Prod.mkHom (f i) (g i) : (a, v) ⟶ (b, w i))) := by
  let t (i : I) : (moritaSpace F).obj (b, v) ⟶ (moritaSpace F).obj (b, w i) :=
    (moritaSpace F).map (Prod.mkHom (𝟙 b) (g i) : (b, v) ⟶ (b, w i))
  have : ∀ i, IsIso (t i) := fun i ↦ by
    have : IsIso (Prod.mkHom (𝟙 b) (g i) : (b, v) ⟶ (b, w i)) :=
      (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 b)), inferInstanceAs (IsIso (g i))⟩
    exact Functor.map_isIso _ _
  refine Eq.mp (congrArg IsWeakEquivalence (Pi.hom_ext _ _ fun i ↦ ?_))
    ((isWeakEquivalence_moritaSpace_lift f hF hf ha hb v).comp
      (IsWeakEquivalence.of_isIso (Limits.Pi.map t)))
  simp only [Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc, t, ← Functor.map_comp]
  exact congrArg (moritaSpace F).map (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- At a parameter with no factors the space of composite algebras is contractible. -/
theorem isWeakEquivalence_terminal_moritaSpace [IsEmpty I] (v : (MultiSimplex (n + 1))ᵒᵖ) :
    IsWeakEquivalence (terminal.from ((moritaSpace F).obj (a, v))) := by
  let P := ∏ᶜ fun _ : I ↦ (moritaSpace F).obj (b, v)
  have : IsIso (terminal.from P) := ⟨Pi.lift fun i ↦ isEmptyElim i,
    Pi.hom_ext _ _ fun i ↦ isEmptyElim i, terminal.hom_ext _ _⟩
  exact Eq.mp (congrArg IsWeakEquivalence (terminal.hom_ext _ _))
    ((isWeakEquivalence_moritaSpace_lift f hF hf ha hb v).comp
      (IsWeakEquivalence.of_isIso (terminal.from P)))

/-- The space of composite algebras at a product of parameters is an `(n + 1)`-uple Segal space
when that of each factor is one. -/
theorem isNUpleSegalSpace_moritaSpace (E : EnMonoidalQuasicategory.{u} n)
    (hE : E.diagram = F.obj a)
    (hseg : MultiSimplicialSpace.IsNUpleSegalSpace ((Functor.curry.obj (moritaSpace F)).obj b)) :
    MultiSimplicialSpace.IsNUpleSegalSpace ((Functor.curry.obj (moritaSpace F)).obj a) :=
  MultiSimplicialSpace.isNUpleSegalSpace_of_family (kanComplex_moritaSpace_obj E hE ha)
    (fun _ ↦ hseg) (fun i ↦ (Functor.curry.obj (moritaSpace F)).map (f i))
    fun v ↦ isWeakEquivalence_moritaSpace_lift f hF hf ha hb v

end Canon
