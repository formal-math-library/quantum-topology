/-
Symmetric monoidal functors out of discrete Γ-objects.
-/
import Canon.Lemmas.HigherCat.GammaMonoidFunctor

/-!
# Symmetric monoidal functors out of discrete `Γ`-objects

A functor from Segal's category to sets gives a `Γ`-object with only identity morphisms and constant
paths.  The functors out of one that is corepresented by `⟨1⟩` are the objects of the target.

## Main definitions

* `HigherCat.gammaSetSource n P`: the source of the functors out of a `Γ`-set `P`.
* `HigherCat.gammaSetIso P`: it gives the symmetric monoidal functors out of `P`.

## Main results

* `HigherCat.isWeakEquivalence_evalObj_coyoneda`: evaluation at the generator is an equivalence.
* `HigherCat.isEssentiallyConstant_zero`: in dimension zero every category is an `∞`-groupoid.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

universe u

variable {n : ℕ} (P : SegalGamma ⥤ Type)

variable (n) in
/-- The source of the symmetric monoidal functors out of a `Γ`-set is the `Γ`-set at every level. -/
abbrev gammaSetSource : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (CategoryTheory.Prod.fst SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ P) ⋙ discrete

/-- The symmetric monoidal functors out of a `Γ`-set are the coherent maps out of its levels. -/
def gammaSetIso : Functor.uncurry.obj (P ⋙ discrete ⋙ Functor.const _) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≅ gammaSetSource n P where
  hom := { app := fun d => { app := fun q => ↾fun x => x.1 } }
  inv :=
    { app := fun d =>
        { app := fun q => ↾fun x => (x, ULift.up (Quot.mk _ (toZero d.2.unop))) } }
  hom_inv_id := by
    ext d q x
    · rfl
    · exact ULift.ext _ _ ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n d.2).elim _ _)

/-- The spaces of these maps are equivalent. -/
theorem isWeakEquivalence_precomp_gammaSetIso_inv (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (coherentNat.precomp (gammaSetIso P).inv (Functor.uncurry.obj C)) :=
  @isWeakEquivalence_of_isIso _ _ _ ⟨coherentNat.precomp (gammaSetIso P).hom _,
    by rw [← coherentNat.precomp_comp, Iso.hom_inv_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, Iso.inv_hom_id, coherentNat.precomp_id]⟩

variable {P} in
/-- Under this identification the value at an object is the value at its level. -/
theorem precomp_gammaSetIso_inv_evalAt (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (b : P.obj (1 : ℕ)) :
    coherentNat.precomp (gammaSetIso P).inv (Functor.uncurry.obj C) ≫
        coherentNat.evalAt (F := gammaSetSource n P) ((1 : ℕ), op (zeroIndex n)) b =
      symmMonoidalFun.evalObj (A := P ⋙ discrete ⋙ Functor.const _) C b :=
  (coherentNat.precomp_evalAt _ _ _).trans (symmMonoidalFun.evalObj_eq C _).symm

/-- The identity of `⟨m⟩` is a universal element of the `Γ`-set that `⟨m⟩` corepresents. -/
def gammaUniversal (n : ℕ) (m : SegalGamma) : UniversalElement
    (CategoryTheory.Prod.fst SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ coyoneda.obj (op m))
    (m, op (zeroIndex n)) where
  elt := 𝟙 m
  arrow {d} p := (p, (toZero d.2.unop).op)
  map_arrow p := Category.id_comp p
  arrow_map f := Prod.ext (Category.id_comp f.1)
    (Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _))

/-- In dimension zero every category is an `∞`-groupoid: there is only one level. -/
theorem isEssentiallyConstant_zero (X : NUpleSimplicialSpace.{u} 0) : IsEssentiallyConstant X := by
  intro k
  obtain rfl : k = zeroIndex 0 := Subsingleton.elim _ _
  rw [show toZero (zeroIndex 0) = 𝟙 _ from funext fun i => i.elim0, op_id,
    CategoryTheory.Functor.map_id]
  exact isWeakEquivalence_id _

/-- The functors out of the `Γ`-object corepresented by `⟨1⟩` are the objects of the target. -/
theorem isWeakEquivalence_evalObj_coyoneda (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (symmMonoidalFun.evalObj
      (A := coyoneda.obj (op (1 : ℕ)) ⋙ discrete ⋙ Functor.const _) C
      (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))) :=
  precomp_gammaSetIso_inv_evalAt (P := coyoneda.obj (op (1 : ℕ))) C _ ▸
    (isWeakEquivalence_precomp_gammaSetIso_inv _ C).comp
      ((gammaUniversal n (1 : ℕ)).isWeakEquivalence_evalAt _)

end HigherCat
