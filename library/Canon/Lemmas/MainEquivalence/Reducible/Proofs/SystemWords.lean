import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorDuals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColourUnions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordDuals

/-!
# Values of the dual labels of words

Let `V'` be a monoidal functor from the opposite of the labels to sheaves on a classifying stack,
such as the sheaves of the dual representations.  The value of a word at a sheaf `Z` on local
systems is the product of the values of its labels under `V'` with the pullback of `Z` to the local
systems with a tuple of points.

## Main definitions

* `MainEquivalence.LabelWord.dualValues`: the product of the values of the labels.
* `MainEquivalence.LabelWord.systemValues`: the values of words on local systems.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- A transformation after an equality of a functor with the identity. -/
theorem whiskerLeft_eqToHom_comp_app {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {F H : 𝒜 ⥤ ℬ}
    {G : ℬ ⥤ ℬ} (e : G = 𝟭 ℬ) (s : F ⟶ H) (Z : 𝒜) :
    (Functor.whiskerLeft F (eqToHom e) ≫ s : F ⋙ G ⟶ H).app Z =
      eqToHom (Functor.congr_obj e (F.obj Z)) ≫ s.app Z := by
  subst e
  simp

namespace LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  (V' : 𝒱ᵒᵖ ⥤ sheafColours B)

/-- The values of the dual labels of a word. -/
abbrev dualValues (a : LabelWord x 𝒱) :
    sheafColours (prod (localSystems X B) (pointTuples X a.length)) :=
  a.valuesAt V' (labelPoints x B a.length)

variable [V'.Monoidal] (L : 𝒱)

/-- A further factor of the label at `x` is a further value. -/
def factorValues (a : LabelWord x 𝒱) :
    dualValues (x := x) V' { a with labels := (L ⊗ a.labels.1, a.labels.2) } ⟶ a.dualValues V' ⊗
      (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj
        ((colourPullback (evaluationAt x B)).obj (V'.obj (op L))) :=
  inv (a.valuesMul V' L (labelPoints x B a.length)) ≫
    a.dualValues V' ◁ eqToHom (colourPullback_obj_of_comp rfl _)

variable (x) in
/-- **The values of words on local systems**: the products of the values of the dual labels with
pullbacks of sheaves. -/
def systemValues : WordValues (LabelWord x 𝒱) (mul L).obj
    (tensorLeft ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)))) (localSystems X B) where
  tuples a := pointTuples X a.length
  crystal a := a.crystal
  value a := colourPullback (prod.fst _ _) ⋙ tensorLeft (a.dualValues V')
  tuplesMap i := i.tuples
  crystalMap i := i.crystals
  valueMap i := pullProducts (i.pullValues i.tuples_labelPoints)
  stepMap _ := 𝟙 _
  stepCrystal _ := eqToHom (colourPullback_obj_of_id rfl _).symm
  stepValue a := Functor.whiskerLeft _ (eqToHom (colourPullback_of_id (prodMap_eq_id rfl))) ≫
    splitTensor (F := colourPullback (prod.fst (localSystems X B) (pointTuples X a.length)))
      (a.factorValues V' L)

theorem systemValues_stepValue_app (a : LabelWord x 𝒱) (Z : sheafColours (localSystems X B)) :
    ((systemValues x V' L).stepValue a).app Z =
      eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _) ≫
        (splitTensor (F := colourPullback (prod.fst (localSystems X B) (pointTuples X a.length)))
          (a.factorValues V' L)).app Z :=
  whiskerLeft_eqToHom_comp_app _ _ _

/-- The step for maps from exterior products. -/
theorem step_systemValues (a : LabelWord x 𝒱) {A Z : sheafColours (localSystems X B)}
    (r : ((systemValues x V' L).maps (𝟙 _) A).Hom ((mul L).obj a) Z) :
    ((systemValues x V' L).maps (𝟙 _) A).step r =
      ExteriorHom.along (M := a.dualValues V' ⊗
          (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj
            ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)) ⊗ Z)) (𝟙 _)
        (eqToHom (colourPullback_obj_of_id rfl a.crystal).symm)
          (eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _) ≫
            (splitTensor (a.factorValues V' L)).app Z) r :=
  congrArg (fun m => ExteriorHom.along (𝟙 _) _ m r) (a.systemValues_stepValue_app V' L Z)

end LabelWord

end MainEquivalence

end
