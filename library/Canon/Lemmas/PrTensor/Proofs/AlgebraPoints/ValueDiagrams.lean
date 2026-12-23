import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.ValuePoints
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ValueRestrictions
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.ModificationCells

/-!
# The diagrams of points given by values

Let `Φ` be a normal pseudofunctor of two variables, an object of a bicategory `B` and an object of a
category.  An object of `B` gives an algebra with `n` compatible multiplications, whose diagram is
that of the values.

## Main result

* `PrTensor.AlgebraPoints.algebraDiagram_eq_valuesAt`: the diagram of the algebra of an object.
-/

universe u v w v' w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat
open HigherCat (NUpleSimplicialSpace SegalGamma dropFunctor initFunctor rowsAmbient takeFunctor)
open HigherCat.Bridge (gammaIdentity)
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram
open Published2.DuskinNerve

namespace PrTensor.AlgebraPoints

/-- The image of an arrow under a functor. -/
theorem mk₁_comp_eq {E E' : Type*} [Category E] [Category E'] {f g : E} (η : f ⟶ g) (G : E ⥤ E') :
    ComposableArrows.mk₁ η ⋙ G = ComposableArrows.mk₁ (G.map η) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

section

variable {K K' L L' : SSet.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {l : SimplexCategory}

/-- The restriction of a diagram of values on a product. -/
theorem comap_valuesOver (X : Diagram L (Chains B l)) (P : K ⟶ nerve C) (f : K' ⟶ K) (g : L' ⟶ L) :
    (valuesOver Φ X P).comap (f ⊗ₘ g) = valuesOver Φ (X.comap g) (f ≫ P) :=
  rfl

end

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type v} [Bicategory.{w, v'} D]
  {C : Type (max v w v')} [Category.{0} C]
  {Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D} {n : ℕ}
  {K : Fin (n + 1 + 1) → SimplexCategory} {I : Fin n → SimplexCategory} {b : SimplexCategory}
  {A : NUpleSimplicialSpace.{max v w v'} (n + 1 + 1)}
  (j : A ⟶ (rowsAmbient (rows D) n).obj (1 : ℕ)) (γ : I ≅ algebraIndex K) (δ : b ≅ mapLength K)
  {X : Diagram (SSet.stdSimplex.{max v w v'}.obj (mapLength K)) (Chains B (chainLength K))}
  {Q : gammaUnder.{max v w v'}.obj (op (1 : ℕ)) ⊗ NDelta.over.{max v w v'} (algebraIndex K) ⟶
    nerve C} {y : (A.obj (op K)) _⦋0⦌} (hy : (j.app (op K)).app _ y = valuePoint Φ X Q)

include hy

/-- The diagram of a point given by values. -/
theorem pointDiagram_eq_comap {S : SSet.{max v w v'}} (e : S ⟶ chainDomain n 1 K) :
    pointDiagram j e y =
      (valuesOver Φ X (lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ Q)).comap e :=
  (Equiv.symm_apply_eq _).2 ((congrArg (e ≫ ·) ((congrArg pointValue hy).trans
    (pointValue_valuePoint Φ X Q))).trans (homEquiv_comap e _).symm)

/-- The diagram of a point given by values, at a multi-index whose entries have other names. -/
theorem pointDiagram_eq_valuesOver : pointDiagram j (shapeIso γ δ).hom y =
    valuesOver Φ (X.comap (SSet.stdSimplex.map δ.hom))
      (shapeMap γ.hom ≫ lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ Q) :=
  (pointDiagram_eq_comap j hy _).trans (comap_valuesOver Φ X _ (shapeMap γ.hom)
    (SSet.stdSimplex.map δ.hom))

/-- **The diagram of the algebra of an object** is the diagram of its values. -/
theorem algebraDiagram_eq_valuesAt (δ : ⦋0⦌ ≅ mapLength K)
    (v : (SSet.stdSimplex.{max v w v'}.obj (mapLength K)) _⦋0⦌) : algebraDiagram j γ δ y =
      valuesAt Φ (shapeMap γ.hom ≫ lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ Q)
        (X.obj v).as := by
  have hv : (SSet.stdSimplex.{max v w v'}.map δ.hom).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = v :=
    have : ∀ (b : SimplexCategory) (_ : b = ⦋0⦌),
        Subsingleton ((SSet.stdSimplex.{max v w v'}.obj b) _⦋0⦌) := by
      rintro _ rfl
      exact (Equiv.subsingleton_congr SSet.stdSimplex.obj₀Equiv).2
        (inferInstanceAs (Subsingleton (Fin 1)))
    (this _ (SimplexCategory.skeletal ⟨δ⟩).symm).elim _ _
  subst hv
  exact (congrArg (fun Z => Diagrams.mk (Chains.eval 0 (Diagram.comap (inclAt _ _) Z)))
    (pointDiagram_eq_valuesOver j γ δ hy)).trans
      (congrArg (fun Z => Diagrams.mk (Chains.eval 0 (Diagrams.as Z)))
        (curry_obj_valuesOver Φ (X.comap (SSet.stdSimplex.map δ.hom)) _ _))

end PrTensor.AlgebraPoints
