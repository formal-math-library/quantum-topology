/-
The diagrams of the objects and the 1-morphisms of spaces of algebras with one multiplication.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraRestrictions
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.HomFrames

/-!
# The diagrams of algebras and of bimodules

Single algebras with one multiplication in the rows of a bicategory form the objects of a 3-fold
simplicial space, and bimodules the 1-morphisms.  The ends of the diagram of a bimodule are the
diagrams of its source and its target, and bimodules with the same ends are homotopic if a
transformation by equivalences over identities joins their diagrams that is an identity at the ends.

## Main definitions and results

* `PrTensor.AlgebraPoints.tensorDiagram`, `PrTensor.AlgebraPoints.bimoduleDiagram`: the diagrams.
* `PrTensor.AlgebraPoints.restrictObj_bimoduleDiagram`: the ends of the diagram of a bimodule.
* `PrTensor.AlgebraPoints.π₀_mk_bimodule_eq`: homotopic bimodules.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap)
open CobordismLow.DualLink (IsComponentInclusion)

namespace PrTensor.AlgebraPoints

/-- The names of the entries for the 1-morphisms are those of the first entries. -/
theorem homFrame_algebra_app {X : MultiSimplicialSpace.{u} 3} (x y : X.Object)
    (l : MultiSimplex 2) : (homFrame x y).algebra.app l =
      firstIndex ((MultiSimplex.cons 2).obj (⦋1⦌, l)) :=
  Iso.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rfl)

variable {B : Type v} [Bicategory.{w, w'} B] {X : MultiSimplicialSpace.{max v w w'} 3}
  (j : X ⟶ (rowsAmbient (rows B) 1).obj (1 : ℕ))

/-- The diagram of a restriction of a single algebra with one multiplication. -/
theorem algebraDiagram_firstIndex_map {K K' : Fin (1 + 1 + 1) → SimplexCategory}
    (δ : ⦋0⦌ ≅ mapLength K) (δ' : ⦋0⦌ ≅ mapLength K') (hK : chainLength K = ⦋0⦌) (w : K' ⟶ K)
    (y : (X.obj (op K)) _⦋0⦌) :
    algebraDiagram j (firstIndex K') δ' ((X.map w.op).app _ y) =
      restrictObj ((NDelta.overFunctor 1).map fun _ => w 0)
        (algebraDiagram j (firstIndex K) δ y) := by
  refine (algebraDiagram_map j (firstIndex K) δ (firstIndex K') δ' hK w y).trans ?_
  rw [← Category.assoc, firstIndex_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- Diagrams are restricted to themselves along identities. -/
theorem restrictObj_of_eq_id {I : Fin 1 → SimplexCategory} {f : I ⟶ I} (hf : f = 𝟙 I)
    (D : Diagrams (NDelta.over.{max v w w'} I) B) : restrictObj (shapeMap f) D = D := by
  subst hf
  exact congrArg (fun φ => restrictObj φ D) ((NDelta.overFunctor 1).map_id I)

/-- The diagram of an object. -/
abbrev tensorDiagram (x : X.Object) : Diagrams (chainShape.{max v w w'} 0) B :=
  algebraDiagram j (firstIndex (MultiSimplex.zero 3)) (Iso.refl _) x

variable {x y : X.Object}

/-- The diagram of a 1-morphism. -/
abbrev bimoduleDiagram (z : (Hom x y).Object) : Diagrams (chainShape.{max v w w'} 1) B :=
  objectDiagram j ((CellSpace.refl X).hom x y) (homFrame.{max v w w'} x y) z

/-- The diagram of a 1-morphism in terms of the first entry of its multi-index. -/
theorem bimoduleDiagram_eq (z : (Hom x y).Object) : bimoduleDiagram j z =
    algebraDiagram j (firstIndex ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)))
      ((homFrame.{max v w w'} x y).map.app (MultiSimplex.zero 2))
        (((CellSpace.refl X).hom x y).point z) :=
  congrArg (fun γ => algebraDiagram j γ _ _)
    (homFrame_algebra_app.{max v w w'} x y (MultiSimplex.zero 2))

/-- The ends of the diagram of a 1-morphism are the diagrams of its source and its target. -/
theorem restrictObj_bimoduleDiagram (z : (Hom x y).Object) (i : Fin 2) :
    restrictObj (endMap i) (bimoduleDiagram j z) = tensorDiagram j (![y, x] i) := by
  let K₁ := (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)
  let K₀ := (MultiSimplex.cons 2).obj (⦋0⦌, MultiSimplex.zero 2)
  let d : K₀ ⟶ K₁ := (MultiSimplex.cons 2).map (SimplexCategory.δ i, 𝟙 _)
  have h₁ := algebraDiagram_firstIndex_map j (K := K₁)
    ((homFrame.{max v w w'} x y).map.app (MultiSimplex.zero 2)) (Iso.refl _) rfl d
      (((CellSpace.refl X).hom x y).point z)
  have h₀ := algebraDiagram_firstIndex_map j (K := MultiSimplex.zero 3) (K' := K₀)
    (Iso.refl _) (Iso.refl _) rfl (MultiSimplex.toZero _) (![y, x] i)
  have h : (X.map d.op).app _ z.1 = (X.map (MultiSimplex.toZero K₀).op).app _ (![y, x] i) :=
    Supplements.slice_map_eq_objectSimplex z i
  refine (congrArg (restrictObj (endMap i)) (bimoduleDiagram_eq j z)).trans ?_
  refine h₁.symm.trans ((congrArg (algebraDiagram j (firstIndex K₀) (Iso.refl _)) h).trans
    (h₀.trans ?_))
  exact restrictObj_of_eq_id (I := fun _ => ⦋0⦌) (f := fun _ => MultiSimplex.toZero K₀ 0)
    (funext fun _ => SimplexCategory.hom_zero_zero _) _

variable {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal ((rowsProj P).app l))
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (1 + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) 1}
  (hι : IsAlgRowsEmbedding (rowsProj P) ι) {j : X ⟶ Y.obj (1 : ℕ)}
  (hj : ∀ K, IsComponentInclusion (j.app K))

include hπ hι hj

/-- Two 1-morphisms with the same ends are homotopic if a transformation by equivalences over
identities joins their diagrams that is an identity at the ends. -/
theorem π₀_mk_bimodule_eq {z z' : (Hom x y).Object} {A A' : Diagrams (chainShape.{max v w w'} 1) B}
    (hA : bimoduleDiagram (j ≫ ι.app (1 : ℕ)) z = A)
    (hA' : bimoduleDiagram (j ≫ ι.app (1 : ℕ)) z' = A') {σ : A ⟶ A'}
    (hσ : ∀ s, IsUnitArrow P (σ.app s)) (h : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  refine π₀_mk_eq_of_trans hπ hι hj ((CellSpace.refl X).hom x y).isCellInclusion_incl
    ((homFrame.{max v w w'} x y).algebra.app _)
      ((homFrame.{max v w w'} x y).map.app (MultiSimplex.zero 2)) rfl hA hA' hσ
      fun i _ I' f hf => ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain ⟨p, t, ht⟩ := Supplements.exists_comp_δ_eq hf.1 (f 0)
  let t' : I' ⟶ fun _ : Fin 1 => ⦋0⦌ := fun i => match i with | 0 => t
  have e : shapeMap f = shapeMap t' ≫ endMap.{max v w w'} p :=
    (congrArg shapeMap (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ht.symm : f = t' ≫ fun _ => SimplexCategory.δ p)).trans
        ((NDelta.overFunctor.{max v w w'} 1).map_comp _ _)
  rw [e]
  exact exists_restrictMap_comp_eq (h p) _

end PrTensor.AlgebraPoints
