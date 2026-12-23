import Canon.Lemmas.PrTensor.Proofs.AlgebraSegal.AlgebraDiagrams
import Canon.Lemmas.PrTensor.Proofs.GridCells.CellDiagrams
import Canon.Lemmas.PrTensor.Proofs.GridCells.LowCells
import Canon.Lemmas.PrTensor.Proofs.GridCells.SquareSides

/-!
# Every component contains an object, a 1-morphism or a 2-morphism of `BrTens`

Let `X` be the space of algebras with two compatible multiplications in the finite families of
locally presentable categories, of their maps and of chains of these.  If braided tensor categories
have objects of `X` with the diagrams of their planes, then these reach every component.  The same
holds for central algebras, as 1-morphisms, and for centered bimodule categories, as 2-morphisms.

## Main results

* `PrTensor.surjective_of_zeroDiagram_eq`: objects.
* `PrTensor.surjective_of_oneDiagram_eq`: 1-morphisms.
* `PrTensor.surjective_of_twoDiagram_eq`: 2-morphisms.
-/

universe u

noncomputable section

open CategoryTheory Simplicial SSet Opposite InfinityCat Published2.DuskinNerve
open HigherCat HigherCat.Bridge CobordismLow.DualLink Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open ComparisonTheorems.TCPresentation.Diagrams
open PrTensor.AlgebraPoints

namespace PrTensor

section Sides

/-- A map from a point to an edge is one of the two ends. -/
theorem exists_eq_comp_δ {A : SimplexCategory} (hA : A = ⦋0⦌) (g : A ⟶ ⦋1⦌) :
    ∃ (p : Fin 2) (r : A ⟶ ⦋0⦌), g = r ≫ SimplexCategory.δ p := by
  subst hA
  refine ⟨![1, 0] (g.toOrderHom 0), 𝟙 _, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun a => ?_))⟩
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  change g.toOrderHom 0 = (SimplexCategory.δ (![1, 0] (g.toOrderHom 0))).toOrderHom 0
  generalize g.toOrderHom 0 = b
  revert b
  decide

variable {I : Fin 2 → SimplexCategory}

/-- A side of an edge comes from one of the two ends. -/
theorem exists_eq_comp_vertex {f : I ⟶ sideShape 1} (hf : IsSide 0 f) :
    ∃ (p : Fin 2) (r : I ⟶ pointShape), f = r ≫ vertex 1 p := by
  obtain ⟨p, r, hr⟩ := exists_eq_comp_δ hf.1 (f 0)
  exact ⟨p, fun i => match i with
    | 0 => r
    | 1 => f 1, funext fun i => match i with
      | 0 => hr
      | 1 => (Category.comp_id _).symm⟩

end Sides

/-- A transformation that is an identity over a part is one over the parts of this part. -/
theorem exists_restrictMap_shapeMap_eq {k : Type u} [Field k] {I I₁ I₂ : Fin 2 → SimplexCategory}
    {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} {σ : X ⟶ Y}
    {g : I₁ ⟶ I} (h : ∃ h, restrictMap (shapeMap g) σ = eqToHom h) {f : I₂ ⟶ I} {r : I₂ ⟶ I₁}
    (hf : f = r ≫ g) : ∃ h, restrictMap (shapeMap f) σ = eqToHom h := by
  subst hf
  rw [← shapeMap_comp]
  exact exists_restrictMap_comp_eq h (shapeMap r)

section Exhaustion

variable {k : Type u} [Field k] {W : PlaneDiagrams k}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal ((rowsProj (PrOp2.proj.{u} k)).app l))
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4} {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 2}
  (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι) {X : MultiSimplicialSpace.{u + 2} 4}
  {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, IsComponentInclusion (j.app K))

include hπ hι hj

/-- Braided tensor categories reach every component of objects. -/
theorem surjective_of_zeroDiagram_eq {c : BrTensCat k → X.Object}
    (hc : ∀ A, zeroDiagram (j ≫ ι.app (1 : ℕ)) (c A) =
      W.obj (I := pointShape) (objPlane A (Fin 1))) :
    Function.Surjective fun A => SSet.π₀.mk (c A) := by
  intro z
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨B, ψ, hψ, hψ'⟩ := W.exists_trans (I := pointShape) (isSegalDiagram_algebraDiagram hι j
    (K := MultiSimplex.zero 4) (Iso.refl pointShape) (Iso.refl _) z)
  obtain ⟨A, σ, hσ⟩ := PlaneDiagrams.exists_brTensCat hψ hψ'
  exact ⟨A, (π₀_mk_eq_of_trans hπ hι hj (isCellInclusion_zero X) (Iso.refl pointShape) (Iso.refl _)
    rfl rfl (hc A) hσ fun i hi => absurd rfl hi).symm⟩

section Edges

variable {x y : X.Object} {A B : BrTensCat k}
  (hx : zeroDiagram (j ≫ ι.app (1 : ℕ)) x = W.obj (I := pointShape) (objPlane A (Fin 1)))
  (hy : zeroDiagram (j ≫ ι.app (1 : ℕ)) y = W.obj (I := pointShape) (objPlane B (Fin 1)))

include hx hy

/-- Central algebras reach every component of 1-morphisms. -/
theorem surjective_of_oneDiagram_eq {c : CentralAlg A B → (Hom x y).Object}
    (hc : ∀ C, oneDiagram (j ≫ ι.app (1 : ℕ)) (c C) = W.obj (I := sideShape 1) (onePlane C)) :
    Function.Surjective fun C => SSet.π₀.mk (c C) := by
  intro z
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨D, ψ, hψ, hψ'⟩ := W.exists_trans (I := sideShape 1)
    (isSegalDiagram_algebraDiagram hι j edgeIndexIso (Iso.refl _) ((edgeIncl x y).app _ z))
  have h (p : Fin 2) : restrictObj (shapeMap (vertex 1 p))
      (oneDiagram (j ≫ ι.app (1 : ℕ)) z) = W.obj (I := pointShape) (objEnd A B p) := by
    refine (restrictObj_oneDiagram (j ≫ ι.app (1 : ℕ)) z p).trans ?_
    match p with
    | 0 => exact PlaneDiagrams.restrict_eq hy (𝟙 pointShape)
    | 1 => exact PlaneDiagrams.restrict_eq hx (𝟙 pointShape)
  obtain ⟨C, σ, hσ, hσ'⟩ := PlaneDiagrams.exists_centralAlg hψ hψ' h
  refine ⟨C, (π₀_mk_eq_of_trans hπ hι hj (isCellInclusion_zero (Hom x y)).hom edgeIndexIso
    (Iso.refl _) rfl rfl (hc C) hσ fun i hi I' f hf => ?_).symm⟩
  match i with
  | 0 =>
    obtain ⟨p, r, hr⟩ := exists_eq_comp_vertex hf
    exact exists_restrictMap_shapeMap_eq (hσ' p) hr
  | 1 => exact absurd rfl hi

/-- Centered bimodule categories reach every component of 2-morphisms. -/
theorem surjective_of_twoDiagram_eq {C D : CentralAlg A B} {f g : (Hom x y).Object}
    (hf : oneDiagram (j ≫ ι.app (1 : ℕ)) f = W.obj (I := sideShape 1) (onePlane C))
    (hg : oneDiagram (j ≫ ι.app (1 : ℕ)) g = W.obj (I := sideShape 1) (onePlane D))
    {c : CenteredBimod C D → (Hom f g).Object}
    (hc : ∀ M, twoDiagram (j ≫ ι.app (1 : ℕ)) (c M) = W.obj (I := squareShape) (bimodPlane M)) :
    Function.Surjective fun M => SSet.π₀.mk (c M) := by
  intro z
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨E, ψ, hψ, hψ'⟩ := W.exists_trans (I := squareShape)
    (isSegalDiagram_algebraDiagram hι j squareIndexIso (Iso.refl _) ((squareIncl f g).app _ z))
  have h₀ (p : Fin 2) : restrictObj (shapeMap (side (0, p)))
      (twoDiagram (j ≫ ι.app (1 : ℕ)) z) = W.obj (objSide A B p) := by
    let s : sideShape 0 ⟶ pointShape := fun i => SimplexCategory.const _ ⦋0⦌ 0
    refine (restrictObj_twoDiagram_zero (j ≫ ι.app (1 : ℕ)) z p s).trans ?_
    match p with
    | 0 => exact PlaneDiagrams.restrict_eq hy s
    | 1 => exact PlaneDiagrams.restrict_eq hx s
  have h₁ (p : Fin 2) : restrictObj (shapeMap (side (1, p)))
      (twoDiagram (j ≫ ι.app (1 : ℕ)) z) = W.obj (oneSide C D p) := by
    refine (restrictObj_twoDiagram_one (j ≫ ι.app (1 : ℕ)) z p).trans ?_
    match p with
    | 0 => exact PlaneDiagrams.restrict_eq hg (𝟙 (sideShape 1))
    | 1 => exact PlaneDiagrams.restrict_eq hf (𝟙 (sideShape 1))
  obtain ⟨M, σ, hσ, hσ'⟩ := PlaneDiagrams.exists_centeredBimod hψ hψ' h₀ h₁
  refine ⟨M, (π₀_mk_eq_of_trans hπ hι hj (isCellInclusion_zero (Hom f g)).hom.hom squareIndexIso
    (Iso.refl _) rfl rfl (hc M) hσ fun i _ I' f hf => ?_).symm⟩
  obtain ⟨p, r, hr⟩ := exists_eq_comp_side hf
  exact exists_restrictMap_shapeMap_eq (hσ' (i, p)) hr.symm

end Edges

end Exhaustion

end PrTensor
