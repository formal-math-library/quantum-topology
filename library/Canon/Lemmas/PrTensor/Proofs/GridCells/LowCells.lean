import Canon.Lemmas.PrTensor.Proofs.GridCells.Sides
import Canon.Lemmas.PrTensor.Proofs.GridCells.Squares
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectExhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PrescribedSides

/-!
# Diagrams with the sides of a cell

A diagram of finite families of locally presentable categories on a point, an edge or a square that
is equivalent to the diagram of a plane, and whose sides are the diagrams of given braided tensor
categories and central algebras, is equivalent to the diagram of a braided tensor category, of a
central algebra or of a centered bimodule category with these sides, by a transformation that is an
identity over the sides.

## Main results

* `PrTensor.PlaneDiagrams.exists_brTensCat`: diagrams on a point.
* `PrTensor.PlaneDiagrams.exists_centralAlg`: diagrams on an edge.
* `PrTensor.PlaneDiagrams.exists_centeredBimod`: diagrams on a square.
-/

universe u

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open ComparisonTheorems.TCPresentation.Diagrams
open Supplements (HasInverse)
open PrTensor.AlgebraPoints (IsUnitArrow hasInverse_of_iso shapeMap)

namespace PrTensor

section Sides

variable {k : Type u} [Field k] {X Y : BrTensCat k} {C D : CentralAlg X Y}

variable (X Y) in
/-- The planes of two braided tensor categories as planes on two opposite sides of a square. -/
def objSide (p : Fin 2) : PlaneData k (sideShape 0 0) (sideShape 0 1) := match p with
  | 0 => objPlane Y (Fin 2)
  | 1 => objPlane X (Fin 2)

variable (X Y) in
/-- The planes of two braided tensor categories as planes on the ends of an edge. -/
def objEnd (p : Fin 2) : PlaneData k ⦋0⦌ ⦋0⦌ := match p with
  | 0 => objPlane Y (Fin 1)
  | 1 => objPlane X (Fin 1)

variable (C D) in
/-- The planes of two central algebras as planes on the other two sides of a square. -/
def oneSide (p : Fin 2) : PlaneData k (sideShape 1 0) (sideShape 1 1) := match p with
  | 0 => onePlane D
  | 1 => onePlane C

/-- The planes of the sides agree at the vertices of the square. -/
theorem planeOn_objSide (p q : Fin 2) :
    planeOn (objSide X Y p) (vertex 0 q) = planeOn (oneSide C D q) (vertex 1 p) :=
  match p, q with
  | 0, 0 => (onePlane_target D).symm
  | 0, 1 => (onePlane_target C).symm
  | 1, 0 => (onePlane_source D).symm
  | 1, 1 => (onePlane_source C).symm

end Sides

namespace PlaneDiagrams

variable {k : Type u} [Field k] {W : PlaneDiagrams k} {X Y : BrTensCat k} {C D : CentralAlg X Y}

/-- A diagram on a point that is equivalent to that of a plane is equivalent to the diagram of a
braided tensor category. -/
theorem exists_brTensCat {Z : Diagrams (NDelta.over.{u + 2} fun _ => ⦋0⦌) (PrOp2.{u} k)}
    {B : PlaneData k ⦋0⦌ ⦋0⦌} {ψ : Z ⟶ W.obj (I := fun _ => ⦋0⦌) B} (hψ : KeepsIndices ψ)
    (hψ' : ∀ x, HasInverse (ψ.app x)) :
    ∃ (X : BrTensCat k) (σ : Z ⟶ W.obj (I := fun _ => ⦋0⦌) (objPlane X (Fin 1))),
      ∀ x, IsUnitArrow (PrOp2.proj k) (σ.app x) := by
  obtain ⟨X, F, hF⟩ := exists_planeHom_objPlane B
  have : ∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence := hF
  obtain ⟨σ, hσ, -⟩ := exists_isUnitArrow (I := fun _ => ⦋0⦌) (W := W) (F := F.inverse)
    (fun _ _ _ _ _ _ => inferInstance) hψ hψ' (τ := Empty) (J := nofun) (f := nofun) nofun
  exact ⟨X, σ, hσ⟩

/-- A diagram on an edge that is equivalent to that of a plane and begins and ends at two braided
tensor categories is equivalent to the diagram of a central algebra, over identities on the ends. -/
theorem exists_centralAlg {Z : Diagrams (NDelta.over.{u + 2} (sideShape 1)) (PrOp2.{u} k)}
    {B : PlaneData k (sideShape 1 0) (sideShape 1 1)} {ψ : Z ⟶ W.obj B} (hψ : KeepsIndices ψ)
    (hψ' : ∀ x, HasInverse (ψ.app x))
    (h : ∀ p, restrictObj (shapeMap (vertex 1 p)) Z = W.obj (I := fun _ => ⦋0⦌) (objEnd X Y p)) :
    ∃ (C : CentralAlg X Y) (σ : Z ⟶ W.obj (I := sideShape 1) (onePlane C)),
      (∀ x, IsUnitArrow (PrOp2.proj k) (σ.app x)) ∧
        ∀ p, ∃ h, restrictMap (shapeMap (vertex 1 p)) σ = eqToHom h := by
  obtain ⟨ψ₁, α, e, he⟩ := exists_writes (fun p => isOverlap_self fun i a b _ => by
      fin_cases i <;> exact Subsingleton.elim (α := Fin 1) a b) (fun p q h => ⟨0, δ_apply_ne h⟩)
    hψ hψ' h
  obtain ⟨C, F, hF, hF₁, hF₀⟩ := exists_onePlane_equivalence B (e 1) (e 0)
  exact ⟨C, exists_isUnitArrow (I := sideShape 1) (N := onePlane C) hF (hψ.of_iso α)
    (fun x => hasInverse_of_iso (isoApp α x) (hψ' x)) fun p =>
    match p with
    | 0 => (he 0).of_heq (onePlane_target C).symm rfl hF₀.symm rfl rfl HEq.rfl
    | 1 => (he 1).of_heq (onePlane_source C).symm rfl hF₁.symm rfl rfl HEq.rfl⟩

/-- A diagram on a square that is equivalent to that of a plane and has the sides of a centered
bimodule category is equivalent to the diagram of one, over identities on the sides. -/
theorem exists_centeredBimod {Z : Diagrams (NDelta.over.{u + 2} squareShape) (PrOp2.{u} k)}
    {B : PlaneData k (squareShape 0) (squareShape 1)} {ψ : Z ⟶ W.obj B} (hψ : KeepsIndices ψ)
    (hψ' : ∀ x, HasInverse (ψ.app x))
    (h₀ : ∀ p, restrictObj (shapeMap (side (0, p))) Z = W.obj (objSide X Y p))
    (h₁ : ∀ p, restrictObj (shapeMap (side (1, p))) Z = W.obj (oneSide C D p)) :
    ∃ (M : CenteredBimod C D) (σ : Z ⟶ W.obj (I := squareShape) (bimodPlane M)),
      (∀ x, IsUnitArrow (PrOp2.proj k) (σ.app x)) ∧
        ∀ t, ∃ h, restrictMap (shapeMap (side t)) σ = eqToHom h := by
  have hi (t i) := side_injective t i
  have hd (i : Fin 2) (p q : Fin 2) (h : p ≠ q) : AreDisjoint (side (i, p)) (side (i, q)) :=
    match i with
    | 0 => ⟨0, δ_apply_ne h⟩
    | 1 => ⟨1, δ_apply_ne h⟩
  obtain ⟨ψ₁, α, e, he⟩ := exists_writes (fun p => isOverlap_self (hi (1, p))) (hd 1) hψ hψ' h₁
  obtain ⟨ψ₂, β, e', he₁, he₀, hee'⟩ := exists_writes_step isOverlap_vertex (fun p q q' => by
      obtain rfl | h := eq_or_ne q q'
      · exact .inr ⟨_, _, _, isOverlap_self fun i a b _ => by
          fin_cases i <;> exact Subsingleton.elim (α := Fin 1) a b⟩
      · exact .inl ⟨1, δ_apply_ne h⟩) (fun p => isOverlap_self (hi (0, p))) (hd 0) (hψ.of_iso α)
    (fun x => hasInverse_of_iso (isoApp α x) (hψ' x))
    (isCompatible_of_areDisjoint (fun p => hi (1, p)) (hd 1) e) he h₀ planeOn_objSide
  obtain ⟨M, F, hF, hF₁, hF₀, hF₁', hF₀'⟩ := exists_centeredPlane_equivalence B (e' 1) (e' 0) (e 1)
    (e 0) (hee' 1 1).symm (hee' 0 1).symm (hee' 1 0).symm (hee' 0 0).symm
  exact ⟨M, exists_isUnitArrow (I := squareShape) (N := bimodPlane M) hF ((hψ.of_iso α).of_iso β)
    (fun x => hasInverse_of_iso (isoApp β x) (hasInverse_of_iso (isoApp α x) (hψ' x))) fun t =>
    match t with
    | (0, 0) => (he₀ 0).of_heq (bimodPlane_right M).symm rfl hF₀.symm rfl rfl HEq.rfl
    | (0, 1) => (he₀ 1).of_heq (bimodPlane_left M).symm rfl hF₁.symm rfl rfl HEq.rfl
    | (1, 0) => (he₁ 0).of_heq (bimodPlane_target M).symm rfl hF₀'.symm rfl rfl HEq.rfl
    | (1, 1) => (he₁ 1).of_heq (bimodPlane_source M).symm rfl hF₁'.symm rfl rfl HEq.rfl⟩

end PlaneDiagrams

end PrTensor
