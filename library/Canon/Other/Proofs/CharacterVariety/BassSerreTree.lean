import Mathlib.Algebra.Module.Lattice
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The Bass–Serre tree of SL₂ over a valued field

For a field `F` and a valuation subring `O`, the vertices are the homothety classes of
`O`-lattices in `F²`, and `SL(2, F)` acts on them through its action on `F²`. When `O` is a
discrete valuation ring the graph of this file is the tree of Bruhat–Tits and Serre on which
Culler–Shalen theory rests.
-/

open Pointwise MatrixGroups

namespace Canon.BassSerreTree

variable {F : Type*} [Field F] (O : ValuationSubring F)

/-- The lattices of the plane `F²` over `O`: finitely generated `O`-submodules spanning it
over `F`.


-/
abbrev PlaneLattice : Type _ :=
  {L : Submodule O (Fin 2 → F) // Submodule.IsLattice F L}

/-- Two lattices are homothetic when one is a non-zero scalar multiple of the other. -/
def homothetySetoid : Setoid (PlaneLattice O) where
  r L L' := ∃ a : Fˣ, a • L.1 = L'.1
  iseqv :=
    { refl := fun L => ⟨1, one_smul _ _⟩
      symm := fun ⟨a, ha⟩ => ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩
      trans := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b * a, by rw [mul_smul, ha, hb]⟩ }

/-- The vertices of the tree: homothety classes of lattices in `F²`.

-/
def Vertex : Type _ := Quotient (homothetySetoid O)

variable {O}

/-- The vertex of a lattice, namely its homothety class. -/
def Vertex.of (L : PlaneLattice O) : Vertex O := Quotient.mk _ L

theorem Vertex.of_eq_of {L L' : PlaneLattice O} :
    Vertex.of L = Vertex.of L' ↔ ∃ a : Fˣ, a • L.1 = L'.1 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem Vertex.exists_of (v : Vertex O) : ∃ L : PlaneLattice O, Vertex.of L = v :=
  Quotient.exists_rep v

/-- The `O`-linear map of the plane given by a matrix of determinant one. -/
def matrixMap (g : SL(2, F)) : (Fin 2 → F) →ₗ[O] (Fin 2 → F) :=
  (Matrix.SpecialLinearGroup.toLin' g).toLinearMap.restrictScalars O

theorem matrixMap_apply (g : SL(2, F)) (x : Fin 2 → F) :
    matrixMap (O := O) g x = (g : Matrix (Fin 2) (Fin 2) F).mulVec x := by
  simp [matrixMap, Matrix.SpecialLinearGroup.toLin'_apply]

theorem map_isLattice (g : SL(2, F)) (L : PlaneLattice O) :
    Submodule.IsLattice F (L.1.map (matrixMap g)) where
  fg := L.2.fg.map _
  span_eq_top := by
    have h : (L.1.map (matrixMap g) : Set (Fin 2 → F)) =
        (Matrix.SpecialLinearGroup.toLin' g).toLinearMap '' (L.1 : Set (Fin 2 → F)) := rfl
    rw [h, Submodule.span_image, L.2.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact (Matrix.SpecialLinearGroup.toLin' g).surjective

theorem map_smul_units (g : SL(2, F)) (a : Fˣ) (L : Submodule O (Fin 2 → F)) :
    (a • L).map (matrixMap g) = a • L.map (matrixMap g) := by
  refine SetLike.coe_injective ?_
  simp only [Submodule.map_coe]
  exact Set.image_smul_comm _ _ _ fun x => by
    simp [matrixMap, map_smul]

/-- The image of a vertex under `g ∈ SL(2, F)`: the class of `L` goes to the class of its image
under `g`.

-/
def Vertex.image (g : SL(2, F)) : Vertex O → Vertex O :=
  Quotient.map (fun L => ⟨L.1.map (matrixMap g), map_isLattice g L⟩)
    (by
      rintro L L' ⟨a, ha⟩
      exact ⟨a, by simp [← ha, map_smul_units]⟩)

/-- The action of `SL(2, F)` on vertices by taking images of lattices. -/
instance : MulAction SL(2, F) (Vertex O) where
  smul := Vertex.image
  one_smul := by
    rintro ⟨L⟩
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    have h : matrixMap (O := O) (1 : SL(2, F)) = LinearMap.id :=
      LinearMap.ext fun x => by simp [matrixMap_apply]
    show L.1.map (matrixMap 1) = L.1
    rw [h, Submodule.map_id]
  mul_smul g g' := by
    rintro ⟨L⟩
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    have h : matrixMap (O := O) (g * g') = (matrixMap g).comp (matrixMap g') :=
      LinearMap.ext fun x => by simp [matrixMap_apply, Matrix.mulVec_mulVec]
    show L.1.map (matrixMap (g * g')) = (L.1.map (matrixMap g')).map (matrixMap g)
    rw [h, Submodule.map_comp]

theorem smul_of (g : SL(2, F)) (L : PlaneLattice O) :
    g • Vertex.of L = Vertex.of ⟨L.1.map (matrixMap g), map_isLattice g L⟩ := rfl

variable (O)

/-- The graph on homothety classes of lattices: two different vertices are adjacent when they
have representatives `L`, `L'`, in one order or the other, with `𝔪 L' ⊊ L ⊊ L'`, where `𝔪`
is the maximal ideal of `O`. For a discrete valuation ring this is a tree.


-/
def graph : SimpleGraph (Vertex O) :=
  SimpleGraph.fromRel fun v w => ∃ L L' : PlaneLattice O, Vertex.of L = v ∧ Vertex.of L' = w ∧
    IsLocalRing.maximalIdeal O • L'.1 < L.1 ∧ L.1 < L'.1

variable {Γ : Type*} [Group Γ]

/-- A subgroup of `Γ`, acting through `ρ : Γ →* SL(2, F)`, fixes a vertex of the tree.

-/
def FixesVertex (ρ : Γ →* SL(2, F)) (H : Subgroup Γ) : Prop :=
  ∃ v : Vertex O, ∀ g ∈ H, ρ g • v = v

/-- A subgroup of `Γ`, acting through `ρ : Γ →* SL(2, F)`, fixes an edge of the tree,
both ends included.


-/
def FixesEdge (ρ : Γ →* SL(2, F)) (H : Subgroup Γ) : Prop :=
  ∃ v w : Vertex O, (graph O).Adj v w ∧ ∀ g ∈ H, ρ g • v = v ∧ ρ g • w = w

/-- The action of `Γ` on the tree through `ρ` is nontrivial: the stabiliser of every vertex
is a proper subgroup.

-/
def IsNontrivialAction (ρ : Γ →* SL(2, F)) : Prop :=
  ∀ v : Vertex O, ∃ g : Γ, ρ g • v ≠ v

end Canon.BassSerreTree
