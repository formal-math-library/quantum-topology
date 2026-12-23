import Canon.Other.Proofs.FiniteType.JacobiDiagram
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Contraction
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# Evaluating Jacobi diagrams in a metrised Lie superalgebra

Every internal vertex of a diagram gets the trilinear form made of the bracket and the metric, every
edge the Casimir tensor, and a multilinear form receives what is left at the univalent vertices. The
factors are permuted by the symmetric group action with Koszul signs.
-/

namespace Canon.FiniteType

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

namespace LieSuperalgebra

/-- The form at a trivalent vertex with arguments in the cyclic order of the vertex. The sign is
the one for which the STU relation of `Canon.FiniteType.jacobiRelations` becomes the bracket in a
representation. -/
noncomputable def vertexForm (g : LieSuperalgebra K L) (B : LinearMap.BilinForm K L) :
    MultilinearMap K (fun _ : Fin 3 => L) K where
  toFun x := -B (g.bracket (x 0) (x 1)) (x 2)
  map_update_add' {inst} x i u v := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;> simp [add_comm]
  map_update_smul' {inst} x i c u := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;> simp

end LieSuperalgebra

/-- The product of a copy of `f` for each of `v` blocks of three arguments and of `Ψ` for the
remaining `k` arguments. -/
noncomputable def blockForm (f : MultilinearMap K (fun _ : Fin 3 => L) K) (v : ℕ) {k : ℕ}
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    MultilinearMap K (fun _ : Fin (v * 3 + k) => L) K :=
  ((LinearMap.mul' K K).compMultilinearMap
      (((MultilinearMap.mkPiAlgebra K (Fin v) K).compMultilinearMap fun _ => f).domCoprod
        Ψ)).domDomCongr
    (((((Equiv.sigmaEquivProd (Fin v) (Fin 3)).trans finProdFinEquiv).sumCongr
      (Equiv.refl (Fin k)))).trans finSumFinEquiv)

namespace JacobiDiagram

/-- The univalent vertices of a closed diagram on the circle are the points on it, which are read
along the orientation. -/
def pointsEquiv (D : JacobiDiagram Skeleton.circle Empty) :
    Fin (D.numPoints (.inl 0)) ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs where
  toFun q := .inl ⟨.inl 0, q⟩
  invFun
    | .inl ⟨.inl 0, q⟩ => q
    | .inl ⟨.inr x, _⟩ => x.elim0
    | .inr j => (D.colour j).elim
  left_inv _ := rfl
  right_inv
    | .inl ⟨.inl 0, _⟩ => rfl
    | .inl ⟨.inr x, _⟩ => x.elim0
    | .inr j => (D.colour j).elim

/-- The univalent vertices of a diagram without skeleton whose legs are in bijection with three
colours are the legs, which are read in the order of the colours. -/
noncomputable def legsEquiv (D : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hD : Function.Bijective D.colour) :
    Fin 3 ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs :=
  (Equiv.ofBijective _ hD).symm.trans
    { toFun := .inr
      invFun := Sum.elim (fun z => z.1.elim Fin.elim0 Fin.elim0) id
      left_inv := fun _ => rfl
      right_inv := Sum.rec (fun z => z.1.elim Fin.elim0 Fin.elim0) fun _ => rfl }

variable {X : Skeleton} {C : Type*}

/-- The ends of a diagram in a row: the vertices one after another, each in its cyclic order, then
the univalent vertices as listed by `o`. -/
def rowEquiv (D : JacobiDiagram X C) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) :
    Fin (D.numVertices * 3 + k) ≃ D.Ends :=
  finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr o)

/-- The contraction of a diagram in a metrised Lie superalgebra: the vertex form at each internal
vertex, the Casimir tensor at each edge and `Ψ` at the univalent vertices, numbered by `o`, with the
Koszul signs of the rearrangement. On a closed diagram the numbering is the order along the circle
(`closedLieValue`), on a diagram with fixed legs the order of the legs. -/
noncomputable def lieValue [FiniteDimensional K L] (D : JacobiDiagram X C) (g : LieSuperalgebra K L)
    (B : LinearMap.BilinForm K L) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) : K :=
  contract g.toSuperGrading B (fun p => s(p, (D.rowEquiv o).symm (D.mate (D.rowEquiv o p))))
    (blockForm (g.vertexForm B) D.numVertices Ψ)

/-- The tensor `T_g` of a closed diagram in a metrised Lie superalgebra, paired with a multilinear
form: the tensor `-J` at each vertex and the Casimir tensor at each edge are contracted, and the
factors left at the points of the circle are rearranged, with Koszul signs, into their order along
the oriented circle from the base point before the point numbered `0`.


-/
noncomputable abbrev closedLieValue [FiniteDimensional K L]
    (D : JacobiDiagram Skeleton.circle Empty)
    {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L} (_hB : g.IsMetric B)
    (Ψ : MultilinearMap K (fun _ : Fin (D.numPoints (.inl 0)) => L) K) : K :=
  D.lieValue g B D.pointsEquiv Ψ

end JacobiDiagram

end Canon.FiniteType
