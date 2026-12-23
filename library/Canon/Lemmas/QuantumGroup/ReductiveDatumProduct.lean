/-
The root datum of the product of two connected reductive groups.
-/
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.QuantumGroup.ReductiveDatum
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Products of root data

* `QuantumGroup.ReductiveDatum.prod`: the root datum of the product of two connected reductive
  groups. The weights are the pairs of weights, and the simple roots and coroots are those of the two
  factors.
-/

namespace QuantumGroup.ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]
variable {J : Type*} [Fintype J] {Λ' : Type*} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ']

/-- The root datum of the product of two connected reductive groups. -/
def prod (G : ReductiveDatum I Λ) (G' : ReductiveDatum J Λ') :
    ReductiveDatum (I ⊕ J) (Λ × Λ') where
  cartan := CartanDatum.FiniteTypes.sum G.cartan G'.cartan
  isFiniteType :=
    (CartanDatum.FiniteTypes.isFiniteType_sum_iff _ _).2 ⟨G.isFiniteType, G'.isFiniteType⟩
  isNormalized :=
    (CartanDatum.FiniteTypes.isNormalized_sum_iff _ _).2 ⟨G.isNormalized, G'.isNormalized⟩
  root := Sum.elim (fun i => (G.root i, 0)) fun j => (0, G'.root j)
  coroot := Sum.elim (fun i => (G.coroot i).comp (AddMonoidHom.fst Λ Λ'))
    fun j => (G'.coroot j).comp (AddMonoidHom.snd Λ Λ')
  coroot_root i j := by
    cases i <;> cases j <;> simp [CartanDatum.FiniteTypes.sum, coroot_root]

variable (G : ReductiveDatum I Λ) (G' : ReductiveDatum J Λ')

@[simp]
theorem prod_root_inl (i : I) : (G.prod G').root (Sum.inl i) = (G.root i, 0) :=
  rfl

@[simp]
theorem prod_root_inr (j : J) : (G.prod G').root (Sum.inr j) = (0, G'.root j) :=
  rfl

@[simp]
theorem prod_coroot_inl (i : I) (x : Λ × Λ') :
    (G.prod G').coroot (Sum.inl i) x = G.coroot i x.1 :=
  rfl

@[simp]
theorem prod_coroot_inr (j : J) (x : Λ × Λ') :
    (G.prod G').coroot (Sum.inr j) x = G'.coroot j x.2 :=
  rfl

@[simp]
theorem prod_d_inl (i : I) : (G.prod G').cartan.d (Sum.inl i) = G.cartan.d i :=
  rfl

@[simp]
theorem prod_d_inr (j : J) : (G.prod G').cartan.d (Sum.inr j) = G'.cartan.d j :=
  rfl

end QuantumGroup.ReductiveDatum
