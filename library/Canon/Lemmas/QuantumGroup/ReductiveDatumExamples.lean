/-
Examples of root data of connected reductive groups.
-/
import Canon.QuantumGroup.ReductiveDatum
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Examples of root data of connected reductive groups

The data `QuantumGroup.ReductiveDatum` of `SL₂`, `PGL₂`, `GL₂`, `SL₃`, `GL₃` and of a torus,
and, for every normalised Cartan datum of finite type, of the simply connected group (weights in
fundamental coordinates) and of the adjoint group (weights in the root lattice); the Langlands
dual of a datum, on the coweight lattice, with the simple roots and coroots exchanged.
-/

namespace QuantumGroup

namespace ReductiveDatum

open CartanDatum

/-- The root datum of `SL₂`: the weight lattice is `ℤ`, the simple root is `2` and the simple
coroot is the identity, so that the fundamental weight `1` pairs to `1` with the coroot. -/
def sl2 : ReductiveDatum (Fin 1) ℤ where
  cartan := typeA 1
  isFiniteType := typeA1_isFiniteType_and_isIndecomposable.1
  isNormalized := by decide
  root _ := 2
  coroot _ := AddMonoidHom.id ℤ
  coroot_root i j := by
    fin_cases i; fin_cases j
    decide

/-- The root datum of `PGL₂`: the weight lattice is the root lattice `ℤ`, the simple root is
`1` and the simple coroot is multiplication by `2`. -/
def pgl2 : ReductiveDatum (Fin 1) ℤ where
  cartan := typeA 1
  isFiniteType := typeA1_isFiniteType_and_isIndecomposable.1
  isNormalized := by decide
  root _ := 1
  coroot _ := zmultiplesHom ℤ 2
  coroot_root i j := by
    fin_cases i; fin_cases j
    decide

/-- The root datum of `GL₂`: the weight lattice is `ℤ × ℤ`, the simple root is `(1, -1)` and
the simple coroot is `(a, b) ↦ a - b`. -/
def gl2 : ReductiveDatum (Fin 1) (ℤ × ℤ) where
  cartan := typeA 1
  isFiniteType := typeA1_isFiniteType_and_isIndecomposable.1
  isNormalized := by decide
  root _ := (1, -1)
  coroot _ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
  coroot_root i j := by
    fin_cases i; fin_cases j
    decide

/-- The root datum of a torus with weight lattice `Λ`: there are no roots. -/
def torus (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    ReductiveDatum (Fin 0) Λ where
  cartan := typeA 0
  isFiniteType := fun β hβ => absurd (Subsingleton.elim β 0) hβ
  isNormalized := by decide
  root := Fin.elim0
  coroot := Fin.elim0
  coroot_root i := i.elim0

/-- The root datum of the simply connected group of a normalised Cartan datum of finite type:
the weight lattice in the coordinates `x i = ⟨x, α_i^∨⟩` on the fundamental weights, in which
the simple root `α_j` is the `j`-th column of the Cartan matrix. -/
def simplyConnected {I : Type*} [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType)
    (hN : C.IsNormalized) : ReductiveDatum I (I → ℤ) where
  cartan := C
  isFiniteType := hC
  isNormalized := hN
  root j i := C.cartan i j
  coroot i := Pi.evalAddMonoidHom (fun _ => ℤ) i
  coroot_root _ _ := rfl

/-- The root datum of the adjoint group of a normalised Cartan datum of finite type: the weight
lattice is the root lattice, in the coordinates on the simple roots, and the simple coroot
`α_i^∨` is the `i`-th row of the Cartan matrix. -/
def adjoint {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
    (hN : C.IsNormalized) : ReductiveDatum I (I → ℤ) where
  cartan := C
  isFiniteType := hC
  isNormalized := hN
  root j := Pi.single j 1
  coroot i :=
    { toFun := fun x => ∑ j, C.cartan i j * x j
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  coroot_root i j := by
    change ∑ l, C.cartan i l * (Pi.single j 1 : I → ℤ) l = _
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]

/-- The root datum of `SL₃`, the simply connected group of type `A₂`: the weight lattice in the
coordinates on the two fundamental weights, with the simple roots `(2, -1)` and `(-1, 2)`. -/
abbrev sl3 : ReductiveDatum (Fin 2) (Fin 2 → ℤ) :=
  simplyConnected (typeA 2) typeA2_isFiniteType_and_isIndecomposable.1 (by decide)

/-- The root datum of `GL₃`: the weight lattice is `ℤ³`, the simple roots are `e₀ - e₁` and
`e₁ - e₂`, and the simple coroots are `x ↦ x₀ - x₁` and `x ↦ x₁ - x₂`. -/
def gl3 : ReductiveDatum (Fin 2) (Fin 3 → ℤ) where
  cartan := typeA 2
  isFiniteType := typeA2_isFiniteType_and_isIndecomposable.1
  isNormalized := by decide
  root := ![![1, -1, 0], ![0, 1, -1]]
  coroot := ![Pi.evalAddMonoidHom (fun _ => ℤ) 0 - Pi.evalAddMonoidHom (fun _ => ℤ) 1,
    Pi.evalAddMonoidHom (fun _ => ℤ) 1 - Pi.evalAddMonoidHom (fun _ => ℤ) 2]
  coroot_root i j := by
    fin_cases i <;> fin_cases j <;> decide

/-- The Cartan datum of type `C₂`, the transpose of `typeB2`: the Cartan matrix has the rows
`(2, -1)` and `(-2, 2)` and the symmetrizers are `(2, 1)`, so the first simple root is long and
the second short. -/
def typeC2 : CartanDatum (Fin 2) where
  cartan := !![2, -1; -2, 2]
  d := ![2, 1]
  cartan_diag i := by
    fin_cases i <;> rfl
  cartan_nonpos i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  d_pos i := by
    fin_cases i <;> decide
  symm i j := by
    fin_cases i <;> fin_cases j <;> rfl

/-- The **Langlands dual** of a root datum `G`, for a normalised Cartan datum `C` of finite type
whose Cartan matrix is the transpose of that of `G`: its weight lattice is the coweight lattice
`Λ^∨ = Hom(Λ, ℤ)` of `G`, its simple roots are the simple coroots of `G`, and its simple coroots
are the evaluations at the simple roots of `G`. -/
def langlandsDual {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (C : CartanDatum I) (hC : C.IsFiniteType)
    (hN : C.IsNormalized) (h : ∀ i j, C.cartan i j = G.cartan.cartan j i) :
    ReductiveDatum I (Λ →+ ℤ) where
  cartan := C
  isFiniteType := hC
  isNormalized := hN
  root := G.coroot
  coroot i := AddMonoidHom.eval (G.root i)
  coroot_root i j := by
    rw [AddMonoidHom.eval_apply_apply, G.coroot_root, h]

end ReductiveDatum

end QuantumGroup
