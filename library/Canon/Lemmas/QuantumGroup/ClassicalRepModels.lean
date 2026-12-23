/-
Representations of the enveloping algebras of the Lie algebras of `SL₂` and of a torus.
-/
import Canon.Lemmas.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraExamples
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Representations of `U(𝔰𝔩₂)` and of `U` of a torus

* `envelopingAlgebra.sl2StdRep k`: the defining representation of `SL₂`.
* `envelopingAlgebra.vermaRep k`: the Verma module of highest weight `0` of `𝔰𝔩₂`, which is not
  locally finite.
* `envelopingAlgebra.torusRep k c`: a one-dimensional representation of a torus.
-/

noncomputable section

universe u

namespace QuantumGroup

open ReductiveDatum

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type u) [Field k] [CharZero k]

namespace ReductiveDatum.envelopingAlgebra

/-- The defining action of `U(𝔰𝔩₂)` on `k²`. -/
def sl2StdRep : sl2.envelopingAlgebra k →ₐ[k] Module.End k (Fin 2 → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp
    (lift sl2 k (lieAlgebra.sl2Rep k))

theorem sl2StdRep_ι (x : sl2.lieAlgebra k) (v : Fin 2 → k) :
    sl2StdRep k (ι sl2 k x) v = (lieAlgebra.sl2Rep k x).mulVec v := by
  rw [sl2StdRep, AlgHom.comp_apply, lift_ι]
  rfl

/-- In the defining action `h_μ` multiplies the first basis vector by `μ 1`. -/
theorem sl2StdRep_h_single_zero (μ : ℤ →+ ℤ) :
    sl2StdRep k (ι sl2 k (lieAlgebra.h sl2 k μ)) (Pi.single (0 : Fin 2) (1 : k)) =
      (μ 1 : k) • Pi.single (0 : Fin 2) (1 : k) := by
  rw [sl2StdRep_ι, lieAlgebra.sl2Rep_h]
  ext j
  fin_cases j <;> simp

/-- In the defining action `h_μ` multiplies the second basis vector by `μ (-1)`. -/
theorem sl2StdRep_h_single_one (μ : ℤ →+ ℤ) :
    sl2StdRep k (ι sl2 k (lieAlgebra.h sl2 k μ)) (Pi.single (1 : Fin 2) (1 : k)) =
      (μ (-1) : k) • Pi.single (1 : Fin 2) (1 : k) := by
  rw [sl2StdRep_ι, lieAlgebra.sl2Rep_h]
  ext j
  fin_cases j <;> simp

/-- In the defining action `e` sends the second basis vector to the first one. -/
theorem sl2StdRep_e_single_one (i : Fin 1) :
    sl2StdRep k (ι sl2 k (lieAlgebra.e sl2 k i)) (Pi.single (1 : Fin 2) (1 : k)) =
      Pi.single (0 : Fin 2) (1 : k) := by
  rw [sl2StdRep_ι, lieAlgebra.sl2Rep_e]
  ext j
  fin_cases j <;> simp

/-- The operator `e` of the Verma module of highest weight `0`: `e v_n = -n (n - 1) v_(n-1)`. -/
def vermaE : Module.End k (ℕ →₀ k) :=
  Finsupp.lsum k fun n => LinearMap.toSpanSingleton k (ℕ →₀ k)
    (Finsupp.single (n - 1) (-((n : k) * ((n : k) - 1))))

/-- The operator `f` of the Verma module: `f v_n = v_(n+1)`. -/
def vermaF : Module.End k (ℕ →₀ k) :=
  Finsupp.lmapDomain k k (· + 1)

/-- The operator of `h_μ` on the Verma module of highest weight `0`. -/
def vermaH : (ℤ →+ ℤ) →+ Module.End k (ℕ →₀ k) :=
  AddMonoidHom.mk' (fun μ => Finsupp.lsum k fun n => LinearMap.toSpanSingleton k (ℕ →₀ k)
    (Finsupp.single n (-((μ 1 : k) * (2 * (n : k))))))
    fun μ ν => Finsupp.lhom_ext fun n a => by
      simp [add_mul, add_comm, Finsupp.single_add]

variable {k} in
omit [CharZero k] in
theorem vermaE_single (n : ℕ) (a : k) :
    vermaE k (Finsupp.single n a) = Finsupp.single (n - 1) (-((n : k) * ((n : k) - 1)) * a) := by
  rw [vermaE, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Finsupp.smul_single,
    smul_eq_mul, mul_comm]

variable {k} in
omit [CharZero k] in
theorem vermaF_single (n : ℕ) (a : k) :
    vermaF k (Finsupp.single n a) = Finsupp.single (n + 1) a := by
  rw [vermaF, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

variable {k} in
omit [CharZero k] in
theorem vermaH_single (μ : ℤ →+ ℤ) (n : ℕ) (a : k) :
    vermaH k μ (Finsupp.single n a) = Finsupp.single n (-((μ 1 : k) * (2 * (n : k))) * a) := by
  rw [vermaH, AddMonoidHom.mk'_apply, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- The action of the Lie algebra of `SL₂` on the Verma module of highest weight `0`. -/
def vermaLie : sl2.lieAlgebra k →ₗ⁅k⁆ Module.End k (ℕ →₀ k) :=
  lieAlgebra.lift sl2 (vermaH k) (fun _ => vermaE k) (fun _ => vermaF k)
    (fun μ ν => Finsupp.lhom_ext fun n a => by
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, vermaH_single, vermaH_single, vermaH_single, vermaH_single,
        LinearMap.zero_apply, sub_eq_zero]
      ring_nf)
    (fun μ i => Finsupp.lhom_ext fun n a => by
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, vermaE_single, vermaH_single, vermaH_single, vermaE_single,
        LinearMap.smul_apply, vermaE_single, Finsupp.smul_single, ← Finsupp.single_sub]
      rcases n with _ | n
      · simp
      · congr 1
        rw [show sl2.root i = (2 : ℤ) from rfl, show μ 2 = 2 * μ 1 by
          rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]]
        push_cast
        simp only [smul_eq_mul]
        ring)
    (fun μ i => Finsupp.lhom_ext fun n a => by
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, vermaF_single, vermaH_single, vermaH_single, vermaF_single,
        LinearMap.neg_apply, LinearMap.smul_apply, vermaF_single, Finsupp.smul_single,
        ← Finsupp.single_sub, ← Finsupp.single_neg]
      congr 1
      rw [show sl2.root i = (2 : ℤ) from rfl, show μ 2 = 2 * μ 1 by
        rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]]
      push_cast
      simp only [smul_eq_mul]
      ring)
    (fun i => Finsupp.lhom_ext fun n a => by
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, vermaF_single, vermaE_single, vermaE_single, vermaF_single,
        vermaH_single, show sl2.coroot i 1 = (1 : ℤ) from rfl]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, ← Finsupp.single_sub]
        congr 1
        push_cast
        ring)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

/-- The Verma module of highest weight `0`, as a representation of `U(𝔰𝔩₂)`. -/
def vermaRep : sl2.envelopingAlgebra k →ₐ[k] Module.End k (ℕ →₀ k) :=
  lift sl2 k (vermaLie k)

theorem vermaRep_f_single (n : ℕ) :
    vermaRep k (ι sl2 k (lieAlgebra.f sl2 k 0)) (Finsupp.single n 1) =
      Finsupp.single (n + 1) 1 := by
  rw [vermaRep, lift_ι, vermaLie, lieAlgebra.lift_f, vermaF_single]

/-- The `n`-th basis vector of the Verma module is a weight vector of weight `-2n`. -/
theorem vermaRep_h_single (μ : ℤ →+ ℤ) (n : ℕ) (a : k) :
    vermaRep k (ι sl2 k (lieAlgebra.h sl2 k μ)) (Finsupp.single n a) =
      (μ (-2 * (n : ℤ)) : k) • Finsupp.single n a := by
  rw [vermaRep, lift_ι, vermaLie, lieAlgebra.lift_h, vermaH_single, Finsupp.smul_single,
    show μ (-2 * (n : ℤ)) = (-2 * (n : ℤ)) * μ 1 by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_zsmul, smul_eq_mul, smul_eq_mul, mul_one]]
  push_cast
  congr 1
  simp only [smul_eq_mul]
  ring

/-- No finite-dimensional subspace that contains the highest weight vector is stable under
`f`. -/
theorem not_exists_finite_vermaRep :
    ¬ ∃ N : Submodule k (ℕ →₀ k), Finsupp.single 0 1 ∈ N ∧ Module.Finite k N ∧
      ∀ a, ∀ w ∈ N, vermaRep k a w ∈ N := by
  rintro ⟨N, h0, hN, hρ⟩
  have hmem : ∀ n : ℕ, (Finsupp.single n 1 : ℕ →₀ k) ∈ N := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact vermaRep_f_single k n ▸ hρ _ _ ih
  have hli : LinearIndependent k (fun n : ℕ => (⟨Finsupp.single n 1, hmem n⟩ : N)) :=
    LinearIndependent.of_comp N.subtype (Finsupp.basisSingleOne (R := k) (ι := ℕ)).linearIndependent
  exact not_finite_iff_infinite.2 inferInstance hli.finite

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The action of the Lie algebra of a torus through an additive map `c` on the coweights. -/
def torusLie (c : (Λ →+ ℤ) →+ k) : (torus Λ).lieAlgebra k →ₗ⁅k⁆ Module.End k k :=
  lieAlgebra.lift (torus Λ)
    (AddMonoidHom.mk' (fun μ => c μ • LinearMap.id) fun μ ν => by rw [map_add, add_smul])
    Fin.elim0 Fin.elim0
    (fun μ ν => LinearMap.ext fun a => by
      simp [LieRing.of_associative_ring_bracket, mul_left_comm])
    (fun _ i => i.elim0) (fun _ i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)

/-- The one-dimensional representation of `U` of a torus Lie algebra given by `c`. -/
def torusRep (c : (Λ →+ ℤ) →+ k) : (torus Λ).envelopingAlgebra k →ₐ[k] Module.End k k :=
  lift (torus Λ) k (torusLie k c)

theorem torusRep_h (c : (Λ →+ ℤ) →+ k) (μ : Λ →+ ℤ) (a : k) :
    torusRep k c (ι (torus Λ) k (lieAlgebra.h (torus Λ) k μ)) a = c μ * a := by
  rw [torusRep, lift_ι, torusLie, lieAlgebra.lift_h]
  rfl

end ReductiveDatum.envelopingAlgebra

end QuantumGroup

end
