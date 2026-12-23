/-
Closure properties of the semi-invariants of a module algebra.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction

/-!
# Semi-invariants of `GL_d` modulo an ideal

The semi-invariants of one weight modulo an ideal form a linear subspace, the constants have
weight zero, and weights add under multiplication, the Lie algebra acting by derivations.

## Main results

* `QuantumGroup.GlModuleAlgebra.mul_semiInvariant`: weights add under multiplication.
* `QuantumGroup.GlModuleAlgebra.algebraMap_semiInvariant`: constants have weight zero.
-/

noncomputable section

namespace QuantumGroup.GlModuleAlgebra

open ReductiveDatum
open scoped TensorProduct

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ}
  (σ : GlModuleAlgebra d Z) (I : Ideal Z) (θ : Q.I₀ → ℤ)

/-- Each element of the Lie algebra at a vertex acts as a derivation. -/
theorem atVertex_act_ι_mul (v : Q.I₀) (x : (gl (d v)).lieAlgebra ℂ) (a b : Z) :
    (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) (a * b) =
      (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) a * b +
        a * (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) b := by
  rw [(σ.atVertex v).act_mul, envelopingAlgebra.comul_ι, TensorProduct.add_tmul]
  simp [TensorProduct.tensorTensorTensorComm]

/-- The product of semi-invariants of weights `θ ^ m` and `θ ^ n` has weight `θ ^ (m + n)`. -/
theorem mul_semiInvariant {m n : ℕ} {a b : Z} (ha : a ∈ σ.semiInvariants I θ m)
    (hb : b ∈ σ.semiInvariants I θ n) : a * b ∈ σ.semiInvariants I θ (m + n) := by
  refine fun v => ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [atVertex_act_ι_mul]
    have e := I.add_mem (I.mul_mem_right b ((ha v).1 μ)) (I.mul_mem_left a ((hb v).1 μ))
    convert e using 1
    simp only [Nat.cast_add, add_mul, add_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  · rw [atVertex_act_ι_mul]
    exact I.add_mem (I.mul_mem_right b ((ha v).2 p).1) (I.mul_mem_left a ((hb v).2 p).1)
  · rw [atVertex_act_ι_mul]
    exact I.add_mem (I.mul_mem_right b ((ha v).2 p).2) (I.mul_mem_left a ((hb v).2 p).2)

/-- The constants have weight zero. -/
theorem algebraMap_semiInvariant (c : ℂ) : algebraMap ℂ Z c ∈ σ.semiInvariants I θ 0 := by
  have h : ∀ v x, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) (algebraMap ℂ Z c) = 0 := by
    intro v x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.ModuleAlgebra.act_one,
      envelopingAlgebra.counit_ι, zero_smul, smul_zero]
  exact fun v => ⟨fun μ => by simp [h], fun p => by simp [h]⟩

/-- Zero has every weight. -/
theorem zero_semiInvariant (m : ℕ) : (0 : Z) ∈ σ.semiInvariants I θ m :=
  fun v => ⟨fun μ => by simp, fun p => by simp⟩

/-- Semi-invariants of one weight are closed under sums. -/
theorem add_semiInvariant {m : ℕ} {a b : Z} (ha : a ∈ σ.semiInvariants I θ m)
    (hb : b ∈ σ.semiInvariants I θ m) : a + b ∈ σ.semiInvariants I θ m := by
  refine fun v => ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · convert I.add_mem ((ha v).1 μ) ((hb v).1 μ) using 1
    rw [map_add, smul_add]
    abel
  · rw [map_add]; exact I.add_mem ((ha v).2 p).1 ((hb v).2 p).1
  · rw [map_add]; exact I.add_mem ((ha v).2 p).2 ((hb v).2 p).2

/-- Semi-invariants of one weight are closed under scalar multiples. -/
theorem smul_semiInvariant {m : ℕ} (c : ℂ) {a : Z} (ha : a ∈ σ.semiInvariants I θ m) :
    c • a ∈ σ.semiInvariants I θ m := by
  have h := mul_semiInvariant σ I θ (algebraMap_semiInvariant σ I θ c) ha
  rwa [zero_add, ← Algebra.smul_def] at h

/-- The classes of the semi-invariants of weight `θ ^ m`, as a subspace of the quotient. -/
def semiInvariantClasses (m : ℕ) : Submodule ℂ (Z ⧸ I) where
  carrier := Ideal.Quotient.mk I '' σ.semiInvariants I θ m
  zero_mem' := ⟨0, zero_semiInvariant σ I θ m, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_semiInvariant σ I θ ha hb, map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, smul_semiInvariant σ I θ c ha, rfl⟩

/-- The classes multiply with added weights. -/
theorem mul_semiInvariantClasses {m n : ℕ} {a b : Z ⧸ I} (ha : a ∈ semiInvariantClasses σ I θ m)
    (hb : b ∈ semiInvariantClasses σ I θ n) : a * b ∈ semiInvariantClasses σ I θ (m + n) := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a * b, mul_semiInvariant σ I θ ha hb, map_mul _ _ _⟩

/-- The unit is a class of weight zero. -/
theorem one_semiInvariantClasses : (1 : Z ⧸ I) ∈ semiInvariantClasses σ I θ 0 :=
  ⟨algebraMap ℂ Z 1, algebraMap_semiInvariant σ I θ 1, by simp⟩

end QuantumGroup.GlModuleAlgebra

end
