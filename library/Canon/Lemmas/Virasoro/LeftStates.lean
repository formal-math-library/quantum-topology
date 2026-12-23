/-
The left moving states in the vacuum module of two copies of the Virasoro algebra.
-/
import Canon.Lemmas.Virasoro.ProductPrimary
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Left moving states

In `L(1, 0) ⊗ L(1, 0)` the tensors `x ⊗ y` with a fixed `y ≠ 0` form a simple module over every
algebra of operators that contains the modes `L_n` of the first copy and acts on the left factor
alone.

## Main definitions and results

* `VirasoroAlgebra.FockQuotient.eq_bot_or_eq_top`: subspaces of `L(1, μ²/2)` stable under all `L_n`.
* `VirasoroAlgebra.ProductPrimary.leftStates y`: the tensors `x ⊗ y`.
* `VirasoroAlgebra.ProductPrimary.isSimpleModule_leftStates`: they form a simple module.
-/

noncomputable section

namespace VirasoroAlgebra

/-- A subspace of `L(1, μ²/2)` that is stable under all `L_n` is zero or everything. -/
theorem FockQuotient.eq_bot_or_eq_top {μ : ℂ} {P : Submodule ℂ (FockQuotient μ)}
    (hP : ∀ n : ℤ, ∀ x ∈ P, ⁅L n, x⁆ ∈ P) : P = ⊥ ∨ P = ⊤ := by
  let K : LieSubalgebra ℂ VirasoroAlgebra :=
    { carrier := {x | ∀ m ∈ P, ⁅x, m⁆ ∈ P}
      add_mem' := fun hx hy m hm => by rw [add_lie]; exact add_mem (hx m hm) (hy m hm)
      zero_mem' := fun m _ => by rw [zero_lie]; exact zero_mem _
      smul_mem' := fun c x hx m hm => by rw [smul_lie]; exact P.smul_mem c (hx m hm)
      lie_mem' := fun hx hy m hm => by
        rw [lie_lie]; exact sub_mem (hx _ (hy m hm)) (hy _ (hx m hm)) }
  have hK : K = ⊤ := lieSubalgebra_eq_top K hP fun m hm => by
    rw [FockQuotient.hasCentralCharge, one_smul]; exact hm
  let Q : LieSubmodule ℂ VirasoroAlgebra (FockQuotient μ) :=
    { P with lie_mem := fun {x m} hm => (hK ▸ LieSubalgebra.mem_top x : x ∈ K) m hm }
  have := FockQuotient.isIrreducible μ
  exact (IsSimpleOrder.eq_bot_or_eq_top Q).imp (fun h => congrArg LieSubmodule.toSubmodule h)
    fun h => congrArg LieSubmodule.toSubmodule h

namespace ProductPrimary

/-- The tensors `x ⊗ y` in `L(1, μ²/2) ⊗ L(1, ν²/2)` with a fixed `y`. -/
def leftStates {μ ν : ℝ} (y : FockQuotient (ν : ℂ)) : Submodule ℂ (Space μ ν) :=
  LinearMap.range ((TensorProduct.mk ℂ (FockQuotient (μ : ℂ)) (FockQuotient (ν : ℂ))).flip y)

variable {μ ν : ℝ} {S : Subalgebra ℂ (Module.End ℂ (Space μ ν))} {y : FockQuotient (ν : ℂ)}

/-- If an algebra of operators contains the modes of the first copy, a submodule that consists of
tensors `x ⊗ y` for a fixed `y ≠ 0` and contains all of them is simple. -/
theorem isSimpleModule_leftStates (hS : ∀ n : ℤ,
      LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) (Space μ ν) (L n, 0) ∈ S)
    {R : Submodule S (Space μ ν)} (hR : R.restrictScalars ℂ = leftStates y) (hy : y ≠ 0) :
    IsSimpleModule S R := by
  have hmem : ∀ x, x ∈ R ↔ ∃ m, OuterTensor.tmul m y = x := fun x => by
    rw [← Submodule.restrictScalars_mem ℂ, hR]
    rfl
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h0 => ?_, fun N hN => ?_⟩
  · have h1 : OuterTensor.tmul (FockQuotient.vacuum (μ : ℂ)) y ∈ R := (hmem _).2 ⟨_, rfl⟩
    rw [h0, Submodule.mem_bot] at h1
    exact tmul_ne_zero (FockQuotient.isHighestWeightVector_vacuum _).1 hy h1
  · let P := (N.restrictScalars ℂ).comap
      ((TensorProduct.mk ℂ (FockQuotient (μ : ℂ)) (FockQuotient (ν : ℂ))).flip y)
    have hP := FockQuotient.eq_bot_or_eq_top (P := P) fun n x hx => by
      have h := N.smul_mem (⟨_, hS n⟩ : S) hx
      change ⁅((L n, 0) : VirasoroAlgebra × VirasoroAlgebra), OuterTensor.tmul x y⁆ ∈ N at h
      rwa [lie_left] at h
    refine hP.elim (fun h => (Submodule.eq_bot_iff _).2 fun x hx => ?_) fun h =>
      absurd (fun x hx => ?_) hN.not_ge
    · obtain ⟨m, rfl⟩ := (hmem x).1 (hN.le hx)
      rw [(Submodule.eq_bot_iff _).1 h m hx]
      exact OuterTensor.zero_tmul y
    · obtain ⟨m, rfl⟩ := (hmem x).1 hx
      exact (h ▸ Submodule.mem_top : m ∈ P)

end ProductPrimary

end VirasoroAlgebra
