import Canon.StatementNotions.WebsterWilliamson.FrobeniusSheaf
import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Weights and powers of the square root of two

If a power of the square root of two is the only eigenvalue of its weight, the part of this weight
is its generalised eigenspace.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {i : ℤ} {V : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))}

theorem weightSpace_eq_top_of_eq_smul {μ : ℂ} (h : V.str = μ • 𝟙 V.V) (hμ : ‖μ‖ ^ 2 = 2 ^ i) :
    weightSpace i V = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun v ↦ Submodule.mem_iSup_of_mem ⟨μ, hμ⟩
    (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_))
  change V.str v = μ • v
  rw [h]
  rfl

/-- If everything has the weight `t`, the parts of the other weights are zero. -/
theorem weightSpace_eq_bot_of_eq_top {t : ℤ} (h : weightSpace t V = ⊤) (hi : i ≠ t) :
    weightSpace i V = ⊥ := by
  rw [← disjoint_top, ← h, weightSpace, weightSpace, iSup_subtype, iSup_subtype]
  exact (operator V).independent_maxGenEigenspace.disjoint_biSup_biSup
    (s := {α : ℂ | ‖α‖ ^ 2 = 2 ^ i}) (t := {α : ℂ | ‖α‖ ^ 2 = 2 ^ t})
    (Set.disjoint_left.2 fun α h h' ↦
      hi (zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by simp) (h.symm.trans h')))

/-- If `μ` is the only eigenvalue of weight `i`, the part of weight `i` is its generalised
eigenspace. -/
theorem weightSpace_eq_maxGenEigenspace {μ : ℂ} (hμ : ‖μ‖ ^ 2 = 2 ^ i)
    (h : ∀ β : ℂ, ‖β‖ ^ 2 = 2 ^ i → β ≠ μ → (operator V).maxGenEigenspace β = ⊥) :
    weightSpace i V = (operator V).maxGenEigenspace μ := by
  refine le_antisymm (iSup_le fun β ↦ ?_)
    (le_iSup (fun β : {β : ℂ // ‖β‖ ^ 2 = 2 ^ i} ↦ (operator V).maxGenEigenspace β.1) ⟨μ, hμ⟩)
  obtain h₁ | h₁ := eq_or_ne β.1 μ
  · rw [h₁]
  · rw [h β.1 β.2 h₁]
    exact bot_le

variable {r : ℂ} (hr : r ^ 2 = 2)

include hr

theorem norm_zpow_sq (t : ℤ) : ‖r ^ t‖ ^ 2 = 2 ^ t := by
  rw [← Complex.norm_pow, ← zpow_natCast, zpow_comm, zpow_natCast, hr, Complex.norm_zpow,
    Complex.norm_two]

theorem eq_of_norm_zpow_sq {t : ℤ} (h : ‖r ^ t‖ ^ 2 = 2 ^ i) : t = i :=
  zpow_right_injective₀ two_pos (by simp) ((norm_zpow_sq hr t).symm.trans h)

theorem injective_zpow : Function.Injective fun a : ℤ ↦ r ^ a := fun _ b h ↦
  eq_of_norm_zpow_sq hr ((congrArg (‖·‖ ^ 2) h).trans (norm_zpow_sq hr b))

end WebsterWilliamson
