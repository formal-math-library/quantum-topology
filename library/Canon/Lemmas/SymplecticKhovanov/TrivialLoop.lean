import Canon.SymplecticKhovanov.Braid

/-!
# Loops of the trivial braid on two strands

On two strands there is one generator and no relation, so in a word of the trivial braid the letters
cancel, and a loop that represents this braid can be contracted.

## Main results

* `SymplecticKhovanov.BraidLoops.homotopic_refl_of_isBraidLoop_one`
-/

open Braid MulOpposite

namespace SymplecticKhovanov.BraidLoops

/-- The loop of a word of the trivial braid on two strands can be contracted. -/
theorem wordLoop_homotopic_refl {w : List (Fin (2 - 1) × Bool)}
    (h : BraidGroup.mk 2 (FreeGroup.mk w) = 1) :
    (wordLoop w).Homotopic (Path.refl (planeBase 2)) := by
  let c : Path (planeBase 2) (planeBase 2) → ConfigBraidGroup 2 := fun p =>
    op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  let e : BraidGroup 2 →* ConfigBraidGroup 2 :=
    BraidGroup.lift halfTwistClass (fun i j h => by omega) fun i j h => by omega
  have key : ∀ w, c (wordLoop w) = (e (BraidGroup.mk 2 (FreeGroup.mk w)))⁻¹ := fun w => by
    induction w with
    | nil =>
      rw [show FreeGroup.mk ([] : List (Fin (2 - 1) × Bool)) = 1 from rfl, map_one, map_one,
        inv_one]
      rfl
    | cons x w ih =>
      obtain ⟨j, b⟩ := x
      have h1 : FreeGroup.mk ((j, b) :: w) = FreeGroup.mk [(j, b)] * FreeGroup.mk w :=
        (FreeGroup.mul_mk (L₁ := [(j, b)]) (L₂ := w)).symm
      have h2 : c (if b then (halfTwistLoop j).symm else halfTwistLoop j) =
          (e (BraidGroup.mk 2 (FreeGroup.mk [(j, b)])))⁻¹ := by
        have hj : e (BraidGroup.mk 2 (FreeGroup.of j)) = halfTwistClass j :=
          BraidGroup.lift_σ _ _ _ j
        cases b
        · rw [show FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ from rfl, map_inv, map_inv,
            inv_inv, hj]
          rfl
        · rw [show FreeGroup.mk [(j, true)] = FreeGroup.of j from rfl, hj]
          rfl
      rw [h1, map_mul, map_mul, mul_inv_rev, ← ih, ← h2]
      rfl
  have h1 := key w
  rw [h, map_one, inv_one] at h1
  exact Path.Homotopic.Quotient.eq.1 (op_injective h1)

/-- **Loops of the trivial braid on two strands can be contracted.** -/
theorem homotopic_refl_of_isBraidLoop_one {t : Fin 2 → ℝ} {γ : ℝ → Fin 2 → ℂ}
    (h : IsBraidLoop t 1 γ) : ∃ (a : UnorderedConfigurationSpace (Fin 2) ℂ) (p : Path a a),
      IsTraceOf γ p ∧ p.Homotopic (Path.refl a) := by
  obtain ⟨-, a, p, seg, w, hp, -, hw, H⟩ := h
  refine ⟨a, p, hp, H.trans ?_⟩
  exact (((Path.Homotopic.refl seg).hcomp (wordLoop_homotopic_refl hw)).trans
    ⟨Path.Homotopy.transRefl seg⟩).hcomp (.refl _) |>.trans ⟨(Path.Homotopy.reflTransSymm seg).symm⟩

end SymplecticKhovanov.BraidLoops
