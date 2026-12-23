import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The dependencies of the colouring matrix

The rows of the colouring matrix have sum zero. For a flat state of one component the rows, each
with the power of `t` given by the negative of the winding number beside its edge, add up to
zero as well, so all minors of codimension one agree up to units and one of them, the cut
determinant, carries the whole first elementary ideal.
-/

noncomputable section

namespace Canon

namespace SkeinState

variable {X : Type*} {σ : Equiv.Perm (X × Bool)} {S : Finset X}

/-- Any two visits of a state of one component lie on the same cycle. -/
lemma sameCycle_of_numCycles_eq_one [Finite X] (h : numCycles σ = 1) (v w : X × Bool) :
    σ.SameCycle v w := by
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h
  exact Quotient.exact (hsub.elim (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) v) (Quotient.mk _ w))

/-- The flow of one unit along every edge has an integral potential on a flat state of one
component: the winding number of the diagram beside the edge. -/
lemma IsFlat.exists_winding [Finite X] (h : IsFlat σ S) (h₁ : numCycles σ = 1) :
    ∃ L : X × Bool → ℤ, (∀ v, v.1 ∉ S → L (σ v) = L v) ∧ ∀ x ∈ S,
      L (σ (x, true)) = L (x, false) ∧ L (x, true) = L (x, false) - 1 ∧
        L (σ (x, false)) = L (x, false) - 1 := by
  rcases isEmpty_or_nonempty (X × Bool) with he | ⟨⟨v₀⟩⟩
  · exact ⟨fun _ => 0, fun v => isEmptyElim v, fun x _ => isEmptyElim (x, false)⟩
  obtain ⟨L, hL₀, hL⟩ := h (fun _ => 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hstep : ∀ v, ∃ k : ℤ, L (σ v) = L v + k := by
    rintro ⟨x, b⟩
    by_cases hx : x ∈ S
    · obtain ⟨e₁, e₂, e₃⟩ := hL x hx
      cases b
      · exact ⟨-1, by rw [e₃]; push_cast; ring⟩
      · exact ⟨1, by rw [e₁, e₂]; push_cast; ring⟩
    · exact ⟨0, by rw [hL₀ (x, b) hx]; simp⟩
  have hint : ∀ v, ∃ k : ℤ, L v = L v₀ + k := by
    intro v
    obtain ⟨n, rfl⟩ := (sameCycle_of_numCycles_eq_one h₁ v₀ v).exists_nat_pow_eq
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := hstep ((σ ^ n) v₀)
      exact ⟨k + k', by rw [pow_succ', Equiv.Perm.mul_apply, hk', hk]; push_cast; ring⟩
  choose K hK using hint
  refine ⟨K, fun v hv => ?_, fun x hx => ?_⟩
  · have e := hL₀ v hv
    rw [hK (σ v), hK v] at e
    exact_mod_cast add_left_cancel e
  · obtain ⟨e₁, e₂, e₃⟩ := hL x hx
    rw [hK (σ (x, true)), hK (x, false)] at e₁
    rw [hK (x, true), hK (x, false)] at e₂
    rw [hK (σ (x, false)), hK (x, false)] at e₃
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast add_left_cancel e₁
    · have : ((K (x, true) : ℤ) : ℚ) = (K (x, false) : ℤ) - 1 := by linarith
      exact_mod_cast this
    · have : ((K (σ (x, false)) : ℤ) : ℚ) = (K (x, false) : ℤ) - 1 := by linarith
      exact_mod_cast this

variable [DecidableEq X] [Fintype X] {R : Type*} [CommRing R] (t : Rˣ) {o : X → Bool}

/-- Weighted by the winding numbers, the rows of the colouring matrix add up to zero. -/
theorem sum_winding_smul_colourMatrix {L : X × Bool → ℤ}
    (h₀ : ∀ v, v.1 ∉ S → L (σ v) = L v)
    (h : ∀ x ∈ S, L (σ (x, true)) = L (x, false) ∧ L (x, true) = L (x, false) - 1 ∧
      L (σ (x, false)) = L (x, false) - 1) :
    ∑ v, ((t ^ (-L v) : Rˣ) : R) • colourMatrix t σ S o v = 0 := by
  set ω : X × Bool → R := fun v => ((t ^ (-L v) : Rˣ) : R)
  have hrow : ∀ v, colourMatrix t σ S o v = Pi.single v (1 : R) - colourMix t σ S o v :=
    fun v => rfl
  have hcross : ∀ x, ω (x, false) • colourMix t σ S o (x, false) +
      ω (x, true) • colourMix t σ S o (x, true) =
        (ω (σ (x, false)) • Pi.single (σ (x, false)) 1 +
          ω (σ (x, true)) • Pi.single (σ (x, true)) 1 : X × Bool → R) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨e₁, e₂, e₃⟩ := h x hx
      set k := L (x, false)
      have u₂ : ((t ^ (1 : ℤ) : Rˣ) : R) * ((t ^ (-k) : Rˣ) : R) =
          ((t ^ (-(k - 1)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have u₃ : ((t ^ (-1 : ℤ) : Rˣ) : R) * ((t ^ (-(k - 1)) : Rˣ) : R) =
          ((t ^ (-k) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      simp only [ω, e₁, e₂, e₃]
      cases hox : o x
      · simp only [colourMix, crossingSign, hox, hx, ne_eq, not_true_eq_false, and_false, if_false,
          Bool.true_eq_false, not_false_eq_true, and_self, if_true, Bool.not_true,
          Bool.false_eq_true]
        match_scalars
        · linear_combination -u₃
        · linear_combination u₃
      · simp only [colourMix, crossingSign, hox, hx, ne_eq, not_true_eq_false, and_false, if_false,
          Bool.false_eq_true, not_false_eq_true, and_self, if_true, Bool.not_false,
          neg_neg]
        match_scalars
        · linear_combination u₂
        · linear_combination -u₂
    · simp [ω, colourMix, hx, h₀ (x, false) hx, h₀ (x, true) hx]
  have hout : ∑ v, ω v • colourMix t σ S o v =
      ∑ v, ω (σ v) • (Pi.single (σ v) 1 : X × Bool → R) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [Fintype.sum_bool]
      linear_combination hcross x
  show ∑ v, ω v • colourMatrix t σ S o v = 0
  simp only [hrow, smul_sub, Finset.sum_sub_distrib, hout,
    Equiv.sum_comp σ fun v => ω v • (Pi.single v 1 : X × Bool → R), sub_self]

end SkeinState

end Canon
