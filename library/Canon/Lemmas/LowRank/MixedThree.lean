import Canon.Lemmas.LowRank.Invertible

/-!
# Modular data with three labels, one of them invertible

Modular data with three labels that have an invertible label `g` besides the unit and a label
`x` that is not invertible have the fusion rule of `SU(2)` at level two: `g g = 1`, `g x = x`
and `x x = 1 + g`.  The fusion rule leaves the multiplicity `b` of `x` in `x x` open; the
`S`-matrix decides it: the dimension `d x` and the entry `S g x` are both roots of
`X ^ 2 = 2 + b X` with equal squares, they are not equal as the rows of `g` and of the unit
would then be equal, so they are opposite and `b = 0`.

* `ModularData.IsCongruenceData.fusionRuleEquiv_su2Rule_two`: the fusion rule of such data.
-/

namespace ModularData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

namespace IsCongruenceData

/-- **Three labels, one invertible, one not.**  Modular data with three labels, among them an
invertible label other than the unit and a label that is not invertible, have the fusion rule
of `SU(2)` at level two. -/
theorem fusionRuleEquiv_su2Rule_two (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 3) {g x : I} (hg : g ≠ one)
    (hginv : IsInvertibleLabel N dual one g) (hxinv : ¬IsInvertibleLabel N dual one x) :
    FusionRuleEquiv N (su2Rule 2) := by
  have hd1 : dual one = one := h.dual_one
  have hx : ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hxinv hne
  -- the three labels
  have hx1 : x ≠ one := by
    intro hx1
    obtain ⟨z, hz, hN⟩ := hx
    rw [hx1, h.N_one_left, hd1, if_neg (Ne.symm hz)] at hN
    exact hN rfl
  have hxg : x ≠ g := by
    intro hxg
    obtain ⟨z, hz, hN⟩ := hx
    rw [hxg] at hN
    exact hN (hginv z hz)
  have huniv : ({one, g, x} : Finset I) = univ :=
    eq_univ_of_card _ (by
      rw [hcard]
      exact card_eq_three.mpr ⟨one, g, x, Ne.symm hg, Ne.symm hx1, Ne.symm hxg, rfl⟩)
  have htri : ∀ y, y = one ∨ y = g ∨ y = x := by
    intro y
    have hy := mem_univ y
    rw [← huniv] at hy
    simpa using hy
  have hsum : ∀ f : I → ℂ, ∑ w, f w = f one + f g + f x := by
    intro f
    rw [← huniv, sum_insert (by simp [Ne.symm hg, Ne.symm hx1]),
      sum_insert (by simpa using Ne.symm hxg), sum_singleton, add_assoc]
  -- the duality fixes every label
  have hdg : dual g = g := by
    rcases htri (dual g) with h1 | h1 | h1
    · exact absurd (by rw [← h.pre.hdual g, h1, hd1]) hg
    · exact h1
    · exfalso
      obtain ⟨z, hz, hN⟩ := hx
      have hdx : dual x = g := by rw [← h1, h.pre.hdual]
      rw [hdx, h.pre.hcomm x g z, ← h1] at hN
      exact hN (hginv z hz)
  have hdx : dual x = x := by
    rcases htri (dual x) with h1 | h1 | h1
    · exact absurd (by rw [← h.pre.hdual x, h1, hd1]) hx1
    · exact absurd (by rw [← h.pre.hdual x, h1, hdg]) hxg
    · exact h1
  -- the fusion rule, up to the multiplicity of `x` in `x x`
  have hgg : ∀ z, N g g z = if z = one then 1 else 0 := by
    intro z
    split_ifs with hz
    · have h1 := h.pre.hN1 g
      rwa [hdg, ← hz] at h1
    · have h1 := hginv z hz
      rwa [hdg] at h1
  obtain ⟨w, hw⟩ : ∃ w, ∀ z, N g x z = if z = w then 1 else 0 :=
    ⟨_, h.N_eq_ite_of_isInvertibleLabel hginv x⟩
  have hw1 : w ≠ one := by
    intro hw1
    have h1 := hw one
    rw [if_pos hw1.symm, h.pre.hfrob g x one, hdx, h.N_one_left, if_neg hxg] at h1
    exact zero_ne_one h1
  have hwg : w ≠ g := by
    intro hwg
    have h1 := hw g
    rw [if_pos hwg.symm, h.pre.hcomm g x g, h.pre.hfrob x g g, hdg, hgg, if_neg hx1] at h1
    exact zero_ne_one h1
  have hwx : w = x := by
    rcases htri w with h1 | h1 | h1
    · exact absurd h1 hw1
    · exact absurd h1 hwg
    · exact h1
  rw [hwx] at hw
  have hxg' : ∀ z, N x g z = if z = x then 1 else 0 := fun z => by rw [h.pre.hcomm x g z, hw]
  have hxx1 : N x x one = 1 := by
    have h1 := h.pre.hN1 x
    rwa [hdx] at h1
  have hxxg : N x x g = 1 := by
    rw [h.pre.hfrob x x g, hdx, hw, if_pos rfl]
  -- the multiplicity of `x` in `x x` vanishes
  have hdim : ∀ y z, d y * d z = ∑ w, (N y z w : ℂ) * d w :=
    dim_mul_dim_eq_sum h.pre.hS h.pre.hsymm h.pre.hone h.pre.hd1
  have hdg1 : d g = 1 := by
    have h1 := hdim g x
    rw [hsum, hw, hw, hw, if_neg (Ne.symm hx1), if_neg (Ne.symm hxg), if_pos rfl] at h1
    have h2 : d g * d x = 1 * d x := by rw [h1]; push_cast; ring
    exact mul_right_cancel₀ (h.pre.hd x) h2
  have hdxx : d x * d x = 2 + (N x x x : ℂ) * d x := by
    rw [hdim x x, hsum, hxx1, hxxg, hdg1, h.pre.hd1]
    push_cast
    ring
  have hSxg : S x g * S x g = d x * d x := by
    have h1 := h.pre.hS x g g
    rw [hsum, hgg, hgg, hgg, if_pos rfl, if_neg hg, if_neg hx1, h.pre.hone] at h1
    rw [h1]
    push_cast
    ring
  have hSgx0 : S g x ≠ 0 := by
    intro h0
    rw [h.pre.hsymm x g, h0, zero_mul] at hSxg
    exact mul_self_ne_zero.mpr (h.pre.hd x) hSxg.symm
  have hSgg : S g g = 1 := by
    have h1 := h.pre.hS g g x
    rw [hsum, hw, hw, hw, if_neg (Ne.symm hx1), if_neg (Ne.symm hxg), if_pos rfl, hdg1] at h1
    have h2 : S g g * S g x = 1 * S g x := by rw [h1]; push_cast; ring
    exact mul_right_cancel₀ hSgx0 h2
  have hSgx : S g x * S g x = 2 + (N x x x : ℂ) * S g x := by
    have h1 := h.pre.hS g x x
    rw [hsum, hxx1, hxxg, h.pre.hone, hSgg, hdg1] at h1
    rw [h1]
    push_cast
    ring
  have hxxx : N x x x = 0 := by
    have hsq : (S g x - d x) * (S g x + d x) = 0 := by
      rw [h.pre.hsymm x g] at hSxg
      linear_combination hSxg
    rcases mul_eq_zero.mp hsq with h1 | h1
    · exfalso
      have h2 : S g x = d x := sub_eq_zero.mp h1
      refine h.det.ne_zero (Matrix.det_zero_of_row_eq hg ?_)
      funext y
      rcases htri y with rfl | rfl | rfl
      · rw [h.pre.hone, h.pre.hone, hdg1, h.pre.hd1]
      · rw [hSgg, h.pre.hsymm, h.pre.hone, hdg1]
      · rw [h2, h.pre.hsymm, h.pre.hone]
    · have h2 : S g x = -d x := eq_neg_of_add_eq_zero_left h1
      rw [h2] at hSgx
      have h3 : (N x x x : ℂ) * d x = 0 := by linear_combination (hSgx - hdxx) / 2
      exact_mod_cast (mul_eq_zero.mp h3).resolve_right (h.pre.hd x)
  -- the bijection with the labels `0`, `1`, `2` of `SU(2)` at level two
  have hv : Function.Bijective (![one, x, g] : Fin 3 → I) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [hcard, Fintype.card_fin]⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have key : ∀ a b c : Fin 3, N (![one, x, g] a) (![one, x, g] b) (![one, x, g] c) =
      su2Rule 2 a b c := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [h.N_one_left, h.N_one_right, hgg, hw, hxg', hxx1, hxxg, hxxx, hg, hx1, hxg,
        Ne.symm hg, Ne.symm hx1, Ne.symm hxg] <;> decide
  refine ⟨(Equiv.ofBijective _ hv).symm, fun a b c => ?_⟩
  have h1 := key ((Equiv.ofBijective _ hv).symm a) ((Equiv.ofBijective _ hv).symm b)
    ((Equiv.ofBijective _ hv).symm c)
  simpa only [Equiv.ofBijective_apply_symm_apply] using h1

end IsCongruenceData

end ModularData
