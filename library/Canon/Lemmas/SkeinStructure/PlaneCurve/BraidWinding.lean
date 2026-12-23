/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ConfLoop.HolonomyPerm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Topology.LogChange
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The exponent sum of a holonomy is a winding number

Two points of a configuration in the half-plane differ by the vector `Δz + i Δr`.  A crossing
turns this vector through the real axis, and a positive crossing turns it counterclockwise.  So
the exponent sum of the holonomy of a loop of configurations is the winding number of the
product of the differences over the ordered pairs of points.

## Main results

* `SkeinStructure.PlaneCurve.two_mul_exponentSum_eq`: twice the exponent sum of a holonomy is
  the number of passages of the arguments of the differences through the multiples of `π`.
* `SkeinStructure.PlaneCurve.logChange_prod_pairDiff`: for a loop, the winding number.
-/

open Set Braid Real

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {m : ℕ}

/-- The difference of the points `a` and `b` of a configuration, as `Δz + i Δr`. -/
def pairDiff (r z : Fin (m + 1) → ℝ) (a b : Fin (m + 1)) : ℂ :=
  ⟨z a - z b, r a - r b⟩

/-- Whether, in the slots of one configuration, the point `a` is before the point `b` and lower
in the given heights. -/
def sortTerm (r z w : Fin (m + 1) → ℝ) (a b : Fin (m + 1)) : ℤ :=
  if (slotPerm r z)⁻¹ a < (slotPerm r z)⁻¹ b ∧ w a < w b then 1 else 0

/-- The exponent sum of a sorting braid is the number of the pairs of places in increasing
order of heights. -/
theorem exponentSum_sortBraid {α : Type*} [LinearOrder α] (ζ : Fin (m + 1) → α) :
    Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) (sortBraid ζ)) =
      ∑ j, ∑ k, if j < k ∧ ζ j < ζ k then (1 : ℤ) else 0 := by
  set v := Tuple.sort fun k => OrderDual.toDual (ζ k) with hv
  have h1 : ∀ w : List (Fin m), Multiplicative.toAdd (BraidGroup.exponentSum (m + 1)
      (w.map fun i => BraidGroup.σ (n := m + 1) i).prod) = w.length := by
    intro w
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, BraidGroup.toAdd_exponentSum_mul, ih,
        BraidGroup.toAdd_exponentSum_σ (n := m + 1), List.length_cons]
      push_cast
      ring
  have h2 : Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) (sortBraid ζ)) =
      (Garside.Perm.invCount v⁻¹ : ℤ) := by
    have h3 := Garside.Perm.exists_isReduced v
    refine (h1 _).trans (congrArg Nat.cast ?_)
    rw [Garside.Perm.invCount_inv, ← h3.choose_spec.2, h3.choose_spec.1]
  rw [h2, Garside.Perm.invCount, Garside.Perm.inversions, Finset.card_filter, Nat.cast_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have key : j < k → (v⁻¹ k < v⁻¹ j ↔ ζ j < ζ k) := by
    intro hjk
    refine ⟨fun h => ?_, fun h => sort_symm_lt_of_lt _ (OrderDual.toDual_lt_toDual.2 h)⟩
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h' | h'
    · exact lt_asymm h (sort_symm_lt_of_lt _ (OrderDual.toDual_lt_toDual.2 h'))
    · have h3 := (Tuple.eq_sort_iff.1 hv).2 _ _ h (by simpa using h')
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h3
      exact lt_asymm hjk h3
  by_cases h : j < k ∧ ζ j < ζ k
  · rw [if_pos h, if_pos ⟨h.1, (key h.1).2 h.2⟩, Nat.cast_one]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, (key h'.1).1 h'.2⟩, Nat.cast_zero]

/-- The exponent sum of the sorting braid of heights put into the slots of a configuration. -/
theorem exponentSum_sortBraid_slots (r z w : Fin (m + 1) → ℝ) :
    Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) (sortBraid (w ∘ slotPerm r z))) =
      ∑ a, ∑ b, sortTerm r z w a b := by
  rw [exponentSum_sortBraid, ← Equiv.sum_comp (slotPerm r z)
    (fun a => ∑ b, sortTerm r z w a b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (slotPerm r z) (fun b => sortTerm r z w (slotPerm r z j) b)]
  simp [sortTerm]

/-- A continuous function on an interval which starts between two values and takes neither
stays between them. -/
theorem mem_Ioo_of_avoid {f : ℝ → ℝ} {α β c d : ℝ} (hf : ContinuousOn f (Icc α β))
    (h : f α ∈ Ioo c d) (hc : ∀ θ ∈ Icc α β, f θ ≠ c) (hd : ∀ θ ∈ Icc α β, f θ ≠ d) {θ : ℝ}
    (hθ : θ ∈ Icc α β) : f θ ∈ Ioo c d := by
  have hsub : Icc α θ ⊆ Icc α β := Icc_subset_Icc le_rfl hθ.2
  by_contra hcon
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
  rcases hcon with hl | hr
  · obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc' hθ.1 (hf.mono hsub) ⟨hl, h.1.le⟩
    exact hc x (hsub hx) hxc
  · obtain ⟨x, hx, hxd⟩ := intermediate_value_Icc hθ.1 (hf.mono hsub) ⟨h.2.le, hr⟩
    exact hd x (hsub hx) hxd

/-- The number of multiples of `π` below an argument. -/
def argDiv (φ : ℝ) : ℤ := toIocDiv Real.pi_pos 0 φ

/-- The defining property of the number of multiples of `π` below an argument. -/
theorem argDiv_eq {φ : ℝ} {n : ℤ} (h1 : (n : ℝ) * π < φ) (h2 : φ ≤ n * π + π) :
    argDiv φ = n := by
  rw [argDiv, toIocDiv_eq_iff, zsmul_eq_mul, zero_add]
  exact ⟨by linarith, by linarith⟩

variable {r z : Fin (m + 1) → ℝ → ℝ}

/-- On a piece with a constant pattern the passages of one difference through the real axis are
its contributions to the two sorting braids. -/
theorem argDiv_sub_argDiv {α β : ℝ} (hαβ : α ≤ β) (hp : PatternOn r z α β) {a b : Fin (m + 1)}
    (hab : a ≠ b) {ℓ : ℝ → ℂ} (hℓ : ContinuousOn ℓ (Icc α β))
    (hexp : ∀ θ ∈ Icc α β,
      Complex.exp (ℓ θ) = pairDiff (fun c => r c θ) (fun c => z c θ) a b) :
    argDiv (ℓ β).im - argDiv (ℓ α).im =
      (sortTerm (fun c => r c α) (fun c => z c α) (fun c => z c α) a b +
        sortTerm (fun c => r c α) (fun c => z c α) (fun c => z c α) b a) -
      (sortTerm (fun c => r c β) (fun c => z c β) (fun c => z c α) a b +
        sortTerm (fun c => r c β) (fun c => z c β) (fun c => z c α) b a) := by
  have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  set φ : ℝ → ℝ := fun θ => (ℓ θ).im with hφ
  have hφc : ContinuousOn φ (Icc α β) := Complex.continuous_im.comp_continuousOn hℓ
  set ρ : ℝ → ℝ := fun θ => Real.exp (ℓ θ).re with hρ
  have hρ0 : ∀ θ, 0 < ρ θ := fun θ => Real.exp_pos _
  have hdz : ∀ θ ∈ Icc α β, z a θ - z b θ = ρ θ * Real.cos (φ θ) := fun θ hθ => by
    have h := congrArg Complex.re (hexp θ hθ)
    rw [Complex.exp_re] at h
    exact h.symm
  have hdr : ∀ θ ∈ Icc α β, r a θ - r b θ = ρ θ * Real.sin (φ θ) := fun θ hθ => by
    have h := congrArg Complex.im (hexp θ hθ)
    rw [Complex.exp_im] at h
    exact h.symm
  -- the slots of the two points, in terms of the argument
  have hslot : ∀ θ ∈ Icc α β,
      ((slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ a <
        (slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ b ↔
      0 < Real.sin (φ θ) ∨ Real.sin (φ θ) = 0 ∧ Real.cos (φ θ) < 0) := fun θ hθ => by
    rw [slotPerm_inv_lt_iff (hp θ hθ θ hθ), ← mul_pos_iff_of_pos_left (hρ0 θ), ← hdr θ hθ,
      sub_pos, ← neg_pos (a := Real.cos (φ θ)), ← mul_pos_iff_of_pos_left (hρ0 θ), mul_neg,
      ← hdz θ hθ, neg_sub, sub_pos]
    refine or_congr Iff.rfl (and_congr_left' ?_)
    rw [← sub_eq_zero, hdr θ hθ, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (hρ0 θ).ne', Or.inr⟩
  have hother : ∀ θ, ((slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ b <
        (slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ a ↔
      ¬ (slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ a <
        (slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ b) := fun θ => by
    refine ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) fun h' => hab ?_⟩
    exact ((slotPerm (fun c => r c θ) fun c => z c θ)⁻¹.injective h').symm
  have hor : (∀ θ ∈ Icc α β, Real.cos (φ θ) ≠ 0) ∨ ∀ θ ∈ Icc α β, Real.sin (φ θ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨θ, hθ, hcθ⟩, θ', hθ', hsθ⟩ := hcon
    rcases hp θ hθ θ' hθ' a b hab with h | h
    · rw [hdr θ' hθ', hsθ, mul_zero, mul_zero] at h
      exact lt_irrefl _ h
    · rw [hdz θ hθ, hcθ, mul_zero, zero_mul] at h
      exact lt_irrefl _ h
  rcases hor with hcos | hsin
  · -- the heights keep their order
    obtain ⟨j, hj⟩ : ∃ j : ℤ, φ α ∈ Ioo ((j : ℝ) * π - π / 2) (j * π + π / 2) := by
      obtain ⟨h1, h2⟩ := sub_toIocDiv_zsmul_mem_Ioc Real.pi_pos (-(π / 2)) (φ α)
      set j := toIocDiv Real.pi_pos (-(π / 2)) (φ α)
      rw [zsmul_eq_mul] at h1 h2
      refine ⟨j, by linarith, lt_of_le_of_ne (by linarith) fun h => hcos α hα ?_⟩
      rw [h, Real.cos_eq_zero_iff]
      exact ⟨j, by ring⟩
    have hin : ∀ θ ∈ Icc α β, φ θ ∈ Ioo ((j : ℝ) * π - π / 2) (j * π + π / 2) :=
      fun θ hθ => mem_Ioo_of_avoid hφc hj
        (fun t ht h => hcos t ht (by
          rw [h, Real.cos_eq_zero_iff]; exact ⟨j - 1, by push_cast; ring⟩))
        (fun t ht h => hcos t ht (by
          rw [h, Real.cos_eq_zero_iff]; exact ⟨j, by ring⟩)) hθ
    set ε : ℝ := (-1) ^ j with hε
    have hc : ∀ θ, Real.cos (φ θ) = ε * Real.cos (φ θ - j * π) := fun θ => by
      rw [hε, ← Real.cos_add_int_mul_pi, sub_add_cancel]
    have hs : ∀ θ, Real.sin (φ θ) = ε * Real.sin (φ θ - j * π) := fun θ => by
      rw [hε, ← Real.sin_add_int_mul_pi, sub_add_cancel]
    have hcpos : ∀ θ ∈ Icc α β, 0 < Real.cos (φ θ - j * π) := fun θ hθ =>
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hin θ hθ).1], by linarith [(hin θ hθ).2]⟩
    have hdiv : ∀ θ ∈ Icc α β,
        argDiv (ℓ θ).im = if (j : ℝ) * π < φ θ then j else j - 1 := fun θ hθ => by
      have := hin θ hθ
      split_ifs with h
      · exact argDiv_eq h (by linarith [Real.pi_pos, this.2])
      · exact argDiv_eq (by push_cast; linarith [Real.pi_pos, this.1])
          (by push_cast; linarith [Real.pi_pos, not_lt.1 h])
    have hsign : ∀ θ ∈ Icc α β, ∀ ψ : ℝ, ψ = φ θ - j * π →
        (0 < Real.sin ψ ↔ (j : ℝ) * π < φ θ) ∧ (Real.sin ψ < 0 ↔ φ θ < (j : ℝ) * π) := by
      rintro θ hθ ψ rfl
      have := hin θ hθ
      rcases lt_trichotomy (φ θ) ((j : ℝ) * π) with h | h | h
      · have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := φ θ - j * π) (by linarith)
          (by linarith [Real.pi_pos, this.1, this.2])
        exact ⟨iff_of_false hneg.le.not_gt h.le.not_gt, iff_of_true hneg h⟩
      · simp [h]
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (x := φ θ - j * π) (by linarith)
          (by linarith [Real.pi_pos, this.1, this.2])
        exact ⟨iff_of_true hpos h, iff_of_false hpos.le.not_gt h.le.not_gt⟩
    rw [hdiv β hβ, hdiv α hα]
    rcases Int.even_or_odd j with hev | hod
    · have hε1 : ε = 1 := by rw [hε, hev.neg_one_zpow]
      have hzab : z b α < z a α := sub_pos.1 (by
        rw [hdz α hα, hc, hε1, one_mul]; exact mul_pos (hρ0 α) (hcpos α hα))
      have hA : ∀ θ ∈ Icc α β,
          ((slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ a <
            (slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ b ↔ (j : ℝ) * π < φ θ) := fun θ hθ => by
        rw [hslot θ hθ, hs, hc, hε1, one_mul, one_mul, (hsign θ hθ _ rfl).1]
        simp [(hcpos θ hθ).le.not_gt]
      simp only [sortTerm, hzab, hzab.le.not_gt, and_true, and_false, if_false, hother,
        hA α hα, hA β hβ]
      split_ifs <;> omega
    · have hε1 : ε = -1 := by rw [hε, hod.neg_one_zpow]
      have hzab : z a α < z b α := sub_neg.1 (by
        rw [hdz α hα, hc, hε1, neg_one_mul, mul_neg, neg_neg_iff_pos]
        exact mul_pos (hρ0 α) (hcpos α hα))
      have hA : ∀ θ ∈ Icc α β,
          ((slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ a <
            (slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ b ↔ ¬ (j : ℝ) * π < φ θ) := fun θ hθ => by
        rw [hslot θ hθ, hs, hc, hε1, neg_one_mul, neg_one_mul, neg_pos, neg_eq_zero,
          (hsign θ hθ _ rfl).2, neg_neg_iff_pos, not_lt]
        refine ⟨fun h => h.elim le_of_lt fun h' => not_lt.1 fun hlt => ?_, fun h =>
          h.lt_or_eq.imp id fun h' => ⟨by rw [h', sub_self, Real.sin_zero], hcpos θ hθ⟩⟩
        exact (((hsign θ hθ _ rfl).1).2 hlt).ne' h'.1
      simp only [sortTerm, hzab, hzab.le.not_gt, and_true, and_false, if_false, hother,
        hA α hα, hA β hβ]
      split_ifs <;> omega
  · -- the radii keep their order
    obtain ⟨j, hj⟩ : ∃ j : ℤ, φ α ∈ Ioo ((j : ℝ) * π) (j * π + π) := by
      obtain ⟨h1, h2⟩ := sub_toIocDiv_zsmul_mem_Ioc Real.pi_pos 0 (φ α)
      set j := toIocDiv Real.pi_pos 0 (φ α)
      rw [zsmul_eq_mul] at h1 h2
      refine ⟨j, by linarith, lt_of_le_of_ne (by linarith) fun h => hsin α hα ?_⟩
      rw [h, Real.sin_eq_zero_iff]
      exact ⟨j + 1, by push_cast; ring⟩
    have hin : ∀ θ ∈ Icc α β, φ θ ∈ Ioo ((j : ℝ) * π) (j * π + π) :=
      fun θ hθ => mem_Ioo_of_avoid hφc hj
        (fun t ht h => hsin t ht (by rw [h, Real.sin_eq_zero_iff]; exact ⟨j, rfl⟩))
        (fun t ht h => hsin t ht (by
          rw [h, Real.sin_eq_zero_iff]; exact ⟨j + 1, by push_cast; ring⟩)) hθ
    have hdiv : ∀ θ ∈ Icc α β, argDiv (ℓ θ).im = j := fun θ hθ =>
      argDiv_eq (hin θ hθ).1 (hin θ hθ).2.le
    have hA : ∀ θ ∈ Icc α β,
        ((slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ a <
          (slotPerm (fun c => r c θ) fun c => z c θ)⁻¹ b ↔ 0 < (-1 : ℝ) ^ j) := fun θ hθ => by
      have hpos : 0 < Real.sin (φ θ - j * π) := Real.sin_pos_of_pos_of_lt_pi
        (by linarith [(hin θ hθ).1]) (by linarith [(hin θ hθ).2])
      have hs : Real.sin (φ θ) = (-1) ^ j * Real.sin (φ θ - j * π) := by
        rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
      rw [hslot θ hθ, or_iff_left fun h => hsin θ hθ h.1, hs, mul_pos_iff_of_pos_right hpos]
    rw [hdiv β hβ, hdiv α hα]
    simp only [sortTerm, hother, hA α hα, hA β hβ]
    ring

/-- **Twice the exponent sum of a holonomy** is the number of passages of the arguments of the
differences over the ordered pairs of points through the multiples of `π`. -/
theorem two_mul_exponentSum_eq {α β : ℝ} {g : BraidGroup (m + 1)} (h : Holonomy r z α β g)
    {ℓ : Fin (m + 1) → Fin (m + 1) → ℝ → ℂ}
    (hℓ : ∀ a b, a ≠ b → ContinuousOn (ℓ a b) (Icc α β))
    (hexp : ∀ a b, a ≠ b → ∀ θ ∈ Icc α β,
      Complex.exp (ℓ a b θ) = pairDiff (fun c => r c θ) (fun c => z c θ) a b) :
    2 * Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) g) =
      ∑ p ∈ Finset.univ.offDiag,
        (argDiv (ℓ p.1 p.2 β).im - argDiv (ℓ p.1 p.2 α).im) := by
  induction h with
  | @piece α β hαβ hp =>
    rw [Finset.sum_congr rfl fun (p : Fin (m + 1) × Fin (m + 1))
      (hmem : p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag) =>
        argDiv_sub_argDiv hαβ hp (Finset.mem_offDiag.1 hmem).2.2
          (hℓ _ _ (Finset.mem_offDiag.1 hmem).2.2) (hexp _ _ (Finset.mem_offDiag.1 hmem).2.2)]
    have key : ∀ (r' z' w : Fin (m + 1) → ℝ),
        ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
          (sortTerm r' z' w p.1 p.2 + sortTerm r' z' w p.2 p.1) =
        2 * Multiplicative.toAdd
          (BraidGroup.exponentSum (m + 1) (sortBraid (w ∘ slotPerm r' z'))) := by
      intro r' z' w
      rw [exponentSum_sortBraid_slots]
      have hdiag : ∀ F : Fin (m + 1) × Fin (m + 1) → ℤ, (∀ a, F (a, a) = 0) →
          ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, F p = ∑ a, ∑ b, F (a, b) := by
        intro F hF
        rw [← Fintype.sum_prod_type]
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        obtain ⟨a, b⟩ := p
        obtain rfl : a = b := by simpa using hp
        exact hF a
      rw [hdiag _ fun a => by simp [sortTerm]]
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a b => sortTerm r' z' w b a)]
      ring
    rw [Finset.sum_sub_distrib, key, key, transportAt, transport,
      BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv]
    ring
  | @trans α β γ g g' h h' ih ih' =>
    rw [BraidGroup.toAdd_exponentSum_mul, mul_add,
      ih (fun a b hab => (hℓ a b hab).mono (Icc_subset_Icc le_rfl h'.le))
        (fun a b hab θ hθ => hexp a b hab θ ⟨hθ.1, hθ.2.trans h'.le⟩),
      ih' (fun a b hab => (hℓ a b hab).mono (Icc_subset_Icc h.le le_rfl))
        (fun a b hab θ hθ => hexp a b hab θ ⟨h.le.trans hθ.1, hθ.2⟩), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- An argument is the part in `(0, π]` and a multiple of `π`, and the part is the same for
arguments of one number. -/
theorem toIocMod_im_eq {u v : ℂ} (h : Complex.exp u = Complex.exp v) :
    toIocMod Real.pi_pos 0 u.im = toIocMod Real.pi_pos 0 v.im := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him : u.im = v.im + (2 * k) • π := by
    rw [hk, Complex.add_im, zsmul_eq_mul]
    simp
    ring
  rw [him, toIocMod_add_zsmul]

/-- **The exponent sum of the holonomy of a loop** is the winding number of the product of the
differences over the ordered pairs of points. -/
theorem logChange_prod_pairDiff {τ : Equiv.Perm (Fin (m + 1))}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * π)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * π)))
    (hinj : ∀ θ ∈ Icc 0 (2 * π), ∀ a b, a ≠ b → r a θ ≠ r b θ ∨ z a θ ≠ z b θ)
    (hτr : ∀ a, r a (2 * π) = r (τ a) 0) (hτz : ∀ a, z a (2 * π) = z (τ a) 0)
    {g : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * π) g) :
    Complex.logChange (fun s : unitInterval => ∏ p ∈ Finset.univ.offDiag,
        pairDiff (fun c => r c (2 * π * s)) (fun c => z c (2 * π * s)) p.1 p.2) =
      ((Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) g) : ℤ) : ℂ) *
        (2 * π * Complex.I) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have htime : ∀ s : unitInterval, 2 * π * (s : ℝ) ∈ Icc 0 (2 * π) := fun s =>
    ⟨mul_nonneg hpi.le s.2.1, mul_le_of_le_one_right hpi.le s.2.2⟩
  set w : Fin (m + 1) → Fin (m + 1) → unitInterval → ℂ := fun a b s =>
    pairDiff (fun c => r c (2 * π * s)) (fun c => z c (2 * π * s)) a b with hw
  have hcont : ∀ a b, Continuous (w a b) := fun a b => by
    have hc : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 (2 * π)) →
        Continuous fun s : unitInterval => f (2 * π * s) := fun f hf =>
      hf.comp_continuous (continuous_const.mul continuous_subtype_val) htime
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((hc _ (hz a)).sub (hc _ (hz b))).prodMk ((hc _ (hr a)).sub (hc _ (hr b))))
  have hne : ∀ a b, a ≠ b → ∀ s, w a b s ≠ 0 := fun a b hab s h => by
    rcases hinj _ (htime s) a b hab with h' | h'
    · exact h' (sub_eq_zero.1 (congrArg Complex.im h))
    · exact h' (sub_eq_zero.1 (congrArg Complex.re h))
  choose l hlc hle using fun a b (hab : a ≠ b) =>
    Complex.exists_continuous_log_of_ne_zero (hcont a b) (hne a b hab)
  set ℓ : Fin (m + 1) → Fin (m + 1) → ℝ → ℂ := fun a b θ =>
    if hab : a ≠ b then l a b hab (projIcc (0 : ℝ) 1 zero_le_one (θ / (2 * π))) else 0 with hℓ
  have hℓc : ∀ a b, a ≠ b → ContinuousOn (ℓ a b) (Icc 0 (2 * π)) := fun a b hab => by
    simp only [hℓ, dif_pos hab]
    exact ((hlc a b hab).comp (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn
  have hℓe : ∀ a b, a ≠ b → ∀ θ ∈ Icc 0 (2 * π),
      Complex.exp (ℓ a b θ) = pairDiff (fun c => r c θ) (fun c => z c θ) a b := by
    intro a b hab θ hθ
    have hmem : θ / (2 * π) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hθ.1 hpi.le, (div_le_one hpi).2 hθ.2⟩
    simp only [hℓ, dif_pos hab, hle, hw, projIcc_of_mem _ hmem, mul_div_cancel₀ _ hpi.ne']
  have hcount := two_mul_exponentSum_eq hg hℓc hℓe
  have hlog : Complex.logChange (fun s : unitInterval => ∏ p ∈ Finset.univ.offDiag,
        w p.1 p.2 s) = ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
        (ℓ p.1 p.2 (2 * π) - ℓ p.1 p.2 0) := by
    rw [Complex.logChange_prod _ _ (fun p _ => hcont p.1 p.2)
      fun p hp => hne p.1 p.2 (Finset.mem_offDiag.1 hp).2.2]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hab := (Finset.mem_offDiag.1 hp).2.2
    rw [Complex.logChange_eq (hlc _ _ hab) (hle _ _ hab)]
    simp only [hℓ, dif_pos hab, div_self hpi.ne', zero_div, projIcc_left, projIcc_right]
    rfl
  rw [hlog]
  -- the differences at the end are those at the start, renumbered
  have hend : ∀ a b, a ≠ b →
      Complex.exp (ℓ a b (2 * π)) = Complex.exp (ℓ (τ a) (τ b) 0) := fun a b hab => by
    rw [hℓe a b hab _ ⟨hpi.le, le_rfl⟩,
      hℓe _ _ (τ.injective.ne hab) _ ⟨le_rfl, hpi.le⟩]
    simp [pairDiff, hτr, hτz]
  have hperm : ∀ F : Fin (m + 1) × Fin (m + 1) → ℝ,
      ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, F (τ p.1, τ p.2) =
        ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, F p :=
    fun F => Finset.sum_equiv (τ.prodCongr τ) (fun p => by simp) fun p _ => rfl
  apply Complex.ext
  · rw [Complex.re_sum]
    have hre : ∀ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
        (ℓ p.1 p.2 (2 * π) - ℓ p.1 p.2 0).re =
          (ℓ (τ p.1) (τ p.2) 0).re - (ℓ p.1 p.2 0).re := fun p hp => by
      have h := congrArg (‖·‖) (hend _ _ (Finset.mem_offDiag.1 hp).2.2)
      simp only [Complex.norm_exp] at h
      rw [Complex.sub_re, Real.exp_injective h]
    rw [Finset.sum_congr rfl hre, Finset.sum_sub_distrib, hperm fun p => (ℓ p.1 p.2 0).re]
    simp
  · rw [Complex.im_sum]
    have him : ∀ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
        (ℓ p.1 p.2 (2 * π) - ℓ p.1 p.2 0).im =
          ((argDiv (ℓ p.1 p.2 (2 * π)).im - argDiv (ℓ p.1 p.2 0).im : ℤ) : ℝ) * π +
            (toIocMod Real.pi_pos 0 (ℓ (τ p.1) (τ p.2) 0).im -
              toIocMod Real.pi_pos 0 (ℓ p.1 p.2 0).im) := fun p hp => by
      rw [← toIocMod_im_eq (hend _ _ (Finset.mem_offDiag.1 hp).2.2), Complex.sub_im, argDiv,
        argDiv, toIocMod, toIocMod, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl him, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hperm fun p => toIocMod Real.pi_pos 0 (ℓ p.1 p.2 0).im, sub_self, add_zero,
      ← Finset.sum_mul, ← Int.cast_sum, ← hcount]
    simp
    ring

end SkeinStructure.PlaneCurve
