import Canon.Lemmas.Quantum.NLTS.Expander.SpectralPlane
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# A uniform Kazhdan constant for the special linear groups of degree three over prime fields

The elementary matrices `1 ± E_{ij}` of `SL(3, ZMod p)` move every mean-zero function by a fixed
proportion of its norm, uniformly in the prime `p`: almost invariance under them spreads to every
transvection by the finite relative property (T), and every matrix is a product of boundedly many
transvections.
-/

namespace NLTS.Expander

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

/-- The special linear group of degree three over the integers modulo `p`. -/
abbrev SL₃ (p : ℕ) := Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

/-- The elementary matrix with an off-diagonal entry, as an element of the special linear group;
on the diagonal it is the identity. -/
def elementary (i j : Fin 3) (t : ZMod p) : SL₃ p :=
  if h : i ≠ j then SpecialLinearGroup.transvection h t else 1

omit [Fact p.Prime] in
lemma elementary_coe {i j : Fin 3} (h : i ≠ j) (t : ZMod p) :
    (elementary i j t : Matrix (Fin 3) (Fin 3) (ZMod p)) = Matrix.transvection i j t := by
  simp only [elementary, dif_pos h]
  rfl

lemma elementary_add {i j : Fin 3} (s t : ZMod p) :
    elementary i j (s + t) = elementary i j s * elementary i j t := by
  by_cases h : i ≠ j
  · simp only [elementary, dif_pos h, SpecialLinearGroup.transvection_add]
  · simp [elementary, dif_neg h]

lemma elementary_zero (i j : Fin 3) : elementary i j (0 : ZMod p) = 1 := by
  by_cases h : i ≠ j <;> simp [elementary, h]

/-- The plane of translations in the column of index `k`. -/
def plane (i j k : Fin 3) (u : ZMod p × ZMod p) : SL₃ p :=
  elementary i k u.1 * elementary j k u.2

lemma plane_add {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k)
    (u v : ZMod p × ZMod p) : plane i j k (u + v) = plane i j k u * plane i j k v := by
  apply Subtype.ext
  simp [plane, elementary_coe hik, elementary_coe hjk, Matrix.transvection, Matrix.single_add,
    mul_add, add_mul, single_mul_single_of_ne _ _ _ _ hik.symm,
    single_mul_single_of_ne _ _ _ _ hjk.symm]
  abel

lemma shear_plane {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : ZMod p)
    (u : ZMod p × ZMod p) :
    elementary j i c * plane i j k u = plane i j k (u.1, u.2 + c * u.1) * elementary j i c ∧
      elementary i j c * plane i j k u = plane i j k (u.1 + c * u.2, u.2) * elementary i j c := by
  constructor <;>
  · apply Subtype.ext
    simp [plane, elementary_coe hij, elementary_coe hij.symm, elementary_coe hik,
      elementary_coe hjk, Matrix.transvection, Matrix.single_add, mul_add, add_mul,
      single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hjk.symm,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm]
    abel

/-- If every elementary generator moves a function little, so does every transvection. -/
lemma moveSq_elementary_le (f : (SL₃ p) → ℂ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h : ∀ i j : Fin 3, ∀ c : ZMod p, c = 1 ∨ c = -1 →
      moveSq (elementary i j c) f ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (i j : Fin 3) (t : ZMod p) :
    moveSq (elementary i j t) f ≤ 88 * ε * ∑ x, ‖f x‖ ^ 2 := by
  by_cases hij : i = j
  · simp only [elementary, hij, ne_eq, not_true_eq_false, dite_false, moveSq, one_mul, sub_self,
      norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  obtain ⟨k, hjk, hki⟩ : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by revert i j; decide
  have e₁ : elementary i j t = plane i k j (t, 0) := by simp [plane, elementary_zero]
  rw [e₁]
  refine moveSq_plane_le (plane i k j) (plane_add hij hki) (k₁ := elementary k i (-1))
    (k₁' := elementary k i 1) (k₂ := elementary i k (-1)) (k₂' := elementary i k 1)
    (fun u ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_) hε hε₁ ?_ (t, 0)
  · simpa [sub_eq_add_neg] using (shear_plane hjk hij hki (-1) u).1
  · simpa using (shear_plane hjk hij hki 1 u).1
  · simpa [sub_eq_add_neg] using (shear_plane hjk hij hki (-1) u).2
  · simpa using (shear_plane hjk hij hki 1 u).2
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    refine ⟨h _ _ _ (Or.inr rfl), h _ _ _ (Or.inl rfl), h _ _ _ (Or.inr rfl), h _ _ _ (Or.inl rfl),
      ?_, ?_⟩
    · simpa [plane, elementary_zero] using h i j 1 (Or.inl rfl)
    · simpa [plane, elementary_zero] using h k j 1 (Or.inl rfl)

lemma elementary_mul_apply {i j : Fin 3} (h : i ≠ j) (t : ZMod p) (g : SL₃ p) (a b : Fin 3) :
    (elementary i j t * g).1 a b = if a = i then g.1 a b + t * g.1 j b else g.1 a b := by
  rw [SpecialLinearGroup.coe_mul, elementary_coe h]
  split_ifs with ha
  · subst ha; exact transvection_mul_apply_same a j b t g.1
  · exact transvection_mul_apply_of_ne i j a b ha t g.1

lemma mul_elementary_apply {i j : Fin 3} (h : i ≠ j) (t : ZMod p) (g : SL₃ p) (a b : Fin 3) :
    (g * elementary i j t).1 a b = if b = j then g.1 a b + t * g.1 a i else g.1 a b := by
  rw [SpecialLinearGroup.coe_mul, elementary_coe h]
  split_ifs with hb
  · subst hb; exact mul_transvection_apply_same i b a t g.1
  · exact mul_transvection_apply_of_ne i j a b hb t g.1

/-- A sub-additive size that is small on transvections is small on the whole group, with a
constant independent of the prime. -/
lemma size_le_of_elementary (μ : (SL₃ p) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hone : μ 1 ≤ δ) (hmul : ∀ g h, μ (g * h) ≤ 2 * μ g + 2 * μ h)
    (htv : ∀ i j t, μ (elementary i j t) ≤ δ) (g : SL₃ p) : μ g ≤ 4 ^ 11 * δ := by
  have mono : ∀ (n : ℕ) (g : SL₃ p), μ g ≤ 4 ^ n * δ → μ g ≤ 4 ^ (n + 1) * δ := fun n g h ↦
    h.trans (by gcongr <;> norm_num)
  have left : ∀ (n : ℕ) (g : SL₃ p) i j t,
      μ (elementary i j t * g) ≤ 4 ^ n * δ → μ g ≤ 4 ^ (n + 1) * δ := fun n g i j t h ↦ by
    have e := hmul (elementary i j (-t)) (elementary i j t * g)
    rw [← mul_assoc, ← elementary_add, neg_add_cancel, elementary_zero, one_mul] at e
    have : δ ≤ 4 ^ n * δ := le_mul_of_one_le_left hδ (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith [htv i j (-t)]
  have right : ∀ (n : ℕ) (g : SL₃ p) i j t,
      μ (g * elementary i j t) ≤ 4 ^ n * δ → μ g ≤ 4 ^ (n + 1) * δ := fun n g i j t h ↦ by
    have e := hmul (g * elementary i j t) (elementary i j (-t))
    rw [mul_assoc, ← elementary_add, add_neg_cancel, elementary_zero, mul_one] at e
    have : δ ≤ 4 ^ n * δ := le_mul_of_one_le_left hδ (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith [htv i j (-t)]
  -- Elimination, from the last stage back to the first.
  have s₁ : ∀ g : SL₃ p, g.1 0 0 = 1 → g.1 1 0 = 0 → g.1 2 0 = 0 → g.1 0 1 = 0 → g.1 0 2 = 0 →
      g.1 1 1 = 1 → μ g ≤ 4 ^ 2 * δ := by
    intro g h00 h10 h20 h01 h02 h11
    refine left 1 g 2 1 (-g.1 2 1) (right 0 _ 1 2 (-g.1 1 2) ?_)
    rw [pow_zero, one_mul]
    suffices h : elementary 2 1 (-g.1 2 1) * g * elementary 1 2 (-g.1 1 2) = 1 by rwa [h]
    set g' := elementary 2 1 (-g.1 2 1) * g with hg'
    have hdet : g'.1.det = 1 := g'.2
    rw [det_fin_three] at hdet
    simp [hg', elementary_mul_apply, h00, h10, h20, h01, h02, h11] at hdet
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hg', mul_elementary_apply, elementary_mul_apply, h00, h10, h20, h01, h02, h11]
    linear_combination hdet
  have s₂ : ∀ g : SL₃ p, g.1 0 0 = 1 → g.1 1 0 = 0 → g.1 2 0 = 0 → g.1 0 1 = 0 → g.1 0 2 = 0 →
      g.1 2 1 ≠ 0 → μ g ≤ 4 ^ 3 * δ := by
    intro g h00 h10 h20 h01 h02 h21
    refine left 2 g 1 2 ((1 - g.1 1 1) / g.1 2 1) (s₁ _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp [elementary_mul_apply, h00, h10, h20, h01, h02, h21]
  have s₃ : ∀ g : SL₃ p, g.1 0 0 = 1 → g.1 1 0 = 0 → g.1 2 0 = 0 → g.1 0 1 = 0 → g.1 0 2 = 0 →
      μ g ≤ 4 ^ 4 * δ := by
    intro g h00 h10 h20 h01 h02
    by_cases h21 : g.1 2 1 = 0
    · have h11 : g.1 1 1 ≠ 0 := fun h ↦ by
        have hdet : g.1.det = 1 := g.2
        rw [det_fin_three] at hdet
        simp [h00, h10, h20, h01, h02, h, h21] at hdet
      refine left 3 g 2 1 1 (s₂ _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        simp [elementary_mul_apply, h00, h10, h20, h01, h02, h21, h11]
    · exact mono 3 g (s₂ g h00 h10 h20 h01 h02 h21)
  have s₄ : ∀ g : SL₃ p, g.1 0 0 = 1 → μ g ≤ 4 ^ 8 * δ := by
    intro g h00
    refine left 7 g 1 0 (-g.1 1 0) (left 6 _ 2 0 (-g.1 2 0)
      (right 5 _ 0 1 (-g.1 0 1) (right 4 _ 0 2 (-g.1 0 2) (s₃ _ ?_ ?_ ?_ ?_ ?_)))) <;>
      simp [mul_elementary_apply, elementary_mul_apply, h00]
  have s₅ : ∀ g : SL₃ p, g.1 1 0 ≠ 0 → μ g ≤ 4 ^ 9 * δ := fun g h10 ↦
    left 8 g 0 1 ((1 - g.1 0 0) / g.1 1 0) (s₄ _ (by simp [elementary_mul_apply, h10]))
  refine mono 10 g ?_
  by_cases h10 : g.1 1 0 = 0
  · by_cases h00 : g.1 0 0 = 0
    · have h20 : g.1 2 0 ≠ 0 := fun h ↦ by
        have hdet : g.1.det = 1 := g.2
        rw [det_fin_three] at hdet
        simp [h00, h10, h] at hdet
      exact left 9 g 1 2 1 (s₅ _ (by simp [elementary_mul_apply, h10, h20]))
    · exact left 9 g 1 0 1 (s₅ _ (by simp [elementary_mul_apply, h10, h00]))
  · exact mono 9 g (s₅ g h10)

/-- The average squared displacement of a mean-zero function is twice its squared norm. -/
lemma sum_moveSq {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (hf : ∑ x, f x = 0) :
    ∑ g : G, ∑ x, (f (g * x) - f x) ^ 2 = 2 * Fintype.card G * ∑ x, f x ^ 2 := by
  rw [sum_comm]
  have e₁ : ∀ x : G, ∑ g, f (g * x) ^ 2 = ∑ y, f y ^ 2 := fun x ↦
    Equiv.sum_comp (Equiv.mulRight x) fun y ↦ f y ^ 2
  have e₂ : ∀ x : G, ∑ g, f (g * x) = 0 := fun x ↦
    (Equiv.sum_comp (Equiv.mulRight x) f).trans hf
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, e₁, e₂, sum_const,
    card_univ, nsmul_eq_mul]
  ring

/-- **Kazhdan bound.** One of the elementary generators of `SL(3, ZMod p)` moves a given mean-zero
function by a proportion of its norm that does not depend on the prime. -/
theorem exists_elementary_gap : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (p : ℕ) [Fact p.Prime]
    (f : (SL₃ p) → ℝ), ∑ x, f x = 0 → ∃ i j : Fin 3, ∃ b : Bool,
      κ * ∑ x, f x ^ 2 ≤ ∑ x, (f (elementary i j (if b then 1 else -1) * x) - f x) ^ 2 := by
  set K : ℝ := 4 ^ 11 * 88 with hK
  refine ⟨K⁻¹ ^ 2, by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_), ?_⟩
  · norm_num [hK]
  intro p _ f hf
  by_contra! hcon
  have hsmall : ∀ i j : Fin 3, ∀ c : ZMod p, c = 1 ∨ c = -1 →
      moveSq (elementary i j c) (fun x ↦ (f x : ℂ)) ≤
        K⁻¹ ^ 2 * ∑ x, ‖(f x : ℂ)‖ ^ 2 := by
    intro i j c hc
    have hb : ∀ b : Bool, moveSq (elementary i j (if b then 1 else -1 : ZMod p))
        (fun x ↦ (f x : ℂ)) ≤ K⁻¹ ^ 2 * ∑ x, ‖(f x : ℂ)‖ ^ 2 := fun b ↦ by
      simpa [moveSq, ← Complex.ofReal_sub] using (hcon i j b).le
    rcases hc with rfl | rfl
    · simpa using hb true
    · simpa using hb false
  have hε₁ : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num [hK])
  have hall : ∀ g : SL₃ p, ∑ x, (f (g * x) - f x) ^ 2 ≤ ∑ x, f x ^ 2 := by
    intro g
    have h := size_le_of_elementary (fun g ↦ moveSq g fun x ↦ (f x : ℂ))
      (δ := 88 * K⁻¹ * ∑ x, ‖(f x : ℂ)‖ ^ 2) (by positivity)
      (by simpa [moveSq] using mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ sq_nonneg (f x)))
      (fun g h ↦ moveSq_mul_le g h _)
      (moveSq_elementary_le _ (by positivity) hε₁ hsmall) g
    have e : (4 : ℝ) ^ 11 * (88 * K⁻¹) = 1 := by
      rw [← mul_assoc, ← hK, mul_inv_cancel₀ (by norm_num [hK])]
    rw [← mul_assoc, e, one_mul] at h
    simpa [moveSq, ← Complex.ofReal_sub] using h
  have hsum := sum_le_sum fun g (_ : g ∈ (univ : Finset (SL₃ p))) ↦ hall g
  rw [sum_moveSq f hf, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hpos : 0 < ∑ x, f x ^ 2 := by
    refine lt_of_not_ge fun h ↦ ?_
    have h0 : ∑ x, f x ^ 2 = 0 := le_antisymm h (sum_nonneg fun x _ ↦ sq_nonneg (f x))
    have := hcon 0 1 true
    rw [h0, mul_zero] at this
    have hz : ∀ x, f x = 0 := fun x ↦
      pow_eq_zero_iff two_ne_zero |>.1 <|
        (sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg (f x)).1 h0 x (mem_univ x)
    simp [hz] at this
  have hc : (0 : ℝ) < Fintype.card (SL₃ p) := by exact_mod_cast Fintype.card_pos
  nlinarith [mul_pos hc hpos]

end NLTS.Expander
