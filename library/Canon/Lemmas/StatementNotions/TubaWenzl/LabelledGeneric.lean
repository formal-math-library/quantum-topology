/-
The parameters of a category labelled by all Young diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledChains
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledMarks
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericParameters
import Canon.Lemmas.StatementNotions.TubaWenzl.HasParameters

/-!
# Categories labelled by all Young diagrams have generic parameters

* `StatementNotions.isGeneric_iff`: parameters are generic exactly when no quantum integer `[j]`,
  `j ≠ 0`, and no shifted quantum integer `[y + j]` vanishes.
* `StatementNotions.IsGeneric.neg`: the parameters `-q`, `-r`, `d` are generic with `q`, `r`, `d`.
* `StatementNotions.exists_isGeneric`: a category labelled by all diagrams has the eigenvalues and
  the self-duality scalar of generic parameters, by the first columns and rows of all lengths.
-/

namespace StatementNotions

open TubaWenzl CategoryTheory

section Parameters

variable {k : Type*} [Field k] (P : Param k)

/-- The difference of two contents is a quantum integer, up to a power of `q`. -/
theorem content_sub_content (a b : ℤ) :
    P.content a - P.content b = (P.q : k) ^ (a + b) * P.qz (a - b) := by
  have ha := zpow_ne_zero a P.q.ne_zero
  have hb := zpow_ne_zero b P.q.ne_zero
  have ea := P.eta_mul_qz a
  have eb := P.eta_mul_qz b
  rw [zpow_neg] at ea eb
  rw [P.content_eq, P.content_eq, sub_eq_add_neg a b, P.qz_add, P.qz_neg, neg_neg,
    zpow_add₀ P.q.ne_zero]
  field_simp at ea eb
  linear_combination (P.q : k) ^ a * P.qz a * eb - (P.q : k) ^ b * P.qz b * ea

/-- The difference of the step back along a content and a content is a shifted quantum integer,
up to a factor. -/
theorem conj_content_sub_content (a b : ℤ) :
    P.conj (P.content a) - P.content b =
      -((P.r : k)⁻¹ * (P.q : k) ^ (b - a) * P.shifted (a + b)) := by
  have ha := zpow_ne_zero a P.q.ne_zero
  have hb := zpow_ne_zero b P.q.ne_zero
  have hr := P.r.ne_zero
  have ea := P.eta_mul_shifted a
  have eb := P.eta_mul_qz b
  rw [zpow_neg] at ea eb
  rw [P.conj_content_shifted, P.content_eq, P.shifted_add, zpow_sub₀ P.q.ne_zero, zpow_neg]
  field_simp at ea eb ⊢
  linear_combination (P.q : k) ^ b * P.qz b * ea - (P.q : k) ^ a * P.r * P.shifted a * eb

variable {P}

/-- **Generic parameters** are those for which no quantum integer but `[0]` and no shifted quantum
integer vanishes. -/
theorem isGeneric_iff :
    IsGeneric P ↔ (∀ j, j ≠ 0 → P.qz j ≠ 0) ∧ ∀ j, P.shifted j ≠ 0 := by
  have hq := fun j : ℤ => zpow_ne_zero j P.q.ne_zero
  refine ⟨fun h => ⟨fun j hj h0 => hj (h.content_injective ?_), fun j h0 =>
    h.conj_content_ne 0 j ?_⟩, fun h => ⟨fun a b e => ?_, fun a b e => ?_⟩⟩
  · rw [← sub_eq_zero, content_sub_content, sub_zero, h0, mul_zero]
  · rw [← sub_eq_zero, conj_content_sub_content, zero_add, h0, mul_zero, neg_zero]
  · rw [← sub_eq_zero, content_sub_content, mul_eq_zero] at e
    exact sub_eq_zero.1 (not_not.1 fun hab => h.1 _ hab (e.resolve_left (hq _)))
  · rw [← sub_eq_zero, conj_content_sub_content, neg_eq_zero, mul_eq_zero] at e
    exact h.2 _ (e.resolve_left (mul_ne_zero (inv_ne_zero P.r.ne_zero) (hq _)))

/-- The negated parameters have the negated contents. -/
theorem neg_content (c : ℤ) : P.neg.content c = -P.content c := by
  have h1 : Function.Semiconj Neg.neg P.right P.neg.right := fun u => by
    simp only [Param.right, Param.neg_q, Units.val_neg]
    ring
  have h2 : Function.Semiconj Neg.neg P.below P.neg.below := fun u => by
    simp only [Param.below, Param.neg_q, Units.val_neg, inv_neg, neg_sq]
    ring
  rcases c with n | n
  · have h := h1.iterate_right n 0
    rw [neg_zero] at h
    exact h.symm
  · have h := h2.iterate_right (n + 1) 0
    rw [neg_zero] at h
    exact h.symm

/-- The negated parameters are generic. -/
theorem IsGeneric.neg (h : IsGeneric P) : IsGeneric P.neg where
  content_injective a b e := h.content_injective (neg_injective (by
    rw [← neg_content, ← neg_content, e]))
  conj_content_ne a b e := h.conj_content_ne a b (neg_injective (by
    rw [← neg_content b, ← e, neg_content]
    simp only [Param.conj, Param.eta_neg, Param.neg_r, Param.neg_d, Units.val_neg, inv_neg,
      neg_mul_neg]
    rw [← neg_div]
    ring))

end Parameters

universe w v u

/-- **A category labelled by all Young diagrams has generic parameters.** -/
theorem exists_isGeneric {A : Type w} [Ring A] {B : Set A}
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    (hX : IsBoxRuleLabelling Set.univ X) :
    ∃ (P : Param ℂ) (γ : ℂ), IsGeneric P ∧ (γ = 1 ∨ γ = Complex.I) ∧ HasParameters X P γ := by
  have := 𝒞.isTensor.toIsMultitensor
  have hm : ∀ μ : YoungDiagram, μ ∈ (Set.univ : Set YoungDiagram) := Set.mem_univ
  obtain ⟨P, γ, p, T, hγ, hq, hT, -, -, he, hd⟩ :=
    exists_parameters (k := ℂ) hX (hm _) (hm _) (Or.inl ⟨hm _, hm _, hm _⟩)
  have hlab : T.IsLabelled p γ Set.univ :=
    ⟨hX, .of_le fun _ _ _ _ => hm _, hT, fun h => by simp [h] at hγ, hq, he⟩
  obtain ⟨hcol, hrow⟩ := hlab.hasChain (hm _) (hm _) (Or.inl ⟨hm _, hm _, hm _⟩)
    (fun _ _ => hm _) fun _ _ => hm _
  have h2 := P.qz_two_ne_zero_of_sq_ne hq
  obtain ⟨R₃, -⟩ := hrow 3 (by norm_num) (hm _) (Or.inl le_rfl)
  have h1 := P.shifted_one_ne R₃ le_rfl h2
  have hC : ∀ n : ℕ, 1 ≤ n → P.qz (n + 1) ≠ 0 ∧ P.shifted (1 - n) ≠ 0 := fun n hn => by
    obtain ⟨C, -⟩ := hcol (n + 1) (by omega) (hm _) (Or.inr h1)
    exact C.ne_zero_below h2 h1 hn n.lt_succ_self
  have h1' : P.transpose.shifted 1 ≠ 0 := by
    rw [P.transpose_shifted]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by simpa using (hC 2 one_le_two).2)
  have hR : ∀ n : ℕ, 1 ≤ n → P.shifted (n - 1) ≠ 0 := fun n hn => by
    obtain ⟨R, -⟩ := hrow (n + 1) (by omega) (hm _) (Or.inr h1')
    have h := (R.ne_zero_below (P.qz_transpose_ne h2) h1' hn n.lt_succ_self).2
    rw [P.transpose_shifted, neg_sub] at h
    exact right_ne_zero_of_mul h
  have hz : ∀ n : ℕ, P.qz (n + 1) ≠ 0 := fun n => by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (hC n hn).1
  have hP : IsGeneric P := by
    refine isGeneric_iff.2 ⟨fun j hj => ?_, fun j => ?_⟩
    · rcases lt_or_gt_of_ne hj with h | h
      · rw [← neg_neg j, P.qz_neg, neg_ne_zero]
        convert hz (-j - 1).toNat using 2
        omega
      · convert hz (j - 1).toNat using 2
        omega
    · rcases le_total j 0 with h | h
      · convert (hC (1 - j).toNat (by omega)).2 using 2
        omega
      · convert hR (j + 1).toNat (by omega) using 2
        omega
  obtain ⟨s, hs, hsγ⟩ := exists_normalised_sign hγ
  rcases hs with rfl | rfl
  · rw [one_mul] at hsγ
    exact ⟨P, γ, hP, hsγ, he, hd⟩
  · rw [neg_one_mul] at hsγ
    refine ⟨P.neg, -γ, hP.neg, hsγ, ?_, ?_⟩
    · convert he using 1 <;> simp [inv_neg]
    · rwa [neg_sq]

end StatementNotions
