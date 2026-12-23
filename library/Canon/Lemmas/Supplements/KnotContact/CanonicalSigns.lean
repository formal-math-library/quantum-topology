/-
Signs of closed discs: there is at most one, and it fixes the number of equations.
-/
import Canon.KnotContact.DiscOrientation
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.KnotContact.PositiveForms

/-!
# Signs of closed discs

An operator that is closed up has at most one sign, and then its equations are as many as the index
demands.  So a disc has at most one sign, and a disc with a sign is rigid.

## Main results

* `Supplements.HasCanonicalSign.unique`, `Supplements.HasCanonicalSign.index_add`
* `Supplements.hasSign_unique`, `Supplements.isRigid_of_hasSign`
-/

open KnotContact Set

namespace Supplements

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K} {A C : EndOperator}
  {m : ℕ} {φ : Fin m → ℂ → Vec} {s s' : ℤˣ}

/-- A closed disc has one sign only. -/
theorem HasCanonicalSign.unique (h : HasCanonicalSign J c C A φ s)
    (h' : HasCanonicalSign J c C A φ s') : s = s' := by
  obtain ⟨R, ⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩ := (h.and h').exists
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
  obtain ⟨⟨Φ, hΦ⟩, h1⟩ := h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  exact Units.ext ((h1 Φ hΦ).eq_sign ((h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩).2 Φ hΦ))

/-- The equations of a closed disc with a sign. -/
theorem HasCanonicalSign.index_add (h : HasCanonicalSign J c C A φ s) :
    C.index + A.index = m + 4 := by
  obtain ⟨R, ε₀, hε₀, h⟩ := h.exists
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 hε₀
  obtain ⟨⟨Φ, hΦ⟩, h⟩ := h ε hε
  have e := (h Φ hΦ).index_eq s.ne_zero
  simp only [SingularInstanton.Border.n, SingularInstanton.Border.m] at e
  omega

variable {D : ConeDisc K J} {cap : ∀ c : ReebChord K, CappingOperator J c}

/-- **A disc has at most one sign.** -/
theorem hasSign_unique (h : D.HasSign cap s) (h' : D.HasSign cap s') : s = s' := by
  obtain ⟨⟨Q, hQ⟩, ⟨C, hC⟩, h⟩ := h
  choose P hP using fun c => (cap c).exists_isPositive
  obtain ⟨τ, h1, ε₁, hε₁, h2⟩ := h Q hQ P hP C hC
  obtain ⟨τ', h1', ε₂, hε₂, h2'⟩ := h'.2.2 Q hQ P hP C hC
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
  have h3 := (h2 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).unique
    (h2' ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩)
  rw [h1.unique h1'] at h3
  exact mul_left_cancel h3

/-- **Only a rigid disc has a sign.** -/
theorem isRigid_of_hasSign (h : D.HasSign cap s) : D.IsRigid := by
  obtain ⟨⟨Q, hQ⟩, ⟨C, hC⟩, h⟩ := h
  choose P hP using fun c => (cap c).exists_isPositive
  obtain ⟨τ, h1, ε₀, hε₀, h2⟩ := h Q hQ P hP C hC
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 hε₀
  have e := h1.index_add
  have e' := (h2 ε hε).index_add
  simp only [EndOperator.index, endOperator, ConeDisc.cappedForms, List.length_append,
    List.length_ofFn, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    at e e'
  unfold ConeDisc.IsRigid
  omega

end Supplements
