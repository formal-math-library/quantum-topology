/-
Decorations of lists of slices between rows of free strings: the distinguished string cannot be
closed.
-/
import Canon.Lemmas.PlanarAlgebra.StringErasure.Decoration
import Mathlib.Data.Finset.Max

/-!
# Decorations without a distinguished string

Time grows strictly along the distinguished string, so it cannot close up.  Hence a decoration
that starts and ends with rows of free strings has no turn at all, and erasing the distinguished
string leaves the list of slices as it is.  A decoration of a list of slices that fits on the
first strings of the rows restricts to these strings.

## Main statements

* `PlanarAlgebraB.Erase.Erasure.strip`: the restriction of a decoration to the strings that the
  list of slices fits on.
* `PlanarAlgebraB.Erase.Erasure.eq_of_free`: between rows of free strings nothing is erased.
-/

universe u

namespace PlanarAlgebraB.Erase

variable {L : ℕ → Type u}

/-- `DnClosed ρ`: every piece of the distinguished string going down through the row `ρ` is
followed, later, by a piece going up through it: the string does not stay below the row. -/
def DnClosed (ρ : List Mark) : Prop :=
  ∀ t, Mark.dn t ∈ ρ → ∃ t', t < t' ∧ Mark.up t' ∈ ρ

/-- `UpClosed ρ`: every piece of the distinguished string going up through the row `ρ` is
followed, later, by a piece going down through it: the string does not stay above the row. -/
def UpClosed (ρ : List Mark) : Prop :=
  ∀ t, Mark.up t ∈ ρ → ∃ t', t < t' ∧ Mark.dn t' ∈ ρ

/-- If the distinguished string does not stay below a row, it does not stay below the row
above. -/
theorem DnClosed.of_adv {ρ ρ' : List Mark} (hS : DnClosed ρ') (h : RowAdv ρ ρ') : DnClosed ρ := by
  intro t ht
  obtain ⟨t₁, h1, h2⟩ := h.exists_dn_of_mem ht
  obtain ⟨t₂, h3, h4⟩ := hS t₁ h1
  obtain ⟨t₃, h5, h6⟩ := h.exists_up_of_mem h4
  exact ⟨t₃, by linarith, h5⟩

/-- If the distinguished string does not stay above a row, it does not stay above the row
below. -/
theorem UpClosed.adv {ρ ρ' : List Mark} (hS : UpClosed ρ) (h : RowAdv ρ ρ') : UpClosed ρ' := by
  intro t ht
  obtain ⟨t₁, h1, h2⟩ := h.exists_up_of_mem ht
  obtain ⟨t₂, h3, h4⟩ := hS t₁ h1
  obtain ⟨t₃, h5, h6⟩ := h.exists_dn_of_mem h4
  exact ⟨t₃, by linarith, h5⟩

/-- A row of free strings has no piece of the distinguished string. -/
theorem not_mem_of_nmarked {ρ : List Mark} (h : nmarked ρ = 0) {m : Mark} (hm : m ∈ ρ) :
    m = Mark.free := by
  rw [eq_replicate_of_nmarked_eq_zero h] at hm
  exact List.eq_of_mem_replicate hm

/-- The distinguished string does not stay below a row of free strings. -/
theorem dnClosed_of_nmarked {ρ : List Mark} (h : nmarked ρ = 0) : DnClosed ρ :=
  fun _ ht => Mark.noConfusion (not_mem_of_nmarked h ht)

/-- The distinguished string does not stay above a row of free strings. -/
theorem upClosed_of_nmarked {ρ : List Mark} (h : nmarked ρ = 0) : UpClosed ρ :=
  fun _ ht => Mark.noConfusion (not_mem_of_nmarked h ht)

/-- A row that the distinguished string stays neither below nor above has no piece of it: the
last piece would be followed by a later one. -/
theorem nmarked_eq_zero_of_closed {ρ : List Mark} (hS : DnClosed ρ) (hS' : UpClosed ρ) :
    nmarked ρ = 0 := by
  by_contra hne
  have hex : ∃ m ∈ ρ, m ≠ Mark.free := by
    by_contra hall
    push Not at hall
    exact hne (nmarked_eq_zero_of_forall hall)
  obtain ⟨m₀, hm₀, hne₀⟩ := hex
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (ρ.toFinset.filter fun m => m ≠ Mark.free)
    Mark.time ⟨m₀, by simp [hm₀, hne₀]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hx hmax
  cases x with
  | free => exact hx.2 rfl
  | dn t =>
    obtain ⟨t', h1, h2⟩ := hS t hx.1
    have h3 : t' ≤ t := hmax (Mark.up t') ⟨h2, by simp⟩
    linarith
  | up t =>
    obtain ⟨t', h1, h2⟩ := hS' t hx.1
    have h3 : t' ≤ t := hmax (Mark.dn t') ⟨h2, by simp⟩
    linarith

namespace Loc

variable {κ : Bool ⊕ Sigma L} {T T' : List Mark} {m : Bool}

/-- A piece of the distinguished string going down into a slice turns there: it is followed by a
piece going up out of the slice, later than every piece going down into it. -/
theorem dn_top (h : Loc κ T T' m) {t : ℚ} (ht : Mark.dn t ∈ T) :
    ∃ t₂, t < t₂ ∧ Mark.up t₂ ∈ T ∧ ∀ t'', Mark.dn t'' ∈ T → t'' < t₂ := by
  cases h with
  | cup => simp at ht
  | cupL h =>
    simp only [List.mem_cons, Mark.dn.injEq, reduceCtorEq, List.not_mem_nil, or_false] at ht
    subst ht
    exact ⟨_, h, by simp, by simp [h]⟩
  | cupR h =>
    simp only [List.mem_cons, Mark.dn.injEq, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at ht
    subst ht
    exact ⟨_, h, by simp, by simp [h]⟩
  | cap => simp at ht
  | capL h => simp at ht
  | capR h => simp at ht
  | box x => simp at ht

/-- A piece of the distinguished string going up into a slice from below turns there: it is
followed by a piece going down out of the slice, later than every piece going up into it. -/
theorem up_bot (h : Loc κ T T' m) {t : ℚ} (ht : Mark.up t ∈ T') :
    ∃ t₂, t < t₂ ∧ Mark.dn t₂ ∈ T' ∧ ∀ t'', Mark.up t'' ∈ T' → t'' < t₂ := by
  cases h with
  | cup => simp at ht
  | cupL h => simp at ht
  | cupR h => simp at ht
  | cap => simp at ht
  | capL h =>
    simp only [List.mem_cons, Mark.up.injEq, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at ht
    subst ht
    exact ⟨_, h, by simp, by simp [h]⟩
  | capR h =>
    simp only [List.mem_cons, Mark.up.injEq, reduceCtorEq, List.not_mem_nil, or_false] at ht
    subst ht
    exact ⟨_, h, by simp, by simp [h]⟩
  | box x => simp at ht

/-- A slice whose strings are all free is not a turn. -/
theorem eq_false_of_nmarked (h : Loc κ T T' m) (h0 : nmarked T = 0) (h0' : nmarked T' = 0) :
    m = false := by
  cases h <;> simp at h0 h0' ⊢

end Loc

/-- If the distinguished string does not stay below the row under a slice, it does not stay
below the row over the slice. -/
theorem Core.dnClosed {g : Slice L} {ρa ρb : List Mark} {og : List (Slice L)}
    (hc : Core g ρa ρb og) (hS : DnClosed ρb) : DnClosed ρa := by
  obtain ⟨A, B, T, T', m, rfl, rfl, -, hl, -, -⟩ := hc
  have key : ∀ t, (Mark.dn t ∈ A ∨ Mark.dn t ∈ B) →
      ∃ t', t < t' ∧ (Mark.up t' ∈ A ∨ Mark.up t' ∈ B) := by
    intro t ht
    obtain ⟨t', h1, h2⟩ := hS t (by simp only [List.mem_append]; tauto)
    simp only [List.mem_append] at h2
    rcases h2 with h2 | h2 | h2
    · exact ⟨t', h1, Or.inl h2⟩
    · obtain ⟨t₂, h3, h4, h5⟩ := hl.up_bot h2
      obtain ⟨t₃, h6, h7⟩ := hS t₂ (by simp only [List.mem_append]; tauto)
      simp only [List.mem_append] at h7
      rcases h7 with h7 | h7 | h7
      · exact ⟨t₃, by linarith, Or.inl h7⟩
      · exact absurd (h5 t₃ h7) (by linarith)
      · exact ⟨t₃, by linarith, Or.inr h7⟩
    · exact ⟨t', h1, Or.inr h2⟩
  intro t ht
  simp only [List.mem_append] at ht
  rcases ht with ht | ht | ht
  · obtain ⟨t', h1, h2⟩ := key t (Or.inl ht)
    exact ⟨t', h1, by simp only [List.mem_append]; tauto⟩
  · obtain ⟨t₂, h1, h2, -⟩ := hl.dn_top ht
    exact ⟨t₂, h1, by simp only [List.mem_append]; tauto⟩
  · obtain ⟨t', h1, h2⟩ := key t (Or.inr ht)
    exact ⟨t', h1, by simp only [List.mem_append]; tauto⟩

/-- If the distinguished string does not stay above the row over a slice, it does not stay
above the row under the slice. -/
theorem Core.upClosed {g : Slice L} {ρa ρb : List Mark} {og : List (Slice L)}
    (hc : Core g ρa ρb og) (hS : UpClosed ρa) : UpClosed ρb := by
  obtain ⟨A, B, T, T', m, rfl, rfl, -, hl, -, -⟩ := hc
  have key : ∀ t, (Mark.up t ∈ A ∨ Mark.up t ∈ B) →
      ∃ t', t < t' ∧ (Mark.dn t' ∈ A ∨ Mark.dn t' ∈ B) := by
    intro t ht
    obtain ⟨t', h1, h2⟩ := hS t (by simp only [List.mem_append]; tauto)
    simp only [List.mem_append] at h2
    rcases h2 with h2 | h2 | h2
    · exact ⟨t', h1, Or.inl h2⟩
    · obtain ⟨t₂, h3, h4, h5⟩ := hl.dn_top h2
      obtain ⟨t₃, h6, h7⟩ := hS t₂ (by simp only [List.mem_append]; tauto)
      simp only [List.mem_append] at h7
      rcases h7 with h7 | h7 | h7
      · exact ⟨t₃, by linarith, Or.inl h7⟩
      · exact absurd (h5 t₃ h7) (by linarith)
      · exact ⟨t₃, by linarith, Or.inr h7⟩
    · exact ⟨t', h1, Or.inr h2⟩
  intro t ht
  simp only [List.mem_append] at ht
  rcases ht with ht | ht | ht
  · obtain ⟨t', h1, h2⟩ := key t (Or.inl ht)
    exact ⟨t', h1, by simp only [List.mem_append]; tauto⟩
  · obtain ⟨t₂, h1, h2, -⟩ := hl.up_bot ht
    exact ⟨t₂, h1, by simp only [List.mem_append]; tauto⟩
  · obtain ⟨t', h1, h2⟩ := key t (Or.inr ht)
    exact ⟨t', h1, by simp only [List.mem_append]; tauto⟩

namespace Erasure

variable {ρ ρ' : List Mark} {w o : List (Slice L)}

/-- In a decoration that starts with a row which the distinguished string does not stay above
and ends with a row which it does not stay below, there is no turn: the distinguished string does
not stay below the first row either, and nothing is erased. -/
theorem dnClosed_and_eq (h : Erasure ρ w ρ' o) (hS' : UpClosed ρ) (hS : DnClosed ρ') :
    DnClosed ρ ∧ o = w := by
  induction h with
  | nil h => exact ⟨hS.of_adv h, rfl⟩
  | @cons ρ ρa ρb ρ' g w og o h1 hc _ ih =>
    have hSa' := hS'.adv h1
    have hSb' := hc.upClosed hSa'
    obtain ⟨hSb, rfl⟩ := ih hSb' hS
    have hSa := hc.dnClosed hSb
    refine ⟨hSa.of_adv h1, ?_⟩
    have h0a := nmarked_eq_zero_of_closed hSa hSa'
    have h0b := nmarked_eq_zero_of_closed hSb hSb'
    obtain ⟨A, B, T, T', m, rfl, rfl, hA, hl, -, rfl⟩ := hc
    simp only [nmarked_append] at h0a h0b
    have hm : m = false := hl.eq_false_of_nmarked (by omega) (by omega)
    have e : nfree A = g.1 := by rw [nfree_eq_length (by omega), hA]
    rw [hm, e]
    rfl

/-- Between rows of free strings nothing is erased: a decoration that starts and ends with rows
of free strings has no turn, and what is left is the list of slices itself. -/
theorem eq_of_free (h : Erasure ρ w ρ' o) (h0 : nmarked ρ = 0) (h0' : nmarked ρ' = 0) : o = w :=
  (h.dnClosed_and_eq (upClosed_of_nmarked h0) (dnClosed_of_nmarked h0')).2

/-- A decoration of a list of slices that fits on the first strings `W` of a row restricts to
these strings: the other strings go on, and what is left after erasing the distinguished string
is the same. -/
theorem strip {s : Bool} {c : ℕ} {W B : List Mark} (h : Erasure (W ++ B) w ρ' o)
    (hv : Valid s W.length w c) : ∃ W' B', ρ' = W' ++ B' ∧ RowAdv B B' ∧ Erasure W w W' o := by
  induction w generalizing W B o with
  | nil =>
    obtain ⟨h0, rfl⟩ := nil_iff.1 h
    obtain ⟨W', B', rfl, hW, hB⟩ := h0.of_append_left
    exact ⟨W', B', rfl, hB, .nil hW⟩
  | cons g w ih =>
    obtain ⟨hg, hv⟩ := hv
    obtain ⟨ρa, ρb, og, o', h1, hc, h2, rfl⟩ := cons_iff.1 h
    obtain ⟨Wa, Ba, rfl, hWa, hBa⟩ := h1.of_append_left
    obtain ⟨A, B₂, T, T', m, e, rfl, hA, hl, hpar, rfl⟩ := hc
    have hle := hg.pos_add_top_le
    obtain ⟨i, κ⟩ := g
    have hle : i + Slice.top ((i, κ) : Slice L) ≤ W.length := hle
    have hA : A.length = i := hA
    have hl : Loc κ T T' m := hl
    have htop := hl.length_top i
    have hbot := hl.length_bot i
    obtain ⟨D, hD, rfl, rfl⟩ := exists_of_append_eq_append (X := A ++ T) (Y := B₂) (A := Wa)
      (Z := Ba) (d := W.length - (i + Slice.top ((i, κ) : Slice L)))
      (by rw [List.append_assoc, e])
      (by
        rw [← hWa.length_eq, List.length_append, hA, htop]
        omega)
    have h2' : Erasure ((A ++ (T' ++ D)) ++ Ba) w ρ' o' := by
      simpa only [List.append_assoc] using h2
    have hlen : (A ++ (T' ++ D)).length = W.length - Slice.top ((i, κ) : Slice L)
        + Slice.bot ((i, κ) : Slice L) := by
      simp only [List.length_append]
      omega
    rw [← hlen] at hv
    obtain ⟨W', B', rfl, hB', hE⟩ := ih h2' hv
    refine ⟨W', B', rfl, hBa.trans hB', ?_⟩
    have hWa' : RowAdv W (A ++ (T ++ D)) := by
      simpa only [List.append_assoc] using hWa
    exact .cons hWa' ⟨A, D, T, T', m, rfl, rfl, hA, hl, hpar, rfl⟩ hE

end Erasure

end PlanarAlgebraB.Erase
