/-
The growth of layered A2 webs from weight paths.
-/
import Canon.Lemmas.Skein.Spider.A2.Paths

/-!
# Growth of webs

A path that returns to zero is reduced step by step to the empty path. Undoing the steps gives
a list of layers, the grown web of the path. Its isotopy class does not depend on the choice of
the steps: two steps on disjoint pairs commute, and two steps that share an end meet again
after one more step.

## Main definitions

* `Skein.A2Layers.Step`: one reduction inside a path.
* `Skein.A2Layers.Grow`: the grown webs of a path.

## Main results

* `Skein.A2Layers.exists_grow`: every returning path has a grown web.
* `Skein.A2Layers.Grow.iso`: the grown web is unique up to isotopy.
* `Skein.A2Layers.Grow.exists_iso_of_step`: it grows by every possible last step.
-/

namespace Skein.A2Layers

/-- One reduction inside a path, from the second path to the first. -/
inductive Step : List End → List End → List Layer → Prop
  | mk (u v : List End) {pre out : List End} {p : List Layer} (h : Rule pre out p) :
      Step (u ++ pre ++ v) (u ++ out ++ v) (shift u.length p)

/-- Shifting twice. -/
theorem shift_shift (i j : ℕ) (l : List Layer) : shift i (shift j l) = shift (i + j) l := by
  simp [shift, Function.comp_def, Nat.add_assoc]

/-- Shifting by nothing. -/
@[simp] theorem shift_zero (l : List Layer) : shift 0 l = l := by
  simp [shift]

/-- Shifting a concatenation. -/
theorem shift_append (i : ℕ) (a b : List Layer) : shift i (a ++ b) = shift i a ++ shift i b := by
  simp [shift]

/-- A reduction stays one inside a longer path. -/
theorem Step.context {ρ σ : List End} {q : List Layer} (h : Step ρ σ q) (u v : List End) :
    Step (u ++ ρ ++ v) (u ++ σ ++ v) (shift u.length q) := by
  cases h with
  | mk a c h => simpa [shift_shift] using Step.mk (u ++ a) (c ++ v) h

/-- The layers of a reduction fit. -/
theorem Step.exec_eq {ρ σ : List End} {q : List Layer} (h : Step ρ σ q) :
    exec (letters ρ) q = some (letters σ) := by
  cases h with
  | mk a c h => simpa [letters] using exec_shift h.exec_eq (letters a) (letters c)

/-- A reduced returning path returns. -/
theorem Step.fits {ρ σ : List End} {q : List Layer} (h : Step ρ σ q) (hf : Fits 0 σ 0) :
    Fits 0 ρ 0 := by
  cases h with
  | mk a c h =>
    obtain ⟨m, hm, hc⟩ := fits_append.1 hf
    obtain ⟨n, ha, hn⟩ := fits_append.1 hm
    exact fits_append.2 ⟨m, fits_append.2 ⟨n, ha, h.fits (ha.nonneg le_rfl) hn⟩, hc⟩

/-- A reduction makes a returning path smaller. -/
theorem Step.smaller {ρ σ : List End} {q : List Layer} (h : Step ρ σ q) (hf : Fits 0 σ 0) :
    ρ.length < σ.length ∨ (ρ.length = σ.length ∧ area 0 ρ < area 0 σ) := by
  cases h with
  | mk a c h =>
    obtain ⟨m, hm, hc⟩ := fits_append.1 hf
    obtain ⟨n, ha, hn⟩ := fits_append.1 hm
    have hp := fits_append.2 ⟨n, ha, h.fits (ha.nonneg le_rfl) hn⟩
    rcases h.smaller (ha.nonneg le_rfl) hn with h₁ | ⟨h₁, h₂⟩
    · exact .inl (by simpa using h₁)
    · refine .inr ⟨by simp [h₁], ?_⟩
      rw [area_append hp, area_append hm, area_append ha, area_append ha]
      omega

/-- The grown webs of a path. -/
inductive Grow : List End → List Layer → Prop
  | nil : Grow [] []
  | step {ρ σ : List End} {l q : List Layer} :
      Grow ρ l → Step ρ σ q → Fits 0 σ 0 → Grow σ (l ++ q)

/-- A grown path returns. -/
theorem Grow.fits {π : List End} {l : List Layer} (h : Grow π l) : Fits 0 π 0 := by
  cases h with
  | nil => rfl
  | step _ _ hf => exact hf

/-- The grown web ends at the word of its path. -/
theorem Grow.exec_eq {π : List End} {l : List Layer} (h : Grow π l) :
    exec [] l = some (letters π) := by
  induction h with
  | nil => rfl
  | step _ hs _ ih => simp [exec_append, ih, hs.exec_eq]

/-- The empty path grows the empty web only. -/
theorem Grow.eq_nil {l : List Layer} (h : Grow [] l) : l = [] := by
  generalize hπ : ([] : List End) = π at h
  cases h with
  | nil => rfl
  | step _ hs _ =>
    cases hs with
    | mk a c h => obtain ⟨e, f, rfl⟩ := h.out_eq; simp at hπ

/-- Every returning path has a grown web. -/
theorem exists_grow (π : List End) (hf : Fits 0 π 0) : ∃ l, Grow π l := by
  by_cases hπ : π = []
  · exact ⟨[], hπ ▸ .nil⟩
  · obtain ⟨u, v, pre, out, p, he, h⟩ := exists_rule hπ hf
    have hs : Step (u ++ pre ++ v) π (shift u.length p) := he ▸ Step.mk u v h
    have hm := hs.smaller hf
    obtain ⟨l, hl⟩ := exists_grow _ (hs.fits hf)
    exact ⟨_, hl.step hs hf⟩
termination_by (π.length, area 0 π)
decreasing_by
  rcases hm with h₁ | ⟨h₁, h₂⟩
  · exact Prod.Lex.left _ _ h₁
  · exact h₁ ▸ Prod.Lex.right _ h₂

/-- Two reductions that share one end meet again after one more step. -/
theorem Rule.overlap {pre pre' : List End} {e f g : End} {p p' : List Layer}
    (h : Rule pre [e, f] p) (h' : Rule pre' [f, g] p') :
    ∃ ρ q q', Step ρ (pre ++ [g]) q ∧ Step ρ (e :: pre') q' ∧
      Iso (letters ρ) (q ++ p) (q' ++ shift 1 p') := by
  generalize ho : [f, g] = o at h'
  cases h with
  | fork x a b c hab hc =>
    cases h' with
    | fork y b' d c' hbd hc' =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = y ∧ b = b') ∧ g = (y, d) := by simp_all
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 2 ∧ c' = 2 := by
        simp only [Fin.ext_iff, Fin.lt_def] at hab hbd ⊢
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        omega
      refine ⟨[], [(0, .cup (!x))], [(0, .cup x)], ?_, ?_, ?_⟩
      · simpa using Step.mk [] [] (Rule.cup (!x))
      · simpa using Step.mk [] [] (Rule.cup x)
      · simpa [letters, shift_fork] using (cup_fork_left x).trans (cup_fork_right x).symm
    | cup y =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = y ∧ b = 0) ∧ g = (!y, 2) := by simp_all
      simp at hab
    | hPiece y b' d a'' b'' hbd ha hb =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = y ∧ b = b') ∧ g = (!y, d) := by simp_all
      obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 0 ∧ a'' = 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbd
        simp only [Fin.ext_iff, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two] at hab hbd ⊢
        omega
      refine ⟨[(x, b'')], A2Layers.fork 0 (!x), [(0, .cup x)], ?_, ?_, ?_⟩
      · have h0 : (0 : Fin 3) < d := by
          simp only [Fin.lt_def, Fin.val_zero]; omega
        simpa using Step.mk [] [] (Rule.fork (!x) 0 d b'' h0 (by simpa using hb.symm))
      · simpa using Step.mk [] [(x, b'')] (Rule.cup x)
      · simpa [letters, shift_hPiece] using (cup_hPiece_right x).symm
  | cup x =>
    cases h' with
    | fork y b' d c' hbd hc' =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : ((!x) = y ∧ 2 = b') ∧ g = (y, d) := by simp_all
      simp only [Fin.lt_def, Fin.val_two] at hbd
      omega
    | cup y => simp_all
    | hPiece y b' d a'' b'' hbd ha hb =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : ((!x) = y ∧ 2 = b') ∧ g = (!y, d) := by simp_all
      simp at hbd
  | hPiece x a b a' b₁ hab ha hb =>
    cases h' with
    | fork y b' d c' hbd hc' =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : ((!x) = y ∧ b = b') ∧ g = (y, d) := by simp_all
      obtain ⟨rfl, rfl, rfl, rfl⟩ : b = 1 ∧ d = 2 ∧ b₁ = 0 ∧ c' = 2 := by
        simp only [Fin.ext_iff, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two] at hbd ⊢
        omega
      refine ⟨[(!x, a')], [(1, .cup x)], A2Layers.fork 0 x, ?_, ?_, ?_⟩
      · simpa [shift] using Step.mk [(!x, a')] [] (Rule.cup x)
      · have h2 : a < 2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        simpa using Step.mk [] [] (Rule.fork x a 2 a' h2 (by simp [ha]))
      · simpa [letters, shift_fork] using cup_hPiece_left x
    | cup y =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : ((!x) = y ∧ b = 0) ∧ g = (!y, 2) := by simp_all
      simp at hab
    | hPiece y b' d a'' d' hbd hc hd =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : ((!x) = y ∧ b = b') ∧ g = (!y, d) := by simp_all
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab hbd
      obtain rfl : b = 1 := by
        rcases hbd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
      have ha2 : (a : ℕ) < 2 := by
        rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have hd0 : (0 : ℕ) < d := by omega
      obtain rfl : b₁ = 0 := Fin.ext (by simpa using hb.symm)
      obtain rfl : a'' = 2 := Fin.ext (by simpa using hc)
      refine ⟨[(!x, a'), (!x, d')], A2Layers.fork 1 x, A2Layers.fork 0 x, ?_, ?_, ?_⟩
      · simpa [shift_fork] using
          Step.mk [(!x, a')] [] (Rule.fork x 0 d d' (Fin.lt_def.2 (by simpa using hd0)) (by simp [← hd]))
      · simpa using Step.mk [] [(!x, d')]
          (Rule.fork x a 2 a' (Fin.lt_def.2 (by simpa using ha2)) (by simp [ha]))
      · simpa [letters, shift_hPiece] using fork_hPiece x

/-- Two last steps of one path are equal or meet again. -/
theorem Step.join {π₁ π₂ π : List End} {q₁ q₂ : List Layer}
    (h₁ : Step π₁ π q₁) (h₂ : Step π₂ π q₂) :
    (π₁ = π₂ ∧ q₁ = q₂) ∨ ∃ ρ r₁ r₂, Step ρ π₁ r₁ ∧ Step ρ π₂ r₂ ∧
      Iso (letters ρ) (r₁ ++ q₁) (r₂ ++ q₂) := by
  generalize hσ : π = σ at h₂
  cases h₁ with
  | @mk u₁ v₁ pre₁ out₁ p₁ k₁ =>
  cases h₂ with
  | @mk u₂ v₂ pre₂ out₂ p₂ k₂ =>
  wlog hle : u₁.length ≤ u₂.length generalizing u₁ v₁ pre₁ out₁ p₁ u₂ v₂ pre₂ out₂ p₂
  · rcases this u₂ v₂ k₂ u₁ v₁ k₁ hσ.symm (by omega) with
      ⟨hπ, hq⟩ | ⟨ρ, r₁, r₂, s₁, s₂, hi⟩
    · exact .inl ⟨hπ.symm, hq.symm⟩
    · exact .inr ⟨ρ, r₂, r₁, s₂, s₁, hi.symm⟩
  obtain ⟨e, f, rfl⟩ := k₁.out_eq
  obtain ⟨e', f', rfl⟩ := k₂.out_eq
  simp only [List.append_assoc] at hσ
  obtain ⟨d, rfl⟩ : ∃ d, u₂ = u₁ ++ d := by
    have := congrArg (List.take u₁.length) hσ
    rw [List.take_left, List.take_append_of_le_length hle] at this
    exact ⟨u₂.drop u₁.length, by
      conv_lhs => rw [← List.take_append_drop u₁.length u₂, ← this]⟩
  rw [List.append_assoc, List.append_cancel_left_eq] at hσ
  obtain _ | ⟨d₀, _ | ⟨d₁, d⟩⟩ := d
  · obtain ⟨rfl, rfl, rfl⟩ : e = e' ∧ f = f' ∧ v₁ = v₂ := by simpa using hσ
    obtain ⟨rfl, rfl⟩ := k₁.unique k₂
    exact .inl ⟨by simp, by simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ : e = d₀ ∧ f = e' ∧ v₁ = f' :: v₂ := by simpa using hσ
    obtain ⟨ρ, q, q', s, s', hi⟩ := k₁.overlap k₂
    refine .inr ⟨u₁ ++ ρ ++ v₂, shift u₁.length q, shift u₁.length q', ?_, ?_, ?_⟩
    · simpa using s.context u₁ v₂
    · simpa using s'.context u₁ v₂
    · simpa [letters, shift_shift, shift_append] using hi.shift (letters u₁) (letters v₂)
  · obtain ⟨rfl, rfl, rfl⟩ : e = d₀ ∧ f = d₁ ∧ v₁ = d ++ e' :: f' :: v₂ := by simpa using hσ
    refine .inr ⟨u₁ ++ pre₁ ++ d ++ pre₂ ++ v₂, shift (u₁ ++ pre₁ ++ d).length p₂,
      shift u₁.length p₁, ?_, ?_, ?_⟩
    · simpa [List.append_assoc] using Step.mk (u₁ ++ pre₁ ++ d) v₂ k₂
    · simpa [List.append_assoc] using Step.mk u₁ (d ++ pre₂ ++ v₂) k₁
    · have hb := exec_shift k₂.exec_eq (letters d) []
      have hi := (Iso.exchange_list k₁.exec_eq hb).shift (letters u₁) (letters v₂)
      simpa [letters, shift_append, shift_shift, Nat.add_assoc, Nat.add_comm 2] using hi.symm

/-- The grown web of a path is unique up to isotopy. -/
theorem Grow.iso {π : List End} {l l' : List Layer} (h : Grow π l) (h' : Grow π l') :
    Iso [] l l' := by
  by_cases hπ : π = []
  · subst hπ
    rw [h.eq_nil, h'.eq_nil]
    exact .refl _ _
  · cases h with
    | nil => exact absurd rfl hπ
    | @step π₁ _ l₁ q₁ g₁ s₁ hf =>
      cases h' with
      | nil => exact absurd rfl hπ
      | @step π₂ _ l₂ q₂ g₂ s₂ _ =>
        have hm₁ := s₁.smaller hf
        rcases s₁.join s₂ with ⟨rfl, rfl⟩ | ⟨ρ, r₁, r₂, t₁, t₂, hi⟩
        · exact (Grow.iso g₁ g₂).append_right q₁
        · have hm₂ := s₂.smaller hf
          obtain ⟨l₀, g₀⟩ := exists_grow ρ (t₁.fits (s₁.fits hf))
          have i₁ := (Grow.iso g₁ (g₀.step t₁ (s₁.fits hf))).append_right q₁
          have i₂ := (Grow.iso g₂ (g₀.step t₂ (s₂.fits hf))).append_right q₂
          have i₀ := hi.append_left g₀.exec_eq
          simp only [← List.append_assoc] at i₀
          exact i₁.trans (i₀.trans i₂.symm)
termination_by (π.length, area 0 π)
decreasing_by
  all_goals
    first
      | (rcases hm₁ with h₁ | ⟨h₁, h₂⟩
         · exact Prod.Lex.left _ _ h₁
         · exact h₁ ▸ Prod.Lex.right _ h₂)
      | (rcases hm₂ with h₁ | ⟨h₁, h₂⟩
         · exact Prod.Lex.left _ _ h₁
         · exact h₁ ▸ Prod.Lex.right _ h₂)

/-- A grown web can be grown by any reduction of its path as last step. -/
theorem Grow.exists_iso_of_step {π ρ : List End} {l q : List Layer} (h : Grow π l)
    (hs : Step ρ π q) : ∃ l₀, Grow ρ l₀ ∧ Iso [] l (l₀ ++ q) := by
  obtain ⟨l₀, g⟩ := exists_grow ρ (hs.fits h.fits)
  exact ⟨l₀, g, h.iso (g.step hs h.fits)⟩

end Skein.A2Layers
