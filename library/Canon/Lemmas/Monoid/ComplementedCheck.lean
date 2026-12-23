import Canon.Lemmas.Monoid.Complemented

/-!
# Computable word reversing and a checker for the cube condition

For a complement `f` on an alphabet, `Complemented.rev f n u v` computes a reversing grid with
left side `u` and top side `v`, with recursion depth bounded by `n`.  It yields a Boolean test
`Complemented.cubeCheck` for the cube condition at a triple of letters, which is sound, and
which is invariant under maps of alphabets that commute with the complements.  In this way the
cube condition of an infinite family of presentations is reduced to finitely many evaluations.
-/

namespace Complemented

variable {S S' : Type*}

/-- Word reversing with recursion depth at most `n`: `rev f n u v = some (v', u')` means that
the reversing grid with left side `u` and top side `v` was completed, with bottom side `v'` and
right side `u'`. -/
def rev (f : S → S → List S) : ℕ → List S → List S → Option (List S × List S)
  | _, [], v => some (v, [])
  | _, a :: u, [] => some ([], a :: u)
  | 0, _ :: _, _ :: _ => none
  | n + 1, a :: u, b :: v =>
    match rev f n (f b a) v with
    | none => none
    | some (v₁, u₁) =>
      match rev f n u (f a b) with
      | none => none
      | some (v₂, u₂) =>
        match rev f n u₂ v₁ with
        | none => none
        | some (v₃, u₃) => some (v₂ ++ v₃, u₁ ++ u₃)

/-- A completed reversing is a reversing grid. -/
theorem rev_sound (f : S → S → List S) (n : ℕ) :
    ∀ u v v' u', rev f n u v = some (v', u') → Grid f u v v' u' := by
  induction n with
  | zero =>
    intro u v v' u' h
    cases u with
    | nil =>
      simp only [rev, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Grid.nil_left v
    | cons a u =>
      cases v with
      | nil =>
        simp only [rev, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Grid.nil_right _
      | cons b v => simp [rev] at h
  | succ n ih =>
    intro u v v' u' h
    cases u with
    | nil =>
      simp only [rev, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Grid.nil_left v
    | cons a u =>
      cases v with
      | nil =>
        simp only [rev, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Grid.nil_right _
      | cons b v =>
        simp only [rev] at h
        cases h₁ : rev f n (f b a) v with
        | none => simp [h₁] at h
        | some p₁ =>
          obtain ⟨v₁, u₁⟩ := p₁
          cases h₂ : rev f n u (f a b) with
          | none => simp [h₁, h₂] at h
          | some p₂ =>
            obtain ⟨v₂, u₂⟩ := p₂
            cases h₃ : rev f n u₂ v₁ with
            | none => simp [h₁, h₂, h₃] at h
            | some p₃ =>
              obtain ⟨v₃, u₃⟩ := p₃
              simp only [h₁, h₂, h₃, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have top : Grid f [a] ([b] ++ v) (f a b ++ v₁) u₁ :=
                Grid.hcomp (Grid.cell a b) (ih _ _ _ _ h₁)
              have bot : Grid f u (f a b ++ v₁) (v₂ ++ v₃) u₃ :=
                Grid.hcomp (ih _ _ _ _ h₂) (ih _ _ _ _ h₃)
              exact Grid.vcomp top bot

/-- If reversing `u` against `v` leaves nothing on either side, the words are equivalent. -/
theorem equiv_of_rev {f : S → S → List S} {n : ℕ} {u v : List S}
    (h : rev f n u v = some ([], [])) : Equiv f u v := by
  simpa using (rev_sound f n u v [] [] h).equiv

/-- Boolean test of the cube condition at the triple `a`, `b`, `c`, by reversing with recursion
depth at most `n`. -/
def cubeCheck (f : S → S → List S) (n : ℕ) (a b c : S) : Bool :=
  match rev f n (f c a) (f c b) with
  | none => false
  | some (R, R') =>
    match rev f n (f a b) (f a c ++ R) with
    | some (T, []) =>
      (match rev f n (f b a ++ T) (f b c ++ R') with
        | some ([], []) => true
        | _ => false)
    | _ => false

/-- The Boolean test is sound for the cube condition. -/
theorem cube_of_cubeCheck {f : S → S → List S} {n : ℕ} {a b c : S}
    (h : cubeCheck f n a b c = true) : Cube f a b c := by
  unfold cubeCheck at h
  cases h₁ : rev f n (f c a) (f c b) with
  | none => simp [h₁] at h
  | some p₁ =>
    obtain ⟨R, R'⟩ := p₁
    simp only [h₁] at h
    cases h₂ : rev f n (f a b) (f a c ++ R) with
    | none => simp [h₂] at h
    | some p₂ =>
      obtain ⟨T, E⟩ := p₂
      cases E with
      | cons e E => simp [h₂] at h
      | nil =>
        simp only [h₂] at h
        cases h₃ : rev f n (f b a ++ T) (f b c ++ R') with
        | none => simp [h₃] at h
        | some p₃ =>
          obtain ⟨P, Q⟩ := p₃
          cases P with
          | cons p P => simp [h₃] at h
          | nil =>
            cases Q with
            | cons q Q => simp [h₃] at h
            | nil =>
              refine ⟨R, R', T, rev_sound f n _ _ _ _ h₁, ?_, (equiv_of_rev h₃).symm⟩
              simpa using (rev_sound f n _ _ _ _ h₂).equiv.symm

/-- Reversing commutes with a map of alphabets that commutes with the complements. -/
theorem rev_map {f : S → S → List S} {f' : S' → S' → List S'} (φ : S' → S)
    (hφ : ∀ x y, f (φ x) (φ y) = (f' x y).map φ) (n : ℕ) :
    ∀ u v, rev f n (u.map φ) (v.map φ) =
      (rev f' n u v).map (Prod.map (List.map φ) (List.map φ)) := by
  induction n with
  | zero =>
    intro u v
    cases u with
    | nil => simp [rev]
    | cons a u =>
      cases v with
      | nil => simp [rev]
      | cons b v => simp [rev]
  | succ n ih =>
    intro u v
    cases u with
    | nil => simp [rev]
    | cons a u =>
      cases v with
      | nil => simp [rev]
      | cons b v =>
        simp only [List.map_cons, rev, hφ, ih]
        cases h₁ : rev f' n (f' b a) v with
        | none => simp
        | some p₁ =>
          obtain ⟨v₁, u₁⟩ := p₁
          simp only [Option.map_some, Prod.map_apply]
          cases h₂ : rev f' n u (f' a b) with
          | none => simp
          | some p₂ =>
            obtain ⟨v₂, u₂⟩ := p₂
            simp only [Option.map_some, Prod.map_apply, ih]
            cases h₃ : rev f' n u₂ v₁ with
            | none => simp
            | some p₃ =>
              obtain ⟨v₃, u₃⟩ := p₃
              simp

/-- The Boolean test of the cube condition is invariant under a map of alphabets that commutes
with the complements. -/
theorem cubeCheck_map {f : S → S → List S} {f' : S' → S' → List S'} (φ : S' → S)
    (hφ : ∀ x y, f (φ x) (φ y) = (f' x y).map φ) (n : ℕ) (a b c : S') :
    cubeCheck f n (φ a) (φ b) (φ c) = cubeCheck f' n a b c := by
  unfold cubeCheck
  rw [hφ, hφ, rev_map φ hφ]
  cases h₁ : rev f' n (f' c a) (f' c b) with
  | none => simp
  | some p₁ =>
    obtain ⟨R, R'⟩ := p₁
    simp only [Option.map_some, Prod.map_apply]
    rw [hφ, hφ, ← List.map_append, rev_map φ hφ]
    cases h₂ : rev f' n (f' a b) (f' a c ++ R) with
    | none => simp
    | some p₂ =>
      obtain ⟨T, E⟩ := p₂
      cases E with
      | cons e E => simp
      | nil =>
        simp only [Option.map_some, Prod.map_apply, List.map_nil]
        rw [hφ, hφ, ← List.map_append, ← List.map_append, rev_map φ hφ]
        cases h₃ : rev f' n (f' b a ++ T) (f' b c ++ R') with
        | none => simp
        | some p₃ =>
          obtain ⟨P, Q⟩ := p₃
          cases P with
          | cons p P => simp
          | nil =>
            cases Q with
            | cons q Q => simp
            | nil => simp

end Complemented
