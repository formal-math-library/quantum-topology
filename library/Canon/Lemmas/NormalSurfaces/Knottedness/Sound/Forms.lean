/-
Trivial walks read from a chosen mark.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift

/-!
# Reading trivial walks

A trivial walk that is given by its crossings of the marks, with the segments between, is read
from any of its marks: with two marks it crosses one line there and back, and with three it goes
round a vertex, the sectors following the crossings or running against them.
-/

namespace NormalSurfaces.Knottedness

/-- A list begins with one unmarked segment before its first mark. -/
theorem eq_of_first_mark {α : Type*} {p : α → Bool} {S T A B : List α} {y b : α}
    (hS : ∀ e ∈ S, p e = false) (hA : ∀ e ∈ A, p e = false) (hy : p y = true) (hb : p b = true)
    (h : S ++ y :: T = A ++ b :: B) : S = A ∧ y = b ∧ T = B := by
  induction S generalizing A with
  | nil =>
    cases A with
    | nil => exact ⟨rfl, List.cons_eq_cons.1 h⟩
    | cons a A =>
      rw [(List.cons_eq_cons.1 h).1, hA a List.mem_cons_self] at hy
      exact absurd hy Bool.false_ne_true
  | cons s S ih =>
    cases A with
    | nil =>
      have e := (List.cons_eq_cons.1 h).1
      rw [← e, hS s List.mem_cons_self] at hb
      exact absurd hb Bool.false_ne_true
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [List.forall_mem_cons] at hS hA
      obtain ⟨rfl, h₂⟩ := ih hS.2 hA.2 h
      exact ⟨rfl, h₂⟩

/-- A marked point of a list is in front, or at the first mark, or after it. -/
theorem cases_of_mark {α : Type*} {p : α → Bool} {L R A B : List α} {d b : α}
    (hA : ∀ e ∈ A, p e = false) (hd : p d = true) (hb : p b = true)
    (h : L ++ d :: R = A ++ b :: B) :
    (L = A ∧ d = b ∧ R = B) ∨ ∃ L', L = A ++ b :: L' ∧ L' ++ d :: R = B := by
  induction A generalizing L with
  | nil =>
    cases L with
    | nil => exact Or.inl ⟨rfl, List.cons_eq_cons.1 h⟩
    | cons l L =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
      exact Or.inr ⟨L, rfl, rfl⟩
  | cons a A ih =>
    rw [List.forall_mem_cons] at hA
    cases L with
    | nil =>
      rw [(List.cons_eq_cons.1 h).1, hA.1] at hd
      exact absurd hd Bool.false_ne_true
    | cons l L =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih hA.2 h with ⟨rfl, h₂⟩ | ⟨L', rfl, h₂⟩
      · exact Or.inl ⟨rfl, h₂⟩
      · exact Or.inr ⟨L', rfl, h₂⟩

/-- A rotation that begins with a point splits the list there. -/
theorem exists_of_rotate {α : Type*} {l R : List α} {n : ℕ} {d : α} (h : l.rotate n = d :: R) :
    ∃ L₁ L₂, l = L₁ ++ d :: L₂ ∧ R = L₂ ++ L₁ := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  have hlt := Nat.mod_lt n (List.length_pos_of_ne_nil hne)
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take hlt.le] at h
  cases hq : l.drop (n % l.length) with
  | nil => exact absurd (List.drop_eq_nil_iff.1 hq) (by omega)
  | cons e q =>
    rw [hq, List.cons_append, List.cons_eq_cons] at h
    exact ⟨l.take (n % l.length), q, by rw [← h.1, ← hq, List.take_append_drop], h.2.symm⟩

namespace PatternedComplex

variable {C : PatternedComplex}

/-- **A trivial walk with two marks** slides from the first to the second and is null between. -/
theorem IsTrivialWalk.line_form {x₀ b : Fin C.size} {s w : List (Fin C.size)}
    (hx : C.mark x₀ = true) (hb : C.mark b = true) (hs : ∀ e ∈ s, C.mark e = false)
    (hw : ∀ e ∈ w, C.mark e = false) (h : C.IsTrivialWalk (x₀ :: s ++ b :: w)) :
    ∃ α β, C.Slide x₀ α (C.boundaryMate b) β ∧ β * C.faceValue s = 1 := by
  have k : ∀ t : List (Fin C.size), (∀ e ∈ t, C.mark e = false) → t.countP C.mark = 0 :=
    fun t ht => List.countP_eq_zero.2 fun e he => by simp [ht e he]
  have hcount : (x₀ :: s ++ b :: w).countP C.mark = 2 := by simp [hx, hb, k s hs, k w hw]
  cases h with
  | null hm _ =>
    exact absurd hx (by simp [hm x₀ (by simp)])
  | @line n d x S T α β he hd hx' hst hsl hβ hα =>
    have hS : ∀ e ∈ S, C.mark e = false := fun e he => hst e (List.mem_append_left _ he)
    have hy : C.mark (C.boundaryMate x) = true := by rw [mark_boundaryMate]; exact hx'
    obtain ⟨L₁, L₂, hL, hR⟩ := exists_of_rotate he
    rw [List.cons_append] at hL
    cases L₁ with
    | nil =>
      obtain ⟨rfl, hL₂⟩ := List.cons_eq_cons.1 hL
      rw [List.append_nil, ← hL₂] at hR
      obtain ⟨rfl, hxb, -⟩ := eq_of_first_mark hS hs hy hb hR
      refine ⟨α, β, ?_, hβ⟩
      rw [← hxb, boundaryMate_boundaryMate]
      exact hsl
    | cons l L₁ =>
      obtain ⟨rfl, hL₂⟩ := List.cons_eq_cons.1 hL
      rcases cases_of_mark hs hd hb hL₂.symm with ⟨rfl, rfl, rfl⟩ | ⟨L', -, hL'⟩
      · obtain ⟨rfl, hxy, rfl⟩ := eq_of_first_mark hS hw hy hx hR
        refine ⟨β, α, ?_, mul_eq_one_comm.1 hα⟩
        have := hsl.symm.reverse
        rw [hxy, inv_inv, inv_inv] at this
        exact this
      · exact absurd hd (by simp [hw d (hL' ▸ by simp)])
  | tripod n d x S α β he hd _ _ _ =>
    have := (List.rotate_perm (x₀ :: s ++ b :: w) n).countP_eq C.mark
    rw [he, hcount] at this
    simp [hd] at this
    omega

/-- **A trivial walk with three marks** goes round a vertex, read from any of them. -/
theorem IsTrivialWalk.tripod_form {x₀ m b : Fin C.size} {s₁ s₂ w : List (Fin C.size)}
    (hx : C.mark x₀ = true) (hm : C.mark m = true) (hb : C.mark b = true)
    (hs₁ : ∀ e ∈ s₁, C.mark e = false) (hs₂ : ∀ e ∈ s₂, C.mark e = false)
    (hw : ∀ e ∈ w, C.mark e = false)
    (h : C.IsTrivialWalk (x₀ :: s₁ ++ m :: s₂ ++ b :: w)) :
    ∃ y₀ y₁ y₂ a₀ b₀ a₁ b₁ a₂ b₂,
      (C.Slide x₀ a₀ y₀ b₀ ∧ C.Slide m a₁ y₁ b₁ ∧ C.Slide b a₂ y₂ b₂ ∧
        C.Sector y₀ y₁ ∧ C.Sector y₁ y₂ ∧ C.Sector y₂ y₀ ∧
        b₀ * C.faceValue s₁ * a₁ = C.faceCorner (C.turn y₀) * (C.faceCorner y₁)⁻¹ ∧
        b₁ * C.faceValue s₂ * a₂ = C.faceCorner (C.turn y₁) * (C.faceCorner y₂)⁻¹) ∨
      (C.Slide x₀ a₀ (C.boundaryMate y₀) b₀ ∧ C.Slide m a₁ (C.boundaryMate y₁) b₁ ∧
        C.Slide b a₂ (C.boundaryMate y₂) b₂ ∧
        C.Sector y₁ y₀ ∧ C.Sector y₂ y₁ ∧ C.Sector y₀ y₂ ∧
        b₀ * C.faceValue s₁ * a₁ = C.faceCorner y₀ * (C.faceCorner (C.turn y₁))⁻¹ ∧
        b₁ * C.faceValue s₂ * a₂ = C.faceCorner y₁ * (C.faceCorner (C.turn y₂))⁻¹) := by
  have k : ∀ t : List (Fin C.size), (∀ e ∈ t, C.mark e = false) → t.countP C.mark = 0 :=
    fun t ht => List.countP_eq_zero.2 fun e he => by simp [ht e he]
  have hcount : (x₀ :: s₁ ++ m :: s₂ ++ b :: w).countP C.mark = 3 := by
    simp [hx, hm, hb, k s₁ hs₁, k s₂ hs₂, k w hw]
  cases h with
  | null hm' _ =>
    exact absurd hx (by simp [hm' x₀ (by simp)])
  | @line n d x S T α β he hd hx' hst _ _ _ =>
    have := (List.rotate_perm (x₀ :: s₁ ++ m :: s₂ ++ b :: w) n).countP_eq C.mark
    rw [he, hcount] at this
    simp [hd, mark_boundaryMate, hx', k S fun e he => hst e (List.mem_append_left _ he),
      k T fun e he => hst e (List.mem_append_right _ he)] at this
  | tripod n d X S A B he hd hS _ hsec =>
    simp only [List.cons_append, List.append_assoc] at he
    obtain ⟨c, h₀, h₁, h₂, hS₀, hS₁⟩ : ∃ c : Fin 3,
        d c = x₀ ∧ d (c + 1) = m ∧ d (c + 2) = b ∧ S c = s₁ ∧ S (c + 1) = s₂ := by
      obtain ⟨L₁, L₂, hL, hR⟩ := exists_of_rotate he
      cases L₁ with
      | nil =>
        obtain ⟨rfl, hL₂⟩ := List.cons_eq_cons.1 hL
        rw [List.append_nil, ← hL₂] at hR
        obtain ⟨e₀, e₁, hR⟩ := eq_of_first_mark (hS 0) hs₁ (hd 1) hm hR
        obtain ⟨e₂, e₃, -⟩ := eq_of_first_mark (hS 1) hs₂ (hd 2) hb hR
        exact ⟨0, rfl, e₁, e₃, e₀, e₂⟩
      | cons l L₁ =>
        obtain ⟨rfl, hL₂⟩ := List.cons_eq_cons.1 hL
        rcases cases_of_mark hs₁ (hd 0) hm hL₂.symm with ⟨rfl, e₀, rfl⟩ | ⟨L', rfl, hL'⟩
        · simp only [List.cons_append, List.append_assoc] at hR
          obtain ⟨e₁, e₂, hR⟩ := eq_of_first_mark (hS 0) hs₂ (hd 1) hb hR
          obtain ⟨-, e₃, e₄⟩ := eq_of_first_mark (hS 1) hw (hd 2) hx hR
          exact ⟨2, e₃, e₀, e₂, e₄, e₁⟩
        · rcases cases_of_mark hs₂ (hd 0) hb hL' with ⟨rfl, e₀, rfl⟩ | ⟨L'', -, hL''⟩
          · obtain ⟨-, e₁, hR⟩ := eq_of_first_mark (hS 0) hw (hd 1) hx hR
            obtain ⟨e₂, e₃, e₄⟩ := eq_of_first_mark (hS 1) hs₁ (hd 2) hm hR
            exact ⟨1, e₁, e₃, e₀, e₂, e₄⟩
          · exact absurd (hd 0) (by simp [hw (d 0) (hL'' ▸ by simp)])
    have hc : c + 2 + 1 = c := by fin_cases c <;> rfl
    have hc' : c + 1 + 1 = c + 2 := by fin_cases c <;> rfl
    refine ⟨X c, X (c + 1), X (c + 2), A c, B c, A (c + 1), B (c + 1), A (c + 2), B (c + 2), ?_⟩
    rcases hsec with h | h
    · refine Or.inl ⟨h₀ ▸ (h c).2.1, h₁ ▸ (h (c + 1)).2.1, h₂ ▸ (h (c + 2)).2.1, (h c).1,
        hc' ▸ (h (c + 1)).1, by simpa [hc] using (h (c + 2)).1, hS₀ ▸ (h c).2.2, ?_⟩
      have := (h (c + 1)).2.2
      rwa [hc', hS₁] at this
    · refine Or.inr ⟨h₀ ▸ (h c).2.1, h₁ ▸ (h (c + 1)).2.1, h₂ ▸ (h (c + 2)).2.1, (h c).1,
        hc' ▸ (h (c + 1)).1, by simpa [hc] using (h (c + 2)).1, hS₀ ▸ (h c).2.2, ?_⟩
      have := (h (c + 1)).2.2
      rwa [hc', hS₁] at this

end PatternedComplex

end NormalSurfaces.Knottedness
