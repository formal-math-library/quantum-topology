/-
Gluings in one piece.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Bipyramid
import Canon.Lemmas.Topology.TetrahedralGluing.VPatch

/-!
# Gluings in one piece

A gluing is joined when any two of its tetrahedra are linked by a chain of glued faces.  Patches
in one piece may be exchanged without changing this, and in a joined gluing with another
tetrahedron some face of each tetrahedron leads away from it.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- A face of the one tetrahedron is glued to one of the other. -/
def Adjacent (K : TetrahedralGluing σ) (s t : σ) : Prop :=
  ∃ a, (K.partner (s, a)).1 = t

/-- Any two tetrahedra are linked by glued faces. -/
def IsJoined (K : TetrahedralGluing σ) : Prop :=
  ∀ s t, Relation.EqvGen K.Adjacent s t

/-- A relabelled joined gluing is joined. -/
theorem IsJoined.relabel {K : TetrahedralGluing σ} (h : K.IsJoined) (e : σ ≃ σ')
    (π : σ → Perm (Fin 4)) : (K.relabel e π).IsJoined := by
  intro u v
  obtain ⟨s, rfl⟩ := e.surjective u
  obtain ⟨t, rfl⟩ := e.surjective v
  induction h s t with
  | rel s t h =>
    obtain ⟨a, rfl⟩ := h
    exact .rel _ _ ⟨π s a, by simp [TetrahedralGluing.relabel]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

namespace Patch

variable {α α' B : Type}

/-- The patch is in one piece. -/
def IsJoined (Q : Patch α' B) : Prop :=
  ∀ a a', Relation.EqvGen (fun a a' => ∃ c d, Q.partner (.inl (a, c)) = .inl (a', d)) a a'

/-- A patch in one piece may take the place of a nonempty one in a joined gluing. -/
theorem IsJoined.assemble {P : Patch α B} {Q : Patch α' B} {C : Context τ B} (hQ : Q.IsJoined)
    [Nonempty α] [Nonempty α'] (h : (P.assemble C).IsJoined) : (Q.assemble C).IsJoined := by
  let R : τ ⊕ α → τ ⊕ α' → Prop := fun u v =>
    match u, v with
    | .inl s, .inl t => s = t
    | .inr _, .inr _ => True
    | _, _ => False
  have inner : ∀ a a' : α', Relation.EqvGen (Q.assemble C).Adjacent (.inr a) (.inr a') := by
    intro a a'
    induction hQ a a' with
    | rel a a' h =>
      obtain ⟨c, d, hcd⟩ := h
      exact .rel _ _ ⟨c, by rw [(Q.assemble_inner C hcd).1]⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have same : ∀ u v v', R u v → R u v' → Relation.EqvGen (Q.assemble C).Adjacent v v' := by
    rintro (s | a) (t | b) (t' | b') h h'
    all_goals first | exact h.elim | exact h'.elim | exact inner _ _ | skip
    obtain rfl : s = t := h
    obtain rfl : s = t' := h'
    exact .refl _
  have embedded : ∀ x : τ × Fin 4 ⊕ B, R (P.embed x).1.1 (Q.embed x).1.1 := by
    rintro (f | b)
    exacts [rfl, trivial]
  have key : ∀ {u v}, Relation.EqvGen (P.assemble C).Adjacent u v →
      ∀ u' v', R u u' → R v v' → Relation.EqvGen (Q.assemble C).Adjacent u' v' := by
    intro u v huv
    induction huv with
    | rel u v h =>
      intro u' v' hu hv
      obtain ⟨a, rfl⟩ := h
      rcases hc : P.classify (u, a) with ⟨x, p⟩ | ⟨g, p⟩
      · have he := congrArg Prod.fst (P.embed_of_classify hc)
        have h1 := (P.assemble_embed C x).1
        rw [he] at h1
        rw [h1] at hv
        refine .trans _ _ _ (same u _ _ hu (by simpa [he] using embedded x)) (.trans _ _ _
          (.rel _ _ ⟨(Q.embed x).1.2, rfl⟩) ?_)
        rw [(Q.assemble_embed C x).1]
        exact same _ _ _ (embedded (C.partner x)) hv
      · rcases u with t | i
        · simp [classify] at hc
        · cases hp : P.partner (.inl (i, a)) with
          | inr b => simp [classify, hp] at hc
          | inl k =>
            rw [(P.assemble_inner C hp).1] at hv
            exact same (.inr i) _ _ hu (by rcases v' with t | b <;> simp [R] at hv ⊢)
    | refl u => exact fun u' v' hu hv => same u _ _ hu hv
    | symm u v _ ih => exact fun u' v' hu hv => .symm _ _ (ih v' u' hv hu)
    | trans u v w _ _ ih ih' =>
      intro u' w' hu hw
      rcases v with t | a
      · exact .trans _ _ _ (ih u' (.inl t) hu rfl) (ih' (.inl t) w' rfl hw)
      · exact .trans _ _ _ (ih u' (.inr (Classical.arbitrary α')) hu trivial)
          (ih' (.inr (Classical.arbitrary α')) w' trivial hw)
  intro u v
  obtain ⟨u₀, hu⟩ : ∃ u₀, R u₀ u := by
    rcases u with t | b
    exacts [⟨.inl t, rfl⟩, ⟨.inr (Classical.arbitrary α), trivial⟩]
  obtain ⟨v₀, hv⟩ : ∃ v₀, R v₀ v := by
    rcases v with t | b
    exacts [⟨.inl t, rfl⟩, ⟨.inr (Classical.arbitrary α), trivial⟩]
  exact key (h u₀ v₀) u v hu hv

/-- One tetrahedron is in one piece. -/
theorem isJoined_tetrahedron : tetrahedron.IsJoined := fun a a' => by
  rw [Subsingleton.elim a a']
  exact .refl _

/-- The thickening is in one piece. -/
theorem isJoined_thickTetrahedron : thickTetrahedron.IsJoined := by
  have step : ∀ a : Fin 3, ∃ c d, a = 1 ∨
      thickTetrahedron.partner (.inl (a, c)) = .inl (1, d) := by
    decide +kernel
  intro a a'
  have hub : ∀ a : Fin 3, Relation.EqvGen
      (fun a a' => ∃ c d, thickTetrahedron.partner (.inl (a, c)) = .inl (a', d)) a 1 := fun a => by
    obtain ⟨c, d, rfl | h⟩ := step a
    exacts [.refl _, .rel _ _ ⟨c, d, h⟩]
  exact .trans _ _ _ (hub a) (.symm _ _ (hub a'))

/-- Both sides of a 2–3 move are in one piece. -/
theorem isJoined_bipyramid : twoBipyramid.IsJoined ∧ threeBipyramid.IsJoined := by
  have h2 : ∀ a a' : Fin 2, a ≠ a' → ∃ c d, twoBipyramid.partner (.inl (a, c)) = .inl (a', d) := by
    decide +kernel
  have h3 : ∀ a a' : Fin 3,
      a ≠ a' → ∃ c d, threeBipyramid.partner (.inl (a, c)) = .inl (a', d) := by
    decide +kernel
  constructor <;> intro a a' <;> rcases eq_or_ne a a' with rfl | h
  exacts [.refl _, .rel _ _ (h2 a a' h), .refl _, .rel _ _ (h3 a a' h)]

/-- In a joined gluing with another tetrahedron some face of a tetrahedron leads away. -/
theorem exists_isLeft_of_isJoined [Nonempty τ] {C : Context τ (Fin 4)}
    (h : (tetrahedron.assemble C).IsJoined) : ∃ b, (C.partner (.inr b)).isLeft := by
  by_contra hne
  push Not at hne
  have key : ∀ u v, Relation.EqvGen (tetrahedron.assemble C).Adjacent u v →
      (u.isRight ↔ v.isRight) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨a, rfl⟩ := h
      rcases hc : tetrahedron.classify (u, a) with ⟨x, p⟩ | ⟨g, p⟩
      · have he := congrArg Prod.fst (tetrahedron.embed_of_classify hc)
        have h1 := (tetrahedron.assemble_embed C x).1
        rw [he] at h1
        rw [h1]
        obtain rfl : (tetrahedron.embed x).1.1 = u := congrArg Prod.fst he
        rcases x with f | b
        · rcases hy : C.partner (.inl f) with g | b
          · simp [embed]
          · have := hne b
            rw [← hy, C.partner_partner] at this
            simp at this
        · rcases hy : C.partner (.inr b) with g | b'
          · simpa [hy] using hne b
          · simp [embed]
      · rcases u with t | i
        · simp [classify] at hc
        · simp [classify, tetrahedron] at hc
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  simpa using key _ _ (h (.inl (Classical.arbitrary τ)) (.inr 0))

end Patch

end TetrahedralGluing
