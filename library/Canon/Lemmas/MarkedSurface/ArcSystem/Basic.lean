/-
Tags on an abstract system of arcs.
-/
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.SymmDiff

/-!
# Tags on a system of arcs

The combinatorics of tagged arcs uses little of the surface: the end points of the arcs, their
compatibility, and for an arc `a` with a puncture `b` at one of two different ends the loop that
encloses `a` and `b`.  An arc is compatible with this loop when it is `a`, or is compatible with
`a` and does not end at `b`.  These facts are collected in `MarkedSurface.ArcSystem`; the tagged
arcs of a system are compared with its arcs by `ArcSystem.tag`, which sends the loop enclosing `a`
and `b` to `a` notched at `b`, and by the changes of all tags at given punctures,
`ArcSystem.Tagged.toggle`.

* `MarkedSurface.ArcSystem`, `ArcSystem.IsTriangulation`.
* `MarkedSurface.ArcSystem.Tagged`, `Tagged.Compatible`, `Tagged.toggle`.
* `MarkedSurface.ArcSystem.tag`, `tag_injective`, `compatible_tag`.
-/

open Set

namespace MarkedSurface

/-- Arcs, their end points and compatibility, and the loops that enclose an arc and one of its
end points, with the rules that the combinatorics of tags needs. -/
structure ArcSystem (A V : Type*) where
  /-- The punctures. -/
  puncture : V → Prop
  /-- The end points of an arc. -/
  ends : A → Set V
  /-- Compatibility of arcs. -/
  Compatible : A → A → Prop
  /-- `IsLoop l a b`: the loop `l` encloses the arc `a` and its end point `b`. -/
  IsLoop : A → A → V → Prop
  /-- An arc is compatible with itself. -/
  compatible_refl : ∀ a, Compatible a a
  /-- Compatibility is symmetric. -/
  compatible_symm : ∀ {a b}, Compatible a b → Compatible b a
  /-- An arc has two end points, possibly equal. -/
  exists_ends_eq : ∀ a, ∃ p q, ends a = {p, q}
  /-- The enclosed arc joins the enclosed puncture to the base of the loop. -/
  ends_of_isLoop : ∀ {l a b}, IsLoop l a b →
    puncture b ∧ ∃ p, p ≠ b ∧ ends a = {p, b} ∧ ends l = {p}
  /-- The enclosed arc is no enclosing loop. -/
  not_isLoop_of_isLoop : ∀ {l a b}, IsLoop l a b → ∀ a' b', ¬ IsLoop a a' b'
  /-- The loop is determined by the arc and the puncture. -/
  isLoop_unique : ∀ {l l' a b}, IsLoop l a b → IsLoop l' a b → l = l'
  /-- The arc and the puncture are determined by the loop. -/
  eq_of_isLoop : ∀ {l a a' b b'}, IsLoop l a b → IsLoop l a' b' → a = a' ∧ b = b'
  /-- An arc with two different ends, one a puncture, has a loop around it. -/
  exists_isLoop : ∀ {a b p}, puncture b → b ∈ ends a → p ∈ ends a → p ≠ b → ∃ l, IsLoop l a b
  /-- A loop is compatible with the arc it encloses. -/
  compatible_of_isLoop : ∀ {l a b}, IsLoop l a b → Compatible l a
  /-- The arcs compatible with a loop are those compatible with the enclosed arc that avoid the
  enclosed puncture, and that arc itself. -/
  compatible_loop_iff : ∀ {l a b c}, IsLoop l a b → c ≠ a →
    (Compatible c l ↔ Compatible c a ∧ b ∉ ends c)

namespace ArcSystem

variable {A V : Type*} (S : ArcSystem A V)

/-- A maximal set of pairwise compatible arcs. -/
def IsTriangulation (X : Set A) : Prop :=
  X.Pairwise S.Compatible ∧ ∀ a, (∀ c ∈ X, S.Compatible a c) → a ∈ X

/-- The arc is a loop that encloses an arc and a puncture. -/
def IsEnclosing (l : A) : Prop := ∃ a b, S.IsLoop l a b

/-- An arc which is no enclosing loop, with the set of its notched end points, punctures. -/
@[ext]
structure Tagged where
  /-- The arc without tags. -/
  arc : A
  /-- The notched end points. -/
  notched : Set V
  /-- Notched end points are punctures at ends of the arc. -/
  notched_subset : notched ⊆ {p | p ∈ S.ends arc ∧ S.puncture p}
  /-- The arc is no enclosing loop. -/
  not_isEnclosing : ¬ S.IsEnclosing arc

variable {S}

/-- Compatibility of tagged arcs. -/
def Tagged.Compatible (α β : S.Tagged) : Prop :=
  S.Compatible α.arc β.arc ∧
    (α.arc ≠ β.arc →
      ∀ p ∈ S.ends α.arc, p ∈ S.ends β.arc → (p ∈ α.notched ↔ p ∈ β.notched)) ∧
    (α.arc = β.arc → ∃ p ∈ S.ends α.arc, (p ∈ α.notched ↔ p ∈ β.notched))

/-- Compatibility of tagged arcs is symmetric. -/
theorem Tagged.compatible_symm {α β : S.Tagged} (h : α.Compatible β) : β.Compatible α :=
  ⟨S.compatible_symm h.1, fun hne p hp hp' => (h.2.1 (Ne.symm hne) p hp' hp).symm,
    fun he => by
      obtain ⟨p, hp, h'⟩ := h.2.2 he.symm
      exact ⟨p, he ▸ hp, h'.symm⟩⟩

/-- A tagged arc is compatible with itself. -/
theorem Tagged.compatible_refl (α : S.Tagged) : α.Compatible α := by
  obtain ⟨p, q, h⟩ := S.exists_ends_eq α.arc
  exact ⟨S.compatible_refl _, fun hne => absurd rfl hne, fun _ => ⟨p, by simp [h], Iff.rfl⟩⟩

variable (S) in
/-- A maximal set of pairwise compatible tagged arcs. -/
def IsTaggedTriangulation (T : Set S.Tagged) : Prop :=
  T.Pairwise Tagged.Compatible ∧ ∀ α, (∀ β ∈ T, α.Compatible β) → α ∈ T

/-- Change the tags at the punctures of `σ`. -/
def Tagged.toggle (σ : Set V) (α : S.Tagged) : S.Tagged where
  arc := α.arc
  notched := {p | (p ∈ S.ends α.arc ∧ S.puncture p) ∧ ¬ (p ∈ α.notched ↔ p ∈ σ)}
  notched_subset _ h := h.1
  not_isEnclosing := α.not_isEnclosing

/-- Toggling keeps the arc. -/
@[simp]
theorem Tagged.arc_toggle (σ : Set V) (α : S.Tagged) : (α.toggle σ).arc = α.arc := rfl

/-- The notches after toggling at a set of points. -/
theorem Tagged.mem_notched_toggle {σ : Set V} {α : S.Tagged} {p : V} :
    p ∈ (α.toggle σ).notched ↔
      (p ∈ S.ends α.arc ∧ S.puncture p) ∧ ¬ (p ∈ α.notched ↔ p ∈ σ) :=
  Iff.rfl

/-- Toggling twice toggles at the symmetric difference. -/
theorem Tagged.toggle_toggle (σ τ : Set V) (α : S.Tagged) :
    (α.toggle σ).toggle τ = α.toggle (symmDiff σ τ) := by
  ext p
  · rfl
  · simp only [Tagged.mem_notched_toggle, Tagged.arc_toggle, Set.mem_symmDiff]
    tauto

/-- Toggling at no point changes nothing. -/
@[simp]
theorem Tagged.toggle_empty (α : S.Tagged) : α.toggle ∅ = α := by
  ext p
  · rfl
  · simp only [Tagged.mem_notched_toggle, mem_empty_iff_false, iff_false, not_not]
    exact ⟨fun h => h.2, fun h => ⟨α.notched_subset h, h⟩⟩

/-- Toggling twice at one set changes nothing. -/
@[simp]
theorem Tagged.toggle_self (σ : Set V) (α : S.Tagged) : (α.toggle σ).toggle σ = α := by
  rw [Tagged.toggle_toggle, symmDiff_self]
  exact α.toggle_empty

/-- Toggling is injective. -/
theorem Tagged.toggle_injective (σ : Set V) :
    Function.Injective (Tagged.toggle σ : S.Tagged → S.Tagged) :=
  Function.LeftInverse.injective (g := Tagged.toggle σ) (Tagged.toggle_self σ)

/-- Toggling keeps compatibility. -/
theorem Tagged.Compatible.toggle {α β : S.Tagged} (h : α.Compatible β) (σ : Set V) :
    (α.toggle σ).Compatible (β.toggle σ) := by
  have key : ∀ p, p ∈ S.ends α.arc → p ∈ S.ends β.arc → (p ∈ α.notched ↔ p ∈ β.notched) →
      (p ∈ (α.toggle σ).notched ↔ p ∈ (β.toggle σ).notched) := fun p h1 h2 h3 => by
    simp only [Tagged.mem_notched_toggle, h1, h2, h3]
  refine ⟨h.1, fun hne p h1 h2 => key p h1 h2 (h.2.1 hne p h1 h2), fun he => ?_⟩
  obtain ⟨p, hp, h'⟩ := h.2.2 he
  exact ⟨p, hp, key p hp ((show α.arc = β.arc from he) ▸ hp) h'⟩

/-- Toggled arcs are compatible exactly when the arcs are. -/
theorem Tagged.toggle_compatible_iff {α β : S.Tagged} (σ : Set V) :
    (α.toggle σ).Compatible (β.toggle σ) ↔ α.Compatible β :=
  ⟨fun h => by simpa using h.toggle σ, fun h => h.toggle σ⟩

/-- Toggling maps tagged triangulations to tagged triangulations. -/
theorem IsTaggedTriangulation.image_toggle {T : Set S.Tagged} (h : S.IsTaggedTriangulation T)
    (σ : Set V) : S.IsTaggedTriangulation (Tagged.toggle σ '' T) := by
  refine ⟨?_, fun α hα => ⟨α.toggle σ, h.2 _ fun β hβ => ?_, α.toggle_self σ⟩⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne
    exact (h.1 hα hβ fun e => hne (congrArg _ e)).toggle σ
  · rw [← Tagged.toggle_compatible_iff σ, Tagged.toggle_self]
    exact hα _ (mem_image_of_mem _ hβ)

variable (S) in
/-- The tagged arc of an arc: an enclosing loop gives the enclosed arc notched at the enclosed
puncture, another arc gives itself, plain. -/
noncomputable def tag (c : A) : S.Tagged :=
  open scoped Classical in
  if h : S.IsEnclosing c then
    { arc := h.choose
      notched := {h.choose_spec.choose}
      notched_subset := by
        rintro _ rfl
        obtain ⟨hb, p, -, he, -⟩ := S.ends_of_isLoop h.choose_spec.choose_spec
        exact ⟨by simp [he], hb⟩
      not_isEnclosing := fun ⟨a', b', h'⟩ =>
        S.not_isLoop_of_isLoop h.choose_spec.choose_spec a' b' h' }
  else { arc := c, notched := ∅, notched_subset := empty_subset _, not_isEnclosing := h }

/-- A loop is tagged as its enclosed arc notched at the puncture. -/
theorem tag_of_isLoop {l a : A} {b : V} (h : S.IsLoop l a b) :
    (S.tag l).arc = a ∧ (S.tag l).notched = {b} := by
  have he : S.IsEnclosing l := ⟨a, b, h⟩
  obtain ⟨h1, h2⟩ := S.eq_of_isLoop he.choose_spec.choose_spec h
  rw [tag, dif_pos he]
  exact ⟨h1, by simp [h2]⟩

/-- An arc that is no loop is tagged plain. -/
theorem tag_of_not_isEnclosing {c : A} (h : ¬ S.IsEnclosing c) :
    (S.tag c).arc = c ∧ (S.tag c).notched = ∅ := by
  rw [tag, dif_neg h]
  exact ⟨rfl, rfl⟩

/-- The enclosed arc is no loop. -/
theorem not_isEnclosing_of_isLoop {l a : A} {b : V} (h : S.IsLoop l a b) : ¬ S.IsEnclosing a :=
  fun ⟨a', b', h'⟩ => S.not_isLoop_of_isLoop h a' b' h'

/-- A loop differs from its enclosed arc. -/
theorem ne_of_isLoop {l a : A} {b : V} (h : S.IsLoop l a b) : l ≠ a := fun e =>
  not_isEnclosing_of_isLoop h ⟨a, b, e ▸ h⟩

/-- The enclosed puncture is no end of the loop. -/
theorem not_mem_ends_of_isLoop {l a : A} {b : V} (h : S.IsLoop l a b) : b ∉ S.ends l := by
  obtain ⟨-, p, hp, -, hl⟩ := S.ends_of_isLoop h
  simp [hl, hp.symm]

/-- The puncture is an end of the enclosed arc. -/
theorem mem_ends_of_isLoop {l a : A} {b : V} (h : S.IsLoop l a b) : b ∈ S.ends a := by
  obtain ⟨-, p, -, ha, -⟩ := S.ends_of_isLoop h
  simp [ha]

/-- The ends of a loop are ends of the enclosed arc. -/
theorem ends_subset_of_isLoop {l a : A} {b : V} (h : S.IsLoop l a b) :
    S.ends l ⊆ S.ends a := by
  obtain ⟨-, p, -, ha, hl⟩ := S.ends_of_isLoop h
  simp [ha, hl]

/-- The tag at an end point of the arc itself is plain. -/
theorem not_mem_notched_tag {c : A} {q : V} (hq : q ∈ S.ends c) : q ∉ (S.tag c).notched := by
  by_cases h : S.IsEnclosing c
  · obtain ⟨a, b, h⟩ := h
    rw [(tag_of_isLoop h).2]
    rintro rfl
    exact not_mem_ends_of_isLoop h hq
  · rw [(tag_of_not_isEnclosing h).2]
    exact notMem_empty q

/-- The ends of an arc are ends of its tagged arc. -/
theorem ends_subset_ends_tag (c : A) : S.ends c ⊆ S.ends (S.tag c).arc := by
  by_cases h : S.IsEnclosing c
  · obtain ⟨a, b, h⟩ := h
    rw [(tag_of_isLoop h).1]
    exact ends_subset_of_isLoop h
  · rw [(tag_of_not_isEnclosing h).1]

/-- An arc is determined by its tagged arc. -/
theorem tag_injective : Function.Injective S.tag := by
  intro c d h
  by_cases hc : S.IsEnclosing c
  · obtain ⟨a, b, hc⟩ := hc
    by_cases hd : S.IsEnclosing d
    · obtain ⟨a', b', hd⟩ := hd
      have ha := congrArg Tagged.arc h
      have hb := congrArg Tagged.notched h
      rw [(tag_of_isLoop hc).1, (tag_of_isLoop hd).1] at ha
      rw [(tag_of_isLoop hc).2, (tag_of_isLoop hd).2, singleton_eq_singleton_iff] at hb
      exact S.isLoop_unique hc (ha ▸ hb ▸ hd)
    · have hb := congrArg Tagged.notched h
      rw [(tag_of_isLoop hc).2, (tag_of_not_isEnclosing hd).2] at hb
      exact absurd hb (singleton_ne_empty b)
  · by_cases hd : S.IsEnclosing d
    · obtain ⟨a', b', hd⟩ := hd
      have hb := congrArg Tagged.notched h
      rw [(tag_of_not_isEnclosing hc).2, (tag_of_isLoop hd).2] at hb
      exact absurd hb.symm (singleton_ne_empty b')
    · have ha := congrArg Tagged.arc h
      rwa [(tag_of_not_isEnclosing hc).1, (tag_of_not_isEnclosing hd).1] at ha

/-- Compatible arcs have compatible tagged arcs. -/
theorem compatible_tag {c d : A} (h : S.Compatible c d) : (S.tag c).Compatible (S.tag d) := by
  by_cases hcd : c = d
  · subst hcd
    exact Tagged.compatible_refl _
  -- two arcs of which the first is a loop around `a` and `b`
  have key : ∀ {l a c : A} {b : V}, S.IsLoop l a b → c ≠ l → S.Compatible c l →
      ¬ S.IsEnclosing c → (S.tag l).Compatible (S.tag c) := by
    intro l a c b hl hcl hc hce
    obtain ⟨e1, e2⟩ := tag_of_isLoop hl
    obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing hce
    by_cases hca : c = a
    · obtain ⟨-, p, hp, ha, -⟩ := S.ends_of_isLoop hl
      refine ⟨?_, fun hne => absurd (by rw [e1, f1, hca]) hne, fun _ => ⟨p, ?_, ?_⟩⟩
      · rw [e1, f1, hca]
        exact S.compatible_refl a
      · rw [e1, ha]
        simp
      · simp [e2, f2, hp]
    · obtain ⟨h1, h2⟩ := (S.compatible_loop_iff hl hca).1 hc
      refine ⟨?_, fun _ p hp hp' => ?_, fun he => ?_⟩
      · rw [e1, f1]
        exact S.compatible_symm h1
      · rw [f1] at hp'
        have : p ≠ b := fun e => h2 (e ▸ hp')
        simp [e2, f2, this]
      · rw [e1, f1] at he
        exact absurd he.symm hca
  by_cases hc : S.IsEnclosing c
  · by_cases hd : S.IsEnclosing d
    · obtain ⟨a, b, hc⟩ := hc
      obtain ⟨a', b', hd⟩ := hd
      obtain ⟨e1, e2⟩ := tag_of_isLoop hc
      obtain ⟨f1, f2⟩ := tag_of_isLoop hd
      have hda : d ≠ a := fun e => not_isEnclosing_of_isLoop hc ⟨a', b', e ▸ hd⟩
      obtain ⟨h1, h2⟩ := (S.compatible_loop_iff hc hda).1 (S.compatible_symm h)
      have haa : a ≠ a' := by
        intro e
        subst e
        obtain ⟨-, p, hp, ha, -⟩ := S.ends_of_isLoop hc
        obtain ⟨-, p', hp', ha', hdl⟩ := S.ends_of_isLoop hd
        have hb : b ∈ ({p', b'} : Set V) := ha' ▸ mem_ends_of_isLoop hc
        rcases hb with rfl | rfl
        · exact h2 (by rw [hdl]; exact rfl)
        · exact hcd (S.isLoop_unique hc hd)
      obtain ⟨h3, h4⟩ := (S.compatible_loop_iff hd haa).1 (S.compatible_symm h1)
      refine ⟨?_, fun _ p hp hp' => ?_, fun he => ?_⟩
      · rw [e1, f1]
        exact h3
      · rw [e1] at hp
        rw [f1] at hp'
        rw [e2, f2, mem_singleton_iff, mem_singleton_iff]
        constructor
        · rintro rfl
          obtain ⟨-, p', -, ha', hdl⟩ := S.ends_of_isLoop hd
          rw [ha'] at hp'
          rcases hp' with rfl | h5
          · exact absurd (by rw [hdl]; exact rfl) h2
          · exact h5
        · rintro rfl
          exact absurd hp h4
      · rw [e1, f1] at he
        exact absurd he haa
    · obtain ⟨a, b, hc⟩ := hc
      exact key hc (Ne.symm hcd) (S.compatible_symm h) hd
  · by_cases hd : S.IsEnclosing d
    · obtain ⟨a', b', hd⟩ := hd
      exact Tagged.compatible_symm (key hd hcd h hc)
    · obtain ⟨e1, e2⟩ := tag_of_not_isEnclosing hc
      obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing hd
      refine ⟨?_, fun _ p _ _ => by simp [e2, f2], fun he => ?_⟩
      · rw [e1, f1]
        exact h
      · rw [e1, f1] at he
        exact absurd he hcd

end ArcSystem

end MarkedSurface
