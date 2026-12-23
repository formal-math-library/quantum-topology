/-
Triangulated surfaces labelled by an ordered set of vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Realisation
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic

/-!
# Surfaces with labelled vertices

A surface complex whose vertices are labelled increasingly in an ordered set is recorded by the
set of the labels of its triangles.  The three elementary steps change this set as a flip, a merge
and a split change the complex.

## Main definitions

* `IsLabelled`: the complex of a set of labelled triangles.
* `SamePoints`: two triangulations have one point at each place of some labelled edges.

## Main results

* `IsLabelled.flip`, `IsLabelled.merge`, `IsLabelled.split`: the steps.
* `IsLabelled.exists_numbering`: two surfaces with one set of labelled triangles.
-/

open Set Function AbstractSimplicialComplex TriangulationB
open scoped Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {V : Type*} [LinearOrder V] {n n' : ℕ}

/-- The vertices of the simplices `F` are labelled increasingly by `ρ`, and `F` consists of the
nonempty sets of vertices with labels in a triangle of `X`. -/
structure IsLabelled (F : Set (Finset (Fin n))) (ρ : Fin n → V) (X : Finset (Finset V)) : Prop where
  strictMono : StrictMono ρ
  card_eq : ∀ t ∈ X, t.card = 3
  mem_range : ∀ t ∈ X, ∀ u ∈ t, ∃ i, ρ i = u
  faces_iff : ∀ s, s ∈ F ↔ s.Nonempty ∧ ∃ t ∈ X, s.image ρ ⊆ t

variable {F : Set (Finset (Fin n))} {F' : Set (Finset (Fin n'))} {ρ : Fin n → V}

/-- Two surfaces with one set of labelled triangles differ by a numbering. -/
theorem IsLabelled.exists_numbering {ρ' : Fin n' → V} {X : Finset (Finset V)}
    (h : IsLabelled F ρ X) (h' : IsLabelled F' ρ' X) (hF : ∀ i, {i} ∈ F) (hF' : ∀ i, {i} ∈ F') :
    ∃ φ : Fin n' → Fin n, StrictMono φ ∧ Surjective φ ∧ (∀ i, ρ (φ i) = ρ' i) ∧
      ∀ s, s ∈ F' ↔ s.image φ ∈ F := by
  have hto : ∀ i, ∃ l, ρ l = ρ' i := fun i => by
    obtain ⟨-, t, ht, hsub⟩ := (h'.faces_iff _).1 (hF' i)
    exact h.mem_range t ht _ (hsub (by simp))
  choose φ hφ using hto
  refine ⟨φ, fun i l hil => h.strictMono.lt_iff_lt.1 (by rw [hφ, hφ]; exact h'.strictMono hil),
    fun l => ?_, hφ, fun s => ?_⟩
  · obtain ⟨-, t, ht, hsub⟩ := (h.faces_iff _).1 (hF l)
    obtain ⟨i, hi⟩ := h'.mem_range t ht (ρ l) (hsub (by simp))
    exact ⟨i, h.strictMono.injective ((hφ i).trans hi)⟩
  · rw [h'.faces_iff, h.faces_iff, Finset.image_nonempty, Finset.image_image,
      show ρ ∘ φ = ρ' from funext hφ]

variable {φ : Fin n' → Fin n} {a b c d x : Fin n}

/-- **A flip of labelled triangles.** -/
theorem IsLabelled.flip {R : Finset (Finset V)}
    (h : IsLabelled F ρ (insert {ρ a, ρ b, ρ c} (insert {ρ a, ρ b, ρ d} R)))
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hold : ∀ t ∈ R, ρ a ∈ t → ρ b ∉ t) (hφ : StrictMono φ) (hφs : Surjective φ)
    (hF' : ∀ s, s ∈ F' ↔ (s.image φ ∈ F ∧ ¬{a, b} ⊆ s.image φ) ∨
      s.Nonempty ∧ (s.image φ ⊆ {a, c, d} ∨ s.image φ ⊆ {b, c, d})) :
    IsLabelled F' (ρ ∘ φ) (insert {ρ a, ρ c, ρ d} (insert {ρ b, ρ c, ρ d} R)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hρ := h.strictMono.injective
  refine ⟨h.strictMono.comp hφ, fun t ht => ?_, fun t ht u hu => ?_, fun s => ?_⟩
  · simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact Finset.card_eq_three.2 ⟨_, _, _, hρ.ne h2, hρ.ne h3, hρ.ne h6, rfl⟩
    · exact Finset.card_eq_three.2 ⟨_, _, _, hρ.ne h4, hρ.ne h5, hρ.ne h6, rfl⟩
    · exact h.card_eq t (by simp [ht])
  · obtain ⟨l, rfl⟩ : ∃ l, ρ l = u := by
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      · exact h.mem_range t (by simp [ht]) u hu
    obtain ⟨i, rfl⟩ := hφs l
    exact ⟨i, rfl⟩
  have himg : ∀ y z w : Fin n, ∀ {s : Finset (Fin n)},
      s.image ρ ⊆ {ρ y, ρ z, ρ w} ↔ s ⊆ {y, z, w} := fun y z w s => by
    rw [← Finset.image_subset_image_iff (t := {y, z, w}) hρ]
    simp
  rw [hF', ← Finset.image_image, h.faces_iff, Finset.image_nonempty]
  generalize hu : s.image φ = u
  constructor
  · rintro (⟨⟨hne', t, ht, hsub⟩, hnot⟩ | ⟨hne', hu' | hu'⟩)
    · refine ⟨hne', ?_⟩
      simp only [Finset.mem_insert] at ht ⊢
      have hsplit : ∀ e : Fin n, u ⊆ {a, b, e} →
          u ⊆ {a, e} ∨ u ⊆ {b, e} := fun e he => by
        by_cases ha : a ∈ u
        · refine Or.inl fun i hi => ?_
          have := he hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          exacts [Or.inl rfl,
            absurd (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hi)) hnot, Or.inr rfl]
        · refine Or.inr fun i hi => ?_
          have := he hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          exacts [absurd hi ha, Or.inl rfl, Or.inr rfl]
      rcases ht with rfl | rfl | ht
      · rcases hsplit c ((himg a b c).1 hsub) with hu' | hu'
        · exact ⟨_, Or.inl rfl, (himg a c d).2 (hu'.trans (by simp [Finset.subset_iff]))⟩
        · exact ⟨_, Or.inr (Or.inl rfl),
            (himg b c d).2 (hu'.trans (by simp [Finset.subset_iff]))⟩
      · rcases hsplit d ((himg a b d).1 hsub) with hu' | hu'
        · exact ⟨_, Or.inl rfl, (himg a c d).2 (hu'.trans (by simp [Finset.subset_iff]))⟩
        · exact ⟨_, Or.inr (Or.inl rfl),
            (himg b c d).2 (hu'.trans (by simp [Finset.subset_iff]))⟩
      · exact ⟨t, Or.inr (Or.inr ht), hsub⟩
    · exact ⟨hne', _, Finset.mem_insert_self _ _, (himg a c d).2 hu'⟩
    · exact ⟨hne', _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (himg b c d).2 hu'⟩
  · rintro ⟨hne', t, ht, hsub⟩
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact Or.inr ⟨hne', Or.inl ((himg a c d).1 hsub)⟩
    · exact Or.inr ⟨hne', Or.inr ((himg b c d).1 hsub)⟩
    · exact Or.inl ⟨⟨hne', t, by simp [ht], hsub⟩, fun hab => hold t ht
        (hsub (Finset.mem_image_of_mem ρ (hab (by simp))))
        (hsub (Finset.mem_image_of_mem ρ (hab (by simp))))⟩

/-- What the labelled triangles at a merge give on the complex. -/
theorem IsLabelled.merge_spec {R : Finset (Finset V)}
    (h : IsLabelled F ρ (insert {ρ x, ρ b, ρ c} (insert {ρ a, ρ x, ρ c} (insert {ρ a, ρ b, ρ x} R))))
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
    (habc : {ρ a, ρ b, ρ c} ∉ R) (hx : ∀ t ∈ R, ρ x ∉ t) :
    ({x, b, c} ∈ F ∧ {a, x, c} ∈ F ∧ {a, b, x} ∈ F) ∧ {a, b, c} ∉ F ∧
      ∀ s ∈ F, x ∈ s → s ⊆ {a, b, c, x} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hρ := h.strictMono.injective
  refine ⟨⟨?_, ?_, ?_⟩, fun habcF => ?_, fun s hs hxs => ?_⟩
  · exact (h.faces_iff _).2 ⟨Finset.insert_nonempty _ _, {ρ x, ρ b, ρ c}, by simp, by simp⟩
  · exact (h.faces_iff _).2 ⟨Finset.insert_nonempty _ _, {ρ a, ρ x, ρ c}, by simp, by simp⟩
  · exact (h.faces_iff _).2 ⟨Finset.insert_nonempty _ _, {ρ a, ρ b, ρ x}, by simp, by simp⟩
  · obtain ⟨-, t, ht, hsub⟩ := (h.faces_iff _).1 habcF
    have he : ({a, b, c} : Finset (Fin n)).image ρ = t := Finset.eq_of_subset_of_card_le hsub (by
      rw [h.card_eq t ht, Finset.card_image_of_injective _ hρ,
        Finset.card_eq_three.2 ⟨a, b, c, h1, h2, h4, rfl⟩])
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | ht
    · simpa [hρ.eq_iff, h3.symm, h5.symm, h6.symm] using
        he.ge (show ρ x ∈ ({ρ x, ρ b, ρ c} : Finset V) by simp)
    · simpa [hρ.eq_iff, h3.symm, h5.symm, h6.symm] using
        he.ge (show ρ x ∈ ({ρ a, ρ x, ρ c} : Finset V) by simp)
    · simpa [hρ.eq_iff, h3.symm, h5.symm, h6.symm] using
        he.ge (show ρ x ∈ ({ρ a, ρ b, ρ x} : Finset V) by simp)
    · exact habc (by simpa [← he] using ht)
  · obtain ⟨-, t, ht, hsub⟩ := (h.faces_iff _).1 hs
    intro i hi
    have := hsub (Finset.mem_image_of_mem ρ hi)
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton, hρ.eq_iff] at this ⊢
      rcases this with e | e | e <;> simp [e]
    · simp only [Finset.mem_insert, Finset.mem_singleton, hρ.eq_iff] at this ⊢
      rcases this with e | e | e <;> simp [e]
    · simp only [Finset.mem_insert, Finset.mem_singleton, hρ.eq_iff] at this ⊢
      rcases this with e | e | e <;> simp [e]
    · exact absurd (hsub (Finset.mem_image_of_mem ρ hxs)) (hx t ht)

/-- **A merge of labelled triangles.** -/
theorem IsLabelled.merge {R : Finset (Finset V)}
    (h : IsLabelled F ρ (insert {ρ x, ρ b, ρ c} (insert {ρ a, ρ x, ρ c} (insert {ρ a, ρ b, ρ x} R))))
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
    (hx : ∀ t ∈ R, ρ x ∉ t) (hφ : StrictMono φ) (hrange : ∀ i, i ∈ range φ ↔ i ≠ x)
    (hF' : ∀ s, s ∈ F' ↔ (s.image φ ∈ F ∧ ¬{x} ⊆ s.image φ) ∨
      s.Nonempty ∧ ∃ i ∈ ({x} : Finset (Fin n)), s.image φ ⊆ ({a, b, c} ∪ {x} : Finset (Fin n)).erase i) :
    IsLabelled F' (ρ ∘ φ) (insert {ρ a, ρ b, ρ c} R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hρ := h.strictMono.injective
  have herase : ({a, b, c} ∪ {x} : Finset (Fin n)).erase x = {a, b, c} := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, h | rfl⟩
      exacts [h, absurd rfl hi]
    · intro hi
      refine ⟨?_, Or.inl hi⟩
      rcases hi with rfl | rfl | rfl <;> assumption
  refine ⟨h.strictMono.comp hφ, fun t ht => ?_, fun t ht u hu => ?_, fun s => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact Finset.card_eq_three.2 ⟨_, _, _, hρ.ne h1, hρ.ne h2, hρ.ne h4, rfl⟩
    · exact h.card_eq t (by simp [ht])
  · obtain ⟨l, hl, rfl⟩ : ∃ l, l ≠ x ∧ ρ l = u := by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [⟨_, h3, rfl⟩, ⟨_, h5, rfl⟩, ⟨_, h6, rfl⟩]
      · obtain ⟨l, rfl⟩ := h.mem_range t (by simp [ht]) u hu
        exact ⟨l, fun e => hx t ht (e ▸ hu), rfl⟩
    obtain ⟨i, rfl⟩ := (hrange l).2 hl
    exact ⟨i, rfl⟩
  simp only [hF', Finset.mem_singleton, exists_eq_left, herase, Finset.singleton_subset_iff]
  rw [← Finset.image_image, h.faces_iff, Finset.image_nonempty]
  have hxs : x ∉ s.image φ := fun hxs => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hxs
    exact (hrange x).1 ⟨i, hi⟩ rfl
  generalize s.image φ = u at hxs
  have himg : u ⊆ {a, b, c} ↔ u.image ρ ⊆ {ρ a, ρ b, ρ c} := by
    rw [← Finset.image_subset_image_iff (t := ({a, b, c} : Finset (Fin n))) hρ]
    simp
  constructor
  · rintro (⟨⟨hne', t, ht, hsub⟩, -⟩ | ⟨hne', hu⟩)
    · refine ⟨hne', ?_⟩
      by_cases htR : t ∈ R
      · exact ⟨t, Finset.mem_insert_of_mem htR, hsub⟩
      refine ⟨_, Finset.mem_insert_self _ _, fun v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      have hix : i ≠ x := fun e => hxs (e ▸ hi)
      have := hsub (Finset.mem_image_of_mem ρ hi)
      simp only [Finset.mem_insert, htR, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, hρ.eq_iff, hix, false_or, or_false]
          at this ⊢ <;>
        rcases this with e | e <;> simp [e]
    · exact ⟨hne', _, Finset.mem_insert_self _ _, himg.1 hu⟩
  · rintro ⟨hne', t, ht, hsub⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact Or.inr ⟨hne', himg.2 hsub⟩
    · exact Or.inl ⟨⟨hne', t, by simp [ht], hsub⟩, hxs⟩

/-- **A split of labelled triangles.** -/
theorem IsLabelled.split {R : Finset (Finset V)} {a b c : Fin n} {φ : Fin n → Fin n'}
    {x : Fin n'} {ρ' : Fin n' → V}
    (h : IsLabelled F ρ (insert {ρ a, ρ b, ρ c} R)) (hne : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (habc : {ρ a, ρ b, ρ c} ∉ R) (hx : ∀ t ∈ R, ρ' x ∉ t) (hρ' : StrictMono ρ')
    (hρφ : ∀ i, ρ' (φ i) = ρ i) (hrange : ∀ i, i ∈ range φ ↔ i ≠ x)
    (hF' : ∀ s, s ∈ F' ↔ (∃ t ∈ F, ¬{a, b, c} ⊆ t ∧ t.image φ = s) ∨
      s.Nonempty ∧ (s ⊆ {x, φ b, φ c} ∨ s ⊆ {φ a, x, φ c} ∨ s ⊆ {φ a, φ b, x})) :
    IsLabelled F' ρ' (insert {ρ' x, ρ b, ρ c} (insert {ρ a, ρ' x, ρ c}
      (insert {ρ a, ρ b, ρ' x} R))) := by
  obtain ⟨h1, h2, h4⟩ := hne
  have hρ := h.strictMono.injective
  have hx' : ∀ i, ρ i ≠ ρ' x := fun i e => (hrange _).1 ⟨i, rfl⟩
    (hρ'.injective ((hρφ i).trans e))
  refine ⟨hρ', fun t ht => ?_, fun t ht u hu => ?_, fun s => ?_⟩
  · simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | ht
    · exact Finset.card_eq_three.2 ⟨_, _, _, (hx' b).symm, (hx' c).symm, hρ.ne h4, rfl⟩
    · exact Finset.card_eq_three.2 ⟨_, _, _, hx' a, hρ.ne h2, (hx' c).symm, rfl⟩
    · exact Finset.card_eq_three.2 ⟨_, _, _, hρ.ne h1, hx' a, hx' b, rfl⟩
    · exact h.card_eq t (by simp [ht])
  · simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨x, rfl⟩, ⟨_, hρφ b⟩, ⟨_, hρφ c⟩]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨_, hρφ a⟩, ⟨x, rfl⟩, ⟨_, hρφ c⟩]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨_, hρφ a⟩, ⟨_, hρφ b⟩, ⟨x, rfl⟩]
    · obtain ⟨l, rfl⟩ := h.mem_range t (by simp [ht]) u hu
      exact ⟨φ l, hρφ l⟩
  have himg : ∀ p q r : Fin n', s ⊆ {p, q, r} ↔ s.image ρ' ⊆ {ρ' p, ρ' q, ρ' r} := fun p q r => by
    rw [← Finset.image_subset_image_iff (t := ({p, q, r} : Finset (Fin n'))) hρ'.injective]
    simp
  rw [hF']
  constructor
  · rintro (⟨t, ht, hnot, rfl⟩ | ⟨hne', hs⟩)
    · obtain ⟨hne', u, hu, hsub⟩ := (h.faces_iff t).1 ht
      refine ⟨hne'.image φ, ?_⟩
      rw [Finset.image_image, show ρ' ∘ φ = ρ from funext hρφ]
      by_cases huR : u ∈ R
      · exact ⟨u, by simp [huR], hsub⟩
      obtain rfl := (Finset.mem_insert.1 hu).resolve_right huR
      obtain ⟨z, hz, hzt⟩ : ∃ z ∈ ({a, b, c} : Finset (Fin n)), z ∉ t := by
        by_contra hall
        push Not at hall
        exact hnot hall
      have hsub' : ∀ v ∈ t.image ρ, v ∈ ({ρ a, ρ b, ρ c} : Finset V) ∧ v ≠ ρ z := fun v hv =>
        ⟨hsub hv, fun e => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
          exact hzt (hρ e ▸ hi)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · refine ⟨{ρ' x, ρ b, ρ c}, by simp, fun v hv => ?_⟩
        obtain ⟨hv1, hv2⟩ := hsub' v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, hv2, false_or] at hv1 ⊢
        exact Or.inr hv1
      · refine ⟨{ρ a, ρ' x, ρ c}, by simp, fun v hv => ?_⟩
        obtain ⟨hv1, hv2⟩ := hsub' v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, hv2, false_or] at hv1 ⊢
        exact hv1.imp_right Or.inr
      · refine ⟨{ρ a, ρ b, ρ' x}, by simp, fun v hv => ?_⟩
        obtain ⟨hv1, hv2⟩ := hsub' v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, hv2, or_false] at hv1 ⊢
        exact hv1.imp_right Or.inl
    · refine ⟨hne', ?_⟩
      rcases hs with hs | hs | hs
      · exact ⟨{ρ' x, ρ b, ρ c}, by simp, by rw [← hρφ b, ← hρφ c]; exact (himg _ _ _).1 hs⟩
      · exact ⟨{ρ a, ρ' x, ρ c}, by simp, by rw [← hρφ a, ← hρφ c]; exact (himg _ _ _).1 hs⟩
      · exact ⟨{ρ a, ρ b, ρ' x}, by simp, by rw [← hρφ a, ← hρφ b]; exact (himg _ _ _).1 hs⟩
  · rintro ⟨hne', u, hu, hsub⟩
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | rfl | rfl | hu
    · exact Or.inr ⟨hne', Or.inl ((himg _ _ _).2 (by rwa [hρφ, hρφ]))⟩
    · exact Or.inr ⟨hne', Or.inr (Or.inl ((himg _ _ _).2 (by rwa [hρφ, hρφ])))⟩
    · exact Or.inr ⟨hne', Or.inr (Or.inr ((himg _ _ _).2 (by rwa [hρφ, hρφ])))⟩
    · obtain ⟨t, ht⟩ : ∃ t : Finset (Fin n), t.image φ = s := by
        refine ⟨Finset.univ.filter fun i => φ i ∈ s, Finset.ext fun y => ?_⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hy => ?_⟩
        obtain ⟨i, rfl⟩ := (hrange y).2 fun e => hx u hu (e ▸ hsub (Finset.mem_image_of_mem ρ' hy))
        exact ⟨i, hy, rfl⟩
      subst ht
      rw [Finset.image_image, show ρ' ∘ φ = ρ from funext hρφ] at hsub
      refine Or.inl ⟨t, (h.faces_iff t).2 ⟨Finset.image_nonempty.1 hne', u, by simp [hu], hsub⟩,
        fun habct => habc ?_, rfl⟩
      have he : ({a, b, c} : Finset (Fin n)).image ρ = u := Finset.eq_of_subset_of_card_le
        ((Finset.image_subset_image habct).trans hsub) (by
          rw [h.card_eq u (by simp [hu]), Finset.card_image_of_injective _ hρ,
            Finset.card_eq_three.2 ⟨a, b, c, h1, h2, h4, rfl⟩])
      simpa [← he] using hu

/-- The place of a new label among those in use. -/
theorem exists_place {ρ : Fin n → V} (hρ : StrictMono ρ) {v : V} (hv : ∀ i, ρ i ≠ v) :
    ∃ k : Fin (n + 1), ∀ i : Fin n, (k : ℕ) ≤ i ↔ v < ρ i := by
  refine ⟨⟨(Finset.univ.filter fun i => ρ i < v).card, ?_⟩, fun i => ⟨fun hk => ?_, fun hi => ?_⟩⟩
  · exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)
  · refine (hv i).lt_or_gt.resolve_left fun hlt => ?_
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun l => ρ l < v := fun l hl =>
      Finset.mem_filter.2 ⟨Finset.mem_univ l, (hρ.monotone (Finset.mem_Iic.1 hl)).trans_lt hlt⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    exact absurd (hc.trans hk) (Nat.not_succ_le_self _)
  · have hsub : (Finset.univ.filter fun l => ρ l < v) ⊆ Finset.Iio i := fun l hl =>
      Finset.mem_Iio.2 (hρ.lt_iff_lt.1 ((Finset.mem_filter.1 hl).2.trans hi))
    exact (Finset.card_le_card hsub).trans (Fin.card_Iio i).le

/-- The labels with one more. -/
theorem exists_extended_labels {φ : Fin n → Fin n'} {x : Fin n'} (hρ : StrictMono ρ) {v : V}
    (hv : ∀ i, ρ i ≠ v) (hφ : StrictMono φ) (hrange : ∀ i, i ∈ range φ ↔ i ≠ x)
    (hplace : ∀ i, x < φ i ↔ v < ρ i) :
    ∃ ρ' : Fin n' → V, StrictMono ρ' ∧ ρ' x = v ∧ ∀ i, ρ' (φ i) = ρ i := by
  classical
  let ρ' : Fin n' → V := fun y => if hy : y = x then v else ρ ((hrange y).2 hy).choose
  have h1 : ρ' x = v := dif_pos rfl
  have h2 : ∀ i, ρ' (φ i) = ρ i := fun i => by
    have hi : φ i ≠ x := (hrange _).1 ⟨i, rfl⟩
    rw [show ρ' (φ i) = _ from dif_neg hi, hφ.injective ((hrange _).2 hi).choose_spec]
  refine ⟨ρ', fun y z hyz => ?_, h1, h2⟩
  by_cases hy : y = x
  · obtain ⟨i, rfl⟩ := (hrange z).2 fun e => hyz.ne (hy.trans e.symm)
    rw [hy, h1, h2]
    exact (hplace i).1 (hy ▸ hyz)
  obtain ⟨i, rfl⟩ := (hrange y).2 hy
  by_cases hz : z = x
  · rw [hz, h1, h2]
    exact (hv i).lt_or_gt.resolve_right fun h => lt_asymm (hz ▸ hyz) ((hplace i).2 h)
  obtain ⟨l, rfl⟩ := (hrange z).2 hz
  rw [h2, h2]
  exact hρ (hφ.lt_iff_lt.1 hyz)

section Points

variable {M : Type*} [TopologicalSpace M]

/-- The triangulations `T` and `T'` have one point at each place of the edges with labels in
`E`. -/
def SamePoints (T T' : TriangulationB M) (ρ : Fin T.numVertices → V)
    (ρ' : Fin T'.numVertices → V) (E : Set (Finset V)) : Prop :=
  ∀ (i j : Fin T.numVertices) (i' j' : Fin T'.numVertices), ρ i = ρ' i' → ρ j = ρ' j' →
    {ρ i, ρ j} ∈ E → ∀ (z : stdSimplex ℝ (Fin 2))
      (hz : (stdSimplex.map ![i, j] z : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hz' : (stdSimplex.map ![i', j'] z : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization),
      T.toHomeomorph ⟨_, hz⟩ = T'.toHomeomorph ⟨_, hz'⟩

variable {T T' T'' : TriangulationB M} {E : Set (Finset V)}

theorem SamePoints.refl {ρ : Fin T.numVertices → V} (hρ : Injective ρ) :
    SamePoints T T ρ ρ E := fun i j i' j' hi hj _ z hz hz' => by
  obtain rfl := hρ hi
  obtain rfl := hρ hj
  rfl

theorem SamePoints.symm {ρ : Fin T.numVertices → V} {ρ' : Fin T'.numVertices → V}
    (h : SamePoints T T' ρ ρ' E) : SamePoints T' T ρ' ρ E :=
  fun i j i' j' hi hj he z hz hz' =>
    (h i' j' i j hi.symm hj.symm (by rwa [← hi, ← hj]) z hz' hz).symm

/-- Through a triangulation with all these edges. -/
theorem SamePoints.trans {ρ : Fin T.numVertices → V} {ρ' : Fin T'.numVertices → V}
    {ρ'' : Fin T''.numVertices → V} (h : SamePoints T T' ρ ρ' E) (h' : SamePoints T' T'' ρ' ρ'' E)
    {X : Finset (Finset V)} (hl : IsLabelled T'.faces ρ' X)
    (hcov : ∀ e ∈ E, ∃ t ∈ X, e ⊆ t) : SamePoints T T'' ρ ρ'' E := by
  intro i j i'' j'' hi hj he z hz hz''
  obtain ⟨t, ht, hsub⟩ := hcov _ he
  obtain ⟨i', hi'⟩ := hl.mem_range t ht (ρ i) (hsub (by simp))
  obtain ⟨j', hj'⟩ := hl.mem_range t ht (ρ j) (hsub (by simp))
  have hface : ({i', j'} : Finset _) ∈ T'.faces := (hl.faces_iff _).2
    ⟨Finset.insert_nonempty _ _, t, ht, by simpa [hi', hj'] using hsub⟩
  have hz' : (stdSimplex.map ![i', j'] z : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization :=
    T'.complex.map_mem_realization _ hface (fun k => by fin_cases k <;> simp) z
  exact (h i j i' j' hi'.symm hj'.symm he z hz hz').trans
    (h' i' j' i'' j'' (hi'.trans hi) (hj'.trans hj) (by rwa [hi', hj']) z hz' hz'')

/-- From equal points wherever not all of `A` has weight. -/
theorem samePoints_of_forall_not_subset {ρ : Fin T.numVertices → V}
    {φ : Fin T'.numVertices → Fin T.numVertices} (hρ : Injective ρ)
    {A : Finset (Fin T.numVertices)} (hA : ∀ e ∈ E, ¬A.image ρ ⊆ e)
    (hpoint : ∀ (y : stdSimplex ℝ (Fin T'.numVertices))
      (hy' : (y : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization)
      (hy : (stdSimplex.map φ y : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      ¬A ⊆ (carrier y).image φ → T'.toHomeomorph ⟨_, hy'⟩ = T.toHomeomorph ⟨_, hy⟩) :
    SamePoints T T' ρ (ρ ∘ φ) E := by
  intro i j i' j' hi hj he z hz hz'
  obtain rfl : i = φ i' := hρ hi
  obtain rfl : j = φ j' := hρ hj
  have hm : stdSimplex.map φ (stdSimplex.map ![i', j'] z) = stdSimplex.map ![φ i', φ j'] z := by
    rw [stdSimplex.map_comp_apply, show φ ∘ ![i', j'] = ![φ i', φ j'] from
      funext fun k => by fin_cases k <;> rfl]
  refine ((hpoint _ hz' (by rw [hm]; exact hz) fun hsub => hA _ he fun v hv => ?_).trans
    (congrArg _ (Subtype.ext (congrArg (fun q : stdSimplex ℝ _ => (q : _ → ℝ)) hm :)))).symm
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (hsub hl)
  have hq' : q ∈ ({i', j'} : Finset _) := by_contra fun hn => mem_carrier.1 hq
    ((map_mem_closedFace ![i', j'] (s := {i', j'}) (fun k => by fin_cases k <;> simp) z).2 q hn)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq' ⊢
  rcases hq' with rfl | rfl <;> simp

end Points

end ShortProofs.TuraevViroExtended
