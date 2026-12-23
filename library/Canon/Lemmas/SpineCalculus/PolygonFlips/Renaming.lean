/-
Flip sequences with renamed vertices.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Fronts

/-!
# Renaming the vertices of flip sequences

An injective renaming of the vertices carries flips, the flip across four given points and so the
sequences of triangulations under layers.  A flip across four points changes exactly the
triangles among them.

## Main results

* `SpineCalculus.PolygonFlips.IsFlip.image`, `exists_flips_of_image`, `layerSeq_image`.
* `SpineCalculus.PolygonFlips.IsFlip.exists_quad`: the points of a flip across four points.
-/

open Finset Function

namespace SpineCalculus.PolygonFlips

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {f : ι → ι'}

/-- An injective renaming carries flips. -/
theorem IsFlip.image (hf : Injective f) {A B : Triangles ι} (h : IsFlip A B) :
    IsFlip (A.image (Finset.image f)) (B.image (Finset.image f)) := by
  obtain ⟨a, b, c, d, X, hn, hX, rfl, rfl⟩ := h
  refine ⟨f a, f b, f c, f d, X.image (Finset.image f), hn.map hf, ?_, ?_, ?_⟩
  · have := (disjoint_image (Finset.image_injective hf)).2 hX
    simpa only [image_insert, image_singleton] using this
  all_goals simp only [image_union, image_insert, image_singleton]

/-- A flip of a renamed triangle set is a renamed flip. -/
theorem IsFlip.exists_of_image (hf : Injective f) {A : Triangles ι} {B' : Triangles ι'}
    (h : IsFlip (A.image (Finset.image f)) B') :
    ∃ B, B.image (Finset.image f) = B' ∧ IsFlip A B := by
  obtain ⟨a, b, c, d, X, hn, hX, hA, rfl⟩ := h
  have hrange : ∀ x ∈ ({a, b, c, d} : Finset ι'), ∃ y, f y = x := fun x hx => by
    obtain ⟨s, hs, hxs⟩ : ∃ s ∈ ({{a, b, c}, {a, c, d}} : Triangles ι'), x ∈ s := by
      simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at hx ⊢
      tauto
    obtain ⟨t, -, rfl⟩ := mem_image.1 (hA ▸ mem_union_left X hs)
    exact (mem_image.1 hxs).imp fun _ hy => hy.2
  obtain ⟨a, rfl⟩ := hrange a (by simp)
  obtain ⟨b, rfl⟩ := hrange b (by simp)
  obtain ⟨c, rfl⟩ := hrange c (by simp)
  obtain ⟨d, rfl⟩ := hrange d (by simp)
  obtain ⟨X, -, rfl⟩ := subset_image_iff.1 (hA ▸ subset_union_right : X ⊆ _)
  refine ⟨{{a, b, d}, {b, c, d}} ∪ X, by simp only [image_union, image_insert, image_singleton],
    a, b, c, d, X, (List.nodup_map_iff hf (l := [a, b, c, d])).1 hn, ?_, ?_, rfl⟩
  · refine (disjoint_image (Finset.image_injective hf)).1 ?_
    simpa only [image_insert, image_singleton] using hX
  · refine Finset.image_injective (Finset.image_injective hf) ?_
    simpa only [image_union, image_insert, image_singleton] using hA

/-- A sequence of flips from a renamed triangle set is a renamed sequence of flips. -/
theorem exists_flips_of_image (hf : Injective f) {A : Triangles ι} {n : ℕ} {R : ℕ → Triangles ι'}
    (h0 : R 0 = A.image (Finset.image f)) (hR : ∀ j < n, IsFlip (R j) (R (j + 1))) :
    ∃ r : ℕ → Triangles ι, r 0 = A ∧ (∀ j ≤ n, R j = (r j).image (Finset.image f)) ∧
      ∀ j < n, IsFlip (r j) (r (j + 1)) := by
  have hinj : Injective (Finset.image (Finset.image f)) :=
    Finset.image_injective (Finset.image_injective hf)
  have hex : ∀ j ≤ n, ∃ B : Triangles ι, R j = B.image (Finset.image f) := fun j hj => by
    induction j with
    | zero => exact ⟨A, h0⟩
    | succ j ih =>
      obtain ⟨B, hB⟩ := ih (by omega)
      obtain ⟨B', hB', -⟩ := (hB ▸ hR j hj).exists_of_image hf
      exact ⟨B', hB'.symm⟩
  choose! r hr using hex
  refine ⟨r, hinj ((hr 0 (Nat.zero_le n)).symm.trans h0), hr, fun j hj => ?_⟩
  obtain ⟨B, hB, hflip⟩ := (hr j hj.le ▸ hR j hj).exists_of_image hf
  rwa [hinj (hB.trans (hr (j + 1) hj))] at hflip

/-- An injective renaming carries the flip across four points. -/
theorem flipAcross_image (hf : Injective f) (A : Triangles ι) (Q : Finset ι) :
    flipAcross (A.image (Finset.image f)) (Q.image f) =
      (flipAcross A Q).image (Finset.image f) := by
  have hP : (Q.image f).powersetCard 3 = (Q.powersetCard 3).image (Finset.image f) := by
    ext s
    simp only [mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨hs, h3⟩
      obtain ⟨s, hs', rfl⟩ := subset_image_iff.1 hs
      exact ⟨s, ⟨coe_subset.1 hs', by rwa [card_image_of_injective _ hf] at h3⟩, rfl⟩
    · rintro ⟨s, ⟨hs, h3⟩, rfl⟩
      exact ⟨image_subset_image hs, by rwa [card_image_of_injective _ hf]⟩
  rw [flipAcross, flipAcross, hP, ← image_sdiff _ _ (Finset.image_injective hf),
    ← image_sdiff _ _ (Finset.image_injective hf), ← image_union]

/-- An injective renaming carries the triangulations under layers. -/
theorem layerSeq_image (hf : Injective f) (A : Triangles ι) (l : List (Finset ι)) :
    layerSeq (A.image (Finset.image f)) (l.map (Finset.image f)) =
      (layerSeq A l).map (Finset.image (Finset.image f)) := by
  induction l generalizing A with
  | nil => rfl
  | cons Q l ih => rw [List.map_cons, layerSeq, layerSeq, flipAcross_image hf, ih, List.map_cons]

/-- There is one triangulation more than there are layers. -/
theorem length_layerSeq (A : Triangles ι) (l : List (Finset ι)) :
    (layerSeq A l).length = l.length + 1 := by
  induction l generalizing A with
  | nil => rfl
  | cons Q l ih => rw [layerSeq, List.length_cons, ih, List.length_cons]

/-- The first triangulation is the given one. -/
theorem getElem_layerSeq_zero (A : Triangles ι) (l : List (Finset ι)) :
    (layerSeq A l)[0]'(by rw [length_layerSeq]; omega) = A := by
  cases l <;> rfl

/-- The next triangulation is the flip across the next layer. -/
theorem getElem_layerSeq_succ (A : Triangles ι) (l : List (Finset ι)) {j : ℕ}
    (hj : j < l.length) :
    (layerSeq A l)[j + 1]'(by rw [length_layerSeq]; omega) =
      flipAcross ((layerSeq A l)[j]'(by rw [length_layerSeq]; omega)) l[j] := by
  induction l generalizing A j with
  | nil => simp at hj
  | cons Q l ih =>
    cases j with
    | zero => simp [layerSeq, getElem_layerSeq_zero]
    | succ j => simpa [layerSeq] using ih (flipAcross A Q) (by simpa using hj)

/-- A flip across four points exchanges two triangles with these four vertices. -/
theorem IsFlip.exists_quad {A : Triangles ι} {Q : Finset ι} (hQ : Q.card = 4)
    (h : IsFlip A (flipAcross A Q)) :
    ∃ s t, s ∈ A ∧ t ∈ A ∧ s ∉ flipAcross A Q ∧ t ∉ flipAcross A Q ∧ s ∪ t = Q := by
  obtain ⟨a, b, c, d, X, hn, hX, hA, hB⟩ := h
  have hne := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hne
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hne
  simp only [disjoint_insert_right, disjoint_singleton_right] at hX
  have hs : ({a, b, c} : Finset ι) ∈ A ∧ ({a, b, c} : Finset ι) ∉ flipAcross A Q := by
    refine ⟨hA ▸ by simp, fun hm => ?_⟩
    rw [hB] at hm
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (e | e) | hm
    · have : c ∈ ({a, b, d} : Finset ι) := e ▸ by simp
      simp at this
      grind
    · have : a ∈ ({b, c, d} : Finset ι) := e ▸ by simp
      simp at this
      grind
    · exact hX.1 hm
  have ht : ({a, c, d} : Finset ι) ∈ A ∧ ({a, c, d} : Finset ι) ∉ flipAcross A Q := by
    refine ⟨hA ▸ by simp, fun hm => ?_⟩
    rw [hB] at hm
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (e | e) | hm
    · have : c ∈ ({a, b, d} : Finset ι) := e ▸ by simp
      simp at this
      grind
    · have : a ∈ ({b, c, d} : Finset ι) := e ▸ by simp
      simp at this
      grind
    · exact hX.2.1 hm
  have hsub : ∀ {r : Finset ι}, r ∈ A → r ∉ flipAcross A Q → r ⊆ Q := fun {r} hr hn => by
    by_contra hrQ
    exact hn (mem_union_left _ (mem_sdiff.2 ⟨hr, fun hm => hrQ (mem_powersetCard.1 hm).1⟩))
  refine ⟨_, _, hs.1, ht.1, hs.2, ht.2,
    eq_of_subset_of_card_le (union_subset (hsub hs.1 hs.2) (hsub ht.1 ht.2)) ?_⟩
  rw [hQ]
  have h4 : ({a, b, c, d} : Finset ι).card = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  exact h4.symm.trans_le (card_le_card fun x hx => by
    simp only [mem_insert, mem_singleton, mem_union] at hx ⊢
    tauto)

end SpineCalculus.PolygonFlips
