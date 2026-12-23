/-
Rows of points of lines and walls on decorated spheres.
-/
import Canon.Lemmas.Supplements.RTDefect.Rows

/-!
# Rows without vertices in regions

The vertices in regions can be left out of a row, one after the other.

## Main results

* `Supplements.IsGuided.exists_removal`: one vertex is left out.
* `Supplements.IsGuided.exists_marks`: only points of lines and walls remain.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe u v

namespace Supplements

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S S' : StratifiedComplex (HigherLabel P E) 1} {R : Set (ℕ × ℕ)} {M : Set ℕ} {a b w p q : ℕ}

/-- The pairs in a row at a vertex `c` in it. No pair consists of the two neighbours of `c`. -/
theorem eq_or_eq_and_ne_of_mem_arrows {A B : List ℕ} {p c q : ℕ} {r : ℕ × ℕ}
    (hn : (A ++ p :: c :: q :: B).Nodup) (h : r ∈ arrows (A ++ p :: c :: q :: B)) :
    (∀ u, ({r.1, r.2} : Finset ℕ) = {c, u} → u = p ∨ u = q) ∧ ({r.1, r.2} : Finset ℕ) ≠ {p, q} := by
  have h : r = (p, c) ∨ r = (c, q) ∨ r ∈ arrows (A ++ [p]) ∨ r ∈ arrows (q :: B) := by
    rcases mem_arrows_append h with h | h
    · exact .inr (.inr (.inl h))
    rcases mem_arrows_append (A := [p]) h with h | h
    · exact .inl (mem_arrows_pair.1 h)
    rcases mem_arrows_append (A := [c]) h with h | h
    · exact .inr (.inl (mem_arrows_pair.1 h))
    · exact .inr (.inr (.inr h))
  have hm {l : List ℕ} (h : r ∈ arrows l) : r.1 ∈ l ∧ r.2 ∈ l := by
    simpa using List.IsInfix.subset h
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hn
  simp only [ne_eq, ← Finset.coe_inj, Finset.coe_pair, Set.pair_eq_pair_iff]
  rcases h with rfl | rfl | h | h
  · grind
  · grind
  · have := hm h
    grind
  · have := hm h
    grind

/-- The pairs in a row after a vertex is left out. -/
theorem eq_or_mem_arrows {A B : List ℕ} {p c q : ℕ} {r : ℕ × ℕ}
    (h : r ∈ arrows (A ++ p :: q :: B)) : r = (p, q) ∨ r ∈ arrows (A ++ p :: c :: q :: B) := by
  rcases mem_arrows_append h with h | h
  · exact .inr (List.IsInfix.trans h ⟨[], c :: q :: B, by simp⟩)
  rcases mem_arrows_append (A := [p]) h with h | h
  · exact .inl (mem_arrows_pair.1 h)
  · exact .inr (List.IsInfix.trans h ⟨A ++ [p, c], [], by simp⟩)

/-- A vertex in a region can be left out of a row. -/
theorem IsGuided.exists_removal {A B : List ℕ} {p c q : ℕ}
    (h : IsGuided S (R ∪ arrows (A ++ p :: c :: q :: B)) M) (hM : M ⊆ S.vertices)
    (hn : (A ++ p :: c :: q :: B).Nodup) (hc : ∃ r, S.label {c} = some ⟨3, r⟩)
    (hR : ∀ r ∈ R, c ∉ ({r.1, r.2} : Finset ℕ) ∧ ({r.1, r.2} : Finset ℕ) ≠ {p, q}) :
    ∃ Q, IsFiner S Q ∧ IsGuided Q (R ∪ arrows (A ++ p :: q :: B)) M := by
  have hp : (p, c) ∈ arrows (A ++ p :: c :: q :: B) := ⟨A, q :: B, by simp⟩
  have hq : (c, q) ∈ arrows (A ++ p :: c :: q :: B) := ⟨A ++ [p], B, by simp⟩
  obtain ⟨hpc, r, hr⟩ := h.exists_region _ (.inr hp)
  obtain ⟨hcq, r', hr'⟩ := h.exists_region _ (.inr hq)
  have hpq : p ≠ q := by
    rintro rfl
    simp [List.nodup_append] at hn
  have h₁ : ∀ x ∈ R ∪ arrows (A ++ p :: c :: q :: B),
      (∀ u, ({x.1, x.2} : Finset ℕ) = {c, u} → u = p ∨ u = q) ∧
        ({x.1, x.2} : Finset ℕ) ≠ {p, q} := by
    rintro x (hx | hx)
    · exact ⟨fun u e => absurd (by rw [e]; simp) (hR x hx).1, (hR x hx).2⟩
    · exact eq_or_eq_and_ne_of_mem_arrows hn hx
  obtain ⟨Q, hQ, h₃, h₄⟩ := exists_shortcut h.isDefectSphere hc (p := p) (q := q)
    (Finset.pair_comm p c ▸ mem_faces.2 (by rw [hr]; rfl)) (mem_faces.2 (by rw [hr']; rfl))
    (by simp [hpc.symm, hcq, hpq]) (fun x hx => (h₁ x hx).1) fun x hx => (h₁ x hx).2
  have h₂ := h.of_reflTransGen hM hQ
  have key : IsTangent Q p q := fun x hx => (h₂.isTangent _ (.inr hp) x hx).of_triangle
    h₂.isDefectSphere (by simp [hpc, hcq, hpq]) (by rw [Finset.pair_comm]; exact h₃)
    (not_isWallEdge_of_region (h₂.exists_region _ (.inr hp)).2) (not_isWallEdge_of_region h₄)
  have hsub : ∀ x ∈ R ∪ arrows (A ++ p :: q :: B),
      x = (p, q) ∨ x ∈ R ∪ arrows (A ++ p :: c :: q :: B) := by
    rintro x (hx | hx)
    · exact .inr (.inl hx)
    · exact (eq_or_mem_arrows hx).imp_right .inr
  refine ⟨Q, isFiner_of_reflTransGen hQ, h₂.isDefectSphere, fun x hx => ?_, fun x hx => ?_,
    h₂.exists_piece⟩
  · rcases hsub x hx with rfl | hx
    exacts [⟨hpq, h₄⟩, h₂.exists_region x hx]
  · rcases hsub x hx with rfl | hx
    exacts [key, h₂.isTangent x hx]

/-- All vertices in regions can be left out of a row between two of them. -/
theorem IsGuided.exists_marks {x y : ℕ} {U : List ℕ}
    (h : IsGuided S (R ∪ arrows (x :: U ++ [y])) M) (hM : M ⊆ S.vertices)
    (hn : (x :: U ++ [y]).Nodup) (hR : ∀ r ∈ R, ∀ v ∈ U, v ∉ ({r.1, r.2} : Finset ℕ))
    (hxy : ∀ r ∈ R, ({r.1, r.2} : Finset ℕ) = {x, y} → ∃ v ∈ U, ∀ c, S.label {v} ≠ some ⟨3, c⟩) :
    ∃ Q U', IsFiner S Q ∧ IsGuided Q (R ∪ arrows (x :: U' ++ [y])) M ∧ U'.Sublist U ∧
      ∀ v ∈ U, v ∈ U' ↔ ∀ c, S.label {v} ≠ some ⟨3, c⟩ := by
  induction hU : U.length generalizing S U with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hU
    exact ⟨S, [], .refl S, h, .refl _, by simp⟩
  | succ n ih =>
    by_cases hc : ∃ c ∈ U, ∃ r, S.label {c} = some ⟨3, r⟩
    · obtain ⟨c, hcU, hc⟩ := hc
      have hV {v : ℕ} (hv : v ∈ U) : v ∈ S.vertices :=
        h.mem_vertices (l := x :: U) (e := y) Set.subset_union_right (List.mem_cons_of_mem x hv)
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hcU
      have hcAB (v) (hv : v ∈ A ++ c :: B) : v = c ∨ v ∈ A ++ B := by simpa [or_left_comm] using hv
      have hAB : (A ++ B).Sublist (A ++ c :: B) := by simp
      have hcn : c ∉ A ++ B := (List.nodup_cons.1 (List.nodup_middle.1
        (hn.sublist ((List.sublist_cons_self x _).trans (List.sublist_append_left _ [y]))))).1
      obtain ⟨A', p, hA⟩ := ((x :: A).eq_nil_or_concat').resolve_left (List.cons_ne_nil x A)
      obtain ⟨q, B', hB⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil y B)
      have e : x :: (A ++ c :: B) ++ [y] = A' ++ p :: c :: q :: B' := by
        rw [← hB, ← List.cons_append, hA]
        simp
      have e' : x :: (A ++ B) ++ [y] = A' ++ p :: q :: B' := by
        rw [← hB, ← List.cons_append, hA]
        simp
      obtain ⟨Q, h₁, h₂⟩ := (e ▸ h).exists_removal hM (e ▸ hn) hc fun r hr => by
        refine ⟨hR r hr c hcU, fun he => ?_⟩
        have hp : p ∉ A ++ c :: B := fun h => hR r hr p h (he ▸ Finset.mem_insert_self p _)
        have hq : q ∉ A ++ c :: B := fun h => hR r hr q h (by rw [he]; simp)
        obtain rfl : A = [] := by
          cases A' with
          | nil => exact (List.cons.inj hA).2
          | cons a A' => exact absurd (by simp [(List.cons.inj hA).2]) hp
        obtain rfl : B = [] := by
          cases B with
          | nil => rfl
          | cons b B => exact absurd (by simp [(List.cons.inj hB).1]) hq
        obtain ⟨rfl, rfl⟩ : x = p ∧ y = q :=
          ⟨by simpa using congrArg List.getLast? hA, (List.cons.inj hB).1⟩
        obtain ⟨v, hv, hv'⟩ := hxy r hr he
        obtain rfl := List.mem_singleton.1 hv
        obtain ⟨r, hr⟩ := hc
        exact hv' r hr
      have hl {v : ℕ} (hv : v ∈ A ++ B) : Q.label {v} = S.label {v} :=
        h₁.label_eq v (hV (hAB.subset hv))
      obtain ⟨Q', U', h₃, h₄, h₅, h₆⟩ := ih (S := Q) (U := A ++ B) (e' ▸ h₂) (hM.trans h₁.subset)
        (hn.sublist (by simp)) (fun r hr v hv => hR r hr v (hAB.subset hv)) (fun r hr e => by
          obtain ⟨v, hv, hv'⟩ := hxy r hr e
          rcases hcAB v hv with rfl | hv
          · exact absurd hc (by simpa using hv')
          · exact ⟨v, hv, hl hv ▸ hv'⟩) (by simp at hU ⊢; omega)
      refine ⟨Q', U', h₁.trans h₃, h₄, h₅.trans hAB, fun v hv => ?_⟩
      rcases hcAB v hv with rfl | hv
      · exact iff_of_false (fun h => hcn (h₅.subset h)) (by simpa using hc)
      · rw [← hl hv]
        exact h₆ v hv
    · push Not at hc
      exact ⟨S, U, .refl S, h, .refl _, fun v hv => ⟨fun _ => hc v hv, fun _ => hv⟩⟩

end Supplements

end
