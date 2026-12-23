import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.LocalReplacement
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SmoothingSum.Basic

/-!
# State sums under the Reidemeister moves

A kink multiplies the state sum by a constant. When `a * b * d + a ^ 2 + b ^ 2 = 0`, a removable
bigon multiplies it by `a * b` and a triangle slide keeps it: in both cases one of the circles in
the window makes three states cancel against each other, and the states that are left correspond.
-/

namespace Canon.UnorientedDiagram

open Finset

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram} {a b d : R}

/-- A kink multiplies the state sum by a constant that depends on its sign. -/
theorem IsKink.smoothingSum_eq {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hk : D.IsKink c s)
    (he : D.IsErasure {c} D' e) :
    D.smoothingSum a b d =
      (if (s : ℕ) % 2 = 0 then a * d + b else a + b * d) * D'.smoothingSum a b d := by
  classical
  rw [he.smoothingSum_eq a b d, smoothingSum, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have key : ∀ X ⊆ ({c} : Finset (Fin D.numCrossings)), D.stateCircles (X ∪ B.image e) =
      D'.stateCircles B + if (c ∈ X ↔ (s : ℕ) % 2 = 0) then 0 else 1 := by
    intro X hX
    have hc : c ∈ X ∪ B.image e ↔ c ∈ X := by
      simpa using fun x (_ : x ∈ B) (h : e x = c) =>
        absurd (he.apply_not_mem x) (by simp [h])
    have := hk.stateCircles_eq he (he.mem_union_image_iff hX B)
    simpa only [hc] using this
  have h0 := key ∅ (empty_subset _)
  have h1 := key {c} Subset.rfl
  rw [← insert_empty_eq c, sum_powerset_insert (notMem_empty c), powerset_empty, sum_singleton,
    sum_singleton]
  rw [← insert_empty_eq c] at h1
  simp only [h0, h1, notMem_empty, mem_insert_self, false_iff, true_iff]
  split_ifs <;> simp [pow_succ] <;> ring

section Bigon

variable {c₁ c₂ : Fin D.numCrossings} {s t : Fin 4}

/-- The state that runs across a bigon without turning back has the circles of the diagram
without the bigon. -/
theorem IsBigon.stateCircles_eq {e : Fin D'.numCrossings → Fin D.numCrossings}
    (hk : D.IsBigon c₁ c₂ s t) (he : D.IsErasure {c₁, c₂} D' e)
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : ∀ x, x ∈ B' ↔ e x ∈ B) (hc₁ : c₁ ∈ B ↔ (s : ℕ) % 2 = 1)
    (hc₂ : c₂ ∈ B ↔ (t : ℕ) % 2 = 0) : D.stateCircles B = D'.stateCircles B' := by
  classical
  obtain ⟨hne, h₁, h₂, -⟩ := hk
  let g : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x =>
    if x.1 = c₁ ∨ x.1 = c₂ then D.opposite x else D.smoothPartner B x
  let π : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
    Equiv.swap (c₁, s) (c₁, s + 3) * Equiv.swap (c₂, t) (c₂, t + 1)
  have hg : g.Involutive := fun x => by
    by_cases h : x.1 = c₁ ∨ x.1 = c₂
    · simp only [g, if_pos h]
      rw [if_pos (show (D.opposite x).1 = c₁ ∨ (D.opposite x).1 = c₂ from h)]
      exact D.opposite_involutive x
    · simp only [g, if_neg h]
      rw [if_neg (show ¬((D.smoothPartner B x).1 = c₁ ∨ (D.smoothPartner B x).1 = c₂) from h)]
      exact D.smoothPartner_involutive B x
  have hg₀ : ∀ x, g x ≠ x := fun x => by
    by_cases h : x.1 = c₁ ∨ x.1 = c₂
    · simpa [g, if_pos h] using D.opposite_ne x
    · simpa [g, if_neg h] using D.smoothPartner_ne B x
  have hπ₁ : ∀ q, π (c₁, q) = (c₁, Equiv.swap s (s + 3) q) := fun q => by
    simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.mk.injEq, hne, false_and,
      if_false, true_and]
    split_ifs <;> rfl
  have hπ₂ : ∀ q, π (c₂, q) = (c₂, Equiv.swap t (t + 1) q) := fun q => by
    simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.mk.injEq, true_and]
    split_ifs <;> simp_all
  have hπ₀ : ∀ x, x.1 ≠ c₁ → x.1 ≠ c₂ → π x = x := fun x x₁ x₂ => by
    have x₁' : ∀ r, x ≠ (c₁, r) := fun r h => x₁ (congrArg Prod.fst h)
    have x₂' : ∀ r, x ≠ (c₂, r) := fun r h => x₂ (congrArg Prod.fst h)
    simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def, x₁', x₂']
  have hedge : ∀ x, π (D.edge x) = D.edge (π x) := by
    intro x
    have h₁' : D.edge (c₂, t) = (c₁, s) := by rw [← h₁, D.edge_edge]
    have h₂' : D.edge (c₂, t + 1) = (c₁, s + 3) := by rw [← h₂, D.edge_edge]
    by_cases hx : x = (c₁, s) ∨ x = (c₁, s + 3) ∨ x = (c₂, t) ∨ x = (c₂, t + 1)
    · rcases hx with rfl | rfl | rfl | rfl <;> simp [hπ₁, hπ₂, h₁, h₂, h₁', h₂']
    · obtain ⟨x1, x2, x3, x4⟩ : x ≠ (c₁, s) ∧ x ≠ (c₁, s + 3) ∧ x ≠ (c₂, t) ∧
          x ≠ (c₂, t + 1) := by simpa [not_or] using hx
      have fix : ∀ y, y ≠ (c₁, s) → y ≠ (c₁, s + 3) → y ≠ (c₂, t) → y ≠ (c₂, t + 1) →
          π y = y := fun y y1 y2 y3 y4 => by
        simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def, y1, y2, y3, y4]
      rw [fix x x1 x2 x3 x4, fix]
      exacts [fun h => x3 (D.edge.injective (h.trans h₁'.symm)),
        fun h => x4 (D.edge.injective (h.trans h₂'.symm)),
        fun h => x1 (D.edge.injective (h.trans h₁.symm)),
        fun h => x2 (D.edge.injective (h.trans h₂.symm))]
  have hc₁' : ¬(c₁ ∈ B ↔ (s : ℕ) % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with h | h <;> simp_all
  have hpair : ∀ x, π (D.smoothPartner B x) = g (π x) := by
    rintro ⟨k, q⟩
    by_cases hk₁ : k = c₁
    · subst hk₁
      obtain ⟨r, rfl⟩ : ∃ r, q = s + r := ⟨q - s, by simp⟩
      rw [smoothPartner_add, if_neg hc₁', hπ₁, hπ₁]
      simp only [g, opposite, true_or, if_true]
      exact congrArg (Prod.mk k) (by clear * -; revert s r; decide)
    · by_cases hk₂ : k = c₂
      · subst hk₂
        obtain ⟨r, rfl⟩ : ∃ r, q = t + r := ⟨q - t, by simp⟩
        rw [smoothPartner_add, if_pos hc₂, hπ₂, hπ₂]
        simp only [g, opposite, or_true, if_true]
        exact congrArg (Prod.mk k) (by clear * -; revert t r; decide)
      · rw [hπ₀ (k, q) hk₁ hk₂, hπ₀]
        · simp [g, smoothPartner, hk₁, hk₂]
        · exact hk₁
        · exact hk₂
  have H : IsStopAt g (D.passThrough {c₁, c₂}) (Prod.map e (id : Fin 4 → Fin 4)) :=
    { kept := fun y => by simp [passThrough, he.apply_not_mem y.1]
      other := fun x hx => by
        have : x.1 ∈ ({c₁, c₂} : Finset _) := not_not.1 (mt (he.mem_range_map x).2 hx)
        simp [passThrough, g, this, show x.1 = c₁ ∨ x.1 = c₂ by simpa using this]
      map_kept := fun y => (he.mem_range_map _).2 (by
        have := he.apply_not_mem y.1
        simp only [mem_insert, mem_singleton] at this
        simp [g, this, smoothPartner]) }
  rw [stateCircles, numClassesUnder_congr π hedge hpair,
    he.numClassesUnder_eq hg hg₀ (D'.smoothPartner_involutive B').injective H rfl fun y => ?_]
  · rfl
  have hy := he.apply_not_mem y.1
  simp only [mem_insert, mem_singleton] at hy
  simp [g, hy, smoothPartner, hB y.1]

/-- The state with a circle inside a bigon has one circle more than its two neighbours there. -/
theorem IsBigon.stateCircles_add_one {B B' : Finset (Fin D.numCrossings)}
    {c : Fin D.numCrossings} (hk : D.IsBigon c₁ c₂ s t) (hc₁ : c₁ ∈ B ↔ (s : ℕ) % 2 = 0)
    (hc₂ : c₂ ∈ B ↔ (t : ℕ) % 2 = 1) (hc : c = c₁ ∨ c = c₂)
    (h : ∀ x, x ≠ c → (x ∈ B ↔ x ∈ B')) (hflip : ¬(c ∈ B ↔ c ∈ B')) :
    D.stateCircles B' + 1 = D.stateCircles B := by
  obtain ⟨hne, h₁, h₂, -⟩ := hk
  have h₁' : D.edge (c₂, t) = (c₁, s) := by rw [← h₁, D.edge_edge]
  have h₂' : D.edge (c₂, t + 1) = (c₁, s + 3) := by rw [← h₂, D.edge_edge]
  have hc₂' : ¬(c₂ ∈ B ↔ (t : ℕ) % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one (t : ℕ) with h | h <;> simp_all
  refine stateCircles_add_one_eq_of_mapsTo {(c₁, s), (c₁, s + 3), (c₂, t), (c₂, t + 1)} ?_ ?_ ?_
    h hflip
  · simp [h₁, h₂, h₁', h₂']
  · have p₁ := D.smoothPartner_add B c₁ s 0
    have p₂ := D.smoothPartner_add B c₁ s 3
    have p₃ := D.smoothPartner_add B c₂ t 0
    have p₄ := D.smoothPartner_add B c₂ t 1
    rw [if_pos hc₁] at p₁ p₂
    rw [if_neg hc₂'] at p₃ p₄
    simp only [add_zero] at p₁ p₃
    simp [p₁, p₂, p₃, p₄]
  · rcases hc with rfl | rfl
    · simp [hne]; clear * -; revert s; decide
    · simp [hne.symm]; clear * -; revert t; decide

/-- A removable bigon multiplies the state sum by `a * b`. -/
theorem IsBigon.smoothingSum_eq (hab : a * b * d + a ^ 2 + b ^ 2 = 0)
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hk : D.IsBigon c₁ c₂ s t)
    (he : D.IsErasure {c₁, c₂} D' e) :
    D.smoothingSum a b d = a * b * D'.smoothingSum a b d := by
  classical
  obtain ⟨hne, -, -, hst⟩ := id hk
  rw [he.smoothingSum_eq a b d, smoothingSum, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have m₁ : c₁ ∉ B.image e := by
    simpa using fun x (_ : x ∈ B) (h : e x = c₁) => absurd (he.apply_not_mem x) (by simp [h])
  have m₂ : c₂ ∉ B.image e := by
    simpa using fun x (_ : x ∈ B) (h : e x = c₂) => absurd (he.apply_not_mem x) (by simp [h])
  have tQ : ∀ X ⊆ ({c₁, c₂} : Finset (Fin D.numCrossings)), (c₁ ∈ X ↔ (s : ℕ) % 2 = 1) →
      (c₂ ∈ X ↔ (t : ℕ) % 2 = 0) → D.stateCircles (X ∪ B.image e) = D'.stateCircles B := by
    intro X hX hX₁ hX₂
    exact hk.stateCircles_eq he (he.mem_union_image_iff hX B) (by simp [m₁, hX₁])
        (by simp [m₂, hX₂])
  have tP : ∀ X Y : Finset (Fin D.numCrossings), (c₁ ∈ X ↔ (s : ℕ) % 2 = 0) →
      (c₂ ∈ X ↔ (t : ℕ) % 2 = 1) → ∀ c, (c = c₁ ∨ c = c₂) → (∀ x, x ≠ c → (x ∈ X ↔ x ∈ Y)) →
      ¬(c ∈ X ↔ c ∈ Y) →
      D.stateCircles (Y ∪ B.image e) + 1 = D.stateCircles (X ∪ B.image e) := by
    intro X Y hX₁ hX₂ c hc hother hflip
    refine hk.stateCircles_add_one (by simp [m₁, hX₁]) (by simp [m₂, hX₂]) hc
      (fun x hx => by simp [hother x hx]) ?_
    rcases hc with rfl | rfl <;> simpa [m₁, m₂] using hflip
  rw [sum_powerset_insert (by simp [hne]), ← insert_empty_eq c₂,
    sum_powerset_insert (notMem_empty c₂), sum_powerset_insert (notMem_empty c₂)]
  simp only [powerset_empty, sum_singleton]
  have hc' := hne.symm
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
  · have := tQ {c₂} (by simp) (by simp [hne, hs]) (by simp [← hst, hs])
    have q₁ := tP {c₁} ∅ (by simp [hs]) (by simp [hc', ← hst, hs]) c₁ (Or.inl rfl)
      (fun x hx => by simp [hx]) (by simp)
    have q₂ := tP {c₁} (insert c₁ {c₂}) (by simp [hs]) (by simp [hc', ← hst, hs]) c₂ (Or.inr rfl)
      (fun x hx => by simp [hx]) (by simp [hc'])
    simp only [insert_empty_eq, this]
    rw [← q₁, show D.stateCircles (insert c₁ {c₂} ∪ B.image e) =
      D.stateCircles (∅ ∪ B.image e) by omega, show ({c₁, c₂} : Finset _).card =
        2 from card_pair hne]
    simp [pow_succ]
    linear_combination (a ^ (D'.numCrossings - B.card) * b ^ B.card *
      d ^ D.stateCircles (B.image e)) * hab
  · have := tQ {c₁} (by simp) (by simp [hs]) (by simp [hc', ← hst, hs])
    have q₁ := tP {c₂} ∅ (by simp [hne, hs]) (by simp [← hst, hs]) c₂ (Or.inr rfl)
      (fun x hx => by simp [hx]) (by simp)
    have q₂ := tP {c₂} (insert c₁ {c₂}) (by simp [hne, hs]) (by simp [← hst, hs]) c₁ (Or.inl rfl)
      (fun x hx => by simp [hx]) (by simp [hne])
    simp only [insert_empty_eq, this]
    rw [← q₁, show D.stateCircles (insert c₁ {c₂} ∪ B.image e) =
      D.stateCircles (∅ ∪ B.image e) by omega, show ({c₁, c₂} : Finset _).card =
        2 from card_pair hne]
    simp [pow_succ]
    linear_combination (a ^ (D'.numCrossings - B.card) * b ^ B.card *
      d ^ D.stateCircles (B.image e)) * hab

end Bigon

end Canon.UnorientedDiagram
