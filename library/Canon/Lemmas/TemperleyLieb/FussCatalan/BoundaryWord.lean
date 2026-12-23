/-
Fuss–Catalan diagrams of two colours as coloured matchings of their boundary word.
-/
import Canon.Lemmas.Combinatorics.ColouredNoncrossingMatching
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.Ops

/-!
# Two-coloured Fuss–Catalan diagrams along their boundary

The boundary of a strip with `2 n` points on each edge, read counterclockwise from the bottom
left corner, carries the periodic word `a b b a a b b a …` of length `4 n`.  So the Fuss–Catalan
diagrams are the coloured non-crossing matchings of that word; in particular there are
`(3 n).choose n / (2 n + 1)` of them.  Every such matching has, for `n ≥ 1`, two nested arcs on
four neighbouring points from an even place, or three neighbouring arcs of two points from an odd
place.

## Main results

* `TemperleyLiebB.FussCatalan.natCard_colouredDiagram_two`: the Fuss–Catalan count.
* `NoncrossingMatching.IsColouredMatching.piecewise`: changing a matching inside an invariant
  interval.
* `NoncrossingMatching.IsColouredMatching.exists_nest_or_caps`: the two local shapes.
-/

namespace NoncrossingMatching

/-- Inside an invariant interval a coloured matching may be replaced by any coloured matching of
that interval. -/
theorem IsColouredMatching.piecewise {α κ : Type*} [LinearOrder α] {c : α → κ} {g h : α → α}
    (hg : IsColouredMatching c g) {S : Set α} [∀ x, Decidable (x ∈ S)] (hS : S.OrdConnected)
    (hgS : ∀ x ∈ S, g x ∈ S) (hmem : ∀ x ∈ S, h x ∈ S) (hinv : ∀ x ∈ S, h (h x) = x)
    (hne : ∀ x ∈ S, h x ≠ x)
    (hnc : ∀ x ∈ S, ∀ y ∈ S, x < y → y < h x → h x < h y → False)
    (hc : ∀ x ∈ S, c (h x) = c x) : IsColouredMatching c (S.piecewise h g) := by
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hg
  have hgS' : ∀ x, x ∉ S → g x ∉ S := fun x hx hgx => hx (g1 x ▸ hgS _ hgx)
  refine ⟨⟨fun x => ?_, fun x => ?_, fun x y hxy hy hxy' => ?_⟩, fun x => ?_⟩
  · by_cases hx : x ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ (hmem x hx), hinv x hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Set.piecewise_eq_of_notMem _ _ _ (hgS' x hx), g1]
  · by_cases hx : x ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact hne x hx
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact g2 x
  · by_cases hx : x ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hx] at hy hxy'
      have hyS : y ∈ S := hS.out hx (hmem x hx) ⟨hxy.le, hy.le⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hyS] at hxy'
      exact hnc x hx y hyS hxy hy hxy'
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx] at hy hxy'
      by_cases hyS : y ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ hyS] at hxy'
        exact hgS' x hx (hS.out hyS (hmem y hyS) ⟨hy.le, hxy'.le⟩)
      · rw [Set.piecewise_eq_of_notMem _ _ _ hyS] at hxy'
        exact g3 x y hxy hy hxy'
  · by_cases hx : x ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact hc x hx
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact g4 x

/-- For `n ≥ 1` a coloured matching of the word `a b b a a b b a …` of length `4 n` has two
nested arcs on four neighbouring points from an even place, or three neighbouring arcs of two
points from an odd place. -/
theorem IsColouredMatching.exists_nest_or_caps {N : ℕ} (hN : 0 < N) {g : Fin N → Fin N}
    (hg : IsColouredMatching (fun i : Fin N => abbaColour i) g) :
    (∃ s, ∃ h : s + 3 < N, s % 2 = 0 ∧ (g ⟨s, by omega⟩ : ℕ) = s + 3 ∧
      (g ⟨s + 1, by omega⟩ : ℕ) = s + 2) ∨
    ∃ i, ∃ h : i + 5 < N, i % 2 = 1 ∧ (g ⟨i, by omega⟩ : ℕ) = i + 1 ∧
      (g ⟨i + 2, by omega⟩ : ℕ) = i + 3 ∧ (g ⟨i + 4, by omega⟩ : ℕ) = i + 5 := by
  classical
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hg
  have hcol : ∀ x : Fin N, ((g x : ℕ) % 4 = 1 ∨ (g x : ℕ) % 4 = 2) ↔
      ((x : ℕ) % 4 = 1 ∨ (x : ℕ) % 4 = 2) := fun x => by
    have h := g4 x
    simp only [abbaColour, decide_eq_decide] at h
    exact h
  have hne : ∀ x : Fin N, (g x : ℕ) ≠ x := fun x h => g2 x (Fin.ext h)
  -- a shortest arc that joins no two neighbours
  have hex : ∃ L, ∃ x : Fin N, (g x : ℕ) = x + L ∧ 1 < L := by
    refine ⟨(g ⟨0, hN⟩ : ℕ), ⟨0, hN⟩, by simp, ?_⟩
    have h1 := hcol ⟨0, hN⟩
    have h2 := hne ⟨0, hN⟩
    simp only at h1 h2
    omega
  obtain ⟨s, hs, hL⟩ := Nat.find_spec hex
  set L := Nat.find hex with hLdef
  have hmin : ∀ x : Fin N, (x : ℕ) < g x → (g x : ℕ) - x < L → (g x : ℕ) = x + 1 := by
    intro x hlt hLt
    by_contra h
    exact Nat.find_min hex (hLdef ▸ hLt) ⟨x, by omega, by omega⟩
  have hsN : (s : ℕ) + L < N := hs ▸ (g s).isLt
  -- the points inside that arc are joined to their neighbours
  have hin : ∀ x : Fin N, (s : ℕ) < x → (x : ℕ) < s + L →
      (s : ℕ) < g x ∧ (g x : ℕ) < s + L := by
    intro x h1 h2
    have hb : g (g s) = s := g1 s
    have n1 : (g x : ℕ) ≠ s := fun h => by
      have := congrArg g (Fin.ext h : g x = s)
      rw [g1] at this
      omega
    have n2 : (g x : ℕ) ≠ s + L := fun h => by
      have := congrArg g (Fin.ext (h.trans hs.symm) : g x = g s)
      rw [g1, g1] at this
      omega
    refine ⟨?_, ?_⟩
    · by_contra hlt
      refine g3 (g x) s ?_ ?_ ?_ <;> simp only [g1, Fin.lt_def] <;> omega
    · by_contra hlt
      exact g3 s x (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
        (by simp only [Fin.lt_def]; omega)
  have hcap : ∀ k, ∀ hk : (s : ℕ) + 2 * k + 1 < s + L,
      (g ⟨(s : ℕ) + 2 * k + 1, by omega⟩ : ℕ) = s + 2 * k + 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨x, hx⟩ : ∃ x : Fin N, x = ⟨(s : ℕ) + 2 * k + 1, by omega⟩ := ⟨_, rfl⟩
      have hxv : (x : ℕ) = s + 2 * k + 1 := by rw [hx]
      rw [← hx]
      obtain ⟨hl, hu⟩ := hin x (by omega) (by omega)
      rcases Nat.lt_or_gt_of_ne (hne x) with hlt | hgt
      · -- the partner lies before `x`, and then it is already joined
        exfalso
        rcases Nat.even_or_odd ((g x : ℕ) - s) with ⟨j, hj⟩ | ⟨j, hj⟩
        · have hjk : j - 1 < k := by omega
          have h := ih (j - 1) hjk (by omega)
          have hgg : g x = g ⟨(s : ℕ) + 2 * (j - 1) + 1, by omega⟩ :=
            Fin.ext (by rw [h]; omega)
          have hh := congrArg g hgg
          rw [g1, g1] at hh
          have := congrArg Fin.val hh
          simp only at this
          omega
        · have h := ih j (by omega) (by omega)
          have hgg : g x = ⟨(s : ℕ) + 2 * j + 1, by omega⟩ := Fin.ext (by simp only; omega)
          have hh := congrArg g hgg
          rw [g1] at hh
          have := congrArg Fin.val hh
          simp only [h] at this
          omega
      · have := hmin x hgt (by omega)
        omega
  -- their number is odd
  have hLodd : L % 2 = 1 := by
    by_contra hL2
    have hk : (s : ℕ) + 2 * (L / 2 - 1) + 1 < s + L := by omega
    have h := hcap _ hk
    have := (hin ⟨(s : ℕ) + 2 * (L / 2 - 1) + 1, by omega⟩ (by simp only; omega)
      (by simp only; omega)).2
    omega
  have h1 := hcap 0 (by omega)
  have c1 := hcol ⟨(s : ℕ) + 2 * 0 + 1, by omega⟩
  rw [h1] at c1
  have cs := hcol s
  rw [hs] at cs
  simp only at c1
  rcases Nat.lt_or_ge L 4 with hL4 | hL4
  · refine Or.inl ⟨s, by omega, by omega, ?_, ?_⟩
    · rw [show (⟨(s : ℕ), _⟩ : Fin N) = s from rfl, hs]
      omega
    · simpa using h1
  · have h2 := hcap 1 (by omega)
    have h3 := hcap 2 (by omega)
    refine Or.inr ⟨s + 1, by omega, by omega, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · simpa using h3

end NoncrossingMatching

namespace TemperleyLiebB

open NoncrossingMatching

variable {m p : ℕ}

/-- The numbering of the boundary points of a strip, as an equivalence. -/
noncomputable def boundaryEquiv (m p : ℕ) : Fin m ⊕ Fin p ≃ Fin (m + p) :=
  Equiv.ofBijective (fun x => ⟨boundaryPos x, boundaryPos_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => boundaryPos_injective (Fin.mk.inj_iff.mp h), by simp⟩)

/-- The number of a boundary point is its position. -/
theorem val_boundaryEquiv (x : Fin m ⊕ Fin p) : (boundaryEquiv m p x : ℕ) = boundaryPos x := rfl

/-- A map of the boundary points is the pairing of a diagram exactly when, along the numbering,
it is a non-crossing perfect matching. -/
theorem isDiagram_iff_isNoncrossing (f : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    IsDiagram f ↔ IsNoncrossing fun i => boundaryEquiv m p (f ((boundaryEquiv m p).symm i)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => by simp [h1], fun i h => h2 ((boundaryEquiv m p).symm i) ?_,
      fun i j hij hj hij' => ?_⟩
    · simpa using congrArg (boundaryEquiv m p).symm h
    · refine h3 ((boundaryEquiv m p).symm i) ((boundaryEquiv m p).symm j) ?_ ?_ ?_ <;>
        simp only [← val_boundaryEquiv, Equiv.apply_symm_apply] <;> assumption
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x => ?_, fun x h => h2 (boundaryEquiv m p x) (by simp [h]),
      fun x y hxy hy hxy' => h3 (boundaryEquiv m p x) (boundaryEquiv m p y) ?_ ?_ ?_⟩
    · simpa using h1 (boundaryEquiv m p x)
    all_goals
      simp only [Equiv.symm_apply_apply, Fin.lt_def, val_boundaryEquiv]
      assumption

namespace FussCatalan

/-- The colouring of an edge with two colours is the word `a b b a a b b a …`. -/
theorem colour_two (t : ℕ) :
    colour 2 t = if abbaColour t then 1 else 0 := by
  unfold colour abbaColour
  apply Fin.ext
  by_cases h : Even (t / 2)
  · rw [if_pos h]
    rw [Nat.even_iff] at h
    split_ifs with h' <;> simp only [decide_eq_true_eq] at h' <;> simp <;> omega
  · rw [if_neg h]
    rw [Nat.even_iff] at h
    split_ifs with h' <;> simp only [decide_eq_true_eq] at h' <;> simp [Fin.val_rev] <;> omega

/-- Two places have one colour when both or neither lie in the middle of a block of four. -/
theorem colour_two_eq_iff (s t : ℕ) : colour 2 s = colour 2 t ↔ abbaColour s = abbaColour t := by
  rw [colour_two, colour_two]
  cases abbaColour s <;> cases abbaColour t <;> simp

/-- The colour of a boundary point is the colour of its position in the boundary word. -/
theorem boundaryColour_two {l n : ℕ} (h : (l * 2 + n * 2) % 4 = 0)
    (x : Fin (l * 2) ⊕ Fin (n * 2)) :
    boundaryColour (colour 2) x = colour 2 (boundaryPos x) := by
  rcases x with i | j
  · rfl
  · show colour 2 j = colour 2 (l * 2 + (n * 2 - 1 - j))
    rw [colour_two_eq_iff]
    unfold abbaColour
    rw [decide_eq_decide]
    have := j.isLt
    omega

/-- The coloured matching of the boundary word given by a Fuss–Catalan diagram. -/
noncomputable def toMatching {n : ℕ} (D : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    Fin (n * 2 + n * 2) → Fin (n * 2 + n * 2) :=
  fun i => boundaryEquiv (n * 2) (n * 2) (D.1.1 ((boundaryEquiv (n * 2) (n * 2)).symm i))

/-- The matching of a Fuss–Catalan diagram respects the colours of the boundary word. -/
theorem isColouredMatching_toMatching {n : ℕ} (D : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    IsColouredMatching (fun i : Fin (n * 2 + n * 2) => abbaColour i) (toMatching D) := by
  refine ⟨(isDiagram_iff_isNoncrossing _).mp D.1.2, fun i => ?_⟩
  have h := D.2 ((boundaryEquiv (n * 2) (n * 2)).symm i)
  rw [boundaryColour_two (by omega), boundaryColour_two (by omega), colour_two_eq_iff,
    ← val_boundaryEquiv, ← val_boundaryEquiv, Equiv.apply_symm_apply] at h
  exact h

/-- The Fuss–Catalan diagram of a coloured matching of the boundary word. -/
noncomputable def ofMatching {n : ℕ} (g : Fin (n * 2 + n * 2) → Fin (n * 2 + n * 2))
    (hg : IsColouredMatching (fun i : Fin (n * 2 + n * 2) => abbaColour i) g) :
    ColouredDiagram (colour 2) (n * 2) (n * 2) :=
  ⟨⟨fun x => (boundaryEquiv (n * 2) (n * 2)).symm (g (boundaryEquiv (n * 2) (n * 2) x)),
      (isDiagram_iff_isNoncrossing _).mpr (by simpa using hg.1)⟩, fun x => by
    rw [boundaryColour_two (by omega), boundaryColour_two (by omega), colour_two_eq_iff,
      ← val_boundaryEquiv, ← val_boundaryEquiv, Equiv.apply_symm_apply]
    exact hg.2 _⟩

/-- A diagram is the diagram of its matching. -/
theorem ofMatching_toMatching {n : ℕ} (D : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    ofMatching (toMatching D) (isColouredMatching_toMatching D) = D :=
  Subtype.ext (Subtype.ext (funext fun x => by simp [ofMatching, toMatching]))

/-- A matching is the matching of its diagram. -/
theorem toMatching_ofMatching {n : ℕ} (g : Fin (n * 2 + n * 2) → Fin (n * 2 + n * 2))
    (hg : IsColouredMatching (fun i : Fin (n * 2 + n * 2) => abbaColour i) g) :
    toMatching (ofMatching g hg) = g :=
  funext fun i => by simp [ofMatching, toMatching]

/-- **The Fuss–Catalan count for two colours.** -/
theorem natCard_colouredDiagram_two (n : ℕ) :
    (2 * n + 1) * Nat.card (ColouredDiagram (colour 2) (n * 2) (n * 2)) = (3 * n).choose n := by
  rw [← countColoured_abbaColour, show 4 * n = n * 2 + n * 2 by omega, countColoured,
    ← Nat.card_eq_fintype_card]
  congr 1
  exact Nat.card_congr
    { toFun := fun D => ⟨toMatching D, isColouredMatching_toMatching D⟩
      invFun := fun g => ofMatching g.1 g.2
      left_inv := ofMatching_toMatching
      right_inv := fun g => Subtype.ext (toMatching_ofMatching g.1 g.2) }

end FussCatalan

end TemperleyLiebB
