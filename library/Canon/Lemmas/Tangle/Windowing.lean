/-
Parameter windows of a tangle over a region of the plane, for the proof that Reidemeister moves
of tangle diagrams do not change the isotopy class (Khovanov, A functor-valued invariant of
tangles, Proposition 10, easy direction).
-/
import Canon.Lemmas.Tangle.Components

/-!
# Parameter windows of a tangle over a region of the plane

A Reidemeister move changes a tangle over a rectangle of the plane.  The part of a tangle that
lies over the rectangle consists of finitely many strands, and each strand is the image of a
closed interval of parameters of one component, a *window*.  `TangleB.IsWindowing T V κ t₀ t₁`
records such a description: the points of `T` over `V` are exactly the points at the parameters
of the windows `[t₀ j, t₁ j]` of the components `κ j`.

## Main statements

* `TangleB.IsWindowing.eventually_left`, `TangleB.IsWindowing.eventually_right`: just before and
  just after a window the tangle is not over `V`.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {a c k : ℕ}

/-- Windows of a tangle over a set `V` of the plane: the points of `T` that project into `V` are
exactly the points at the parameters of the closed windows `[t₀ j, t₁ j]` of the components
`κ j`; the windows lie inside the open parameter interval, and two windows of one component are
disjoint. -/
structure IsWindowing (T : TangleB a c) (V : Set (ℝ × ℝ)) (κ : Fin k → Fin a ⊕ Fin c)
    (t₀ t₁ : Fin k → ℝ) : Prop where
  /-- The windows begin after the parameter `0`. -/
  pos : ∀ j, 0 < t₀ j
  /-- The windows are nondegenerate intervals. -/
  lt : ∀ j, t₀ j < t₁ j
  /-- The windows end before the parameter `1`. -/
  lt_one : ∀ j, t₁ j < 1
  /-- A point of the tangle projects into `V` exactly when its parameter lies in a window. -/
  mem_iff : ∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    (proj (T.comp κ₀ t) ∈ V ↔ ∃ j, κ₀ = κ j ∧ t ∈ Icc (t₀ j) (t₁ j))
  /-- Two windows of one component are disjoint. -/
  disjoint : ∀ j l, j ≠ l → κ j = κ l → Disjoint (Icc (t₀ j) (t₁ j)) (Icc (t₀ l) (t₁ l))

namespace IsWindowing

variable {T : TangleB a c} {V : Set (ℝ × ℝ)} {κ : Fin k → Fin a ⊕ Fin c} {t₀ t₁ : Fin k → ℝ}

/-- The parameters of a window lie in the open parameter interval. -/
theorem Icc_subset (hW : IsWindowing T V κ t₀ t₁) (j : Fin k) :
    Icc (t₀ j) (t₁ j) ⊆ Ioo (0 : ℝ) 1 := fun _ ht =>
  ⟨(hW.pos j).trans_le ht.1, ht.2.trans_lt (hW.lt_one j)⟩

/-- The points of a window project into `V`. -/
theorem proj_mem (hW : IsWindowing T V κ t₀ t₁) (j : Fin k) {t : ℝ}
    (ht : t ∈ Icc (t₀ j) (t₁ j)) : proj (T.comp (κ j) t) ∈ V :=
  (hW.mem_iff (κ j) t (Ioo_subset_Icc_self (hW.Icc_subset j ht))).2 ⟨j, rfl, ht⟩

/-- A point of the tangle at a parameter outside the windows does not project into `V`. -/
theorem proj_notMem (hW : IsWindowing T V κ t₀ t₁) {κ₀ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ j, κ₀ = κ j → t ∉ Icc (t₀ j) (t₁ j)) :
    proj (T.comp κ₀ t) ∉ V := fun hV => by
  obtain ⟨j, hj, hj'⟩ := (hW.mem_iff κ₀ t ht).1 hV
  exact h j hj hj'

/-- Just before a window the parameters lie in no window of the same component. -/
theorem eventually_left (hW : IsWindowing T V κ t₀ t₁) (j : Fin k) :
    ∀ᶠ t in 𝓝[<] t₀ j, t ∈ Ioo (0 : ℝ) 1 ∧ ∀ l, κ j = κ l → t ∉ Icc (t₀ l) (t₁ l) := by
  have h1 : ∀ᶠ t in 𝓝[<] t₀ j, t ∈ Ioo (0 : ℝ) (t₀ j) := Ioo_mem_nhdsLT (hW.pos j)
  have h2 : ∀ l, ∀ᶠ t in 𝓝[<] t₀ j, κ j = κ l → t ∉ Icc (t₀ l) (t₁ l) := by
    intro l
    by_cases hκ : κ j = κ l
    · by_cases hjl : j = l
      · subst hjl
        filter_upwards [h1] with t ht _ ht'
        exact absurd ht'.1 (not_le.2 ht.2)
      · have hn : t₀ j ∉ Icc (t₀ l) (t₁ l) := fun h =>
          (hW.disjoint j l hjl hκ).le_bot ⟨⟨le_rfl, (hW.lt j).le⟩, h⟩
        have : ∀ᶠ t in 𝓝 (t₀ j), t ∉ Icc (t₀ l) (t₁ l) := isClosed_Icc.isOpen_compl.mem_nhds hn
        filter_upwards [nhdsWithin_le_nhds this] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hκ
  filter_upwards [h1, eventually_all.2 h2] with t ht ht2
  exact ⟨⟨ht.1, ht.2.trans ((hW.lt j).trans (hW.lt_one j))⟩, ht2⟩

/-- Just after a window the parameters lie in no window of the same component. -/
theorem eventually_right (hW : IsWindowing T V κ t₀ t₁) (j : Fin k) :
    ∀ᶠ t in 𝓝[>] t₁ j, t ∈ Ioo (0 : ℝ) 1 ∧ ∀ l, κ j = κ l → t ∉ Icc (t₀ l) (t₁ l) := by
  have h1 : ∀ᶠ t in 𝓝[>] t₁ j, t ∈ Ioo (t₁ j) 1 := Ioo_mem_nhdsGT (hW.lt_one j)
  have h2 : ∀ l, ∀ᶠ t in 𝓝[>] t₁ j, κ j = κ l → t ∉ Icc (t₀ l) (t₁ l) := by
    intro l
    by_cases hκ : κ j = κ l
    · by_cases hjl : j = l
      · subst hjl
        filter_upwards [h1] with t ht _ ht'
        exact absurd ht'.2 (not_le.2 ht.1)
      · have hn : t₁ j ∉ Icc (t₀ l) (t₁ l) := fun h =>
          (hW.disjoint j l hjl hκ).le_bot ⟨⟨(hW.lt j).le, le_rfl⟩, h⟩
        have : ∀ᶠ t in 𝓝 (t₁ j), t ∉ Icc (t₀ l) (t₁ l) := isClosed_Icc.isOpen_compl.mem_nhds hn
        filter_upwards [nhdsWithin_le_nhds this] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hκ
  filter_upwards [h1, eventually_all.2 h2] with t ht ht2
  exact ⟨⟨(hW.pos j).trans ((hW.lt j).trans ht.1), ht.2⟩, ht2⟩

end IsWindowing

end TangleB
