/-
Covers without four common points from balls of small content.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CollapseCover.Content

/-!
# Three rounds of spheres

Let finitely many balls cover a metric space, each meeting boundedly many others of comparable
size and each of small content in dimension three relative to its radius.  Then the space has three
families of disjoint open sets, each set in one of the doubled balls, that cover it, and the first
ball can be kept in one set only.

Route: cut along spheres chosen by Eilenberg's inequality, so that what is left has small content
in dimension two; cut that again, then once more, and nothing is left.

## Main results

* `CollapseCover.exists_three_families`: the three families.
-/

open Set Metric

namespace CollapseCover

variable {X : Type*} [PseudoMetricSpace X] {N : ℕ}

/-- The pieces into which a choice of radii cuts the space. -/
def piece (x : Fin N → X) (t : Fin N → ℝ) (i : Fin N) : Set X :=
  ball (x i) (t i) \ ⋃ j ∈ Iio i, closedBall (x j) (t j)

theorem isOpen_piece (x : Fin N → X) (t : Fin N → ℝ) (i : Fin N) : IsOpen (piece x t i) :=
  isOpen_ball.sdiff ((Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closedBall)

theorem disjoint_piece {x : Fin N → X} {t : Fin N → ℝ} {i j : Fin N} (hij : i ≠ j) :
    Disjoint (piece x t i) (piece x t j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
  exact disjoint_left.2 fun y hi hj => hj.2 (mem_iUnion₂.2 ⟨i, h, ball_subset_closedBall hi.1⟩)

/-- A point outside all pieces lies on one of the spheres. -/
theorem exists_mem_sphere_of_notMem_piece {x : Fin N → X} {t : Fin N → ℝ} {y : X}
    (hcov : ∃ i, y ∈ closedBall (x i) (t i)) (hy : y ∉ ⋃ i, piece x t i) :
    ∃ i, y ∈ sphere (x i) (t i) := by
  obtain ⟨i, hi⟩ := hcov
  obtain ⟨j, hj, hmin⟩ :=
    Finset.exists_min_image (Finset.univ.filter fun j => dist y (x j) ≤ t j) id
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨j, ((Finset.mem_filter.1 hj).2).eq_or_lt.resolve_right fun hlt => hy ?_⟩
  refine mem_iUnion.2 ⟨j, hlt, fun hmem => ?_⟩
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hmem
  exact (hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyl⟩)).not_gt hl

variable (x : Fin N → X) (r : Fin N → ℝ) (nb : Fin N → Finset (Fin N))

/-- One round: radii between `r` and `2 r` for which what lies outside the pieces has small
content one dimension less. -/
theorem exists_round {k : ℕ} {a : ℝ} {D : ℕ} (ha : 0 ≤ a) (hr : ∀ i, 0 < r i)
    (hcov : ∀ y, ∃ i, y ∈ ball (x i) (r i))
    (hnb : ∀ i j, (closedBall (x i) (2 * r i) ∩ closedBall (x j) (2 * r j)).Nonempty → j ∈ nb i)
    (hcard : ∀ i, (nb i).card ≤ D) (hcomp : ∀ i, ∀ j ∈ nb i, r j ≤ 2 * r i)
    {Z : Set X} (hZ : ∀ i, HasContent (k + 1) (Z ∩ closedBall (x i) (2 * r i)) (a * r i ^ (k + 1))) :
    ∃ t : Fin N → ℝ, (∀ i, t i ∈ Ioc (r i) (2 * r i)) ∧ ∀ i,
      HasContent k ((Z \ ⋃ j, piece x t j) ∩ closedBall (x i) (2 * r i))
        (2 ^ (k + 1) * D * a * r i ^ k) := by
  classical
  choose t ht hcont using fun i => (hZ i).exists_sphere (x i) (r i) (hr i)
  simp only [← two_mul] at ht
  refine ⟨t, ht, fun i => ?_⟩
  refine ((HasContent.biUnion (nb i) fun j _ => hcont j).mono ?_ ?_)
  · rintro y ⟨⟨hyZ, hy⟩, hyi⟩
    obtain ⟨j, hj⟩ := exists_mem_sphere_of_notMem_piece
      ((hcov y).imp fun l hl => (mem_ball.1 hl).le.trans (ht l).1.le) hy
    have hyj : y ∈ closedBall (x j) (2 * r j) := (mem_sphere.1 hj).le.trans (ht j).2
    exact mem_iUnion₂.2 ⟨j, hnb i j ⟨y, hyi, hyj⟩, ⟨hyZ, hyj⟩, hj⟩
  · have hterm : ∀ j ∈ nb i, 2 * (a * r j ^ (k + 1)) / r j ≤ 2 ^ (k + 1) * a * r i ^ k :=
      fun j hj => by
        have : r j ≠ 0 := (hr j).ne'
        calc 2 * (a * r j ^ (k + 1)) / r j = 2 * a * r j ^ k := by field_simp; ring
          _ ≤ 2 * a * (2 * r i) ^ k := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hr j).le (hcomp i j hj) k) (by positivity)
          _ = 2 ^ (k + 1) * a * r i ^ k := by ring
    have := hr i
    calc _ ≤ ∑ j ∈ nb i, 2 ^ (k + 1) * a * r i ^ k := Finset.sum_le_sum hterm
      _ = (nb i).card * (2 ^ (k + 1) * a * r i ^ k) := by simp [nsmul_eq_mul]
      _ ≤ D * (2 ^ (k + 1) * a * r i ^ k) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcard i)) (by positivity)
      _ = 2 ^ (k + 1) * D * a * r i ^ k := by ring

end CollapseCover

namespace CollapseCover

variable {X : Type*} [PseudoMetricSpace X]

/-- **Three rounds of spheres.**  A covering by balls of small content gives three families of
disjoint open sets in the doubled balls that cover the space; the first closed ball meets one of
them only. -/
theorem exists_three_families {N : ℕ} (x : Fin (N + 1) → X) (r : Fin (N + 1) → ℝ)
    (nb : Fin (N + 1) → Finset (Fin (N + 1))) {D : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hsmall : 64 * (D : ℝ) ^ 3 * a < 1) (hr : ∀ i, 0 < r i)
    (hcov : ∀ y, ∃ i, y ∈ ball (x i) (r i))
    (hnb : ∀ i j, (closedBall (x i) (2 * r i) ∩ closedBall (x j) (2 * r j)).Nonempty → j ∈ nb i)
    (hcard : ∀ i, (nb i).card ≤ D) (hcomp : ∀ i, ∀ j ∈ nb i, r j ≤ 2 * r i)
    (hcont : ∀ i, HasContent 3 (closedBall (x i) (2 * r i)) (a * r i ^ 3)) :
    ∃ V : Fin 3 → Fin (N + 1) → Set X,
      (∀ l i, IsOpen (V l i)) ∧ (∀ y, ∃ l i, y ∈ V l i) ∧
      (∀ l i, V l i ⊆ ball (x i) (2 * r i)) ∧ (∀ l, Pairwise fun i j => Disjoint (V l i) (V l j)) ∧
      closedBall (x 0) (r 0) ⊆ V 0 0 ∧
      ∀ l i, (l, i) ≠ (0, 0) → Disjoint (V l i) (closedBall (x 0) (r 0)) := by
  classical
  obtain ⟨t₀, ht₀, h₀⟩ := exists_round x r nb (k := 2) (Z := univ) ha hr hcov hnb hcard hcomp
    (fun i => (univ_inter _).symm ▸ hcont i)
  set a₁ : ℝ := 2 ^ (2 + 1) * D * a
  obtain ⟨t₁, ht₁, h₁⟩ := exists_round x r nb (k := 1) (a := a₁) (by positivity) hr hcov hnb
    hcard hcomp h₀
  set a₂ : ℝ := 2 ^ (1 + 1) * D * a₁
  obtain ⟨t₂, ht₂, h₂⟩ := exists_round x r nb (k := 0) (a := a₂) (by positivity) hr hcov hnb
    hcard hcomp h₁
  let t : Fin 3 → Fin (N + 1) → ℝ := ![t₀, t₁, t₂]
  have ht : ∀ l i, t l i ∈ Ioc (r i) (2 * r i) := by
    intro l i
    fin_cases l
    exacts [ht₀ i, ht₁ i, ht₂ i]
  have hall : ∀ y, ∃ l i, y ∈ piece x (t l) i := by
    intro y
    by_contra! hy
    obtain ⟨i, hi⟩ := hcov y
    have hmem : y ∈ (((univ \ ⋃ j, piece x t₀ j) \ ⋃ j, piece x t₁ j) \
        ⋃ j, piece x t₂ j) ∩ closedBall (x i) (2 * r i) :=
      ⟨⟨⟨⟨mem_univ _, fun h => (mem_iUnion.1 h).elim (hy 0)⟩,
        fun h => (mem_iUnion.1 h).elim (hy 1)⟩, fun h => (mem_iUnion.1 h).elim (hy 2)⟩,
        (mem_ball.1 hi).le.trans (by linarith [hr i])⟩
    rw [(h₂ i).eq_empty] at hmem
    · exact hmem
    · calc (2 : ℝ) ^ (0 + 1) * D * a₂ * r i ^ 0 = 64 * (D : ℝ) ^ 3 * a := by ring
        _ < 1 := hsmall
  refine ⟨fun l i => if (l, i) = (0, 0) then piece x (t l) i
    else piece x (t l) i \ closedBall (x 0) (r 0), fun l i => ?_, fun y => ?_, fun l i => ?_,
    fun l i j hij => ?_, ?_, fun l i hli => ?_⟩
  · dsimp only
    split_ifs
    exacts [isOpen_piece _ _ _, (isOpen_piece _ _ _).sdiff isClosed_closedBall]
  · by_cases hy : y ∈ closedBall (x 0) (r 0)
    · refine ⟨0, 0, ?_⟩
      dsimp only
      rw [if_pos rfl]
      exact ⟨mem_ball.2 ((mem_closedBall.1 hy).trans_lt (ht 0 0).1), by simp⟩
    · obtain ⟨l, i, hi⟩ := hall y
      refine ⟨l, i, ?_⟩
      dsimp only
      split_ifs
      exacts [hi, ⟨hi, hy⟩]
  · dsimp only
    split_ifs
    exacts [sdiff_subset.trans (ball_subset_ball (ht l i).2),
      sdiff_subset.trans (sdiff_subset.trans (ball_subset_ball (ht l i).2))]
  · refine Disjoint.mono ?_ ?_ (disjoint_piece (x := x) (t := t l) hij) <;>
      (dsimp only; split_ifs) <;>
      first | exact subset_rfl | exact sdiff_subset
  · dsimp only
    rw [if_pos rfl]
    exact fun y hy => ⟨mem_ball.2 ((mem_closedBall.1 hy).trans_lt (ht 0 0).1), by simp⟩
  · dsimp only
    rw [if_neg hli]
    exact disjoint_sdiff_left

end CollapseCover
