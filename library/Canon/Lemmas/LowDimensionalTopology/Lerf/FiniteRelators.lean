/-
Finitely many relators for a cobounded proper action on a hyperbolic geodesic space.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Finitely many relators from an action on a hyperbolic space

Let a group act coboundedly and properly by isometries on a geodesic space with the four-point
condition.  Segments from the base point to two nearby orbit points fellow-travel, so in the
quotient of a free group by the multiplication table of a large ball the value of a path along
the segment to `k • o` depends on `k` only.  Hence the relators are generated normally by
finitely many of them.

## Main results

* `LowDimensionalTopology.dist_clamped_segment_le`: segments with a common origin and nearby ends
  fellow-travel.
* `LowDimensionalTopology.exists_finite_relators_of_orbit`: the finitely many relators.
-/

open Set

namespace LowDimensionalTopology

variable {X : Type*} [PseudoMetricSpace X]

/-- Segments with a common origin and ends at distance `L` stay within `3 L + 2 δ` of each other
when both are run at unit speed until they stop. -/
theorem dist_clamped_segment_le {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    {o a b : X} {f g : ℝ → X} (hf0 : f 0 = o) (hfa : f (dist o a) = a)
    (hf : ∀ s ∈ Icc 0 (dist o a), ∀ t ∈ Icc 0 (dist o a), dist (f s) (f t) = |s - t|)
    (hg0 : g 0 = o) (hgb : g (dist o b) = b)
    (hg : ∀ s ∈ Icc 0 (dist o b), ∀ t ∈ Icc 0 (dist o b), dist (g s) (g t) = |s - t|)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (f (min t (dist o a))) (g (min t (dist o b))) ≤ 3 * dist a b + 2 * δ := by
  set p := dist o a with hp
  set q := dist o b with hq
  have hpq : p ≤ q + dist a b := dist_triangle_right o a b
  have hqp : q ≤ p + dist a b := dist_triangle o a b
  set u := min t (min p q) with hu
  have hu0 : 0 ≤ u := le_min ht (le_min dist_nonneg dist_nonneg)
  have hup : u ≤ p := (min_le_right _ _).trans (min_le_left _ _)
  have huq : u ≤ q := (min_le_right _ _).trans (min_le_right _ _)
  have hL : 0 ≤ dist a b := dist_nonneg
  have hfo : dist o (f u) = u := by
    rw [← hf0, hf 0 ⟨le_rfl, dist_nonneg⟩ u ⟨hu0, hup⟩, zero_sub, abs_neg, abs_of_nonneg hu0]
  have hgo : dist o (g u) = u := by
    rw [← hg0, hg 0 ⟨le_rfl, dist_nonneg⟩ u ⟨hu0, huq⟩, zero_sub, abs_neg, abs_of_nonneg hu0]
  have hfu : dist (f u) a = p - u := by
    rw [← hfa, hf u ⟨hu0, hup⟩ p ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hup)]
  have hgu : dist (g u) b = q - u := by
    rw [← hgb, hg u ⟨hu0, huq⟩ q ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 huq)]
  have h1 : dist (f u) b + p ≤ p + q + dist a b - u + δ := by
    refine (hδ (f u) o b a).trans (add_le_add (max_le ?_ ?_) le_rfl)
    · rw [dist_comm (f u), hfo, dist_comm b a]
      linarith
    · rw [hfu, ← hq]
      linarith
  have h2 : dist (f u) (g u) + q ≤ q + dist a b + 2 * δ := by
    refine (hδ (f u) o (g u) b).trans ?_
    rw [dist_comm (f u) o, hfo, hgu, hgo]
    have h3 : max (u + (q - u)) (dist (f u) b + u) ≤ q + dist a b + δ :=
      max_le (by linarith) (by linarith)
    linarith
  have key : |min t p - min t q| ≤ dist a b := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (abs_sub_le_iff.2 ⟨?_, ?_⟩))
    · simp [hL]
    all_goals linarith
  have hfm : dist (f (min t p)) (f u) ≤ dist a b := by
    rw [hf _ ⟨le_min ht dist_nonneg, min_le_right _ _⟩ u ⟨hu0, hup⟩]
    refine le_trans ?_ key
    rw [hu, show min t (min p q) = min (min t p) (min t q) from inf_inf_distrib_left t p q]
    rcases min_cases (min t p) (min t q) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    simp [hp]
  have hgm : dist (g u) (g (min t q)) ≤ dist a b := by
    rw [hg u ⟨hu0, huq⟩ _ ⟨le_min ht dist_nonneg, min_le_right _ _⟩]
    refine le_trans ?_ key
    rw [hu, show min t (min p q) = min (min t p) (min t q) from inf_inf_distrib_left t p q]
    rcases min_cases (min t p) (min t q) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    simp [hq]
  linarith [dist_triangle4 (f (min t p)) (f u) (g u) (g (min t q))]

/-- **Finitely many relators.** For a group that acts coboundedly and properly on a geodesic
space with the four-point condition and a finite family of generators, the relators of the family
are generated normally by finitely many of them. -/
theorem exists_finite_relators_of_orbit {G : Type*} [Group G] (φ : G →* (X ≃ᵢ X)) {o : X} {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    {ι : Type*} [Finite ι] (s : ι → G) (hs : Subgroup.closure (range s) = ⊤) :
    ∃ R : Set (FreeGroup ι), R.Finite ∧ Subgroup.normalClosure R = (FreeGroup.lift s).ker := by
  classical
  have := Fintype.ofFinite ι
  have hsurj : Function.Surjective (FreeGroup.lift s) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hs]
  choose σ hσ using hsurj
  have hdist : ∀ a b : G, dist o (φ (a⁻¹ * b) o) = dist (φ a o) (φ b o) := fun a b => by
    rw [← (φ a).dist_eq o]
    congr 1
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
  -- sampled paths to the points of the orbit
  choose f hf0 hf1 hf using fun k : G => hseg o (φ k o)
  choose h hh using hD
  set D' := max D 0
  let q : G → ℕ → G := fun k j =>
    if j = 0 then 1 else if ⌈dist o (φ k o)⌉₊ ≤ j then k else h (f k (min j (dist o (φ k o))))
  have hq : ∀ k j, dist (φ (q k j) o) (f k (min (j : ℝ) (dist o (φ k o)))) ≤ D' := by
    intro k j
    simp only [q]
    split_ifs with hj hk
    · subst hj
      simp [hf0, D']
    · rw [min_eq_right ((Nat.le_ceil _).trans (by exact_mod_cast hk)), hf1]
      simp [D']
    · rw [dist_comm]
      exact (hh _).trans (le_max_left _ _)
  have hqk : ∀ k j, ⌈dist o (φ k o)⌉₊ < j → q k j = k := fun k j hj => by
    simp only [q]
    rw [if_neg (by omega), if_pos hj.le]
  set L₀ := ∑ i, dist o (φ (s i) o) with hL₀
  have hL₀n : 0 ≤ L₀ := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hD'n : (0 : ℝ) ≤ D' := le_max_right _ _
  set C := 3 * L₀ + 2 * δ + 4 * D' + 1 with hC
  set B := {g : G | dist o (φ g o) ≤ 2 * C} with hB
  let R : Set (FreeGroup ι) :=
    (fun p : G × G => σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹) '' (B ×ˢ B) ∪
      range fun i => FreeGroup.of i * (σ (s i))⁻¹
  refine ⟨R, (((hfin _).prod (hfin _)).image _).union (finite_range _), le_antisymm ?_ ?_⟩
  · refine Subgroup.normalClosure_le_normal ?_
    rintro w (⟨p, -, rfl⟩ | ⟨i, rfl⟩) <;> simp [hσ]
  set N := Subgroup.normalClosure R
  let π := QuotientGroup.mk' N
  let τ : G → FreeGroup ι ⧸ N := fun g => π (σ g)
  have hτ : ∀ a ∈ B, ∀ b ∈ B, τ (a * b) = τ a * τ b := fun a ha b hb => by
    have : π (σ a * σ b * (σ (a * b))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (.inl ⟨(a, b), ⟨ha, hb⟩, rfl⟩))
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at this
    exact this.symm
  have h1B : (1 : G) ∈ B := by
    show dist o (φ 1 o) ≤ 2 * C
    simp only [map_one, IsometryEquiv.coe_one, id_eq, dist_self]
    linarith
  have hτ1 : τ 1 = 1 := by simpa using hτ 1 h1B 1 h1B
  have hgen : ∀ i, π (FreeGroup.of i) = τ (s i) := fun i => by
    have : π (FreeGroup.of i * (σ (s i))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (.inr ⟨i, rfl⟩))
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  -- values along the paths
  let P : G → ℕ → FreeGroup ι ⧸ N := fun k m =>
    ((List.range m).map fun j => τ ((q k j)⁻¹ * q k (j + 1))).prod
  have hPsucc : ∀ k m, P k (m + 1) = P k m * τ ((q k m)⁻¹ * q k (m + 1)) := fun k m => by
    simp [P, List.range_succ]
  let Φ : G → FreeGroup ι ⧸ N := fun k => P k (⌈dist o (φ k o)⌉₊ + 1)
  have hΦ : ∀ k m, ⌈dist o (φ k o)⌉₊ + 1 ≤ m → P k m = Φ k := fun k m hm => by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hPsucc, ih, hqk k m (by omega), hqk k (m + 1) (by omega), inv_mul_cancel, hτ1, mul_one]
  have hstep : ∀ k j, dist o (φ ((q k j)⁻¹ * q k (j + 1)) o) ≤ C := fun k j => by
    rw [hdist]
    have h1 := hq k j
    have h2 := hq k (j + 1)
    rw [dist_comm] at h2
    have h3 : dist (f k (min (j : ℝ) (dist o (φ k o))))
        (f k (min ((j + 1 : ℕ) : ℝ) (dist o (φ k o)))) ≤ 1 := by
      rw [hf k _ ⟨le_min (by positivity) dist_nonneg, min_le_right _ _⟩ _
        ⟨le_min (by positivity) dist_nonneg, min_le_right _ _⟩, Nat.cast_succ]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp
    linarith [dist_triangle4 (φ (q k j) o) (f k (min (j : ℝ) (dist o (φ k o))))
      (f k (min ((j + 1 : ℕ) : ℝ) (dist o (φ k o)))) (φ (q k (j + 1)) o)]
  have hcross : ∀ k i j, dist o (φ ((q k j)⁻¹ * q (k * s i) j) o) ≤ C := fun k i j => by
    rw [hdist]
    have h1 := hq k j
    have h2 := hq (k * s i) j
    rw [dist_comm] at h2
    have hL : dist (φ k o) (φ (k * s i) o) ≤ L₀ := by
      rw [← hdist, inv_mul_cancel_left]
      exact Finset.single_le_sum (fun i _ => dist_nonneg (x := o) (y := φ (s i) o))
        (Finset.mem_univ i)
    have h3 := dist_clamped_segment_le hδ hδ0 (hf0 k) (hf1 k) (hf k) (hf0 (k * s i))
      (hf1 (k * s i)) (hf (k * s i)) (t := (j : ℝ)) (Nat.cast_nonneg j)
    linarith [dist_triangle4 (φ (q k j) o) (f k (min (j : ℝ) (dist o (φ k o))))
      (f (k * s i) (min (j : ℝ) (dist o (φ (k * s i) o)))) (φ (q (k * s i) j) o)]
  have hmemB : ∀ g, dist o (φ g o) ≤ C → g ∈ B := fun g hg => by
    show dist o (φ g o) ≤ 2 * C
    linarith [dist_nonneg (x := o) (y := φ g o)]
  have hcompat : ∀ k i, Φ (k * s i) = Φ k * π (FreeGroup.of i) := by
    intro k i
    have key : ∀ j, P k j * τ ((q k j)⁻¹ * q (k * s i) j) = P (k * s i) j := by
      intro j
      induction j with
      | zero => simp [P, q, hτ1]
      | succ j ih =>
        rw [hPsucc, hPsucc, ← ih, mul_assoc, mul_assoc]
        congr 1
        rw [← hτ _ (hmemB _ (hstep k j)) _ (hmemB _ (hcross k i (j + 1))),
          ← hτ _ (hmemB _ (hcross k i j)) _ (hmemB _ (hstep (k * s i) j))]
        congr 1
        group
    set m := max ⌈dist o (φ k o)⌉₊ ⌈dist o (φ (k * s i) o)⌉₊ + 1 with hm
    have hm1 := le_max_left ⌈dist o (φ k o)⌉₊ ⌈dist o (φ (k * s i) o)⌉₊
    have hm2 := le_max_right ⌈dist o (φ k o)⌉₊ ⌈dist o (φ (k * s i) o)⌉₊
    have := key m
    rw [hΦ k m (by omega), hΦ (k * s i) m (by omega), hqk k m (by omega),
      hqk (k * s i) m (by omega), inv_mul_cancel_left] at this
    rw [← this, hgen]
  have hword : ∀ w k, Φ (k * FreeGroup.lift s w) = Φ k * π w := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => intro k; simp
    | of i => intro k; rw [FreeGroup.lift_apply_of, hcompat]
    | inv_of i _ =>
      intro k
      have := hcompat (k * (s i)⁻¹) i
      rw [inv_mul_cancel_right] at this
      rw [map_inv, FreeGroup.lift_apply_of, map_inv, this, mul_inv_cancel_right]
    | mul a b iha ihb => intro k; rw [map_mul, map_mul, ← mul_assoc, ihb, iha, mul_assoc]
  intro w hw
  have := hword w 1
  rw [MonoidHom.mem_ker] at hw
  rw [hw, mul_one] at this
  refine (QuotientGroup.eq_one_iff w).1 (mul_left_cancel (a := Φ 1) ?_)
  rw [mul_one]
  exact this.symm

end LowDimensionalTopology
