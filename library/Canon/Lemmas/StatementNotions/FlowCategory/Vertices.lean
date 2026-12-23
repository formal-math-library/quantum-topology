/-
The permutohedron is the convex hull of its vertices.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The vertices of the permutohedron

The permutohedron, given by its half-spaces, is the convex hull of the points whose coordinates are
the numbers `1, …, n` in some order. For a linear function a vertex where it is least is found by
giving the larger coordinates to the smaller coefficients, one coordinate after the other.

* `StatementNotions.permutohedron_eq_convexHull`
-/

open Finset

namespace StatementNotions

variable {ι : Type*} {S : Finset ι}

/-- Different positive numbers have at least the sum `1 + ⋯ + |T|`. -/
private theorem card_mul_le_sum {e : ι → ℕ} {T : Finset ι} (hinj : Set.InjOn e T)
    (hpos : ∀ i ∈ T, 1 ≤ e i) : T.card * (T.card + 1) ≤ 2 * ∑ i ∈ T, e i := by
  classical
  induction T using Finset.induction_on_max_value e with
  | empty => simp
  | insert a s ha hmax ih =>
    have hs : s.card ≤ e a - 1 := by
      rw [← Nat.card_Ico]
      refine card_le_card_of_injOn e (fun i hi => ?_)
        (hinj.mono (coe_subset.2 (subset_insert a s)))
      have hne : e i ≠ e a := fun h =>
        ha (hinj (mem_insert_of_mem hi) (mem_insert_self a s) h ▸ hi)
      exact mem_coe.2 (mem_Ico.2 ⟨hpos i (mem_insert_of_mem hi), (hmax i hi).lt_of_ne hne⟩)
    have h1 := ih (hinj.mono (coe_subset.2 (subset_insert a s)))
      fun i hi => hpos i (mem_insert_of_mem hi)
    have h2 := hpos a (mem_insert_self a s)
    rw [card_insert_of_notMem ha, sum_insert ha]
    nlinarith [Nat.sub_add_cancel h2]

/-- The points with the coordinates `1, …, |S|` in some order lie in the permutohedron. -/
private theorem mem_permutohedron_of_bijOn {x : ι → ℝ} (h0 : ∀ i ∉ S, x i = 0)
    (hx : Set.BijOn x S (Nat.cast '' Set.Icc 1 S.card)) : x ∈ permutohedron S := by
  choose! e he hex using fun i (hi : i ∈ S) => hx.mapsTo (mem_coe.2 hi)
  have hinj : Set.InjOn e S := fun i hi j hj h =>
    hx.injOn hi hj (by rw [← hex i hi, ← hex j hj, h])
  have hle : ∀ T ⊆ S, (T.card * (T.card + 1) / 2 : ℝ) ≤ ∑ i ∈ T, x i := fun T hT => by
    have h := card_mul_le_sum (hinj.mono (coe_subset.2 hT)) fun i hi => (he i (hT hi)).1
    have h' : ((T.card * (T.card + 1) : ℕ) : ℝ) ≤ (2 * ∑ i ∈ T, e i : ℕ) := Nat.cast_le.2 h
    push_cast at h'
    rw [sum_congr rfl fun i hi => (hex i (hT hi)).symm]
    linarith
  refine ⟨h0, le_antisymm ?_ (hle S subset_rfl), hle⟩
  have himg : S.image e = Icc 1 S.card := eq_of_subset_of_card_le
    (image_subset_iff.2 fun i hi => mem_Icc.2 (he i hi)) (by
      rw [card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel])
  have hsum : ∑ i ∈ S, (e i : ℝ) = ∑ j ∈ Icc 1 S.card, (j : ℝ) := by
    rw [← himg, sum_image hinj]
  have hG : ∀ n : ℕ, ∑ j ∈ Icc 1 n, (j : ℝ) = n * (n + 1) / 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  rw [sum_congr rfl fun i hi => (hex i hi).symm, hsum, hG]

/-- Among the points with the coordinates `1, …, |S|` in some order is one at which the linear
function with the coefficients `w` is no larger than on the permutohedron. For the induction the
coordinates of `x` may have a larger sum; the excess then counts with the least coefficient. -/
private theorem exists_bijOn_sum_le (w : ι → ℝ) (S : Finset ι) : ∃ v : ι → ℝ, (∀ i ∉ S, v i = 0) ∧
    Set.BijOn v S (Nat.cast '' Set.Icc 1 S.card) ∧ ∀ x : ι → ℝ,
      (∀ T ⊆ S, (T.card * (T.card + 1) / 2 : ℝ) ≤ ∑ i ∈ T, x i) → ∀ m, (∀ i ∈ S, m ≤ w i) →
        ∑ i ∈ S, w i * v i + m * (∑ i ∈ S, x i - S.card * (S.card + 1) / 2) ≤
          ∑ i ∈ S, w i * x i := by
  classical
  induction S using Finset.induction_on_min_value w with
  | empty => exact ⟨0, fun _ _ => rfl, by simp, fun x _ m _ => by simp⟩
  | insert a s ha hmin ih =>
    obtain ⟨v, hv0, hv, hle⟩ := ih
    have hva : ∀ i ∈ s, Function.update v a (s.card + 1) i = v i := fun i hi =>
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    refine ⟨Function.update v a (s.card + 1), fun i hi => ?_, ?_, fun x hx m hm => ?_⟩
    · rw [mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1, hv0 i hi.2]
    · have hI : Set.Icc 1 (s.card + 1) = insert (s.card + 1) (Set.Icc 1 s.card) := by
        ext j
        simp only [Set.mem_Icc, Set.mem_insert_iff]
        omega
      have hlast : Function.update v a ((s.card : ℝ) + 1) a = ((s.card + 1 : ℕ) : ℝ) := by simp
      rw [coe_insert, card_insert_of_notMem ha, hI, Set.image_insert_eq, ← hlast]
      refine (hv.congr fun i hi => (hva i hi).symm).insert ?_
      rw [hlast, Set.mem_image]
      rintro ⟨j, hj, h⟩
      have := Nat.cast_injective h
      rw [Set.mem_Icc] at hj
      omega
    · have h1 := hle x (fun T hT => hx T (hT.trans (subset_insert a s))) (w a) hmin
      have h2 := hx _ subset_rfl
      have h3 := hm a (mem_insert_self a s)
      rw [card_insert_of_notMem ha, sum_insert ha] at h2 ⊢
      rw [sum_insert ha, sum_insert ha, Function.update_self,
        sum_congr rfl fun i hi => by rw [hva i hi]]
      push_cast at h2 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]

/-- `StatementNotions.permutohedron` is the convex hull of the points whose coordinates in `S` are the
numbers `1, …, |S|` in some order and whose other coordinates are zero. -/
theorem permutohedron_eq_convexHull (S : Finset ι) : permutohedron S = convexHull ℝ
    {x | (∀ i ∉ S, x i = 0) ∧ Set.BijOn x S (Nat.cast '' Set.Icc 1 S.card)} := by
  classical
  refine Set.Subset.antisymm (fun x hx => ?_) (convexHull_min
    (fun x hx => mem_permutohedron_of_bijOn hx.1 hx.2) (convex_permutohedron S))
  by_contra hx'
  have hfin : {x : ι → ℝ | (∀ i ∉ S, x i = 0) ∧
      Set.BijOn x S (Nat.cast '' Set.Icc 1 S.card)}.Finite := by
    refine (Set.finite_range fun (e : S → Fin (S.card + 1)) (i : ι) =>
      if h : i ∈ S then ((e ⟨i, h⟩ : ℕ) : ℝ) else 0).subset fun x hx => ?_
    choose! e he hex using fun i (hi : i ∈ S) => hx.2.mapsTo (mem_coe.2 hi)
    refine ⟨fun i => ⟨e i, Nat.lt_succ_of_le (he i i.2).2⟩, funext fun i => ?_⟩
    by_cases hi : i ∈ S
    · simp [hi, hex i hi]
    · simp [hi, hx.1 i hi]
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isClosed_convexHull ℝ) hx'
  have hf : ∀ y : ι → ℝ, (∀ i ∉ S, y i = 0) → f y = ∑ i ∈ S, f (Pi.single i 1) * y i :=
    fun y hy => by
      have h : y = ∑ i ∈ S, y i • Pi.single i (1 : ℝ) := by
        ext j
        by_cases hj : j ∈ S <;> simp [Pi.single_apply, hj, hy]
      conv_lhs => rw [h]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨v, hv0, hv, hle⟩ := exists_bijOn_sum_le (fun i => f (Pi.single i 1)) S
  obtain ⟨m, hm⟩ := (S.image fun i => f (Pi.single i 1)).bddBelow
  have h := hle x hx.2.2 m fun i hi => hm (mem_image_of_mem _ hi)
  rw [hx.2.1, sub_self, mul_zero, add_zero, ← hf v hv0, ← hf x hx.1] at h
  exact absurd (hu v (subset_convexHull ℝ _ ⟨hv0, hv⟩)) (by linarith)

end StatementNotions
