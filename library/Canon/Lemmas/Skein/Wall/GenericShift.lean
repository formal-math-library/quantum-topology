/-
Generic shifts of the heights of finitely many points.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Generic shifts of the heights of finitely many points

This file is free of manifolds.  It concerns finitely many points with real heights, some of
which may be moved, and the straight segment between two such configurations of heights.

## Main results

* `Skein.KRel.exists_mem_forall_affine_ne_zero`: a nonempty open set of `ι → ℝ` has a point off
  finitely many affine hyperplanes.
* `Skein.KRel.exists_shift_forall_ne`: a small shift of the movable points after which
  comparable points have distinct heights.
* `Skein.KRel.exists_shift_forall_coincidence_unique`: a small shift of the movable points after
  which comparable points have distinct heights and, on the lines to finitely many given
  configurations, two different pairs of comparable points never have equal heights at the
  same parameter.
* `Skein.KRel.exists_cuts_of_finset`: an interval cut into pieces each of which contains no
  point of a given finite set, or exactly one, in its interior.
* `Skein.KRel.exists_cuts_forall_coincidence`: the segment between two configurations cut into
  pieces on each of which at most one parameter has a coincidence of heights.
-/

open Set Topology

namespace Skein.KRel

/-- A point of a nonempty open set off finitely many affine hyperplanes. -/
theorem exists_mem_forall_affine_ne_zero {ι κ : Type*} [Fintype ι] [Finite κ]
    (α : κ → ℝ) (β : κ → ι → ℝ) (hαβ : ∀ k, α k ≠ 0 ∨ β k ≠ 0)
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ c ∈ U, ∀ k, α k + ∑ i, β k i * c i ≠ 0 := by
  classical
  have hcont : ∀ k, Continuous fun c : ι → ℝ => α k + ∑ i, β k i * c i := fun k => by fun_prop
  have hopen : ∀ k, IsOpen {c : ι → ℝ | α k + ∑ i, β k i * c i ≠ 0} := fun k =>
    isOpen_ne_fun (hcont k) continuous_const
  have hdense : ∀ k, Dense {c : ι → ℝ | α k + ∑ i, β k i * c i ≠ 0} := by
    intro k
    rw [dense_iff_inter_open]
    rintro V hV ⟨x, hx⟩
    by_cases hx0 : α k + ∑ i, β k i * x i = 0
    · -- move `x` along a coordinate on which the linear part does not vanish
      have hβ : β k ≠ 0 := by
        rcases hαβ k with h | h
        · intro hβ
          apply h
          simpa [hβ] using hx0
        · exact h
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, β k i₀ ≠ 0 := by
        by_contra hcon
        exact hβ (funext fun i => not_not.1 fun hi => hcon ⟨i, hi⟩)
      have hpath : Continuous fun t : ℝ => x + t • (Pi.single i₀ (1 : ℝ) : ι → ℝ) := by fun_prop
      have hmem : (fun t : ℝ => x + t • (Pi.single i₀ (1 : ℝ) : ι → ℝ)) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
        hpath.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hx)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
      have hsum : ∑ i, β k i * (x + (δ / 2) • (Pi.single i₀ (1 : ℝ) : ι → ℝ)) i
          = ∑ i, β k i * x i + δ / 2 * β k i₀ := by
        simp [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_comm]
      refine ⟨x + (δ / 2) • (Pi.single i₀ (1 : ℝ) : ι → ℝ), hball ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith
      · change α k + ∑ i, β k i * (x + (δ / 2) • (Pi.single i₀ (1 : ℝ) : ι → ℝ)) i ≠ 0
        rw [hsum, ← add_assoc, hx0, zero_add]
        positivity
    · exact ⟨x, hx, hx0⟩
  obtain ⟨c, hcU, hc⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty U hU hne
  exact ⟨c, hcU, fun k => mem_iInter.1 hc k⟩

/-- Generic small shifts off finitely many affine hyperplanes.  Points `i : ι` with heights
`h i`, comparable when `R i j`; the points with `mov i` are movable, and two comparable points
which are not movable have distinct heights.  Given finitely many affine functions of the shift
none of which is constantly zero on the shifts of the movable points, there is a shift `c`, as
small as we like and zero on the points which are not movable, such that `h + c` has distinct
heights of comparable points and none of the affine functions vanishes at `c`. -/
theorem exists_shift_forall_ne_and_affine_ne_zero {ι κ : Type*} [Fintype ι] [Finite κ]
    (R : ι → ι → Prop) (mov : ι → Prop) (h : ι → ℝ)
    (hfix : ∀ i j, i ≠ j → R i j → ¬mov i → ¬mov j → h i ≠ h j)
    (α : κ → ℝ) (β : κ → ι → ℝ) (hαβ : ∀ k, α k ≠ 0 ∨ ∃ i, mov i ∧ β k i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ι → ℝ, (∀ i, |c i| < ε) ∧ (∀ i, ¬mov i → c i = 0) ∧
      (∀ i j, i ≠ j → R i j → h i + c i ≠ h j + c j) ∧ ∀ k, α k + ∑ i, β k i * c i ≠ 0 := by
  classical
  -- the point `i` is shifted by `m i * c i`, where `m` is the indicator of the movable points
  obtain ⟨m, hm1, hm0⟩ : ∃ m : ι → ℝ, (∀ i, mov i → m i = 1) ∧ ∀ i, ¬mov i → m i = 0 :=
    ⟨fun i => if mov i then 1 else 0, fun i hi => if_pos hi, fun i hi => if_neg hi⟩
  -- the linear part of the difference of the shifted heights of `i` and `j`
  obtain ⟨B, hB⟩ : ∃ B : ι → ι → ι → ℝ, ∀ i j k,
      B i j k = (if k = i then m i else 0) - (if k = j then m j else 0) := ⟨_, fun _ _ _ => rfl⟩
  have hBsum : ∀ i j (c : ι → ℝ), ∑ k, B i j k * c k = m i * c i - m j * c j := by
    intro i j c
    simp [hB, sub_mul, Finset.sum_sub_distrib, ite_mul]
  -- a small `c` off all the hyperplanes
  obtain ⟨c, hcε, hc⟩ := exists_mem_forall_affine_ne_zero
    (κ := {p : ι × ι // p.1 ≠ p.2 ∧ R p.1 p.2} ⊕ κ)
    (Sum.elim (fun p => h p.1.1 - h p.1.2) α)
    (Sum.elim (fun p => B p.1.1 p.1.2) fun k i => β k i * m i)
    (by
      rintro (⟨⟨i, j⟩, hij, hR⟩ | k)
      · change h i - h j ≠ 0 ∨ B i j ≠ 0
        change i ≠ j at hij
        by_cases hmi : mov i
        · refine Or.inr fun h0 => ?_
          have := congrFun h0 i
          simp [hB, hij, hm1 i hmi] at this
        by_cases hmj : mov j
        · refine Or.inr fun h0 => ?_
          have := congrFun h0 j
          simp [hB, hij.symm, hm1 j hmj] at this
        · exact Or.inl (sub_ne_zero.2 (hfix i j hij hR hmi hmj))
      · rcases hαβ k with h0 | ⟨i, hmi, hi⟩
        · exact Or.inl h0
        · refine Or.inr fun h0 => hi ?_
          have := congrFun h0 i
          simpa [hm1 i hmi] using this)
    (Metric.isOpen_ball (x := (0 : ι → ℝ)) (ε := ε)) ⟨0, Metric.mem_ball_self hε⟩
  have hcε' : ∀ i, |c i| < ε := by
    have := (pi_norm_lt_iff hε).1 (mem_ball_zero_iff.1 hcε)
    simpa [Real.norm_eq_abs] using this
  refine ⟨fun i => m i * c i, fun i => ?_, fun i hi => ?_, fun i j hij hR => ?_, fun k => ?_⟩
  · by_cases hi : mov i
    · simpa [hm1 i hi] using hcε' i
    · simpa [hm0 i hi] using hε
  · simp [hm0 i hi]
  · have := hc (Sum.inl ⟨(i, j), hij, hR⟩)
    simp only [Sum.elim_inl, hBsum] at this
    exact fun heq => this (by linarith)
  · have := hc (Sum.inr k)
    simpa only [Sum.elim_inr, mul_assoc] using this

/-- Generic small shifts.  Points `i : ι` with heights `h i`, comparable when `R i j`; the points
with `mov i` are movable, and two comparable points which are not movable have distinct heights.
There is a shift `c`, as small as we like and zero on the points which are not movable, such
that `h + c` has distinct heights of comparable points. -/
theorem exists_shift_forall_ne {ι : Type*} [Finite ι] (R : ι → ι → Prop) (mov : ι → Prop)
    (h : ι → ℝ) (hfix : ∀ i j, i ≠ j → R i j → ¬mov i → ¬mov j → h i ≠ h j) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c : ι → ℝ, (∀ i, |c i| < ε) ∧ (∀ i, ¬mov i → c i = 0) ∧
      ∀ i j, i ≠ j → R i j → h i + c i ≠ h j + c j := by
  cases nonempty_fintype ι
  obtain ⟨c, hcε, hc0, hcne, -⟩ := exists_shift_forall_ne_and_affine_ne_zero (κ := Empty) R mov h
    hfix (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) hε
  exact ⟨c, hcε, hc0, hcne⟩

/-- Generic small shifts with respect to finitely many configurations.  Points `i : ι` with
heights, comparable when `R i j`; the points with `mov i` are movable, the others have the fixed
heights `h i`.  Given finitely many configurations `y t` with distinct heights of comparable
points, there is a shift `c`, as small as we like and zero on the points which are not movable,
such that `h + c` has distinct heights of comparable points and, on the line through `y t` and
`h + c`, two different pairs of comparable points never have equal heights at the same
parameter. -/
theorem exists_shift_forall_coincidence_unique {ι τ : Type*} [Finite ι] [Finite τ] [Nonempty τ]
    (R : ι → ι → Prop) (hsymm : ∀ i j, R i j → R j i) (htrans : ∀ i j k, R i j → R j k → R i k)
    (mov : ι → Prop) (h : ι → ℝ) (y : τ → ι → ℝ) (hy : ∀ t i, ¬mov i → y t i = h i)
    (hgood : ∀ t i j, i ≠ j → R i j → y t i ≠ y t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ι → ℝ, (∀ i, |c i| < ε) ∧ (∀ i, ¬mov i → c i = 0) ∧
      (∀ i j, i ≠ j → R i j → h i + c i ≠ h j + c j) ∧
      ∀ t (v : ℝ) i j i' j', i ≠ j → i' ≠ j' → R i j → R i' j' →
        (1 - v) * y t i + v * (h i + c i) = (1 - v) * y t j + v * (h j + c j) →
        (1 - v) * y t i' + v * (h i' + c i') = (1 - v) * y t j' + v * (h j' + c j') →
        (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  -- the linear part of the difference of the heights of `i` and `j` as a function of the shift
  obtain ⟨B, hB⟩ : ∃ B : ι → ι → ι → ℝ, ∀ i j k,
      B i j k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := ⟨_, fun _ _ _ => rfl⟩
  have hBsum : ∀ i j (c : ι → ℝ), ∑ k, B i j k * c k = c i - c j := by
    intro i j c
    simp [hB, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hBii : ∀ i j, i ≠ j → B i j i = 1 := by
    intro i j hij
    simp [hB, hij]
  have hBij : ∀ i j, i ≠ j → B i j j = -1 := by
    intro i j hij
    simp [hB, hij.symm]
  have hBik : ∀ i j k, k ≠ i → k ≠ j → B i j k = 0 := by
    intro i j k hki hkj
    simp [hB, hki, hkj]
  -- the linear part of the determinant of two coincidence equations does not vanish at the
  -- points of the first pair
  have h₂ : ∀ t i j i' j', i ≠ j → i' ≠ j' → R i j → R i' j' →
      ¬((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) →
      (y t i - y t j) * B i' j' i - (y t i' - y t j') * B i j i ≠ 0 ∧
        (y t i - y t j) * B i' j' j - (y t i' - y t j') * B i j j ≠ 0 := by
    intro t i j i' j' hij hij' hR hR' hdiff
    have ha' : y t i' - y t j' ≠ 0 := sub_ne_zero.2 (hgood t i' j' hij' hR')
    constructor
    · intro hi
      rw [hBii i j hij, mul_one] at hi
      by_cases h1 : i = i'
      · subst h1
        have hjj' : j' ≠ j := fun hjj => hdiff (Or.inl ⟨rfl, hjj⟩)
        rw [hBii i j' hij'] at hi
        exact hgood t j' j hjj' (htrans _ _ _ (hsymm _ _ hR') hR) (by linarith)
      by_cases h2 : i = j'
      · subst h2
        have hji' : j ≠ i' := fun hji => hdiff (Or.inr ⟨hji.symm, rfl⟩)
        rw [hBij i' i hij'] at hi
        exact hgood t j i' hji' (htrans _ _ _ (hsymm _ _ hR) (hsymm _ _ hR')) (by linarith)
      · rw [hBik i' j' i h1 h2] at hi
        exact ha' (by linarith)
    · intro hj
      rw [hBij i j hij] at hj
      by_cases h1 : j = i'
      · subst h1
        have hij'' : i ≠ j' := fun hij'' => hdiff (Or.inr ⟨rfl, hij''.symm⟩)
        rw [hBii j j' hij'] at hj
        exact hgood t i j' hij'' (htrans _ _ _ hR hR') (by linarith)
      by_cases h2 : j = j'
      · subst h2
        have hi'i : i' ≠ i := fun hi'i => hdiff (Or.inl ⟨hi'i, rfl⟩)
        rw [hBij i' j hij'] at hj
        exact hgood t i' i hi'i (htrans _ _ _ hR' (hsymm _ _ hR)) (by linarith)
      · rw [hBik i' j' j h1 h2] at hj
        exact ha' (by linarith)
  -- a small shift off the hyperplanes of the determinants
  obtain ⟨c, hcε, hc0, hcne, hdet⟩ := exists_shift_forall_ne_and_affine_ne_zero R mov h
    (fun i j hij hR hmi hmj => by
      rw [← hy t₀ i hmi, ← hy t₀ j hmj]
      exact hgood t₀ i j hij hR)
    (κ := {q : τ × (ι × ι) × ι × ι // q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧ R q.2.1.1 q.2.1.2 ∧
      R q.2.2.1 q.2.2.2 ∧ (mov q.2.1.1 ∨ mov q.2.1.2) ∧
      ¬((q.2.2.1 = q.2.1.1 ∧ q.2.2.2 = q.2.1.2) ∨ (q.2.2.1 = q.2.1.2 ∧ q.2.2.2 = q.2.1.1))})
    (fun q => (y q.1.1 q.1.2.1.1 - y q.1.1 q.1.2.1.2) * (h q.1.2.2.1 - h q.1.2.2.2) -
      (y q.1.1 q.1.2.2.1 - y q.1.1 q.1.2.2.2) * (h q.1.2.1.1 - h q.1.2.1.2))
    (fun q k => (y q.1.1 q.1.2.1.1 - y q.1.1 q.1.2.1.2) * B q.1.2.2.1 q.1.2.2.2 k -
      (y q.1.1 q.1.2.2.1 - y q.1.1 q.1.2.2.2) * B q.1.2.1.1 q.1.2.1.2 k)
    (by
      rintro ⟨⟨t, ⟨i, j⟩, i', j'⟩, hij, hij', hR, hR', hmv, hdiff⟩
      rcases hmv with hmi | hmj
      · exact Or.inr ⟨i, hmi, (h₂ t i j i' j' hij hij' hR hR' hdiff).1⟩
      · exact Or.inr ⟨j, hmj, (h₂ t i j i' j' hij hij' hR hR' hdiff).2⟩)
    hε
  refine ⟨c, hcε, hc0, hcne, fun t v i j i' j' hij hij' hR hR' hv hv' => ?_⟩
  by_contra hdiff
  have ha : y t i - y t j ≠ 0 := sub_ne_zero.2 (hgood t i j hij hR)
  -- a pair without movable point never has equal heights
  have hmv : mov i ∨ mov j := by
    by_contra hno
    rw [not_or] at hno
    rw [hc0 i hno.1, hc0 j hno.2, hy t i hno.1, hy t j hno.2] at hv
    exact ha (by rw [hy t i hno.1, hy t j hno.2]; linarith)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact ha (by linarith)
  have hzero : v * ((y t i - y t j) * (h i' - h j') - (y t i' - y t j') * (h i - h j) +
      ((y t i - y t j) * (c i' - c j') - (y t i' - y t j') * (c i - c j))) = 0 := by
    linear_combination (y t i - y t j) * hv' - (y t i' - y t j') * hv
  refine hdet ⟨(t, (i, j), i', j'), hij, hij', hR, hR', hmv, hdiff⟩ ?_
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hBsum]
  linear_combination (mul_eq_zero.1 hzero).resolve_left hv0

/-- Cutting an interval at finitely many points of its interior: the interval `[a, b]` is cut
into finitely many pieces each of which contains no point of the finite set `T`, or exactly one,
which is in its interior. -/
theorem exists_cuts_of_finset {a : ℝ} (T : Finset ℝ) :
    ∀ b, a < b → (∀ x ∈ T, a < x ∧ x < b) →
      ∃ (M : ℕ) (v : ℕ → ℝ), v 0 = a ∧ v M = b ∧ (∀ k < M, v k < v (k + 1)) ∧
        (∀ k ≤ M, v k ∈ Icc a b) ∧
        ∀ k < M, (∀ w ∈ Icc (v k) (v (k + 1)), w ∉ T) ∨
          ∃ w₀ ∈ Ioo (v k) (v (k + 1)), w₀ ∈ T ∧
            ∀ w ∈ Icc (v k) (v (k + 1)), w ≠ w₀ → w ∉ T := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro b hab _
    refine ⟨1, fun k => if k = 0 then a else b, by simp, by simp, fun k hk => ?_, fun k hk => ?_,
      fun k hk => Or.inl fun w _ => Finset.notMem_empty w⟩
    · obtain rfl : k = 0 := by omega
      simpa using hab
    · by_cases hk0 : k = 0
      · simp [hk0, hab.le]
      · simp [hk0, hab.le]
  | insert x s hx ih =>
    intro b hab hT
    -- a cut between the points of `s` and `x`
    obtain ⟨b', hab', hb'x, hsb'⟩ : ∃ b', a < b' ∧ b' < x ∧ ∀ y ∈ s, y < b' := by
      have hne : (insert a s).Nonempty := Finset.insert_nonempty a s
      have hmx : (insert a s).max' hne < x := by
        rw [Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact (hT x (Finset.mem_insert_self x s)).1
        · exact hx y hy
      refine ⟨((insert a s).max' hne + x) / 2, ?_, by linarith, fun y hy => ?_⟩
      · have := Finset.le_max' (insert a s) a (Finset.mem_insert_self a s)
        linarith
      · have := Finset.le_max' (insert a s) y (Finset.mem_insert_of_mem hy)
        linarith
    have hxb : x < b := (hT x (Finset.mem_insert_self x s)).2
    obtain ⟨M, v, hv0, hvM, hmono, hmem, hpieces⟩ := ih b' hab'
      fun y hy => ⟨(hT y (Finset.mem_insert_of_mem hy)).1, hsb' y hy⟩
    refine ⟨M + 1, fun k => if k ≤ M then v k else b, by simpa using hv0, by simp,
      fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · simpa [hk.le, Nat.succ_le_of_lt hk] using hmono k hk
      · simp only [le_refl, if_true, Nat.not_succ_le_self, if_false, hvM]
        linarith
    · by_cases hkM : k ≤ M
      · simp only [hkM, if_true]
        exact ⟨(hmem k hkM).1, (hmem k hkM).2.trans (by linarith)⟩
      · simp only [hkM, if_false]
        exact ⟨hab.le, le_rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · -- an old piece: it is to the left of `x`
        simp only [hk.le, Nat.succ_le_of_lt hk, if_true]
        have hltx : ∀ w ∈ Icc (v k) (v (k + 1)), w ≠ x := fun w hw hwx =>
          absurd (hw.2.trans (hmem (k + 1) (Nat.succ_le_of_lt hk)).2) (by rw [hwx]; linarith)
        rcases hpieces k hk with hnone | ⟨w₀, hw₀, hw₀s, hother⟩
        · exact Or.inl fun w hw hwT =>
            (Finset.mem_insert.1 hwT).elim (hltx w hw) (hnone w hw)
        · exact Or.inr ⟨w₀, hw₀, Finset.mem_insert_of_mem hw₀s, fun w hw hne hwT =>
            (Finset.mem_insert.1 hwT).elim (hltx w hw) (hother w hw hne)⟩
      · -- the new piece contains `x` only
        simp only [le_refl, if_true, Nat.not_succ_le_self, if_false, hvM]
        exact Or.inr ⟨x, ⟨hb'x, hxb⟩, Finset.mem_insert_self x s, fun w hw hne hwT =>
          (Finset.mem_insert.1 hwT).elim hne fun hws => absurd (hsb' w hws) (not_lt.2 hw.1)⟩

/-- Cutting a segment of configurations.  If the two ends `y`, `z` have distinct heights of
comparable points, the segment between them is cut at finitely many parameters into pieces on
each of which the heights of comparable points are distinct throughout, or a pair coincides at
exactly one interior parameter, where the two heights cross with nonzero speed, and no pair
coincides at the other parameters of the piece. -/
theorem exists_cuts_forall_coincidence {ι : Type*} [Finite ι] (R : ι → ι → Prop) (y z : ι → ℝ)
    (hy : ∀ i j, i ≠ j → R i j → y i ≠ y j) (hz : ∀ i j, i ≠ j → R i j → z i ≠ z j) :
    ∃ (M : ℕ) (v : ℕ → ℝ), v 0 = 0 ∧ v M = 1 ∧ (∀ k < M, v k < v (k + 1)) ∧
      ∀ k < M,
        (∀ w ∈ Icc (v k) (v (k + 1)), ∀ i j, i ≠ j → R i j →
          (1 - w) * y i + w * z i ≠ (1 - w) * y j + w * z j) ∨
        ∃ w₀ ∈ Ioo (v k) (v (k + 1)), ∃ i j, i ≠ j ∧ R i j ∧
          (1 - w₀) * y i + w₀ * z i = (1 - w₀) * y j + w₀ * z j ∧ z i - y i ≠ z j - y j ∧
          ∀ w ∈ Icc (v k) (v (k + 1)), w ≠ w₀ → ∀ i j, i ≠ j → R i j →
            (1 - w) * y i + w * z i ≠ (1 - w) * y j + w * z j := by
  classical
  -- the parameters at which two comparable points have equal heights
  have hfin : {w : ℝ | ∃ i j, i ≠ j ∧ R i j ∧
      (1 - w) * y i + w * z i = (1 - w) * y j + w * z j}.Finite := by
    refine (Set.finite_range fun p : ι × ι =>
      (y p.1 - y p.2) / ((y p.1 - y p.2) - (z p.1 - z p.2))).subset ?_
    rintro w ⟨i, j, hij, hR, hw⟩
    refine ⟨(i, j), ?_⟩
    have hne : y i - y j ≠ 0 := sub_ne_zero.2 (hy i j hij hR)
    have hmul : y i - y j = w * ((y i - y j) - (z i - z j)) := by linarith
    have hden : (y i - y j) - (z i - z j) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hne hmul
    change (y i - y j) / ((y i - y j) - (z i - z j)) = w
    rw [div_eq_iff hden]
    exact hmul
  have hmemT : ∀ w ∈ Icc (0 : ℝ) 1, (∃ i j, i ≠ j ∧ R i j ∧
      (1 - w) * y i + w * z i = (1 - w) * y j + w * z j) →
      w ∈ (hfin.inter_of_left (Ioo 0 1)).toFinset := by
    rintro w ⟨h0, h1⟩ hw
    refine (Set.Finite.mem_toFinset _).2 ⟨hw, lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_⟩
    · rintro rfl
      obtain ⟨i, j, hij, hR, hw⟩ := hw
      exact hy i j hij hR (by simpa using hw)
    · rintro rfl
      obtain ⟨i, j, hij, hR, hw⟩ := hw
      exact hz i j hij hR (by simpa using hw)
  obtain ⟨M, v, hv0, hvM, hmono, hmem, hpieces⟩ :=
    exists_cuts_of_finset (hfin.inter_of_left (Ioo 0 1)).toFinset 1 one_pos
      fun x hx => ((Set.Finite.mem_toFinset _).1 hx).2
  refine ⟨M, v, hv0, hvM, hmono, fun k hk => ?_⟩
  have hsub : Icc (v k) (v (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨(hmem k hk.le).1.trans hw.1, hw.2.trans (hmem (k + 1) (Nat.succ_le_of_lt hk)).2⟩
  rcases hpieces k hk with hnone | ⟨w₀, hw₀, hw₀T, hother⟩
  · exact Or.inl fun w hw i j hij hR hcoin => hnone w hw (hmemT w (hsub hw) ⟨i, j, hij, hR, hcoin⟩)
  · obtain ⟨i, j, hij, hR, hcoin⟩ := ((Set.Finite.mem_toFinset _).1 hw₀T).1
    refine Or.inr ⟨w₀, hw₀, i, j, hij, hR, hcoin, fun hsp => ?_, fun w hw hne i' j' hij' hR' hc =>
      hother w hw hne (hmemT w (hsub hw) ⟨i', j', hij', hR', hc⟩)⟩
    exact hy i j hij hR (by linear_combination hcoin - w₀ * hsp)

end Skein.KRel
