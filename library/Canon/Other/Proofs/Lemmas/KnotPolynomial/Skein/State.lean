import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination

/-!
# States of a flat diagram for skein inductions

A crossing `x` is visited twice, as `(x, false)` and `(x, true)`, and a successor permutation of
the visits records the components. A live crossing is a genuine crossing, at which the strand
through `(x, false)` runs east and the one through `(x, true)` runs north; a crossing that is
not live is a marker through which the two strands pass without meeting. Smoothing composes the
successor with a transposition, so different smoothings commute on the nose.

A state is flat when every integral flow along its edges is the jump of a potential on the
regions beside them, which is what planarity gives.
-/

namespace Canon

variable {X : Type*}

namespace SkeinState

section Flat

variable [DecidableEq X]

/-- The successor after the oriented smoothing at `x`. -/
def smoothPerm (σ : Equiv.Perm (X × Bool)) (x : X) : Equiv.Perm (X × Bool) :=
  σ * Equiv.swap (x, false) (x, true)

/-- After smoothing at `x` the east-running visit of `x` is followed by what followed the
north-running one. -/
@[simp] lemma smoothPerm_apply_false (σ : Equiv.Perm (X × Bool)) (x : X) :
    smoothPerm σ x (x, false) = σ (x, true) := by simp [smoothPerm]

/-- After smoothing at `x` the north-running visit of `x` is followed by what followed the
east-running one. -/
@[simp] lemma smoothPerm_apply_true (σ : Equiv.Perm (X × Bool)) (x : X) :
    smoothPerm σ x (x, true) = σ (x, false) := by simp [smoothPerm]

/-- After smoothing at `x` a visit of `x` is followed by what followed the other visit of `x`. -/
lemma smoothPerm_apply_visit (σ : Equiv.Perm (X × Bool)) (x : X) (b : Bool) :
    smoothPerm σ x (x, b) = σ (x, !b) := by cases b <;> simp

/-- Smoothing at `x` does not change the successor of a visit at another crossing. -/
lemma smoothPerm_apply_of_ne {σ : Equiv.Perm (X × Bool)} {x : X} {v : X × Bool} (h : v.1 ≠ x) :
    smoothPerm σ x v = σ v := by
  have : ∀ b, v ≠ (x, b) := fun b hb => h (by rw [hb])
  simp [smoothPerm, Equiv.swap_apply_of_ne_of_ne (this false) (this true)]

/-- Smoothings at two different crossings commute. -/
lemma smoothPerm_comm (σ : Equiv.Perm (X × Bool)) {x y : X} (h : x ≠ y) :
    smoothPerm (smoothPerm σ x) y = smoothPerm (smoothPerm σ y) x := by
  refine Equiv.ext fun ⟨a, b⟩ => ?_
  rcases eq_or_ne a x with rfl | hx
  · rw [smoothPerm_apply_of_ne (x := y) h, smoothPerm_apply_visit, smoothPerm_apply_visit,
      smoothPerm_apply_of_ne (x := y) h]
  · rcases eq_or_ne a y with rfl | hy
    · rw [smoothPerm_apply_visit, smoothPerm_apply_of_ne (x := x) hx,
        smoothPerm_apply_of_ne (x := x) hx, smoothPerm_apply_visit]
    · rw [smoothPerm_apply_of_ne (x := y) hy, smoothPerm_apply_of_ne (x := x) hx,
        smoothPerm_apply_of_ne (x := x) hx, smoothPerm_apply_of_ne (x := y) hy]

/-- A flow: constant through markers and balanced at live crossings. Edges are indexed by the
visit at which they end. -/
def IsFlow (σ : Equiv.Perm (X × Bool)) (S : Finset X) (Z : X × Bool → ℚ) : Prop :=
  (∀ v, v.1 ∉ S → Z (σ v) = Z v) ∧
    ∀ x ∈ S, Z (σ (x, false)) + Z (σ (x, true)) = Z (x, false) + Z (x, true)

/-- A potential on the left of each edge whose jump across the edge is the flow. -/
def IsPotential (σ : Equiv.Perm (X × Bool)) (S : Finset X) (Z L : X × Bool → ℚ) : Prop :=
  (∀ v, v.1 ∉ S → L (σ v) = L v) ∧
    ∀ x ∈ S, L (σ (x, true)) = L (x, false) ∧ L (x, true) = L (x, false) - Z (x, false) ∧
      L (σ (x, false)) = L (x, false) - Z (σ (x, true))

/-- Every flow has a potential. -/
def IsFlat (σ : Equiv.Perm (X × Bool)) (S : Finset X) : Prop :=
  ∀ Z, IsFlow σ S Z → ∃ L, IsPotential σ S Z L

variable {σ : Equiv.Perm (X × Bool)} {S : Finset X}

/-- The smoothing of a flat state at a live crossing is flat. -/
lemma IsFlat.smooth (h : IsFlat σ S) {x : X} (hx : x ∈ S) :
    IsFlat (smoothPerm σ x) (S.erase x) := by
  intro Z hZ
  have hf : Z (σ (x, true)) = Z (x, false) := by simpa using hZ.1 (x, false) (by simp)
  have ht : Z (σ (x, false)) = Z (x, true) := by simpa using hZ.1 (x, true) (by simp)
  have hflow : IsFlow σ S Z := by
    refine ⟨fun v hv => ?_, fun y hy => ?_⟩
    · have hne : v.1 ≠ x := fun e => hv (e ▸ hx)
      simpa [smoothPerm_apply_of_ne hne] using hZ.1 v (by simp [hv])
    · rcases eq_or_ne y x with rfl | hne
      · linear_combination hf + ht
      · simpa [smoothPerm_apply_of_ne (v := (y, false)) hne,
          smoothPerm_apply_of_ne (v := (y, true)) hne] using
          hZ.2 y (Finset.mem_erase.2 ⟨hne, hy⟩)
  obtain ⟨L, hL⟩ := h Z hflow
  refine ⟨L, fun v hv => ?_, fun y hy => ?_⟩
  · rcases eq_or_ne v.1 x with hvx | hne
    · obtain ⟨a, b⟩ := v
      obtain rfl : a = x := hvx
      obtain ⟨h1, h2, h3⟩ := hL.2 a hx
      cases b
      · simpa using h1
      · simp only [smoothPerm_apply_true]
        linear_combination h3 - h2 - hf
    · rw [smoothPerm_apply_of_ne hne]
      exact hL.1 v fun hS => hv (Finset.mem_erase.2 ⟨hne, hS⟩)
  · have hne := (Finset.mem_erase.1 hy).1
    simpa [smoothPerm_apply_of_ne (v := (y, false)) hne,
      smoothPerm_apply_of_ne (v := (y, true)) hne] using hL.2 y (Finset.mem_erase.1 hy).2

/-- The crossings of `S` that avoid the visits in `K`. -/
def avoiding (S : Finset X) (K : Finset (X × Bool)) : Finset X :=
  S.filter fun x => (x, false) ∉ K ∧ (x, true) ∉ K

/-- A live crossing avoids `K` exactly when neither of its two visits lies in `K`. -/
lemma mem_avoiding {K : Finset (X × Bool)} {x : X} :
    x ∈ avoiding S K ↔ x ∈ S ∧ (x, false) ∉ K ∧ (x, true) ∉ K := Finset.mem_filter

/-- The crossings avoiding a set of visits are live. -/
lemma avoiding_subset (K : Finset (X × Bool)) : avoiding S K ⊆ S := Finset.filter_subset _ _

/-- Components may be deleted. -/
lemma IsFlat.avoiding (h : IsFlat σ S) {K : Finset (X × Bool)} (hK : ∀ v, σ v ∈ K ↔ v ∈ K) :
    IsFlat σ (avoiding S K) := by
  intro Z hZ
  let Z₀ : X × Bool → ℚ := fun v => if v ∈ K then 0 else Z v
  have hdead : ∀ v : X × Bool, v.1 ∉ SkeinState.avoiding S K → Z₀ (σ v) = Z₀ v := fun v hv => by
    simp only [Z₀, hK, hZ.1 v hv]
  have hflow : IsFlow σ S Z₀ := by
    refine ⟨fun v hv => hdead v fun hS => hv (avoiding_subset K hS), fun x hx => ?_⟩
    by_cases hxT : x ∈ SkeinState.avoiding S K
    · obtain ⟨-, hf, ht⟩ := mem_avoiding.1 hxT
      simp only [Z₀, hK, hf, ht, if_false]
      exact hZ.2 x hxT
    · rw [hdead (x, false) hxT, hdead (x, true) hxT]
  obtain ⟨L, hL⟩ := h Z₀ hflow
  refine ⟨fun v => if v ∈ K then 0 else L v, fun v hv => ?_, fun x hx => ?_⟩
  · simp only [hK]
    split_ifs with hvK
    · rfl
    · by_cases hvS : v.1 ∈ S
      · obtain ⟨a, b⟩ := v
        obtain ⟨h1, h2, h3⟩ := hL.2 a hvS
        cases b
        · have htK : (a, true) ∈ K := by
            by_contra hc; exact hv (mem_avoiding.2 ⟨hvS, hvK, hc⟩)
          rw [h3]; simp [Z₀, hK, htK]
        · have hfK : (a, false) ∈ K := by
            by_contra hc; exact hv (mem_avoiding.2 ⟨hvS, hc, hvK⟩)
          rw [h1, h2]; simp [Z₀, hfK]
      · exact hL.1 v hvS
  · obtain ⟨hxS, hf, ht⟩ := mem_avoiding.1 hx
    simpa [Z₀, hK, hf, ht] using hL.2 x hxS

/-- A loop that leaves a crossing `w` and comes back to it may be deleted with other components:
the set `K` is made of components of the diagram smoothed at that crossing. -/
lemma IsFlat.avoiding_loop [Finite X] (h : IsFlat σ S) {w : X × Bool} (hwS : w.1 ∈ S)
    {K : Finset (X × Bool)} (hK : ∀ v, smoothPerm σ w.1 v ∈ K ↔ v ∈ K)
    (hw : w ∈ K) (hw' : (w.1, !w.2) ∉ K) : IsFlat σ (SkeinState.avoiding S K) := by
  obtain ⟨x, b⟩ := w
  simp only at hwS hK hw' ⊢
  set τ := smoothPerm σ x with hτdef
  have heq : SkeinState.avoiding (S.erase x) K = SkeinState.avoiding S K := by
    ext y
    simp only [mem_avoiding, Finset.mem_erase]
    refine ⟨fun hy => ⟨hy.1.2, hy.2⟩, fun hy => ⟨⟨?_, hy.1⟩, hy.2⟩⟩
    rintro rfl
    cases b
    · exact hy.2.1 hw
    · exact hy.2.2 hw
  have h₀ : IsFlat τ (SkeinState.avoiding S K) := heq ▸ (h.smooth hwS).avoiding hK
  have hdeadK : ∀ {v : X × Bool}, v ∈ K → v.1 ∉ SkeinState.avoiding S K := by
    rintro ⟨y, c⟩ hv hy
    cases c
    · exact (mem_avoiding.1 hy).2.1 hv
    · exact (mem_avoiding.1 hy).2.2 hv
  have hxdead : x ∉ SkeinState.avoiding S K := hdeadK hw
  have hσw : σ (x, b) = τ (x, !b) := by simp [hτdef, smoothPerm_apply_visit]
  have hσw' : σ (x, !b) = τ (x, b) := by simp [hτdef, smoothPerm_apply_visit]
  have hσ : ∀ v : X × Bool, v.1 ≠ x → σ v = τ v := fun v hv => by
    rw [hτdef, smoothPerm_apply_of_ne hv]
  have hmem : ∀ k : ℕ, (τ⁻¹ ^ k) (x, b) ∈ K := by
    intro k
    induction k with
    | zero => exact hw
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hK]; simpa using ih
  intro Z hZ
  have hconst : ∀ k : ℕ, Z ((τ⁻¹ ^ k) (x, b)) = Z (x, b) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases eq_or_ne ((τ⁻¹ ^ (k + 1)) (x, b)) (x, b) with he | he
      · rw [he]
      · set v := (τ⁻¹ ^ (k + 1)) (x, b) with hvdef
        have hvK : v ∈ K := hmem (k + 1)
        have hτv : τ v = (τ⁻¹ ^ k) (x, b) := by
          simp [hvdef, pow_succ', Equiv.Perm.mul_apply]
        have hvx : v.1 ≠ x := by
          intro hvx
          rcases Bool.eq_or_eq_not v.2 b with hb | hb
          · exact he (Prod.ext hvx hb)
          · exact hw' (by rwa [← hvx, ← hb])
        rw [← hZ.1 v (hdeadK hvK), hσ v hvx, hτv, ih]
  have hcirc : Z (τ (x, b)) = Z (x, b) := by
    obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := τ⁻¹)
      (Equiv.Perm.sameCycle_inv.2 (Equiv.Perm.sameCycle_apply_right.2 (.refl τ (x, b))))
    rw [← hk]; exact hconst k
  have hZw : Z (x, !b) = Z (x, b) := by
    rw [← hcirc, ← hσw', hZ.1 (x, !b) hxdead]
  have hflow : IsFlow τ (SkeinState.avoiding S K) Z := by
    refine ⟨fun v hv => ?_, fun y hy => ?_⟩
    · rcases eq_or_ne v.1 x with hvx | hvx
      · obtain ⟨a, c⟩ := v
        obtain rfl : a = x := hvx
        rcases Bool.eq_or_eq_not c b with rfl | rfl
        · exact hcirc
        · rw [← hσw, hZ.1 (a, b) hxdead, hZw]
      · rw [← hσ v hvx]; exact hZ.1 v hv
    · have hyx : y ≠ x := fun e => hxdead (e ▸ hy)
      simpa [hσ (y, false) hyx, hσ (y, true) hyx] using hZ.2 y hy
  obtain ⟨L, hL⟩ := h₀ Z hflow
  refine ⟨fun v => if v ∈ K then L (x, !b) else L v, fun v hv => ?_, fun y hy => ?_⟩
  · rcases eq_or_ne v.1 x with hvx | hvx
    · obtain ⟨a, c⟩ := v
      obtain rfl : a = x := hvx
      rcases Bool.eq_or_eq_not c b with rfl | rfl
      · simp only [hσw, hK, hw, hw', if_true, if_false]
        exact hL.1 (a, !c) hxdead
      · simp only [hσw', hK, hw, hw', if_true, if_false]
    · simp only [hσ v hvx, hK]
      split_ifs with hvK
      · rfl
      · exact hL.1 v hv
  · have hyx : y ≠ x := fun e => hxdead (e ▸ hy)
    obtain ⟨-, hf, ht⟩ := mem_avoiding.1 hy
    simpa [hσ (y, false) hyx, hσ (y, true) hyx, hK, hf, ht] using hL.2 y hy

/-- Two invariant sets of visits meet with algebraic intersection zero. -/
lemma IsFlat.intersection_eq_zero (h : IsFlat σ S) {A B : Finset (X × Bool)}
    (hA : ∀ v, σ v ∈ A ↔ v ∈ A) (hB : ∀ v, σ v ∈ B ↔ v ∈ B) (hAB : Disjoint A B) :
    (∑ v ∈ B, if v.1 ∈ S ∧ (v.1, !v.2) ∈ A then (if v.2 then 1 else -1) else 0 : ℤ) = 0 := by
  let Z : X × Bool → ℚ := fun v => if v ∈ A then 1 else 0
  obtain ⟨L, hL⟩ := h Z ⟨fun v _ => by simp [Z, hA], fun x _ => by simp [Z, hA]⟩
  have hsum : ∑ v ∈ B, L (σ v) = ∑ v ∈ B, L v :=
    Finset.sum_nbij σ (fun v hv => (hB v).2 hv) σ.injective.injOn
      (fun v hv => ⟨σ.symm v, (hB _).1 (by simpa using hv), by simp⟩) (fun v _ => rfl)
  have hterm : ∀ v ∈ B, L (σ v) - L v =
      ((if v.1 ∈ S ∧ (v.1, !v.2) ∈ A then (if v.2 then 1 else -1) else 0 : ℤ) : ℚ) := by
    rintro ⟨x, b⟩ hv
    have hvA : (x, b) ∉ A := Finset.disjoint_right.1 hAB hv
    by_cases hx : x ∈ S
    · obtain ⟨h1, h2, h3⟩ := hL.2 x hx
      cases b
      · simp only [h3, Z, hA]
        by_cases ha : (x, true) ∈ A <;> simp [hx, ha]
      · simp only [h1, h2, Z]
        by_cases ha : (x, false) ∈ A <;> simp [hx, ha]
    · simp [hx, hL.1 (x, b) hx]
  have hzero := Finset.sum_sub_distrib (s := B) (fun v => L (σ v)) L
  rw [hsum, sub_self, Finset.sum_congr rfl hterm, ← Int.cast_sum, Int.cast_eq_zero] at hzero
  exact hzero

end Flat

end SkeinState

end Canon
