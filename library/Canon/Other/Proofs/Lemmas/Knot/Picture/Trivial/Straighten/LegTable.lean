import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialShape
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The combinatorics of legs

Legs from inner to outer slots, all turning by one profile, are ordered by their angles at each
level; where exactly one pair meets between two levels, it is a pair of neighbours and the order
changes by their exchange.

## Main definitions

* `Canon.LegTable`: slots, directions and which leg is below at a meeting;
* `Canon.LegTable.order`: the legs in the order of their angles at a level;
* `Canon.LegTable.IsSimple`: meetings of distinct pairs are at distinct levels.

## Main results

* `Canon.LegTable.IsSimple.exists_order_swap`.
-/

noncomputable section

open Set

namespace Canon

/-- Slots of `n` legs, their directions and, for each two, whether the first is below where they
meet. -/
structure LegTable (n : ℕ) where
  /-- The inner slot of each leg. -/
  inner : Fin n → ℝ
  /-- The outer slot of each leg. -/
  outer : Fin n → ℝ
  /-- Whether the leg runs outwards. -/
  out : Fin n → Bool
  /-- Whether the first leg is below the second. -/
  below : Fin n → Fin n → Bool

namespace LegTable

variable {n : ℕ} (T : LegTable n)

/-- The angle of a leg at a level in `[0, 1]`. -/
def angle (u : ℝ) (k : Fin n) : ℝ := legAngle (T.inner k) (T.outer k) 0 1 u

theorem angle_eq (u : ℝ) (k : Fin n) :
    T.angle u k = T.inner k + Real.smoothTransition u * (T.outer k - T.inner k) := by
  simp [angle, legAngle]

theorem angle_zero (k : Fin n) : T.angle 0 k = T.inner k := by
  simp [angle_eq, Real.smoothTransition.zero]

theorem angle_one (k : Fin n) : T.angle 1 k = T.outer k := by
  simp [angle_eq, Real.smoothTransition.one]

theorem continuous_angle (k : Fin n) : Continuous fun u => T.angle u k := by
  simp only [angle_eq]
  exact continuous_const.add (Real.smoothTransition.continuous.mul continuous_const)

/-- The legs in the order of their angles at a level. -/
def order (u : ℝ) : Equiv.Perm (Fin n) := Tuple.sort (T.angle u)

/-- A level at which two legs meet. -/
def IsMeetingLevel (u : ℝ) : Prop := ∃ k l, k ≠ l ∧ T.angle u k = T.angle u l

theorem strictMono_order {u : ℝ} (h : ¬T.IsMeetingLevel u) :
    StrictMono (T.angle u ∘ T.order u) :=
  (Tuple.monotone_sort _).strictMono_of_injective fun a b hab => by
    by_contra hne
    exact h ⟨_, _, (T.order u).injective.ne hne, hab⟩

theorem order_eq {u : ℝ} {σ : Equiv.Perm (Fin n)} (h : StrictMono (T.angle u ∘ σ)) :
    T.order u = σ :=
  (Tuple.eq_sort_iff.2 ⟨h.monotone, fun _ _ hij heq => absurd heq (h hij).ne⟩).symm

/-- Meetings of distinct pairs are at distinct levels, and no legs share a slot. -/
structure IsSimple : Prop where
  inner_injective : Function.Injective T.inner
  outer_injective : Function.Injective T.outer
  unique : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k l k' l', k ≠ l → k' ≠ l' → T.angle u k = T.angle u l →
    T.angle u k' = T.angle u l' → (k = k' ∧ l = l') ∨ (k = l' ∧ l = k')

variable {T}

theorem IsSimple.not_isMeetingLevel_zero (h : T.IsSimple) : ¬T.IsMeetingLevel 0 :=
  fun ⟨k, l, hne, he⟩ => hne (h.inner_injective (by simpa [angle_zero] using he))

theorem IsSimple.not_isMeetingLevel_one (h : T.IsSimple) : ¬T.IsMeetingLevel 1 :=
  fun ⟨k, l, hne, he⟩ => hne (h.outer_injective (by simpa [angle_one] using he))

/-- There are finitely many meeting levels. -/
theorem IsSimple.finite_meetingLevels (h : T.IsSimple) :
    {u ∈ Icc (0 : ℝ) 1 | T.IsMeetingLevel u}.Finite := by
  refine Set.Finite.subset (s := ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2},
    {u ∈ Icc (0 : ℝ) 1 | T.angle u p.1.1 = T.angle u p.1.2}) (finite_iUnion fun p => ?_) ?_
  · exact Set.Subsingleton.finite fun u hu v hv =>
      legAngle_eq_unique zero_lt_one (h.inner_injective.ne p.2) hu.1 hv.1 hu.2 hv.2
  · rintro u ⟨hu, k, l, hne, he⟩
    exact mem_iUnion.2 ⟨⟨(k, l), hne⟩, hu, he⟩

variable {u v w : ℝ}

/-- Legs that do not meet between two levels keep their order. -/
theorem angle_lt_iff (huv : u ≤ v) {k l : Fin n}
    (hne : ∀ x ∈ Icc u v, T.angle x k ≠ T.angle x l) :
    T.angle u k < T.angle u l ↔ T.angle v k < T.angle v l := by
  have hc : ContinuousOn (fun x => T.angle x k - T.angle x l) (Icc u v) :=
    ((T.continuous_angle k).sub (T.continuous_angle l)).continuousOn
  have h₀ : (0 : ℝ) ∉ (fun x => T.angle x k - T.angle x l) '' Icc u v := by
    rintro ⟨x, hx, he⟩
    exact hne x hx (sub_eq_zero.1 he)
  constructor <;> intro h <;> refine lt_of_not_ge fun h' => h₀ ?_
  · exact intermediate_value_Icc huv hc ⟨(sub_neg.2 h).le, sub_nonneg.2 h'⟩
  · exact intermediate_value_Icc' huv hc ⟨(sub_neg.2 h).le, sub_nonneg.2 h'⟩

/-- Without meetings between two levels the order stays. -/
theorem order_eq_of_forall (huv : u ≤ v) (h : ∀ x ∈ Icc u v, ¬T.IsMeetingLevel x) :
    T.order u = T.order v := by
  refine T.order_eq fun i j hij => ?_
  exact (T.angle_lt_iff huv fun x hx he => h x hx
    ⟨_, _, (T.order v).injective.ne hij.ne, he⟩).2
      (T.strictMono_order (h v (right_mem_Icc.2 huv)) hij)

/-- Two legs that meet between two levels exchange their order. -/
theorem angle_lt_swap (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioo u v)
    {k l : Fin n} (he : T.angle w k = T.angle w l) (hv' : T.angle v k < T.angle v l) :
    T.angle u l < T.angle u k := by
  have hS := smoothTransition_strictMonoOn
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hw.1.le, hw.2.le.trans hv.2⟩
  have h₁ := sub_pos.2 (hS hu hwI hw.1)
  have h₂ := sub_pos.2 (hS hwI hv hw.2)
  simp only [angle_eq] at he hv' ⊢
  set d := (T.outer l - T.inner l) - (T.outer k - T.inner k)
  have hd : 0 < d := by
    by_contra! hd
    nlinarith
  nlinarith

/-- Where one pair meets between two levels, it is a pair of neighbours in the order at the upper
level and the order at the lower one is that with the two exchanged. -/
theorem IsSimple.exists_order_swap (h : T.IsSimple) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioo u v)
    (hone : ∀ x ∈ Icc u v, T.IsMeetingLevel x ↔ x = w) :
    ∃ (a : ℕ) (ha : a + 2 ≤ n),
      T.angle w (T.order v ⟨a, by omega⟩) = T.angle w (T.order v ⟨a + 1, by omega⟩) ∧
        T.order u = (Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, by omega⟩).trans (T.order v) := by
  have huv := (hw.1.trans hw.2).le
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hw.1.le, hw.2.le.trans hv.2⟩
  have hmv := T.strictMono_order fun hm => hw.2.ne' ((hone v (right_mem_Icc.2 huv)).1 hm)
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ T.angle w (T.order v i) = T.angle w (T.order v j) := by
    obtain ⟨k, l, hne, he⟩ := (hone w (Ioo_subset_Icc_self hw)).2 rfl
    obtain ⟨i, rfl⟩ := (T.order v).surjective k
    obtain ⟨j, rfl⟩ := (T.order v).surjective l
    rcases lt_or_gt_of_ne (fun e : i = j => hne (by rw [e])) with hij | hij
    exacts [⟨i, j, hij, he⟩, ⟨j, i, hij, he.symm⟩]
  have hflip := T.angle_lt_swap hu hv hw he (hmv hij)
  -- the other pairs keep their order
  have hkeep : ∀ p q, p < q → ¬(p = i ∧ q = j) →
      T.angle u (T.order v p) < T.angle u (T.order v q) := by
    intro p q hpq hne
    refine (T.angle_lt_iff huv fun x hx hx' => ?_).2 (hmv hpq)
    obtain rfl := (hone x hx).1 ⟨_, _, (T.order v).injective.ne hpq.ne, hx'⟩
    rcases h.unique x hwI _ _ _ _ ((T.order v).injective.ne hpq.ne)
      ((T.order v).injective.ne hij.ne) hx' he with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact hne ⟨(T.order v).injective e, (T.order v).injective e'⟩
    · obtain rfl := (T.order v).injective e
      obtain rfl := (T.order v).injective e'
      exact lt_asymm hij hpq
  have hadj : (j : ℕ) = i + 1 := by
    by_contra hne
    have hij' : (i : ℕ) < j := hij
    have h1 := hkeep i ⟨i + 1, by omega⟩ (Fin.lt_def.2 (by simp))
      (fun e => by simp [Fin.ext_iff] at e; omega)
    have h2 := hkeep ⟨i + 1, by omega⟩ j (Fin.lt_def.2 (show (i : ℕ) + 1 < j by omega))
      (fun e => by simp [Fin.ext_iff] at e)
    exact lt_asymm hflip (h1.trans h2)
  have ha : (i : ℕ) + 2 ≤ n := by omega
  have hj : (⟨i + 1, by omega⟩ : Fin n) = j := Fin.ext hadj.symm
  refine ⟨i, ha, ?_, T.order_eq fun p q hpq => ?_⟩
  · rw [hj]
    exact he
  rw [hj]
  simp only [Function.comp_apply, Equiv.trans_apply, Fin.eta]
  have hpq' : (p : ℕ) < q := hpq
  by_cases hs : p = i ∧ q = j
  · rw [hs.1, hs.2, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hflip
  refine hkeep _ _ ?_ fun e => ?_
  · simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at hs ⊢
    split_ifs <;> omega
  · have e1 : p = j := Equiv.injective _ (e.1.trans (Equiv.swap_apply_right i j).symm)
    have e2 : q = i := Equiv.injective _ (e.2.trans (Equiv.swap_apply_left i j).symm)
    subst e1 e2
    exact lt_asymm hij hpq

end LegTable

end Canon

end
