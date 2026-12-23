/-
Closed chains of arcs: circles cut into sides.
-/
import Canon.Lemmas.Surface.PlanarPoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Closed chains of arcs

A circle in a space is often given in pieces: a cyclic list of arcs, each ending where the next
one begins, and otherwise disjoint.  This file sets up such closed chains.  The order of the list
is a direction of the circle; the boundary circles of the discs of a disc system are cut into
sides in this way, and a side of one disc is glued to the reversed side of another.

* `Surface.reverseArc`: an arc traversed backwards;
* `Surface.IsClosedChain`: a list of arcs is a closed chain: at least two injective arcs, each
  ending where the cyclically next one begins, with no other coincidences;
* `Surface.subdivideArc`: an arc cut into `m` consecutive arcs;
* `Surface.angleArc`: the arc of the unit circle between two angles;
* `Surface.isClosedChain_iff`: closed chains without cyclic indices;
* `Surface.IsClosedChain.nodup`, `Surface.IsClosedChain.rotate`,
  `Surface.isClosedChain_append_comm`: a closed chain has no repeated arc and stays one under
  cyclic rotation of its list;
* `Surface.isClosedChain_subdivideArc_iff`, `Surface.iUnion_range_subdivideArc`: cutting an arc
  of a list into consecutive pieces changes neither whether it is a closed chain nor its union;
* `Surface.IsClosedChain.of_map`: closed chains pulled back along a map injective on the arcs.
-/

open Set Function

noncomputable section

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The arc `c` traversed backwards. -/
def reverseArc (c : C(unitInterval, X)) : C(unitInterval, X) :=
  c.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- The reversed arc at `s` is the arc at `1 - s`. -/
theorem reverseArc_apply (c : C(unitInterval, X)) (s : unitInterval) :
    reverseArc c s = c (unitInterval.symm s) := rfl

/-- Reversing an arc twice gives it back. -/
theorem reverseArc_reverseArc (c : C(unitInterval, X)) : reverseArc (reverseArc c) = c := by
  ext s
  simp [reverseArc_apply]

/-- An arc and its reverse have the same range. -/
theorem range_reverseArc (c : C(unitInterval, X)) : range (reverseArc c) = range c := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨unitInterval.symm s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨unitInterval.symm s, by simp [reverseArc_apply]⟩

/-- The list of arcs `l` is a **closed chain**: it has at least two arcs, each of them is
injective, each ends where the cyclically next one begins, and two different arcs of the list
have no other point in common.  The union of the arcs is then an embedded circle, traversed once
in the order of the list. -/
structure IsClosedChain (l : List C(unitInterval, X)) : Prop where
  two_le : 2 ≤ l.length
  injective : ∀ c ∈ l, Injective c
  next : ∀ (i : ℕ) (hi : i < l.length),
    l[i] 1 = (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) 0
  separated : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (s t : unitInterval),
    i ≠ j → l[i] s = l[j] t →
      (j = (i + 1) % l.length ∧ s = 1 ∧ t = 0) ∨ (i = (j + 1) % l.length ∧ s = 0 ∧ t = 1)

/-- The affine map `s ↦ (a + s) / m` of the unit interval into itself, for `a < m`. -/
def subInterval (m a : ℕ) (h : a < m) : C(unitInterval, unitInterval) where
  toFun s := ⟨((a : ℝ) + s) / m, by
    have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt h)
    have ha : (a : ℝ) + 1 ≤ m := by exact_mod_cast h
    have h0 := s.2.1
    have h1 := s.2.2
    constructor
    · positivity
    · rw [div_le_one hm]
      linarith⟩
  continuous_toFun := by fun_prop

/-- The arc `c` cut into `m` consecutive arcs of equal parameter length. -/
def subdivideArc (m : ℕ) (c : C(unitInterval, X)) : List C(unitInterval, X) :=
  List.ofFn fun a : Fin m => c.comp (subInterval m a a.isLt)

/-- The arc of the unit circle from the angle `θ₀` to the angle `θ₁`. -/
def angleArc (θ₀ θ₁ : ℝ) : C(unitInterval, Circle) where
  toFun s := Circle.exp ((1 - (s : ℝ)) * θ₀ + s * θ₁)
  continuous_toFun := by fun_prop

/-! ### Sub-intervals -/

/-- The value of the affine map `s ↦ (a + s) / m`. -/
theorem coe_subInterval (m a : ℕ) (h : a < m) (s : unitInterval) :
    ((subInterval m a h s : unitInterval) : ℝ) = ((a : ℝ) + s) / m := rfl

/-- Two points of two sub-intervals agree exactly when `a + s = b + t`. -/
theorem subInterval_eq_subInterval_iff {m a b : ℕ} (ha : a < m) (hb : b < m)
    (s t : unitInterval) :
    subInterval m a ha s = subInterval m b hb t ↔ (a : ℝ) + s = b + t := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt ha).ne'
  rw [Subtype.ext_iff, coe_subInterval, coe_subInterval, div_left_inj' hm]

/-- If `a + s = b + t` for natural numbers `a`, `b` and points `s`, `t` of the unit interval,
then `a = b` and `s = t`, or `a` and `b` are consecutive and `s`, `t` are the two end points. -/
theorem natCast_add_unitInterval_eq {a b : ℕ} {s t : unitInterval}
    (h : (a : ℝ) + s = b + t) :
    (a = b ∧ s = t) ∨ (b = a + 1 ∧ s = 1 ∧ t = 0) ∨ (a = b + 1 ∧ s = 0 ∧ t = 1) := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases lt_trichotomy a b with hab | hab | hab
  · have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have e1 : (s : ℝ) = 1 := by linarith
    have e2 : (t : ℝ) = 0 := by linarith
    refine Or.inr (Or.inl ⟨?_, Subtype.ext e1, Subtype.ext e2⟩)
    have e3 : (b : ℝ) = a + 1 := by linarith
    exact_mod_cast e3
  · subst hab
    exact Or.inl ⟨rfl, Subtype.ext (by linarith)⟩
  · have hab' : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
    have e1 : (s : ℝ) = 0 := by linarith
    have e2 : (t : ℝ) = 1 := by linarith
    refine Or.inr (Or.inr ⟨?_, Subtype.ext e1, Subtype.ext e2⟩)
    have e3 : (a : ℝ) = b + 1 := by linarith
    exact_mod_cast e3

/-- The affine map `s ↦ (a + s) / m` is injective. -/
theorem subInterval_injective (m a : ℕ) (h : a < m) : Injective (subInterval m a h) := by
  intro s t hst
  rw [subInterval_eq_subInterval_iff] at hst
  exact Subtype.ext (by linarith)

/-- The end of the `a`-th sub-interval is the beginning of the next one. -/
theorem subInterval_one_eq_subInterval_zero {m a : ℕ} (h : a + 1 < m) :
    subInterval m a (by omega) 1 = subInterval m (a + 1) h 0 := by
  rw [subInterval_eq_subInterval_iff]
  push_cast
  simp

/-- A point of the `a`-th sub-interval is `0` only for `a = 0`, at its beginning. -/
theorem subInterval_eq_zero_iff {m a : ℕ} (h : a < m) (s : unitInterval) :
    subInterval m a h s = 0 ↔ a = 0 ∧ s = 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt h
  have hs0 := s.2.1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  constructor
  · intro e
    have e' : ((a : ℝ) + s) / m = 0 := congrArg Subtype.val e
    have e2 : (a : ℝ) + s = 0 := by
      rcases div_eq_zero_iff.1 e' with e3 | e3
      · exact e3
      · exact absurd e3 hm.ne'
    refine ⟨?_, Subtype.ext (by simpa using (by linarith : (s : ℝ) = 0))⟩
    have e3 : (a : ℝ) = 0 := by linarith
    exact_mod_cast e3
  · rintro ⟨rfl, rfl⟩
    exact Subtype.ext (by simp [coe_subInterval])

/-- A point of the `a`-th sub-interval is `1` only for `a = m - 1`, at its end. -/
theorem subInterval_eq_one_iff {m a : ℕ} (h : a < m) (s : unitInterval) :
    subInterval m a h s = 1 ↔ a + 1 = m ∧ s = 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt h
  have hs1 := s.2.2
  have ha : (a : ℝ) + 1 ≤ m := by exact_mod_cast h
  constructor
  · intro e
    have e' : ((a : ℝ) + s) / m = 1 := congrArg Subtype.val e
    have e2 : (a : ℝ) + s = m := by
      rw [div_eq_iff hm.ne'] at e'
      linarith
    refine ⟨?_, Subtype.ext (by simpa using (by linarith : (s : ℝ) = 1))⟩
    have e3 : (a : ℝ) + 1 = m := by linarith
    exact_mod_cast e3
  · rintro ⟨rfl, rfl⟩
    apply Subtype.ext
    rw [coe_subInterval]
    push_cast
    exact div_self (by positivity)

/-- The sub-intervals cover the unit interval. -/
theorem exists_subInterval_eq {m : ℕ} (hm : 0 < m) (x : unitInterval) :
    ∃ (a : ℕ) (h : a < m) (s : unitInterval), subInterval m a h s = x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 := x.2.1
  have hx1 := x.2.2
  have hmx : (0 : ℝ) ≤ m * x := mul_nonneg hm'.le hx0
  by_cases hfl : ⌊(m : ℝ) * x⌋₊ < m
  · refine ⟨⌊(m : ℝ) * x⌋₊, hfl, ⟨(m : ℝ) * x - ⌊(m : ℝ) * x⌋₊, ?_, ?_⟩, ?_⟩
    · have := Nat.floor_le hmx
      linarith
    · have := Nat.lt_floor_add_one ((m : ℝ) * x)
      linarith
    · apply Subtype.ext
      rw [coe_subInterval]
      simp only [add_sub_cancel]
      exact mul_div_cancel_left₀ _ hm'.ne'
  · have h1 : (m : ℝ) ≤ m * x := by
      have h2 : (m : ℝ) ≤ (⌊(m : ℝ) * x⌋₊ : ℝ) := by exact_mod_cast not_lt.1 hfl
      exact h2.trans (Nat.floor_le hmx)
    have h3 : (m : ℝ) * x ≤ m := by nlinarith
    have h4 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm]
      simp
    refine ⟨m - 1, by omega, ⟨(m : ℝ) * x - ((m - 1 : ℕ) : ℝ), ?_, ?_⟩, ?_⟩
    · rw [h4]
      linarith
    · rw [h4]
      linarith
    · apply Subtype.ext
      rw [coe_subInterval]
      simp only [add_sub_cancel]
      exact mul_div_cancel_left₀ _ hm'.ne'

/-- The number of arcs of a subdivision. -/
theorem length_subdivideArc (m : ℕ) (c : C(unitInterval, X)) :
    (subdivideArc m c).length = m := by
  simp [subdivideArc]

/-- The `a`-th arc of a subdivision is the arc along the `a`-th sub-interval. -/
theorem getElem_subdivideArc {m : ℕ} {c : C(unitInterval, X)} {a : ℕ} (h : a < m) :
    (subdivideArc m c)[a]'(by rw [length_subdivideArc]; exact h) =
      c.comp (subInterval m a h) := by
  simp [subdivideArc]

/-! ### The calculus of closed chains -/

/-- A closed chain without cyclic indices: at least two injective arcs, each ending where the
next one begins, the last one ending where the first one begins, and an earlier and a later arc
meeting at most in the common end point of consecutive arcs and in the common end point of the
first and the last arc. -/
theorem isClosedChain_iff {l : List C(unitInterval, X)} :
    IsClosedChain l ↔ ∃ _ : 2 ≤ l.length,
      (∀ (i : ℕ) (hi : i < l.length), Injective l[i]) ∧
      (∀ (i : ℕ) (hi : i + 1 < l.length), l[i] 1 = l[i + 1] 0) ∧
      l[l.length - 1] 1 = l[0] 0 ∧
      ∀ (i j : ℕ) (hij : i < j) (hj : j < l.length) (s t : unitInterval), l[i] s = l[j] t →
        (s = 1 ∧ t = 0 ∧ j = i + 1) ∨ (s = 0 ∧ t = 1 ∧ i = 0 ∧ j + 1 = l.length) := by
  constructor
  · intro h
    have h2 := h.two_le
    refine ⟨h2, fun i hi => h.injective _ (List.getElem_mem hi), ?_, ?_, ?_⟩
    · intro i hi
      have e := h.next i (by omega)
      simp only [Nat.mod_eq_of_lt hi] at e
      exact e
    · have e := h.next (l.length - 1) (by omega)
      have e' : (l.length - 1 + 1) % l.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [e'] at e
      exact e
    · intro i j hij hj s t hst
      rcases h.separated i j (by omega) hj s t (by omega) hst with ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at e
        exact Or.inl ⟨hs, ht, e⟩
      · rcases Nat.lt_or_ge (j + 1) l.length with hj' | hj'
        · rw [Nat.mod_eq_of_lt hj'] at e
          omega
        · have hj'' : j + 1 = l.length := by omega
          rw [hj'', Nat.mod_self] at e
          exact Or.inr ⟨hs, ht, e, hj''⟩
  · rintro ⟨h2, hinj, hnext, hlast, hsep⟩
    refine ⟨h2, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact hinj i hi
    · intro i hi
      rcases Nat.lt_or_ge (i + 1) l.length with hi' | hi'
      · simp only [Nat.mod_eq_of_lt hi']
        exact hnext i hi'
      · have hi'' : i + 1 = l.length := by omega
        have e' : (i + 1) % l.length = 0 := by rw [hi'', Nat.mod_self]
        have e'' : i = l.length - 1 := by omega
        simp only [e']
        subst e''
        exact hlast
    · intro i j hi hj s t hne hst
      rcases lt_or_gt_of_ne hne with hij | hij
      · rcases hsep i j hij hj s t hst with ⟨hs, ht, e⟩ | ⟨hs, ht, e, e'⟩
        · refine Or.inl ⟨?_, hs, ht⟩
          rw [Nat.mod_eq_of_lt (by omega)]
          exact e
        · refine Or.inr ⟨?_, hs, ht⟩
          rw [e', Nat.mod_self]
          exact e
      · rcases hsep j i hij hi t s hst.symm with ⟨ht, hs, e⟩ | ⟨ht, hs, e, e'⟩
        · refine Or.inr ⟨?_, hs, ht⟩
          rw [Nat.mod_eq_of_lt (by omega)]
          exact e
        · refine Or.inl ⟨?_, hs, ht⟩
          rw [e', Nat.mod_self]
          exact e

/-- A closed chain has no repeated arc. -/
theorem IsClosedChain.nodup {l : List C(unitInterval, X)} (h : IsClosedChain l) : l.Nodup := by
  rw [List.nodup_iff_injective_get]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  by_contra hne
  have hne' : i ≠ j := fun e => hne (Fin.ext e)
  have hij' : l[i] = l[j] := hij
  rcases h.separated i j hi hj 0 0 hne' (by rw [hij']) with ⟨-, e, -⟩ | ⟨-, -, e⟩
  · exact zero_ne_one e
  · exact zero_ne_one e

/-- Rotating the list of a closed chain gives a closed chain. -/
theorem IsClosedChain.rotate {l : List C(unitInterval, X)} (h : IsClosedChain l) (k : ℕ) :
    IsClosedChain (l.rotate k) := by
  have hn : (l.rotate k).length = l.length := List.length_rotate l k
  have hpos : 0 < l.length := by
    have := h.two_le
    omega
  have key : ∀ (i : ℕ) (hi : i < (l.rotate k).length),
      (l.rotate k)[i] = l[(i + k) % l.length]'(Nat.mod_lt _ hpos) :=
    fun i hi => List.getElem_rotate l k i hi
  refine ⟨by rw [hn]; exact h.two_le, fun c hc => h.injective c (List.mem_rotate.1 hc), ?_, ?_⟩
  · intro i hi
    rw [key i hi, key _ _, h.next]
    have e : ((i + k) % l.length + 1) % l.length =
        ((i + 1) % (l.rotate k).length + k) % l.length := by
      rw [hn, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
    simp only [e]
  · intro i j hi hj s t hne hst
    rw [key i hi, key j hj] at hst
    have hne' : (i + k) % l.length ≠ (j + k) % l.length := by
      intro e
      have e' : i ≡ j [MOD l.length] := Nat.ModEq.add_right_cancel' k e
      exact hne (Nat.ModEq.eq_of_lt_of_lt e' (hn ▸ hi) (hn ▸ hj))
    rcases h.separated _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) s t hne' hst with
      ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩
    · refine Or.inl ⟨?_, hs, ht⟩
      rw [hn]
      rw [Nat.mod_add_mod] at e
      have e' : j ≡ i + 1 [MOD l.length] := by
        apply Nat.ModEq.add_right_cancel' k
        rw [Nat.ModEq, e]
        congr 1
        omega
      exact (Nat.mod_eq_of_lt (hn ▸ hj)).symm.trans e'
    · refine Or.inr ⟨?_, hs, ht⟩
      rw [hn]
      rw [Nat.mod_add_mod] at e
      have e' : i ≡ j + 1 [MOD l.length] := by
        apply Nat.ModEq.add_right_cancel' k
        rw [Nat.ModEq, e]
        congr 1
        omega
      exact (Nat.mod_eq_of_lt (hn ▸ hi)).symm.trans e'

/-- The two ways of joining two lists give closed chains together. -/
theorem isClosedChain_append_comm {l₁ l₂ : List C(unitInterval, X)} :
    IsClosedChain (l₁ ++ l₂) ↔ IsClosedChain (l₂ ++ l₁) := by
  constructor
  · intro h
    have h' := h.rotate l₁.length
    rwa [List.rotate_append_length_eq] at h'
  · intro h
    have h' := h.rotate l₂.length
    rwa [List.rotate_append_length_eq] at h'

/-- Cutting the first arc.  If the list `L` consists of the `m ≥ 1` pieces of an arc `c` followed
by `n ≥ 1` further arcs, and `L'` of `c` followed by the same arcs, then `L` and `L'` are closed
chains together. -/
theorem isClosedChain_iff_of_subdivide {L L' : List C(unitInterval, X)}
    {c : C(unitInterval, X)} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hL : L.length = m + n)
    (hL' : L'.length = n + 1) (h0 : L'[0] = c)
    (ha : ∀ (a : ℕ) (h : a < m), L[a] = c.comp (subInterval m a h))
    (hr : ∀ (r : ℕ) (h : r < n), L[m + r] = L'[r + 1]) :
    IsClosedChain L ↔ IsClosedChain L' := by
  have hidx : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i = j → L[i] = L[j] := by
    intro i j hi hj e
    subst e
    rfl
  have hidx' : ∀ (i j : ℕ) (hi : i < L'.length) (hj : j < L'.length), i = j → L'[i] = L'[j] := by
    intro i j hi hj e
    subst e
    rfl
  have hzero : subInterval m 0 hm 0 = 0 := (subInterval_eq_zero_iff hm 0).2 ⟨rfl, rfl⟩
  have hone : subInterval m (m - 1) (by omega) 1 = 1 :=
    (subInterval_eq_one_iff _ 1).2 ⟨by omega, rfl⟩
  rw [isClosedChain_iff, isClosedChain_iff]
  constructor
  · rintro ⟨h2, hinj, hnext, hlast, hsep⟩
    have hc : ∀ (a b : ℕ) (ha' : a < m) (hb : b < m) (s t : unitInterval), a < b →
        c (subInterval m a ha' s) = c (subInterval m b hb t) →
          subInterval m a ha' s = subInterval m b hb t := by
      intro a b ha' hb s t hab e
      have e' : L[a] s = L[b] t := by
        rw [ha a ha', ha b hb]
        exact e
      rcases hsep a b hab (by omega) s t e' with ⟨hs, ht, e2⟩ | ⟨hs, ht, e2, e3⟩
      · subst e2
        rw [hs, ht]
        exact subInterval_one_eq_subInterval_zero hb
      · omega
    have hcinj : Injective c := by
      intro x y hxy
      obtain ⟨a, ha', s, rfl⟩ := exists_subInterval_eq hm x
      obtain ⟨b, hb, t, rfl⟩ := exists_subInterval_eq hm y
      rcases lt_trichotomy a b with hab | hab | hab
      · exact hc a b ha' hb s t hab hxy
      · subst hab
        have e' : L[a] s = L[a] t := by
          rw [ha a ha']
          exact hxy
        rw [hinj a (by omega) e']
      · exact (hc b a hb ha' t s hab hxy.symm).symm
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [h0]
        exact hcinj
      · obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
        rw [← hr r (by omega)]
        exact hinj _ (by omega)
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have e1 : L'[0] 1 = L[m - 1] 1 := by
          rw [h0, ha (m - 1) (by omega)]
          exact (congrArg c hone).symm
        have e2 : L[m - 1] 1 = L[m - 1 + 1] 0 := hnext (m - 1) (by omega)
        have e3 : L[m - 1 + 1] = L'[0 + 1] :=
          (hidx _ _ (by omega) (by omega) (by omega)).trans (hr 0 hn)
        rw [e1, e2, e3]
      · obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
        have e1 : L[m + r] 1 = L[m + r + 1] 0 := hnext (m + r) (by omega)
        have e2 : L[m + r + 1] = L'[r + 1 + 1] :=
          (hidx _ _ (by omega) (by omega) (by omega)).trans (hr (r + 1) (by omega))
        rw [← hr r (by omega), e1, e2]
    · have e1 : L'[L'.length - 1] = L[L.length - 1] :=
        (hidx' _ _ (by omega) (by omega) (by omega)).trans
          ((hr (n - 1) (by omega)).symm.trans (hidx _ _ (by omega) (by omega) (by omega)))
      have e2 : L[0] 0 = L'[0] 0 := by
        rw [h0, ha 0 hm]
        exact congrArg c hzero
      rw [e1, hlast, e2]
    · intro i j hij hj s t hst
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
        obtain ⟨a, ha', s', rfl⟩ := exists_subInterval_eq hm s
        have e : L[a] s' = L[m + r] t := by
          rw [ha a ha', hr r (by omega), ← hst, h0]
          rfl
        rcases hsep a (m + r) (by omega) (by omega) s' t e with ⟨hs, ht, e2⟩ | ⟨hs, ht, e2, e3⟩
        · exact Or.inl ⟨(subInterval_eq_one_iff _ _).2 ⟨by omega, hs⟩, ht, by omega⟩
        · exact Or.inr ⟨(subInterval_eq_zero_iff _ _).2 ⟨e2, hs⟩, ht, rfl, by omega⟩
      · obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
        obtain ⟨r', rfl⟩ : ∃ r', j = r' + 1 := ⟨j - 1, by omega⟩
        have e : L[m + r] s = L[m + r'] t := by
          rw [hr r (by omega), hr r' (by omega)]
          exact hst
        rcases hsep (m + r) (m + r') (by omega) (by omega) s t e with
          ⟨hs, ht, e2⟩ | ⟨hs, ht, e2, e3⟩
        · exact Or.inl ⟨hs, ht, by omega⟩
        · omega
  · rintro ⟨h2, hinj, hnext, hlast, hsep⟩
    have hcinj : Injective c := by
      have h := hinj 0 (by omega)
      rwa [h0] at h
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i m with him | him
      · rw [ha i him, ContinuousMap.coe_comp]
        exact hcinj.comp (subInterval_injective m i him)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le him
        rw [hr r (by omega)]
        exact hinj _ (by omega)
    · intro i hi
      rcases Nat.lt_or_ge i m with him | him
      · rcases Nat.lt_or_ge (i + 1) m with him' | him'
        · rw [ha i him, ha (i + 1) him']
          exact congrArg c (subInterval_one_eq_subInterval_zero him')
        · have e1 : L[i] 1 = L'[0] 1 := by
            rw [ha i him, h0]
            exact congrArg c ((subInterval_eq_one_iff _ 1).2 ⟨by omega, rfl⟩)
          have e2 : L'[0] 1 = L'[0 + 1] 0 := hnext 0 (by omega)
          have e3 : L'[0 + 1] = L[i + 1] :=
            (hr 0 hn).symm.trans (hidx _ _ (by omega) (by omega) (by omega))
          rw [e1, e2, e3]
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le him
        have e1 : L'[r + 1] 1 = L'[r + 1 + 1] 0 := hnext (r + 1) (by omega)
        have e2 : L'[r + 1 + 1] = L[m + r + 1] :=
          (hr (r + 1) (by omega)).symm.trans (hidx _ _ (by omega) (by omega) (by omega))
        rw [hr r (by omega), e1, e2]
    · have e1 : L[L.length - 1] = L'[L'.length - 1] :=
        (hidx _ _ (by omega) (by omega) (by omega)).trans
          ((hr (n - 1) (by omega)).trans (hidx' _ _ (by omega) (by omega) (by omega)))
      have e2 : L'[0] 0 = L[0] 0 := by
        rw [h0, ha 0 hm]
        exact (congrArg c hzero).symm
      rw [e1, hlast, e2]
    · intro i j hij hj s t hst
      rcases Nat.lt_or_ge j m with hjm | hjm
      · have him : i < m := by omega
        rw [ha i him, ha j hjm] at hst
        have e : subInterval m i him s = subInterval m j hjm t := hcinj hst
        rw [subInterval_eq_subInterval_iff] at e
        rcases natCast_add_unitInterval_eq e with ⟨e1, -⟩ | ⟨e1, hs, ht⟩ | ⟨e1, -, -⟩
        · omega
        · exact Or.inl ⟨hs, ht, e1⟩
        · omega
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hjm
        rcases Nat.lt_or_ge i m with him | him
        · have e : L'[0] (subInterval m i him s) = L'[r' + 1] t := by
            rw [h0, ← hr r' (by omega), ← hst, ha i him]
            rfl
          rcases hsep 0 (r' + 1) (by omega) (by omega) _ t e with ⟨hs, ht, e2⟩ | ⟨hs, ht, -, e3⟩
          · obtain ⟨e4, hs'⟩ := (subInterval_eq_one_iff _ _).1 hs
            exact Or.inl ⟨hs', ht, by omega⟩
          · obtain ⟨e4, hs'⟩ := (subInterval_eq_zero_iff _ _).1 hs
            exact Or.inr ⟨hs', ht, e4, by omega⟩
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le him
          have e : L'[r + 1] s = L'[r' + 1] t := by
            rw [← hr r (by omega), ← hr r' (by omega)]
            exact hst
          rcases hsep (r + 1) (r' + 1) (by omega) (by omega) s t e with
            ⟨hs, ht, e2⟩ | ⟨hs, ht, e2, e3⟩
          · exact Or.inl ⟨hs, ht, by omega⟩
          · omega

/-- Cutting one arc of a list into `m ≥ 1` consecutive arcs does not change whether the list is
a closed chain, provided the list has another arc. -/
theorem isClosedChain_subdivideArc_iff {l₁ l₂ : List C(unitInterval, X)}
    {c : C(unitInterval, X)} {m : ℕ} (hm : 0 < m) (hne : l₁ ++ l₂ ≠ []) :
    IsClosedChain (l₁ ++ subdivideArc m c ++ l₂) ↔ IsClosedChain (l₁ ++ c :: l₂) := by
  have hn : 0 < (l₂ ++ l₁).length := by
    have h := List.length_pos_iff.2 hne
    rw [List.length_append] at h ⊢
    omega
  have key : IsClosedChain (subdivideArc m c ++ (l₂ ++ l₁)) ↔
      IsClosedChain (c :: (l₂ ++ l₁)) := by
    refine isClosedChain_iff_of_subdivide (c := c) hm hn ?_ ?_ rfl ?_ ?_
    · rw [List.length_append, length_subdivideArc]
    · rw [List.length_cons]
    · intro a h
      rw [List.getElem_append_left (by rw [length_subdivideArc]; exact h), getElem_subdivideArc h]
    · intro r h
      rw [List.getElem_append_right (by rw [length_subdivideArc]; omega)]
      simp [length_subdivideArc]
  rw [List.append_assoc, isClosedChain_append_comm, List.append_assoc, key, ← List.cons_append,
    isClosedChain_append_comm]

/-- The arcs of a subdivision cover the arc. -/
theorem iUnion_range_subdivideArc {c : C(unitInterval, X)} {m : ℕ} (hm : 0 < m) :
    ⋃ d ∈ subdivideArc m c, range d = range c := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun d hd => ?_
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hd
    rintro _ ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, s, rfl⟩ := exists_subInterval_eq hm x
    refine mem_iUnion₂.2 ⟨c.comp (subInterval m a ha), ?_, s, rfl⟩
    exact List.mem_ofFn.2 ⟨⟨a, ha⟩, rfl⟩

/-- A list of arcs which a map, injective on their union, carries arc by arc onto a closed chain
is a closed chain. -/
theorem IsClosedChain.of_map {l : List C(unitInterval, X)} {l' : List C(unitInterval, Y)}
    (h' : IsClosedChain l') (hlen : l.length = l'.length) (f : X → Y)
    (hf : InjOn f (⋃ c ∈ l, range c))
    (hfl : ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval),
      f (l[i] s) = (l'[i]'(hlen ▸ hi)) s) :
    IsClosedChain l := by
  have hmem : ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval), l[i] s ∈ ⋃ c ∈ l, range c :=
    fun i hi s => mem_iUnion₂.2 ⟨l[i], List.getElem_mem hi, mem_range_self s⟩
  refine ⟨hlen ▸ h'.two_le, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    intro s t hst
    have e : (l'[i]'(hlen ▸ hi)) s = (l'[i]'(hlen ▸ hi)) t := by
      rw [← hfl i hi s, ← hfl i hi t, hst]
    exact h'.injective _ (List.getElem_mem _) e
  · intro i hi
    apply hf (hmem _ _ _) (hmem _ _ _)
    rw [hfl, hfl, h'.next]
    simp only [hlen]
  · intro i j hi hj s t hne hst
    have e : (l'[i]'(hlen ▸ hi)) s = (l'[j]'(hlen ▸ hj)) t := by
      rw [← hfl i hi s, ← hfl j hj t, hst]
    have h := h'.separated i j _ _ s t hne e
    rw [← hlen] at h
    exact h

end Surface
