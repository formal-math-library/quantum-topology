/-
A continuous function on the circle which changes sign at each of its finitely many zeros has an
even number of zeros.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign changes around the circle

A continuous real function on the circle with finitely many zeros, at each of which it takes
both signs in every neighbourhood, has an even number of zeros: going once around the circle the
sign flips at every zero and comes back to where it started.

## Main results

* `Surface.TorusEven.mul_pos_of_forall_ne_zero`: a continuous function without zeros on an
  interval has the same sign at the two ends.
* `Surface.TorusEven.neg_one_pow_mul_pos_of_sign_changes`: on an interval, the signs at the two
  ends of a continuous function which changes sign at each of its finitely many zeros differ by
  the parity of the number of zeros.
* `Surface.TorusEven.even_ncard_zeros_of_sign_changes`: the statement on the circle.
-/

open Set Filter Topology

namespace Surface.TorusEven

/-- A continuous function without zeros on an interval has the same sign at the two ends. -/
theorem mul_pos_of_forall_ne_zero {g : ℝ → ℝ} (hg : Continuous g) {c d : ℝ} (hcd : c ≤ d)
    (h : ∀ t ∈ Icc c d, g t ≠ 0) : 0 < g c * g d := by
  have hc : g c ≠ 0 := h c (left_mem_Icc.2 hcd)
  have hd : g d ≠ 0 := h d (right_mem_Icc.2 hcd)
  rcases lt_or_gt_of_ne hc with hc' | hc' <;> rcases lt_or_gt_of_ne hd with hd' | hd'
  · exact mul_pos_of_neg_of_neg hc' hd'
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hcd hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g c) (g d) from ⟨hc'.le, hd'.le⟩)
    exact absurd ht0 (h t ht)
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hcd hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g d) (g c) from ⟨hd'.le, hc'.le⟩)
    exact absurd ht0 (h t ht)
  · exact mul_pos hc' hd'

/-- **Sign changes along an interval.**  Let `g` be a continuous function which does not vanish
at `a` and `b`, has `n` zeros in `[a, b]`, and takes both signs in every neighbourhood of each
of these zeros.  Then the signs of `g a` and `g b` differ by `(-1) ^ n`. -/
theorem neg_one_pow_mul_pos_of_sign_changes {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (ha : g a ≠ 0) :
    ∀ (n : ℕ) (b : ℝ), a ≤ b → g b ≠ 0 → {t | t ∈ Icc a b ∧ g t = 0}.Finite →
      {t | t ∈ Icc a b ∧ g t = 0}.ncard = n →
      (∀ t ∈ Ioo a b, g t = 0 → ∀ U ∈ 𝓝 t, (∃ x ∈ U, 0 < g x) ∧ ∃ x ∈ U, g x < 0) →
      0 < (-1 : ℝ) ^ n * g a * g b := by
  intro n
  induction n with
  | zero =>
    intro b hab hb hfin hcard _
    have hempty : {t | t ∈ Icc a b ∧ g t = 0} = ∅ := (ncard_eq_zero hfin).1 hcard
    have hne : ∀ t ∈ Icc a b, g t ≠ 0 := fun t ht h0 => by
      have : t ∈ {t | t ∈ Icc a b ∧ g t = 0} := ⟨ht, h0⟩
      rw [hempty] at this
      exact this
    simpa using mul_pos_of_forall_ne_zero hg hab hne
  | succ n ih =>
    intro b hab hb hfin hcard hchange
    set Z : Set ℝ := {t | t ∈ Icc a b ∧ g t = 0} with hZ
    have hZne : Z.Nonempty := by
      rw [← ncard_pos hfin, hcard]
      exact Nat.succ_pos n
    -- the largest zero `z`
    obtain ⟨z, hzZ, hzle⟩ : ∃ z ∈ Z, ∀ t ∈ Z, t ≤ z := Z.exists_max_image id hfin hZne
    have hgz : g z = 0 := hzZ.2
    have haz : a < z := lt_of_le_of_ne hzZ.1.1 fun h => ha (h ▸ hgz)
    have hzb : z < b := lt_of_le_of_ne hzZ.1.2 fun h => hb (h ▸ hgz)
    -- the other zeros stay away from `z`
    have hclosed : IsClosed (Z \ {z}) := (hfin.subset sdiff_subset).isClosed
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl z
      (fun h => h.2 rfl)
    set c : ℝ := max a (z - ε / 2) with hc
    have hac : a ≤ c := le_max_left _ _
    have hcz : c < z := max_lt haz (by linarith)
    have hleft : ∀ t ∈ Ico c z, g t ≠ 0 := by
      intro t ht h0
      have htZ : t ∈ Z := ⟨⟨hac.trans ht.1, (ht.2.trans hzb).le⟩, h0⟩
      have hmem : t ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor
        · linarith [le_max_right a (z - ε / 2), ht.1]
        · linarith [ht.2]
      exact hball hmem ⟨htZ, ne_of_lt ht.2⟩
    have hright : ∀ t ∈ Ioc z b, g t ≠ 0 := fun t ht h0 =>
      absurd (hzle t ⟨⟨(haz.trans ht.1).le, ht.2⟩, h0⟩) (not_le.2 ht.1)
    have hsignL : ∀ t ∈ Ico c z, 0 < g c * g t := fun t ht =>
      mul_pos_of_forall_ne_zero hg ht.1 fun s hs => hleft s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hsignR : ∀ t ∈ Ioc z b, 0 < g t * g b := fun t ht =>
      mul_pos_of_forall_ne_zero hg ht.2 fun s hs => hright s ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
    -- the sign flips at `z`
    have hflip : g c * g b < 0 := by
      obtain ⟨⟨x, hxU, hx⟩, y, hyU, hy⟩ := hchange z ⟨haz, hzb⟩ hgz (Ioo c b)
        (Ioo_mem_nhds hcz hzb)
      have hxz : x ≠ z := fun h => by rw [h, hgz] at hx; exact lt_irrefl _ hx
      have hyz : y ≠ z := fun h => by rw [h, hgz] at hy; exact lt_irrefl _ hy
      rcases lt_or_gt_of_ne hxz with hx' | hx' <;> rcases lt_or_gt_of_ne hyz with hy' | hy'
      · have h1 := hsignL x ⟨hxU.1.le, hx'⟩
        have h2 := hsignL y ⟨hyU.1.le, hy'⟩
        have h3 : 0 < g c := pos_of_mul_pos_left h1 hx.le
        have h4 : g c < 0 := neg_of_mul_pos_left h2 hy.le
        exact absurd h3 (not_lt.2 h4.le)
      · have h1 := hsignL x ⟨hxU.1.le, hx'⟩
        have h2 := hsignR y ⟨hy', hyU.2.le⟩
        have h3 : 0 < g c := pos_of_mul_pos_left h1 hx.le
        have h4 : g b < 0 := neg_of_mul_pos_right h2 hy.le
        exact mul_neg_of_pos_of_neg h3 h4
      · have h1 := hsignR x ⟨hx', hxU.2.le⟩
        have h2 := hsignL y ⟨hyU.1.le, hy'⟩
        have h3 : 0 < g b := pos_of_mul_pos_right h1 hx.le
        have h4 : g c < 0 := neg_of_mul_pos_left h2 hy.le
        exact mul_neg_of_neg_of_pos h4 h3
      · have h1 := hsignR x ⟨hx', hxU.2.le⟩
        have h2 := hsignR y ⟨hy', hyU.2.le⟩
        have h3 : 0 < g b := pos_of_mul_pos_right h1 hx.le
        have h4 : g b < 0 := neg_of_mul_pos_right h2 hy.le
        exact absurd h3 (not_lt.2 h4.le)
    -- the zeros in `[a, c]` are the zeros in `[a, b]` other than `z`
    have hgc : g c ≠ 0 := hleft c ⟨le_rfl, hcz⟩
    have hset : {t | t ∈ Icc a c ∧ g t = 0} = Z \ {z} := by
      ext t
      constructor
      · rintro ⟨ht, h0⟩
        exact ⟨⟨⟨ht.1, ht.2.trans (hcz.trans hzb).le⟩, h0⟩, ne_of_lt (lt_of_le_of_lt ht.2 hcz)⟩
      · rintro ⟨htZ, htz⟩
        have htz' : t < z := lt_of_le_of_ne (hzle t htZ) htz
        refine ⟨⟨htZ.1.1, ?_⟩, htZ.2⟩
        by_contra hct
        exact hleft t ⟨(not_le.1 hct).le, htz'⟩ htZ.2
    have hcard' : {t | t ∈ Icc a c ∧ g t = 0}.ncard = n := by
      rw [hset, ncard_sdiff_singleton_of_mem hzZ, hcard]
      rfl
    have hih := ih c hac hgc (hset ▸ hfin.subset sdiff_subset) hcard' fun t ht =>
      hchange t ⟨ht.1, ht.2.trans (hcz.trans hzb)⟩
    -- combine
    have hP : 0 < (-1 : ℝ) ^ n * g a * g c := hih
    have hgoal : (-1 : ℝ) ^ (n + 1) * g a * g b = -((-1 : ℝ) ^ n * g a * g b) := by ring
    rw [hgoal, neg_pos]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_pos_of_neg h1 (neg_of_mul_neg_right hflip h2.le)
    · exact mul_neg_of_neg_of_pos h1 (pos_of_mul_neg_right hflip h2.le)

/-- **Sign changes around the circle.**  A continuous real function on the circle with finitely
many zeros, at each of which it takes both signs in every neighbourhood, has an even number of
zeros. -/
theorem even_ncard_zeros_of_sign_changes {f : Circle → ℝ} (hf : Continuous f)
    (hfin : {ζ | f ζ = 0}.Finite)
    (hchange : ∀ ζ, f ζ = 0 → ∀ U ∈ 𝓝 ζ, (∃ x ∈ U, 0 < f x) ∧ ∃ x ∈ U, f x < 0) :
    Even {ζ | f ζ = 0}.ncard := by
  -- a point `ζ₀` which is not a zero
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀, f ζ₀ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨⟨x, -, hx⟩, -⟩ := hchange 1 (h 1) univ univ_mem
    rw [h x] at hx
    exact lt_irrefl _ hx
  -- the function read along the circle, starting at `ζ₀`
  set φ : ℝ → Circle := fun t => Circle.exp t * ζ₀ with hφ
  have hφc : Continuous φ := Circle.exp.continuous.mul continuous_const
  have hφo : IsOpenMap φ :=
    (Homeomorph.mulRight ζ₀).isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap
  set g : ℝ → ℝ := fun t => f (φ t) with hg
  have hgc : Continuous g := hf.comp hφc
  have hg0 : g 0 = f ζ₀ := by simp [hg, hφ]
  have hg1 : g (2 * Real.pi) = f ζ₀ := by simp [hg, hφ]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- the zeros of `f` are the images of the zeros of `g` in `[0, 2π]`
  set S : Set ℝ := {t | t ∈ Icc 0 (2 * Real.pi) ∧ g t = 0} with hS
  have hSsub : S ⊆ Ico 0 (2 * Real.pi) := fun t ht =>
    ⟨ht.1.1, lt_of_le_of_ne ht.1.2 fun h => hζ₀ (by rw [← hg1, ← h]; exact ht.2)⟩
  have hinj : InjOn φ S := fun s hs t ht h =>
    Circle.exp_injOn_Ico (by linarith) (hSsub hs) (hSsub ht) (mul_right_cancel h)
  have himage : φ '' S = {ζ | f ζ = 0} := by
    ext ζ
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.2
    · intro hζ
      refine ⟨Circle.angleDiff ζ₀ ζ, ⟨⟨Circle.angleDiff_nonneg _ _,
        (Circle.angleDiff_lt_two_pi _ _).le⟩, ?_⟩, Circle.exp_angleDiff_mul⟩
      change f (Circle.exp (Circle.angleDiff ζ₀ ζ) * ζ₀) = 0
      rw [Circle.exp_angleDiff_mul]
      exact hζ
  have hSfin : S.Finite := Finite.of_finite_image (himage ▸ hfin) hinj
  have hcard : S.ncard = {ζ | f ζ = 0}.ncard := by
    rw [← himage, hinj.ncard_image]
  -- every zero of `g` is a sign change
  have hgchange : ∀ t ∈ Ioo 0 (2 * Real.pi), g t = 0 →
      ∀ U ∈ 𝓝 t, (∃ x ∈ U, 0 < g x) ∧ ∃ x ∈ U, g x < 0 := by
    intro t _ ht U hU
    obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hchange (φ t) ht (φ '' U) (hφo.image_mem_nhds hU)
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨⟨x', hx', hx0⟩, y', hy', hy0⟩
  have hkey := neg_one_pow_mul_pos_of_sign_changes hgc (a := 0) (by rwa [hg0]) S.ncard
    (2 * Real.pi) hpi (by rwa [hg1]) hSfin rfl hgchange
  rw [hg0, hg1, mul_assoc] at hkey
  rw [← hcard]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hkey
  nlinarith [mul_self_nonneg (f ζ₀)]

end Surface.TorusEven
