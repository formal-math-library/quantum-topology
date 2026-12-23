/-
Families of tangles whose arcs are transversal to the top and bottom faces of the box at their
end points: a family with fixed end points is pushed into such a family by vertical shears.
-/
import Canon.Lemmas.Tangle.Events
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Reidemeister.GenericOpen

/-!
# Making the ends of a family of tangles transversal to the faces

An arc of a tangle may be tangent to the face of the box on which it ends.  This file shows that
a smooth family of tangles with fixed end points, constant before the time `0` and after the time
`1`, whose members at the times `0` and `1` have arcs vertical near their end points, can be
deformed into a family all of whose members meet the top and bottom faces transversally
(`TangleB.exists_transversal_family`), without changing the members before `0` and after `1`.

The deformation moves every member by a vertical shear `(x, y, z) ↦ (x, y, z + l * g s (x, y, z))`
of space.  Such a shear is injective and has injective derivative as soon as `l * g s` has
Lipschitz constant less than `1` (`TangleB.exists_shear`), so that no argument on the stability of
embeddings is needed.  The function `g s` (`TangleB.exists_pushField`) is, near each end point, the
linear function whose gradient is the horizontal velocity of the arc at this end point at the
time `s`, with the sign that pushes the arc into the box; it vanishes when the arc is vertical.
That the pushed arcs stay inside the box near their end points is the content of
`TangleB.exists_pos_forall_add_mul_pos`.

## Main definitions and results

* `TangleB.HasVerticalEnds`: the arcs of a tangle are vertical near their end points.
* `TangleB.exists_shear`: the image of a tangle under a vertical shear.
* `TangleB.exists_transversal_family`: the family with transversal ends.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The arcs of a tangle are vertical near their end points: the velocity of each arc has no
component in the directions `x` and `y` for the parameters near `0` and near `1`. -/
def HasVerticalEnds (T : TangleB a c) : Prop :=
  ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
    (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0

/-! ### Small perturbations of positive functions -/

/-- A nonnegative continuous function on a compact set, perturbed by a small positive multiple of
a continuous function that is positive at its zeros, is positive on the set. -/
theorem exists_pos_forall_add_mul_pos_of_isCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {Z B : X → ℝ} (hZ : Continuous Z) (hB : Continuous B)
    (h0 : ∀ p ∈ K, 0 ≤ Z p) (h1 : ∀ p ∈ K, Z p = 0 → 0 < B p) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ∈ Ioc 0 l₀, ∀ p ∈ K, 0 < Z p + l * B p := by
  -- a bound for `B`
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
  -- a positive lower bound for `Z` where `B` is not positive
  have hN : IsCompact (K ∩ B ⁻¹' Iic 0) := hK.inter_right (isClosed_Iic.preimage hB)
  obtain ⟨m, hm, hmN⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K ∩ B ⁻¹' Iic 0, m ≤ Z p := by
    rcases (K ∩ B ⁻¹' Iic 0).eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun p hp => by simp [hempty] at hp⟩
    · obtain ⟨x, hx, hmin⟩ := hN.exists_isMinOn hne hZ.continuousOn
      refine ⟨Z x, ?_, fun p hp => hmin hp⟩
      rcases (h0 x hx.1).lt_or_eq with h | h
      · exact h
      · exact absurd hx.2 (not_le.2 (h1 x hx.1 h.symm))
  refine ⟨m / (2 * (|M| + 1)), by positivity, fun l hl p hp => ?_⟩
  by_cases hBp : B p ≤ 0
  · have h2 : m ≤ Z p := hmN p ⟨hp, hBp⟩
    have h3 : |B p| ≤ |M| := (hM p hp).trans (le_abs_self M)
    have h4 : l * |B p| ≤ m / (2 * (|M| + 1)) * |M| :=
      mul_le_mul hl.2 h3 (abs_nonneg _) (by positivity)
    have h5 : m / (2 * (|M| + 1)) * |M| < m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg M]
    have h6 : -(l * |B p|) ≤ l * B p := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hl.1.le
    linarith
  · have h2 : 0 < l * B p := mul_pos hl.1 (not_le.1 hBp)
    linarith [h0 p hp]

/-- A perturbed family of functions stays positive near a common zero.  Let `ζ s t` and `β s t`
be jointly smooth, with `ζ s t` positive for `s ∈ [0, 1]` and `t ∈ (0, 1 / 2]`.  Suppose that
either `ζ s 0` is positive for all `s ∈ [0, 1]`, or for all `s ∈ [0, 1]` both `ζ s` and `β s`
vanish at `0`, the derivative of `β s` at `0` is nonnegative, and it is positive when the
derivative of `ζ s` at `0` vanishes.  Then for all small positive `l` the functions
`ζ s + l * β s` are positive on `(0, 1 / 2]`, with positive derivative at `0` when `ζ s`
vanishes there. -/
theorem exists_pos_forall_add_mul_pos {ζ β : ℝ → ℝ → ℝ}
    (hζ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ζ p.1 p.2)
    (hβ : ContDiff ℝ ∞ fun p : ℝ × ℝ => β p.1 p.2)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < ζ s t)
    (h : (∀ s ∈ Icc (0 : ℝ) 1, 0 < ζ s 0) ∨
      ∀ s ∈ Icc (0 : ℝ) 1, ζ s 0 = 0 ∧ β s 0 = 0 ∧ 0 ≤ deriv (β s) 0 ∧
        (deriv (ζ s) 0 = 0 → 0 < deriv (β s) 0)) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ∈ Ioc 0 l₀, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < ζ s t + l * β s t) ∧
        (ζ s 0 = 0 → 0 < deriv (ζ s) 0 + l * deriv (β s) 0) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) := isCompact_Icc.prod isCompact_Icc
  rcases h with h | h
  · -- the functions `ζ s` are positive up to the end point
    have hpos' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2), 0 < ζ p.1 p.2 := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]
        exact h s hs
      · exact hpos s hs t ⟨h0, ht.2⟩
    obtain ⟨l₀, hl₀, hl⟩ := exists_pos_forall_add_mul_pos_of_isCompact hK
      hζ.continuous hβ.continuous (fun p hp => (hpos' p hp).le)
      (fun p hp h0 => absurd h0 (hpos' p hp).ne')
    refine ⟨l₀, hl₀, fun l hll s hs => ⟨fun t ht => ?_, fun h0 => ?_⟩⟩
    · exact hl l hll (s, t) ⟨hs, ht.1.le, ht.2⟩
    · exact absurd h0 (h s hs).ne'
  · -- divide by the second variable
    have hZc : Continuous fun p : ℝ × ℝ => dslope (ζ p.1) 0 p.2 :=
      (Reidemeister.continuous_dslope_of_contDiff (hζ.of_le (by simp))).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2))
    have hBc : Continuous fun p : ℝ × ℝ => dslope (β p.1) 0 p.2 :=
      (Reidemeister.continuous_dslope_of_contDiff (hβ.of_le (by simp))).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2))
    have hζt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ζ s t = t * dslope (ζ s) 0 t := by
      intro s hs t
      have := sub_smul_dslope (ζ s) 0 t
      rw [(h s hs).1, sub_zero, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hβt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, β s t = t * dslope (β s) 0 t := by
      intro s hs t
      have := sub_smul_dslope (β s) 0 t
      rw [(h s hs).2.1, sub_zero, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hZpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < dslope (ζ s) 0 t := by
      intro s hs t ht
      have h2 := hpos s hs t ht
      rw [hζt s hs t] at h2
      exact (pos_iff_pos_of_mul_pos h2).1 ht.1
    have hZ0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2), 0 ≤ dslope (ζ p.1) 0 p.2 := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · have hc : Continuous fun t : ℝ => dslope (ζ s) 0 t :=
          hZc.comp (by fun_prop : Continuous fun t : ℝ => (s, t))
        have ht' : Tendsto (fun t : ℝ => dslope (ζ s) 0 t) (𝓝[>] 0) (𝓝 (dslope (ζ s) 0 0)) :=
          hc.continuousWithinAt.tendsto
        rw [← h0]
        refine ge_of_tendsto ht' ?_
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        exact (hZpos s hs t ht).le
      · exact (hZpos s hs t ⟨h0, ht.2⟩).le
    have hZB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2), dslope (ζ p.1) 0 p.2 = 0 →
        0 < dslope (β p.1) 0 p.2 := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩ hz
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        simp only [dslope_same] at hz ⊢
        exact (h s hs).2.2.2 hz
      · exact absurd hz (hZpos s hs t ⟨h0, ht.2⟩).ne'
    obtain ⟨l₀, hl₀, hl⟩ := exists_pos_forall_add_mul_pos_of_isCompact hK hZc hBc hZ0 hZB
    refine ⟨l₀, hl₀, fun l hll s hs => ⟨fun t ht => ?_, fun _ => ?_⟩⟩
    · have h2 := hl l hll (s, t) ⟨hs, ht.1.le, ht.2⟩
      rw [hζt s hs t, hβt s hs t]
      have h3 := mul_pos ht.1 h2
      linarith
    · have h2 := hl l hll (s, 0) ⟨hs, le_rfl, by norm_num⟩
      simpa only [dslope_same] using h2

/-- A family of functions with values in `(0, h)` for the parameters in `(0, 1/2]`, which all
start at `0` or all start at `h`, keeps its values in `(0, h)` after the addition of a small
positive multiple of a family of functions that start at `0` with velocities pointing into the
interval, and nonzero where the velocity of the given function vanishes. The initial velocities
of the new functions do not vanish. -/
theorem exists_pos_forall_mem_Ioo_add_mul {z β : ℝ → ℝ → ℝ} {h : ℝ}
    (hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => z p.1 p.2)
    (hβ : ContDiff ℝ ∞ fun p : ℝ × ℝ => β p.1 p.2)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < z s t ∧ z s t < h) (hh : 0 < h)
    (hβ0 : ∀ s ∈ Icc (0 : ℝ) 1, β s 0 = 0)
    (hend : (∀ s ∈ Icc (0 : ℝ) 1, z s 0 = 0 ∧ 0 ≤ deriv (β s) 0 ∧
        (deriv (z s) 0 = 0 → 0 < deriv (β s) 0)) ∨
      ∀ s ∈ Icc (0 : ℝ) 1, z s 0 = h ∧ deriv (β s) 0 ≤ 0 ∧
        (deriv (z s) 0 = 0 → deriv (β s) 0 < 0)) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ∈ Ioc 0 l₀, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < z s t + l * β s t ∧ z s t + l * β s t < h) ∧
        deriv (z s) 0 + l * deriv (β s) 0 ≠ 0 := by
  have hz' : ContDiff ℝ ∞ fun p : ℝ × ℝ => h - z p.1 p.2 := contDiff_const.sub hz
  have hβ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => -β p.1 p.2 := hβ.neg
  have d1 : ∀ s, deriv (fun t => h - z s t) 0 = -deriv (z s) 0 := fun s =>
    deriv_const_sub h
  have d2 : ∀ s, deriv (fun t => -β s t) 0 = -deriv (β s) 0 := fun s => deriv.fun_neg
  obtain ⟨l₁, hl₁, H₁⟩ := exists_pos_forall_add_mul_pos (ζ := z) (β := β) hz hβ
    (fun s hs t ht => (hmem s hs t ht).1) (by
      rcases hend with hb | ht
      · exact Or.inr fun s hs => ⟨(hb s hs).1, hβ0 s hs, (hb s hs).2.1, (hb s hs).2.2⟩
      · exact Or.inl fun s hs => by rw [(ht s hs).1]; exact hh)
  obtain ⟨l₂, hl₂, H₂⟩ := exists_pos_forall_add_mul_pos (ζ := fun s t => h - z s t)
    (β := fun s t => -β s t) hz' hβ'
    (fun s hs t ht => by have := (hmem s hs t ht).2; linarith) (by
      rcases hend with hb | ht
      · exact Or.inl fun s hs => by simp only [(hb s hs).1]; linarith
      · refine Or.inr fun s hs => ⟨by simp only [(ht s hs).1]; ring, by
          simp only [hβ0 s hs, neg_zero], by rw [d2]; linarith [(ht s hs).2.1], fun h0 => ?_⟩
        rw [d1, neg_eq_zero] at h0
        rw [d2]
        linarith [(ht s hs).2.2 h0])
  refine ⟨min l₁ l₂, lt_min hl₁ hl₂, fun l hl s hs => ?_⟩
  have hl1 : l ∈ Ioc 0 l₁ := ⟨hl.1, hl.2.trans (min_le_left _ _)⟩
  have hl2 : l ∈ Ioc 0 l₂ := ⟨hl.1, hl.2.trans (min_le_right _ _)⟩
  refine ⟨fun t ht => ⟨(H₁ l hl1 s hs).1 t ht, ?_⟩, ?_⟩
  · have := (H₂ l hl2 s hs).1 t ht
    linarith
  · rcases hend with hb | ht
    · exact ((H₁ l hl1 s hs).2 (hb s hs).1).ne'
    · have := (H₂ l hl2 s hs).2 (by simp only [(ht s hs).1]; ring)
      rw [d1, d2] at this
      intro h0
      linarith

/-- A nonzero vector of `ℝ³` without vertical component has a nonzero horizontal part. -/
theorem sq_add_sq_pos_of_ne_zero {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (h : v.2.2 = 0) :
    0 < v.1 ^ 2 + v.2.1 ^ 2 := by
  by_contra hcon
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
  have h2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
  exact hv (Prod.ext h1 (Prod.ext h2 h))

/-- The coordinates of a differentiable curve in `ℝ³` are differentiable, with derivatives the
coordinates of the velocity. -/
theorem hasDerivAt_coords {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).1) v.1 t ∧ HasDerivAt (fun t => (γ t).2.1) v.2.1 t ∧
      HasDerivAt (fun t => (γ t).2.2) v.2.2 t :=
  ⟨h.fst, h.snd.fst, h.snd.snd⟩

/-! ### Vertical shears -/

/-- The image of a tangle under a vertical shear `(x, y, z) ↦ (x, y, z + k (x, y, z))`, where `k`
is smooth with Lipschitz constant less than `1` and vanishes at the end points of the arcs, is a
tangle as soon as the new heights of the points of the tangle stay inside the box. -/
theorem exists_shear (T : TangleB a c) {k : ℝ × ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : C < 1) (hlip : ∀ p q, |k p - k q| ≤ C * dist p q)
    (harc : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < (T.arc i t).2.2 + k (T.arc i t) ∧ (T.arc i t).2.2 + k (T.arc i t) < T.height)
    (hcirc : ∀ j t,
      0 < (T.circle j t).2.2 + k (T.circle j t) ∧
        (T.circle j t).2.2 + k (T.circle j t) < T.height)
    (h0 : ∀ i, k (T.arc i 0) = 0) (h1 : ∀ i, k (T.arc i 1) = 0) :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = ((T.arc i t).1, (T.arc i t).2.1, (T.arc i t).2.2 + k (T.arc i t))) ∧
      ∀ j t, T'.circle j t =
        ((T.circle j t).1, (T.circle j t).2.1, (T.circle j t).2.2 + k (T.circle j t)) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∀ p, Ψ p = (p.1, p.2.1, p.2.2 + k p) :=
    ⟨_, fun _ => rfl⟩
  have hΨs : ContDiff ℝ ∞ Ψ := by
    have : Ψ = fun p => (p.1, p.2.1, p.2.2 + k p) := funext hΨ
    rw [this]
    exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add hk))
  have hinj : Function.Injective Ψ := by
    intro p q hpq
    rw [hΨ, hΨ] at hpq
    obtain ⟨e1, e23⟩ := Prod.mk.inj hpq
    obtain ⟨e2, e3⟩ := Prod.mk.inj e23
    have hd : dist p q = |p.2.2 - q.2.2| := by
      rw [Prod.dist_eq, Prod.dist_eq, e1, e2, dist_self, dist_self, Real.dist_eq]
      simp
    have h3 := hlip p q
    rw [hd] at h3
    have h4 : |p.2.2 - q.2.2| = |k p - k q| := by
      rw [show p.2.2 - q.2.2 = -(k p - k q) by linarith, abs_neg]
    have h5 : |p.2.2 - q.2.2| = 0 := by nlinarith [abs_nonneg (p.2.2 - q.2.2)]
    have e3' : p.2.2 = q.2.2 := sub_eq_zero.1 (abs_eq_zero.1 h5)
    exact Prod.ext e1 (Prod.ext e2 e3')
  have hL : LipschitzWith (Real.toNNReal C) k := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.dist_eq, Real.coe_toNNReal C hC0]
    exact hlip p q
  have hder : ∀ (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ), ContDiff ℝ ∞ γ → deriv γ t ≠ 0 →
      deriv (fun t => Ψ (γ t)) t ≠ 0 := by
    intro γ t hγ hne hzero
    have g1 : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable (by simp)) t).hasDerivAt
    have g2 : HasFDerivAt k (fderiv ℝ k (γ t)) (γ t) :=
      ((hk.differentiable (by simp)) _).hasFDerivAt
    have g3 : HasDerivAt (fun t => k (γ t)) (fderiv ℝ k (γ t) (deriv γ t)) t :=
      g2.comp_hasDerivAt t g1
    have g4 : HasDerivAt (fun t => Ψ (γ t))
        ((deriv γ t).1, (deriv γ t).2.1, (deriv γ t).2.2 + fderiv ℝ k (γ t) (deriv γ t)) t := by
      have : (fun t => Ψ (γ t)) = fun t => ((γ t).1, (γ t).2.1, (γ t).2.2 + k (γ t)) :=
        funext fun t => hΨ _
      rw [this]
      obtain ⟨c1, c2, c3⟩ := hasDerivAt_coords g1
      exact c1.prodMk (c2.prodMk (c3.add g3))
    rw [g4.deriv] at hzero
    obtain ⟨e1, e23⟩ := Prod.mk.inj hzero
    obtain ⟨e2, e3⟩ := Prod.mk.inj e23
    have n1 : ‖fderiv ℝ k (γ t)‖ ≤ C := by
      have := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := γ t)
      rwa [Real.coe_toNNReal C hC0] at this
    have n2 : ‖deriv γ t‖ = |(deriv γ t).2.2| := by
      rw [Prod.norm_def, Prod.norm_def, e1, e2]
      simp
    have n3 : |fderiv ℝ k (γ t) (deriv γ t)| ≤ C * |(deriv γ t).2.2| := by
      rw [← n2, ← Real.norm_eq_abs]
      exact ((fderiv ℝ k (γ t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right n1 (norm_nonneg _))
    have n4 : |(deriv γ t).2.2| = |fderiv ℝ k (γ t) (deriv γ t)| := by
      rw [show (deriv γ t).2.2 = -(fderiv ℝ k (γ t) (deriv γ t)) by linarith, abs_neg]
    have n5 : |(deriv γ t).2.2| = 0 := by nlinarith [abs_nonneg (deriv γ t).2.2]
    exact hne (Prod.ext e1 (Prod.ext e2 (abs_eq_zero.1 n5)))
  have hend : ∀ p : ℝ × ℝ × ℝ, k p = 0 → Ψ p = p := fun p hp => by
    rw [hΨ, hp, add_zero]
  refine ⟨{
    width := T.width
    height := T.height
    width_pos := T.width_pos
    height_pos := T.height_pos
    arc := fun i t => Ψ (T.arc i t)
    circle := fun j t => Ψ (T.circle j t)
    arc_contDiff := fun i => hΨs.comp (T.arc_contDiff i)
    circle_contDiff := fun j => hΨs.comp (T.circle_contDiff j)
    circle_periodic := fun j t => by
      change Ψ (T.circle j (t + 1)) = Ψ (T.circle j t)
      rw [T.circle_periodic j t]
    arc_deriv_ne_zero := fun i t ht =>
      hder _ t (T.arc_contDiff i) (T.arc_deriv_ne_zero i t ht)
    circle_deriv_ne_zero := fun j t =>
      hder _ t (T.circle_contDiff j) (T.circle_deriv_ne_zero j t)
    arc_injective := fun i i' t ht t' ht' heq => T.arc_injective i i' t ht t' ht' (hinj heq)
    circle_injective := fun j j' t ht t' ht' heq =>
      T.circle_injective j j' t ht t' ht' (hinj heq)
    arc_ne_circle := fun i j t ht t' heq => T.arc_ne_circle i j t ht t' (hinj heq)
    arc_mem_openBox := fun i t ht => by
      have hb := T.arc_mem_openBox i t ht
      rw [hΨ]
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, (harc i t ht).1, (harc i t ht).2⟩
    circle_mem_openBox := fun j t => by
      have hb := T.circle_mem_openBox j t
      rw [hΨ]
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, (hcirc j t).1, (hcirc j t).2⟩
    arc_zero_mem := fun i => by
      rw [hend _ (h0 i)]
      exact T.arc_zero_mem i
    arc_one_mem := fun i => by
      rw [hend _ (h1 i)]
      exact T.arc_one_mem i }, rfl, rfl, fun i t => hΨ _, fun j t => hΨ _⟩

/-! ### Making the ends transversal to the faces -/

/-- The points of an injective finite family in a metric space are uniformly separated: some
positive number is at most the distance of any two different points of the family. -/
theorem exists_pos_forall_le_dist_of_injective {ι X : Type*} [Finite ι] [MetricSpace X]
    {E : ι → X} (hE : Function.Injective E) :
    ∃ r : ℝ, 0 < r ∧ ∀ e e', e ≠ e' → r ≤ dist (E e) (E e') := by
  cases isEmpty_or_nonempty {p : ι × ι // p.1 ≠ p.2} with
  | inl h => exact ⟨1, one_pos, fun e e' hne => (h.false ⟨(e, e'), hne⟩).elim⟩
  | inr h =>
    obtain ⟨p₀, hp₀⟩ :=
      Finite.exists_min fun p : {p : ι × ι // p.1 ≠ p.2} => dist (E p.1.1) (E p.1.2)
    exact ⟨_, dist_pos.2 fun h => p₀.2 (hE h), fun e e' hne => hp₀ ⟨(e, e'), hne⟩⟩

/-- The push field.  For a smooth family of tangles with fixed end points that is
constant before the time `0` and after the time `1`, and whose first and last members are
vertical near their end points, there is a function `g s p` of the time `s` and of the point `p`
of space, smooth in both, Lipschitz in `p` uniformly in `s`, zero before `0` and after `1`, zero
at the end points of the arcs, and whose derivative along each arc at its initial point is the
square of the horizontal speed there, with the sign `+` on the bottom face and `-` on the top
face; at the final point the signs are exchanged.

Near each end point `e` the function is `± (v₁ (x - x(e)) + v₂ y)`, where `(v₁, v₂)` is the
horizontal velocity of the arc at `e` at the time `s`; bump functions with disjoint supports
around the end points cut these pieces off. -/
theorem exists_pushField {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (hE : HasFixedEnds F)
    (h0 : ∀ s ≤ 0, F s = F 0) (h1 : ∀ s, 1 ≤ s → F s = F 1)
    (hv0 : (F 0).HasVerticalEnds) (hv1 : (F 1).HasVerticalEnds) :
    ∃ g : ℝ → ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => g q.1 q.2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s p q, |g s p - g s q| ≤ C * dist p q) ∧
      (∀ s, s ≤ 0 ∨ 1 ≤ s → ∀ p, g s p = 0) ∧
      (∀ s i, g s ((F s).arc i 0) = 0 ∧ g s ((F s).arc i 1) = 0) ∧
      (∀ s i, deriv (fun t => g s ((F s).arc i t)) 0 =
        (if ((F s).arc i 0).2.2 = 0 then 1 else -1) *
          ((deriv ((F s).arc i) 0).1 ^ 2 + (deriv ((F s).arc i) 0).2.1 ^ 2)) ∧
      ∀ s i, deriv (fun t => g s ((F s).arc i t)) 1 =
        -(if ((F s).arc i 1).2.2 = 0 then 1 else -1) *
          ((deriv ((F s).arc i) 1).1 ^ 2 + (deriv ((F s).arc i) 1).2.1 ^ 2) := by
  -- the end points are indexed by the arc and by the end: `inl i` is the initial point of the
  -- arc `i` and `inr i` its final point
  let idx : Fin a ⊕ Fin a → Fin a := Sum.elim id id
  let τ : Fin a ⊕ Fin a → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  let E : Fin a ⊕ Fin a → ℝ × ℝ × ℝ := fun e => (F 0).arc (idx e) (τ e)
  let V : Fin a ⊕ Fin a → ℝ → ℝ × ℝ × ℝ := fun e s => deriv ((F s).arc (idx e)) (τ e)
  let sgn : Fin a ⊕ Fin a → ℝ :=
    Sum.elim (fun i => if ((F 0).arc i 0).2.2 = 0 then 1 else -1)
      (fun i => -(if ((F 0).arc i 1).2.2 = 0 then 1 else -1))
  have hτ : ∀ e, τ e ∈ Icc (0 : ℝ) 1 := by
    rintro (i | i)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hEinj : Function.Injective E := by
    intro e e' h
    obtain ⟨h1, h2⟩ := (F 0).arc_injective _ _ _ (hτ e) _ (hτ e') h
    rcases e with i | i <;> rcases e' with i' | i'
    · exact congrArg Sum.inl h1
    · exact absurd h2 zero_ne_one
    · exact absurd h2 one_ne_zero
    · exact congrArg Sum.inr h1
  have hEy : ∀ e, (E e).2.1 = 0 := by
    rintro (i | i)
    · exact ((F 0).arc_zero_mem i).2.2.1
    · exact ((F 0).arc_one_mem i).2.2.1
  have hsgn : ∀ e, |sgn e| = 1 := by
    rintro (i | i)
    · change |if ((F 0).arc i 0).2.2 = 0 then (1 : ℝ) else -1| = 1
      split_ifs
      · exact abs_one
      · rw [abs_neg, abs_one]
    · change |-(if ((F 0).arc i 1).2.2 = 0 then (1 : ℝ) else -1)| = 1
      rw [abs_neg]
      split_ifs
      · exact abs_one
      · rw [abs_neg, abs_one]
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_le_dist_of_injective hEinj
  -- bump functions with disjoint supports around the end points
  let φ : ∀ e, ContDiffBump (E e) := fun e => ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let ψx : Fin a ⊕ Fin a → ℝ × ℝ × ℝ → ℝ := fun e p => φ e p * (p.1 - (E e).1)
  let ψy : Fin a ⊕ Fin a → ℝ × ℝ × ℝ → ℝ := fun e p => φ e p * p.2.1
  let g : ℝ → ℝ × ℝ × ℝ → ℝ := fun s p =>
    ∑ e, sgn e * ((V e s).1 * ψx e p + (V e s).2.1 * ψy e p)
  have hV : ∀ e, ContDiff ℝ ∞ (V e) := fun e =>
    (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s t => (F s).arc (idx e) t)
      (hF.contDiff_arc (idx e))).comp (contDiff_id.prodMk (contDiff_const (c := τ e)))
  have hψx : ∀ e, ContDiff ℝ ∞ (ψx e) := fun e =>
    (φ e).contDiff.mul (contDiff_fst.sub contDiff_const)
  have hψy : ∀ e, ContDiff ℝ ∞ (ψy e) := fun e =>
    (φ e).contDiff.mul (contDiff_fst.comp contDiff_snd)
  -- the horizontal velocities at the end points vanish before `0` and after `1`
  have hVzero : ∀ e s, s ≤ 0 ∨ 1 ≤ s → (V e s).1 = 0 ∧ (V e s).2.1 = 0 := by
    intro e s hs
    have key : ∀ T : TangleB a c, T.HasVerticalEnds →
        (deriv (T.arc (idx e)) (τ e)).1 = 0 ∧ (deriv (T.arc (idx e)) (τ e)).2.1 = 0 := by
      intro T hT
      obtain ⟨ε, hε, hT⟩ := hT (idx e)
      refine hT (τ e) ?_
      rcases e with i | i
      · exact Or.inl ⟨le_rfl, hε.le⟩
      · exact Or.inr ⟨sub_le_self 1 hε.le, le_rfl⟩
    rcases hs with hs | hs
    · change (deriv ((F s).arc (idx e)) (τ e)).1 = 0 ∧ (deriv ((F s).arc (idx e)) (τ e)).2.1 = 0
      rw [h0 s hs]
      exact key _ hv0
    · change (deriv ((F s).arc (idx e)) (τ e)).1 = 0 ∧ (deriv ((F s).arc (idx e)) (τ e)).2.1 = 0
      rw [h1 s hs]
      exact key _ hv1
  -- near an end point only its own piece is left
  have hlocal : ∀ e s p, dist p (E e) < δ / 4 →
      g s p = sgn e * ((V e s).1 * (p.1 - (E e).1) + (V e s).2.1 * p.2.1) := by
    intro e s p hp
    have hone : φ e p = 1 := (φ e).one_of_mem_closedBall (Metric.mem_closedBall.2 hp.le)
    have hzero : ∀ e', e' ≠ e → φ e' p = 0 := by
      intro e' hne
      refine (φ e').zero_of_le_dist ?_
      have h2 := hsep e e' hne.symm
      have h3 := dist_triangle_left (E e) (E e') p
      change δ / 2 ≤ dist p (E e')
      linarith
    change ∑ e', sgn e' * ((V e' s).1 * ψx e' p + (V e' s).2.1 * ψy e' p) = _
    rw [Finset.sum_eq_single e]
    · change sgn e * ((V e s).1 * (φ e p * (p.1 - (E e).1)) + (V e s).2.1 * (φ e p * p.2.1)) = _
      rw [hone, one_mul, one_mul]
    · intro e' _ hne
      change sgn e' * ((V e' s).1 * (φ e' p * (p.1 - (E e').1)) +
        (V e' s).2.1 * (φ e' p * p.2.1)) = 0
      rw [hzero e' hne]
      ring
    · exact fun h => absurd (Finset.mem_univ e) h
  have hgE : ∀ e s, g s (E e) = 0 := by
    intro e s
    rw [hlocal e s (E e) (by rw [dist_self]; positivity), sub_self, hEy e]
    ring
  -- the derivative along the arc at an end point
  have hderiv : ∀ e s, deriv (fun t => g s ((F s).arc (idx e) t)) (τ e) =
      sgn e * ((V e s).1 ^ 2 + (V e s).2.1 ^ 2) := by
    intro e s
    have hγ : HasDerivAt ((F s).arc (idx e)) (V e s) (τ e) :=
      (((F s).arc_contDiff (idx e)).differentiable (by simp)).differentiableAt.hasDerivAt
    have hγE : (F s).arc (idx e) (τ e) = E e := by
      rcases e with i | i
      · exact hE.arc_zero s 0 i
      · exact hE.arc_one s 0 i
    have hx : HasDerivAt (fun t => ((F s).arc (idx e) t).1) (V e s).1 (τ e) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (τ e) hγ
    have hy : HasDerivAt (fun t => ((F s).arc (idx e) t).2.1) (V e s).2.1 (τ e) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (τ e) hγ
    have hnear : ∀ᶠ t in 𝓝 (τ e), dist ((F s).arc (idx e) t) (E e) < δ / 4 := by
      have h2 := hγ.continuousAt.eventually_mem
        (Metric.ball_mem_nhds ((F s).arc (idx e) (τ e)) (by positivity : 0 < δ / 4))
      rw [hγE] at h2
      exact h2
    have heq : (fun t => g s ((F s).arc (idx e) t)) =ᶠ[𝓝 (τ e)] fun t =>
        sgn e * ((V e s).1 * (((F s).arc (idx e) t).1 - (E e).1) +
          (V e s).2.1 * ((F s).arc (idx e) t).2.1) :=
      hnear.mono fun t ht => hlocal e s _ ht
    have hd : HasDerivAt (fun t => sgn e * ((V e s).1 * (((F s).arc (idx e) t).1 - (E e).1) +
        (V e s).2.1 * ((F s).arc (idx e) t).2.1))
        (sgn e * ((V e s).1 * (V e s).1 + (V e s).2.1 * (V e s).2.1)) (τ e) :=
      (((hx.sub_const _).const_mul _).add (hy.const_mul _)).const_mul _
    rw [heq.deriv_eq, hd.deriv]
    ring
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness in the time and the point
    refine ContDiff.sum fun e _ => contDiff_const.mul (ContDiff.add ?_ ?_)
    · exact (contDiff_fst.comp ((hV e).comp contDiff_fst)).mul ((hψx e).comp contDiff_snd)
    · exact ((contDiff_fst.comp contDiff_snd).comp ((hV e).comp contDiff_fst)).mul
        ((hψy e).comp contDiff_snd)
  · -- the Lipschitz bound, uniform in the time
    have hLx : ∀ e, ∃ K : NNReal, LipschitzWith K (ψx e) := fun e =>
      ContDiff.lipschitzWith_of_hasCompactSupport (φ e).hasCompactSupport.mul_right (hψx e)
        (by simp)
    have hLy : ∀ e, ∃ K : NNReal, LipschitzWith K (ψy e) := fun e =>
      ContDiff.lipschitzWith_of_hasCompactSupport (φ e).hasCompactSupport.mul_right (hψy e)
        (by simp)
    choose Kx hKx using hLx
    choose Ky hKy using hLy
    have hM : ∀ e, ∃ M : ℝ, ∀ s, ‖V e s‖ ≤ M := by
      intro e
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hV e).continuous.continuousOn (s := Icc (0 : ℝ) 1))
      refine ⟨M, fun s => ?_⟩
      rcases le_total s 0 with hs | hs
      · have h2 : V e s = V e 0 := by
          change deriv ((F s).arc (idx e)) (τ e) = deriv ((F 0).arc (idx e)) (τ e)
          rw [h0 s hs]
        rw [h2]
        exact hM 0 ⟨le_rfl, zero_le_one⟩
      · rcases le_total 1 s with hs1 | hs1
        · have h2 : V e s = V e 1 := by
            change deriv ((F s).arc (idx e)) (τ e) = deriv ((F 1).arc (idx e)) (τ e)
            rw [h1 s hs1]
          rw [h2]
          exact hM 1 ⟨zero_le_one, le_rfl⟩
        · exact hM s ⟨hs, hs1⟩
    choose M hM using hM
    have hM0 : ∀ e, 0 ≤ M e := fun e => (norm_nonneg _).trans (hM e 0)
    refine ⟨∑ e, (M e * Kx e + M e * Ky e),
      Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hM0 e) (Kx e).2)
        (mul_nonneg (hM0 e) (Ky e).2), fun s p q => ?_⟩
    have hterm : ∀ e, |sgn e * ((V e s).1 * ψx e p + (V e s).2.1 * ψy e p) -
        sgn e * ((V e s).1 * ψx e q + (V e s).2.1 * ψy e q)| ≤
        (M e * Kx e + M e * Ky e) * dist p q := by
      intro e
      have hx : |ψx e p - ψx e q| ≤ Kx e * dist p q := by
        rw [← Real.dist_eq]
        exact (hKx e).dist_le_mul p q
      have hy : |ψy e p - ψy e q| ≤ Ky e * dist p q := by
        rw [← Real.dist_eq]
        exact (hKy e).dist_le_mul p q
      have hvx : |(V e s).1| ≤ M e := (norm_fst_le (V e s)).trans (hM e s)
      have hvy : |(V e s).2.1| ≤ M e :=
        ((norm_fst_le (V e s).2).trans (norm_snd_le (V e s))).trans (hM e s)
      have e1 : sgn e * ((V e s).1 * ψx e p + (V e s).2.1 * ψy e p) -
          sgn e * ((V e s).1 * ψx e q + (V e s).2.1 * ψy e q) =
          sgn e * ((V e s).1 * (ψx e p - ψx e q) + (V e s).2.1 * (ψy e p - ψy e q)) := by
        ring
      rw [e1, abs_mul, hsgn e, one_mul]
      calc |(V e s).1 * (ψx e p - ψx e q) + (V e s).2.1 * (ψy e p - ψy e q)|
          ≤ |(V e s).1 * (ψx e p - ψx e q)| + |(V e s).2.1 * (ψy e p - ψy e q)| :=
            abs_add_le _ _
        _ = |(V e s).1| * |ψx e p - ψx e q| + |(V e s).2.1| * |ψy e p - ψy e q| := by
            rw [abs_mul, abs_mul]
        _ ≤ M e * (Kx e * dist p q) + M e * (Ky e * dist p q) :=
            add_le_add (mul_le_mul hvx hx (abs_nonneg _) (hM0 e))
              (mul_le_mul hvy hy (abs_nonneg _) (hM0 e))
        _ = (M e * Kx e + M e * Ky e) * dist p q := by ring
    calc |g s p - g s q|
        = |∑ e, (sgn e * ((V e s).1 * ψx e p + (V e s).2.1 * ψy e p) -
            sgn e * ((V e s).1 * ψx e q + (V e s).2.1 * ψy e q))| := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ e, |sgn e * ((V e s).1 * ψx e p + (V e s).2.1 * ψy e p) -
            sgn e * ((V e s).1 * ψx e q + (V e s).2.1 * ψy e q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, (M e * Kx e + M e * Ky e) * dist p q := Finset.sum_le_sum fun e _ => hterm e
      _ = (∑ e, (M e * Kx e + M e * Ky e)) * dist p q := by rw [Finset.sum_mul]
  · -- zero before `0` and after `1`
    intro s hs p
    change ∑ e, sgn e * ((V e s).1 * ψx e p + (V e s).2.1 * ψy e p) = 0
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [(hVzero e s hs).1, (hVzero e s hs).2]
    ring
  · -- zero at the end points
    intro s i
    constructor
    · rw [hE.arc_zero s 0 i]
      exact hgE (Sum.inl i) s
    · rw [hE.arc_one s 0 i]
      exact hgE (Sum.inr i) s
  · intro s i
    rw [hE.arc_zero s 0 i]
    exact hderiv (Sum.inl i) s
  · intro s i
    rw [hE.arc_one s 0 i]
    exact hderiv (Sum.inr i) s

/-- A smooth family of tangles with fixed end points, constant before the time `0` and after the
time `1`, whose members at these two times have arcs vertical near their end points, can be
deformed, without changing it before `0` and after `1`, into a family all of whose members have
arcs transversal to the top and bottom faces at their end points. -/
theorem exists_transversal_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) (h0 : ∀ s ≤ 0, F s = F 0) (h1 : ∀ s, 1 ≤ s → F s = F 1)
    (hv0 : (F 0).HasVerticalEnds) (hv1 : (F 1).HasVerticalEnds) :
    ∃ P : ℝ → TangleB a c, IsSmoothFamily P ∧ HasFixedEnds P ∧ (∀ s ≤ 0, P s = F 0) ∧
      (∀ s, 1 ≤ s → P s = F 1) ∧
      ∀ s i, (deriv ((P s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((P s).arc i) 1).2.2 ≠ 0 := by
  obtain ⟨g, hg, ⟨C, hC0, hC⟩, hgz, hgE, hd0, hd1⟩ := exists_pushField hF hE h0 h1 hv0 hv1
  have hH : ∀ s, (F s).height = (F 0).height := fun s => hF.height_eq s 0
  -- joint smoothness of the heights and of the push along the components
  have hzA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((F p.1).arc i p.2).2.2 := fun i =>
    (contDiff_snd.comp contDiff_snd).comp (hF.contDiff_arc i)
  have hβA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 ((F p.1).arc i p.2) := fun i =>
    hg.comp (contDiff_fst.prodMk (hF.contDiff_arc i))
  have hzC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((F p.1).circle j p.2).2.2 := fun j =>
    (contDiff_snd.comp contDiff_snd).comp (hF.contDiff_circle j)
  have hβC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 ((F p.1).circle j p.2) := fun j =>
    hg.comp (contDiff_fst.prodMk (hF.contDiff_circle j))
  have hrev : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 1 - p.2) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  -- velocities
  have hvel : ∀ s i t, HasDerivAt ((F s).arc i) (deriv ((F s).arc i) t) t := fun s i t =>
    ((((F s).arc_contDiff i).differentiable (by simp)) t).hasDerivAt
  have hzd : ∀ s i t, deriv (fun τ => ((F s).arc i τ).2.2) t = (deriv ((F s).arc i) t).2.2 :=
    fun s i t => (hasDerivAt_coords (hvel s i t)).2.2.deriv
  have r1 : ∀ s i, deriv (fun t => ((F s).arc i (1 - t)).2.2) 0 =
      -(deriv ((F s).arc i) 1).2.2 := by
    intro s i
    have := deriv_comp_const_sub (f := fun τ => ((F s).arc i τ).2.2) (a := 1) (x := 0)
    rw [this, sub_zero, hzd]
  have r2 : ∀ s i, deriv (fun t => g s ((F s).arc i (1 - t))) 0 =
      -deriv (fun t => g s ((F s).arc i t)) 1 := by
    intro s i
    have := deriv_comp_const_sub (f := fun τ => g s ((F s).arc i τ)) (a := 1) (x := 0)
    rw [this, sub_zero]
  -- the initial halves of the arcs
  have hstart : ∀ i, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < ((F s).arc i t).2.2 + l * g s ((F s).arc i t) ∧
        ((F s).arc i t).2.2 + l * g s ((F s).arc i t) < (F 0).height) ∧
      deriv (fun t => ((F s).arc i t).2.2) 0 +
        l * deriv (fun t => g s ((F s).arc i t)) 0 ≠ 0 := by
    intro i
    obtain ⟨l₀, hl₀, H⟩ := exists_pos_forall_mem_Ioo_add_mul
      (z := fun s t => ((F s).arc i t).2.2) (β := fun s t => g s ((F s).arc i t))
      (h := (F 0).height) (hzA i) (hβA i) (fun s hs t ht => by
        have hb := (F s).arc_mem_openBox i t ⟨ht.1, by linarith [ht.2]⟩
        rw [hH s] at hb
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
      (F 0).height_pos (fun s hs => (hgE s i).1) (by
        have hA : ∀ s, (F s).arc i 0 = (F 0).arc i 0 := fun s => hE.arc_zero s 0 i
        have hne := fun s => (F s).arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩
        rcases ((F 0).arc_zero_mem i).2.2.2 with hb | ht
        · have hif : ∀ s, ((F s).arc i 0).2.2 = 0 := fun s => by rw [hA s]; exact hb
          refine Or.inl fun s hs => ⟨hif s, ?_, fun hz0 => ?_⟩
          · rw [hd0 s i, if_pos (hif s), one_mul]
            positivity
          · beta_reduce at hz0 ⊢
            rw [hzd] at hz0
            rw [hd0 s i, if_pos (hif s), one_mul]
            exact sq_add_sq_pos_of_ne_zero (hne s) hz0
        · have hif : ∀ s, ((F s).arc i 0).2.2 ≠ 0 := fun s => by
            rw [hA s, ht]
            exact (F 0).height_pos.ne'
          refine Or.inr fun s hs => ⟨by rw [hA s]; exact ht, ?_, fun hz0 => ?_⟩
          · rw [hd0 s i, if_neg (hif s)]
            nlinarith [sq_nonneg (deriv ((F s).arc i) 0).1,
              sq_nonneg (deriv ((F s).arc i) 0).2.1]
          · beta_reduce at hz0 ⊢
            rw [hzd] at hz0
            rw [hd0 s i, if_neg (hif s)]
            have := sq_add_sq_pos_of_ne_zero (hne s) hz0
            linarith)
    filter_upwards [Ioc_mem_nhdsGT hl₀] with l hl using H l hl
  -- the final halves of the arcs
  have hfinal : ∀ i, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        0 < ((F s).arc i (1 - t)).2.2 + l * g s ((F s).arc i (1 - t)) ∧
          ((F s).arc i (1 - t)).2.2 + l * g s ((F s).arc i (1 - t)) < (F 0).height) ∧
      deriv (fun t => ((F s).arc i (1 - t)).2.2) 0 +
        l * deriv (fun t => g s ((F s).arc i (1 - t))) 0 ≠ 0 := by
    intro i
    obtain ⟨l₀, hl₀, H⟩ := exists_pos_forall_mem_Ioo_add_mul
      (z := fun s t => ((F s).arc i (1 - t)).2.2) (β := fun s t => g s ((F s).arc i (1 - t)))
      (h := (F 0).height) ((hzA i).comp hrev) ((hβA i).comp hrev) (fun s hs t ht => by
        have hb := (F s).arc_mem_openBox i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [hH s] at hb
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
      (F 0).height_pos (fun s hs => by rw [sub_zero]; exact (hgE s i).2) (by
        have hB : ∀ s, (F s).arc i 1 = (F 0).arc i 1 := fun s => hE.arc_one s 0 i
        have hne := fun s => (F s).arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩
        rcases ((F 0).arc_one_mem i).2.2.2 with hb | ht
        · have hif : ∀ s, ((F s).arc i 1).2.2 = 0 := fun s => by rw [hB s]; exact hb
          refine Or.inl fun s hs => ⟨by rw [sub_zero]; exact hif s, ?_,
            fun hz0 => ?_⟩
          · rw [r2, hd1 s i, if_pos (hif s)]
            nlinarith [sq_nonneg (deriv ((F s).arc i) 1).1,
              sq_nonneg (deriv ((F s).arc i) 1).2.1]
          · beta_reduce at hz0 ⊢
            rw [r1, neg_eq_zero] at hz0
            rw [r2, hd1 s i, if_pos (hif s)]
            have := sq_add_sq_pos_of_ne_zero (hne s) hz0
            linarith
        · have hif : ∀ s, ((F s).arc i 1).2.2 ≠ 0 := fun s => by
            rw [hB s, ht]
            exact (F 0).height_pos.ne'
          refine Or.inr fun s hs => ⟨by rw [sub_zero, hB s]; exact ht, ?_,
            fun hz0 => ?_⟩
          · rw [r2, hd1 s i, if_neg (hif s)]
            nlinarith [sq_nonneg (deriv ((F s).arc i) 1).1,
              sq_nonneg (deriv ((F s).arc i) 1).2.1]
          · beta_reduce at hz0 ⊢
            rw [r1, neg_eq_zero] at hz0
            rw [r2, hd1 s i, if_neg (hif s)]
            have := sq_add_sq_pos_of_ne_zero (hne s) hz0
            linarith)
    filter_upwards [Ioc_mem_nhdsGT hl₀] with l hl using H l hl
  -- the closed curves
  have hcirc : ∀ j, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ((F s).circle j t).2.2 + l * g s ((F s).circle j t) ∧
        ((F s).circle j t).2.2 + l * g s ((F s).circle j t) < (F 0).height := by
    intro j
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hpos : ∀ p : ℝ × ℝ, 0 < ((F p.1).circle j p.2).2.2 := fun p =>
      ((F p.1).circle_mem_openBox j p.2).2.2.2.2.1
    have hlt : ∀ p : ℝ × ℝ, 0 < (F 0).height - ((F p.1).circle j p.2).2.2 := fun p => by
      have := ((F p.1).circle_mem_openBox j p.2).2.2.2.2.2
      rw [hH p.1] at this
      linarith
    obtain ⟨l₁, hl₁, H₁⟩ := exists_pos_forall_add_mul_pos_of_isCompact hK
      (Z := fun p : ℝ × ℝ => ((F p.1).circle j p.2).2.2)
      (B := fun p : ℝ × ℝ => g p.1 ((F p.1).circle j p.2))
      (hzC j).continuous (hβC j).continuous (fun p _ => (hpos p).le)
      (fun p _ h0 => absurd h0 (hpos p).ne')
    obtain ⟨l₂, hl₂, H₂⟩ := exists_pos_forall_add_mul_pos_of_isCompact hK
      (Z := fun p : ℝ × ℝ => (F 0).height - ((F p.1).circle j p.2).2.2)
      (B := fun p : ℝ × ℝ => -g p.1 ((F p.1).circle j p.2))
      (continuous_const.sub (hzC j).continuous) (hβC j).continuous.neg
      (fun p _ => (hlt p).le) (fun p _ h0 => absurd h0 (hlt p).ne')
    filter_upwards [Ioc_mem_nhdsGT (lt_min hl₁ hl₂)] with l hl s hs t ht
    have a1 := H₁ l ⟨hl.1, hl.2.trans (min_le_left _ _)⟩ (s, t) ⟨hs, ht⟩
    have a2 := H₂ l ⟨hl.1, hl.2.trans (min_le_right _ _)⟩ (s, t) ⟨hs, ht⟩
    exact ⟨a1, by linarith⟩
  -- the size of the push
  have hsmall : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * C < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (C + 1) by positivity)] with l hl
    have h2 := hl.2
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [hl.1]
  obtain ⟨l, ⟨hl1, hl2, hl3, hl4⟩, hlpos⟩ := (((eventually_all.2 hstart).and
    ((eventually_all.2 hfinal).and ((eventually_all.2 hcirc).and hsmall))).and
    eventually_mem_nhdsWithin).exists
  have hlpos : 0 < l := hlpos
  -- the pushed heights stay inside the box, at all times
  have hs01 : ∀ s : ℝ, s ∉ Icc (0 : ℝ) 1 → ∀ p, g s p = 0 := fun s hs => hgz s (by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hs ⟨hcon.1.le, hcon.2.le⟩)
  have harc : ∀ s i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ((F s).arc i t).2.2 + l * g s ((F s).arc i t) ∧
      ((F s).arc i t).2.2 + l * g s ((F s).arc i t) < (F s).height := by
    intro s i t ht
    rw [hH s]
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rcases le_or_gt t (1 / 2) with h | h
      · exact (hl1 i s hs).1 t ⟨ht.1, h⟩
      · have := (hl2 i s hs).1 (1 - t) ⟨by linarith [ht.2], by linarith⟩
        rwa [sub_sub_cancel] at this
    · have hb := (F s).arc_mem_openBox i t ht
      rw [hH s] at hb
      rw [hs01 s hs, mul_zero, add_zero]
      exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  have hcircle : ∀ s j t, 0 < ((F s).circle j t).2.2 + l * g s ((F s).circle j t) ∧
      ((F s).circle j t).2.2 + l * g s ((F s).circle j t) < (F s).height := by
    intro s j t
    rw [hH s]
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have e : (F s).circle j t = (F s).circle j (Int.fract t) := by
        conv_lhs => rw [← Int.fract_add_floor t]
        exact (F s).circle_add_int j _ _
      rw [e]
      exact hl3 j s hs _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    · have hb := (F s).circle_mem_openBox j t
      rw [hH s] at hb
      rw [hs01 s hs, mul_zero, add_zero]
      exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  -- the pushed family
  have hk : ∀ s, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => l * g s p := fun s =>
    contDiff_const.mul (hg.comp (contDiff_const.prodMk contDiff_id))
  have hlip : ∀ s p q, |l * g s p - l * g s q| ≤ l * C * dist p q := fun s p q => by
    rw [← mul_sub, abs_mul, abs_of_pos hlpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC s p q) hlpos.le
  choose P hPw hPh hPa hPc using fun s => exists_shear (F s) (hk s) (mul_nonneg hlpos.le hC0)
    hl4 (hlip s) (harc s) (hcircle s) (fun i => by rw [(hgE s i).1, mul_zero])
    (fun i => by rw [(hgE s i).2, mul_zero])
  have hPa' : ∀ s i t, (P s).arc i t = (((F s).arc i t).1, ((F s).arc i t).2.1,
      ((F s).arc i t).2.2 + l * g s ((F s).arc i t)) := hPa
  have hPc' : ∀ s j t, (P s).circle j t = (((F s).circle j t).1, ((F s).circle j t).2.1,
      ((F s).circle j t).2.2 + l * g s ((F s).circle j t)) := hPc
  have hP0 : ∀ s ≤ 0, P s = F 0 := fun s hs => by
    refine ext_of ((hPw s).trans (hF.width_eq s 0)) ((hPh s).trans (hH s)) (fun i t => ?_)
      (fun j t => ?_)
    · rw [hPa', hgz s (Or.inl hs), mul_zero, add_zero, h0 s hs]
    · rw [hPc', hgz s (Or.inl hs), mul_zero, add_zero, h0 s hs]
  have hP1 : ∀ s, 1 ≤ s → P s = F 1 := fun s hs => by
    refine ext_of ((hPw s).trans (hF.width_eq s 1)) ((hPh s).trans (hF.height_eq s 1))
      (fun i t => ?_) (fun j t => ?_)
    · rw [hPa', hgz s (Or.inr hs), mul_zero, add_zero, h1 s hs]
    · rw [hPc', hgz s (Or.inr hs), mul_zero, add_zero, h1 s hs]
  have key0 : ∀ s i, (P s).arc i 0 = (F s).arc i 0 := fun s i => by
    rw [hPa', (hgE s i).1, mul_zero, add_zero]
  have key1 : ∀ s i, (P s).arc i 1 = (F s).arc i 1 := fun s i => by
    rw [hPa', (hgE s i).2, mul_zero, add_zero]
  refine ⟨P, IsSmoothFamily.of_forall
    (fun s => (hPw s).trans ((hF.width_eq s 0).trans (hPw 0).symm))
    (fun s => (hPh s).trans ((hH s).trans (hPh 0).symm)) (fun i => ?_) (fun j => ?_),
    HasFixedEnds.of_forall (fun s i => by rw [key0 s, key0 0, hE.arc_zero s 0 i])
      (fun s i => by rw [key1 s, key1 0, hE.arc_one s 0 i]), hP0, hP1, fun s i => ?_⟩
  · have e : (fun p : ℝ × ℝ => (P p.1).arc i p.2) = fun p : ℝ × ℝ =>
        (((F p.1).arc i p.2).1, ((F p.1).arc i p.2).2.1,
          ((F p.1).arc i p.2).2.2 + l * g p.1 ((F p.1).arc i p.2)) :=
      funext fun p => hPa' _ _ _
    rw [e]
    exact (contDiff_fst.comp (hF.contDiff_arc i)).prodMk
      (((contDiff_fst.comp contDiff_snd).comp (hF.contDiff_arc i)).prodMk
        ((hzA i).add (contDiff_const.mul (hβA i))))
  · have e : (fun p : ℝ × ℝ => (P p.1).circle j p.2) = fun p : ℝ × ℝ =>
        (((F p.1).circle j p.2).1, ((F p.1).circle j p.2).2.1,
          ((F p.1).circle j p.2).2.2 + l * g p.1 ((F p.1).circle j p.2)) :=
      funext fun p => hPc' _ _ _
    rw [e]
    exact (contDiff_fst.comp (hF.contDiff_circle j)).prodMk
      (((contDiff_fst.comp contDiff_snd).comp (hF.contDiff_circle j)).prodMk
        ((hzC j).add (contDiff_const.mul (hβC j))))
  · have main : ∀ s ∈ Icc (0 : ℝ) 1,
        (deriv ((P s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((P s).arc i) 1).2.2 ≠ 0 := by
      intro s hs
      have hβs : ContDiff ℝ ∞ fun τ : ℝ => g s ((F s).arc i τ) :=
        (hβA i).comp (contDiff_const.prodMk contDiff_id)
      have hPd : ∀ t, (deriv ((P s).arc i) t).2.2 = (deriv ((F s).arc i) t).2.2 +
          l * deriv (fun τ => g s ((F s).arc i τ)) t := by
        intro t
        have e : (P s).arc i = fun τ => (((F s).arc i τ).1, ((F s).arc i τ).2.1,
            ((F s).arc i τ).2.2 + l * g s ((F s).arc i τ)) := funext fun τ => hPa' s i τ
        obtain ⟨c1, c2, c3⟩ := hasDerivAt_coords (hvel s i t)
        have hβd : HasDerivAt (fun τ => g s ((F s).arc i τ))
            (deriv (fun τ => g s ((F s).arc i τ)) t) t :=
          ((hβs.differentiable (by simp)) t).hasDerivAt
        have hd : HasDerivAt (fun τ => (((F s).arc i τ).1, ((F s).arc i τ).2.1,
            ((F s).arc i τ).2.2 + l * g s ((F s).arc i τ)))
            ((deriv ((F s).arc i) t).1, (deriv ((F s).arc i) t).2.1,
              (deriv ((F s).arc i) t).2.2 + l * deriv (fun τ => g s ((F s).arc i τ)) t) t :=
          c1.prodMk (c2.prodMk (c3.add (hβd.const_mul l)))
        rw [e, hd.deriv]
      constructor
      · rw [hPd, ← hzd]
        exact (hl1 i s hs).2
      · rw [hPd]
        have := (hl2 i s hs).2
        rw [r1, r2] at this
        intro h0
        apply this
        linarith
    rcases le_or_gt s 0 with hs | hs
    · rw [hP0 s hs, ← hP0 0 le_rfl]
      exact main 0 ⟨le_rfl, zero_le_one⟩
    · rcases le_or_gt 1 s with hs' | hs'
      · rw [hP1 s hs', ← hP1 1 le_rfl]
        exact main 1 ⟨zero_le_one, le_rfl⟩
      · exact main s ⟨hs.le, hs'.le⟩

end TangleB
