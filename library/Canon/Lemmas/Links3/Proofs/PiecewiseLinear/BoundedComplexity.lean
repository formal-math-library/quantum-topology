/-
Piecewise linear homeomorphisms of bounded complexity.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.BoundedPL
import Canon.Published3.PiecewiseLinear.BoundedComplexity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Piecewise linear homeomorphisms of bounded complexity

A homeomorphism that is piecewise linear within `N` in the sense of the proofs is affine on each
closed region into which at most `N` affine functions cut the space. The official definition asks
for an affine map on each of the smaller sets on which `N` affine functions have given signs. One of
these sets is dense in a given region, so the two conditions are equivalent.

## Main results

* `Published3.Links.BoundedComplexity.isPLWithin_iff`
-/

open Set

namespace Published3.Links.BoundedComplexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- The points at which the affine functions `l i` have the given signs or vanish. -/
def region (l : Fin N → E →ᵃ[ℝ] ℝ) (σ : Fin N → Bool) : Set E :=
  {x | ∀ i, if σ i then 0 ≤ l i x else l i x ≤ 0}

/-- On the segment from `x` to `y` in a region, apart from `x`, the function `l i` has the sign that
it has at `y`, unless it vanishes at `y` and not at `x`. -/
theorem sign_lineMap {l : Fin N → E →ᵃ[ℝ] ℝ} {σ : Fin N → Bool} {x y : E}
    (hx : x ∈ region l σ) (hy : y ∈ region l σ) {i : Fin N} (h0 : l i y = 0 → l i x = 0) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    SignType.sign (l i (AffineMap.lineMap x y t)) = SignType.sign (l i y) := by
  have h : l i (AffineMap.lineMap x y t) = (1 - t) * l i x + t * l i y := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hxi := hx i
  have hyi := hy i
  rcases lt_trichotomy (l i y) 0 with hn | hz | hp
  · have hσ : σ i = false := by
      by_contra hc
      rw [if_pos (by simpa using hc)] at hyi
      exact absurd hyi (not_le.2 hn)
    rw [hσ, if_neg Bool.false_ne_true] at hxi
    rw [sign_neg hn, h, sign_neg]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h1 hxi)
      (mul_neg_of_pos_of_neg ht.1 hn)
  · rw [h, h0 hz, hz, mul_zero, mul_zero, add_zero]
  · have hσ : σ i = true := by
      by_contra hc
      rw [if_neg hc] at hyi
      exact absurd hyi (not_le.2 hp)
    rw [hσ, if_pos rfl] at hxi
    rw [sign_pos hp, h, sign_pos]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hxi) (mul_pos ht.1 hp)

/-- A region has a point at which only those of the affine functions vanish that vanish on the whole
region. -/
theorem exists_generic {l : Fin N → E →ᵃ[ℝ] ℝ} {σ : Fin N → Bool} (h : (region l σ).Nonempty) :
    ∃ y ∈ region l σ, ∀ x ∈ region l σ, ∀ i, l i y = 0 → l i x = 0 := by
  obtain ⟨S, hS⟩ := ((region l σ).image fun x => {i | l i x ≠ 0}).toFinite.exists_maximal
    (h.image _)
  obtain ⟨y, hy, rfl⟩ := hS.1
  refine ⟨y, hy, fun x hx i hi => ?_⟩
  by_contra hne
  have hz : ∀ j, l j (midpoint ℝ x y) = (l j x + l j y) / 2 := fun j => by
    rw [AffineMap.map_midpoint, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  have hmem : midpoint ℝ x y ∈ region l σ := fun j => by
    have hxj := hx j
    have hyj := hy j
    rw [hz]
    split_ifs at hxj hyj ⊢ <;> linarith
  have hle := hS.2 (mem_image_of_mem _ hmem) fun j (hj : l j y ≠ 0) => by
    have hxj := hx j
    have hyj := hy j
    rw [mem_ofPred_eq, hz]
    split_ifs at hxj hyj
    · exact (div_pos (add_pos_of_nonneg_of_pos hxj (lt_of_le_of_ne hyj hj.symm)) two_pos).ne'
    · exact (div_neg_of_neg_of_pos (add_neg_of_nonpos_of_neg hxj (lt_of_le_of_ne hyj hj))
        two_pos).ne
  refine hle (a := i) ?_ hi
  rw [mem_ofPred_eq, hz, hi, add_zero]
  exact div_ne_zero hne two_ne_zero

/-- A continuous map that is affine where the functions `l i` have given signs is affine on each
region. -/
theorem exists_eqOn_region {l : Fin N → E →ᵃ[ℝ] ℝ} {f : E → E} (hf : Continuous f)
    (h : ∀ s : Fin N → SignType, ∃ a : E →ᵃ[ℝ] E,
      ∀ x, (∀ i, SignType.sign (l i x) = s i) → f x = a x) (σ : Fin N → Bool) :
    ∃ a : E →ᵃ[ℝ] E, EqOn f a (region l σ) := by
  rcases (region l σ).eq_empty_or_nonempty with h0 | h0
  · exact ⟨AffineMap.id ℝ E, by simp [h0]⟩
  obtain ⟨y, hy, hgen⟩ := exists_generic h0
  obtain ⟨a, ha⟩ := h fun i => SignType.sign (l i y)
  refine ⟨a, fun x hx => ?_⟩
  have key : EqOn (fun t : ℝ => f (AffineMap.lineMap x y t))
      (fun t : ℝ => AffineMap.lineMap (a x) (a y) t) (closure (Ioc 0 1)) :=
    EqOn.closure (fun t ht => by
      rw [← AffineMap.apply_lineMap]
      exact ha _ fun i => sign_lineMap hx hy (hgen x hx i) ht)
      (hf.comp AffineMap.lineMap_continuous) AffineMap.lineMap_continuous
  have h0 := key (closure_Ioc (zero_ne_one' ℝ) ▸ left_mem_Icc.2 zero_le_one)
  simpa only [AffineMap.lineMap_apply_zero] using h0

/-- In infinite dimension, the identity is the only homeomorphism with bounded support that is
affine where finitely many functions have given signs. -/
theorem eq_self_of_not_finiteDimensional (hE : ¬ FiniteDimensional ℝ E) {f : E ≃ₜ E}
    (h : Published3.IsPLOfComplexityLE N f) (x : E) : f x = x := by
  obtain ⟨hb, l, hl⟩ := h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 fun h0 =>
    hE (FiniteDimensional.of_injective (LinearMap.pi fun i => (l i).linear)
      (LinearMap.ker_eq_bot.1 h0))
  obtain ⟨a, ha⟩ := hl fun i => SignType.sign (l i x)
  have hline : ∀ t : ℝ, f (t • v +ᵥ x) = t • a.linear v + a x := fun t => by
    rw [ha, AffineMap.map_vadd, map_smul, vadd_eq_add]
    intro i
    rw [AffineMap.map_vadd, map_smul, show (l i).linear v = 0 from congrFun hv i, smul_zero,
      zero_vadd]
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  -- far out on the line through `x` in the direction `v` nothing is moved
  have hfar : ∀ t : ℝ, R + ‖x‖ < t * ‖v‖ → t • a.linear v + a x = t • v + x := fun t ht => by
    rw [← hline]
    by_contra hne
    have h1 := hR _ hne
    have h2 : t * ‖v‖ ≤ ‖t • v‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg v)
    have h3 := norm_sub_le (t • v + x) x
    rw [add_sub_cancel_right] at h3
    rw [vadd_eq_add] at h1
    linarith
  obtain ⟨t, ht⟩ := exists_gt ((R + ‖x‖) / ‖v‖)
  have hvp := norm_pos_iff.2 hv0
  rw [div_lt_iff₀ hvp] at ht
  have h1 := hfar t ht
  have h2 := hfar (t + 1) (by linarith)
  rw [add_smul, add_smul, one_smul, one_smul, add_right_comm, h1, add_right_comm (t • v)] at h2
  rw [add_left_cancel (add_right_cancel h2)] at h1
  have h0 := hline 0
  rw [zero_smul, zero_vadd, zero_smul, zero_add] at h0
  rw [h0, add_left_cancel h1]

/-- **Piecewise linear homeomorphisms.** The homeomorphism `f` is piecewise linear within `N`
exactly when it is a piecewise linear homeomorphism with compact support of complexity at most
`N`. -/
theorem isPLWithin_iff {f : E ≃ₜ E} :
    LowDimensionalTopology.IsPLWithin N f ↔ Published3.IsPLOfComplexityLE N f := by
  classical
  constructor
  · rintro ⟨⟨s, hs, hg⟩, hb⟩
    obtain ⟨e⟩ : Nonempty (s ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hs)
    let l : Fin N → E →ᴬ[ℝ] ℝ := Function.extend e Subtype.val 0
    refine ⟨hb, fun i => l i, fun σ => ?_⟩
    by_cases hne : ∃ y, ∀ i, SignType.sign (l i y) = σ i
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨g, hg⟩ := hg fun k => decide (0 ≤ k y)
      refine ⟨g, fun x hx => hg fun k hk => ?_⟩
      have hlk : l (e ⟨k, hk⟩) = k := e.injective.extend_apply _ _ _
      have h := (hx (e ⟨k, hk⟩)).trans (hy _).symm
      rw [ContinuousAffineMap.coe_toAffineMap, hlk] at h
      split_ifs with h0
      · rw [← sign_nonneg_iff, h, sign_nonneg_iff]
        simpa using h0
      · rw [← sign_nonpos_iff, h, sign_nonpos_iff]
        exact (not_le.1 (by simpa using h0)).le
    · exact ⟨AffineMap.id ℝ E, fun x hx => absurd ⟨x, hx⟩ hne⟩
  · intro h
    by_cases hE : FiniteDimensional ℝ E
    · obtain ⟨hb, l, hl⟩ := h
      let c : (E →ᵃ[ℝ] ℝ) → E →ᴬ[ℝ] ℝ := fun k => ⟨k, k.continuous_of_finiteDimensional⟩
      refine ⟨⟨Finset.univ.image fun i => c (l i),
        Finset.card_image_le.trans_eq (Finset.card_fin N), fun σ => ?_⟩, hb⟩
      obtain ⟨a, ha⟩ := exists_eqOn_region f.continuous hl fun i => σ (c (l i))
      exact ⟨⟨a, a.continuous_of_finiteDimensional⟩, fun x hx => ha fun i =>
        hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    · exact ⟨⟨∅, by simp, fun _ => ⟨ContinuousAffineMap.id ℝ E, fun x _ =>
        eq_self_of_not_finiteDimensional hE h x⟩⟩, h.1⟩

end Published3.Links.BoundedComplexity
