/-
The double of a truncated tetrahedron is the 3-sphere.
-/
import Canon.Topology.Knot.FundamentalShadowLink
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The double of a block

The blocks of a fundamental shadow link are truncated tetrahedra.  Two copies of a block, glued
along the whole boundary, are the 3-sphere: they are the upper and the lower side of a convex body
over the block, whose height over a point `p` is the least of the numbers `p k` and `2 / 3 - p k`.

## Main result

* `FundamentalShadowLink.exists_double`.
-/

open Metric Set

namespace FundamentalShadowLink

/-- **The double of a block is the 3-sphere.** -/
theorem exists_double : ∃ up down : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    Function.Injective up ∧ Function.Injective down ∧ range up ∪ range down = univ ∧
    ∀ p q, up p = down q ↔ p = q ∧ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3 := by
  -- the height of a point of 4-space over the hyperplane of the block
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => (∑ i, x i - 1) / 4
  have hh : ∀ (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 4)), a + b = 1 →
      h (a • x + b • y) = a * h x + b * h y := fun a b x y hab => by
    simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    linear_combination hab / 4
  -- the room that is left at a point, for each side of the convex body
  let g : Fin 4 × ℤˣ → EuclideanSpace ℝ (Fin 4) → ℝ := fun j x =>
    1 / 3 + (j.2 : ℤ) * (x j.1 - h x - 1 / 3) - |h x|
  have hg : ∀ j, Continuous (g j) := fun j => by fun_prop
  have hgc : ∀ (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 4)) j, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * g j x + b * g j y ≤ g j (a • x + b • y) := fun a b x y j ha hb hab => by
    have h1 := abs_add_le (a * h x) (b * h y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    simp only [g, hh a b x y hab, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination h1 + (1 - (j.2 : ℤ)) / 3 * hab
  let K : Set (EuclideanSpace ℝ (Fin 4)) := {x | ∀ j, 0 ≤ g j x}
  have hcl : IsClosed K := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (hg j)
  let c : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ => 1 / 4
  have hc : ∀ j, 0 < g j c := by
    rintro ⟨k, s⟩
    have h0 : h c = 0 := by simp [h, c]
    rcases Int.units_eq_one_or s with rfl | rfl
    · norm_num [g, h0, c]
    · norm_num [g, h0, c]
  have hint : interior K = {x | ∀ j, 0 < g j x} := by
    refine subset_antisymm (fun y hy j => ?_) (interior_maximal (fun y hy j => (hy j).le) ?_)
    · -- beyond an interior point, seen from the centre, there are further points
      have ht : ∀ᶠ t : ℝ in nhds 1, (1 - t) • c + t • y ∈ K := by
        have h : Continuous fun t : ℝ => (1 - t) • c + t • y := by fun_prop
        exact (h.tendsto' 1 y (by simp)).eventually (mem_interior_iff_mem_nhds.1 hy)
      obtain ⟨t, ht, ht1⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
      have ht1 : 1 < t := ht1
      have h0 : 0 < 1 - t⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ ht1)
      have h1 := hgc t⁻¹ (1 - t⁻¹) ((1 - t) • c + t • y) c j (by positivity) h0.le (by ring)
      rw [show t⁻¹ • ((1 - t) • c + t • y) + (1 - t⁻¹) • c = y by
        match_scalars <;> field_simp; ring] at h1
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (ht j))
        (mul_pos h0 (hc j))).trans_le h1
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hg j)
  have hconv : Convex ℝ K := fun x hx y hy a b ha hb hab j =>
    (add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))).trans (hgc a b x y j ha hb hab)
  have hbdd : Bornology.IsBounded K := by
    refine ((isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).image
      (PiLp.continuous_toLp 2 _)).isBounded.subset fun x hx => ⟨x, fun k _ => ?_, rfl⟩
    have h1 := hx (k, 1)
    have h2 := hx (k, -1)
    simp only [g, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h1 h2
    constructor <;> linarith [neg_abs_le (h x), le_abs_self (h x)]
  obtain ⟨Φ, -, -, hΦ⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    ⟨c, by rwa [hint]⟩ hbdd
  have hfr : ∀ x, x ∈ frontier K ↔ (∀ j, 0 ≤ g j x) ∧ ∃ j, g j x = 0 := fun x => by
    rw [hcl.frontier_eq, hint, mem_sdiff]
    refine and_congr_right fun hx => ?_
    simp only [mem_ofPred_eq, not_forall, not_lt]
    exact exists_congr fun j => (hx j).ge_iff_eq'
  -- the height of the convex body over a point of the block
  let r : Fin 4 × ℤˣ → Block → ℝ := fun j p => 1 / 3 + (j.2 : ℤ) * (p.1 j.1 - 1 / 3)
  let b : Block → ℝ := fun p => Finset.univ.inf' Finset.univ_nonempty fun j => r j p
  have hbc : Continuous b := Continuous.finset_inf'_apply _ fun j _ => continuous_const.add
    (continuous_const.mul (((continuous_apply j.1).comp continuous_subtype_val).sub
      continuous_const))
  have hb : ∀ p j, b p ≤ r j p := fun p j => Finset.inf'_le _ (Finset.mem_univ j)
  have hb' : ∀ p, ∃ j, b p = r j p := fun p => by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j => r j p
    exact ⟨j, hj⟩
  have hb0 : ∀ p, 0 ≤ b p := fun p => by
    obtain ⟨⟨k, s⟩, hj⟩ := hb' p
    rw [hj]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [r] <;> linarith [p.2.1 k]
  -- the two sides of the convex body
  let f : ℤˣ → Block → EuclideanSpace ℝ (Fin 4) := fun ε p =>
    WithLp.toLp 2 fun k => p.1 k + (ε : ℤ) * b p
  have hfh : ∀ ε p, h (f ε p) = (ε : ℤ) * b p := fun ε p => by
    simp only [h, f, Finset.sum_add_distrib, p.2.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hfg : ∀ ε p j, g j (f ε p) = r j p - b p := fun ε p j => by
    have h1 : |((ε : ℤ) : ℝ) * b p| = b p := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [abs_of_nonneg (hb0 p)]
    simp only [g, hfh, h1, r, f]
    ring
  have hff : ∀ ε p, f ε p ∈ frontier K := fun ε p => by
    rw [hfr]
    obtain ⟨j, hj⟩ := hb' p
    exact ⟨fun j => by rw [hfg]; linarith [hb p j], j, by rw [hfg, hj, sub_self]⟩
  have hfe : ∀ ε ε' p q, f ε p = f ε' q ↔ p = q ∧ (ε = ε' ∨ b p = 0) := fun ε ε' p q => by
    constructor
    · intro h1
      have h2 : ((ε : ℤ) : ℝ) * b p = (ε' : ℤ) * b q := by rw [← hfh, h1, hfh]
      obtain rfl : p = q := Subtype.ext (funext fun k => by
        have h3 : p.1 k + (ε : ℤ) * b p = q.1 k + (ε' : ℤ) * b q := congrArg (fun x => x k) h1
        linarith)
      exact ⟨rfl, (mul_eq_mul_right_iff.1 h2).imp_left fun h => Units.ext (Int.cast_injective h)⟩
    · rintro ⟨rfl, rfl | h1⟩
      · rfl
      · simp only [f, h1, mul_zero]
  let F : ℤˣ → C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun ε =>
    ⟨fun p => ⟨Φ (f ε p), hΦ ▸ mem_image_of_mem Φ (hff ε p)⟩, Continuous.subtype_mk
      (Φ.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
        ((continuous_apply k).comp continuous_subtype_val).add (continuous_const.mul hbc)))) _⟩
  have hF : ∀ ε ε' p q, F ε p = F ε' q ↔ p = q ∧ (ε = ε' ∨ b p = 0) := fun ε ε' p q =>
    Subtype.ext_iff.trans (Φ.injective.eq_iff.trans (hfe ε ε' p q))
  refine ⟨F 1, F (-1), fun p q h => ((hF _ _ _ _).1 h).1, fun p q h => ((hF _ _ _ _).1 h).1,
    eq_univ_of_forall fun y => ?_, fun p q => (hF _ _ _ _).trans (and_congr_right fun _ => ?_)⟩
  · obtain ⟨x, hx, hxy⟩ := hΦ.ge y.2
    obtain ⟨hx, j, hj⟩ := (hfr x).1 hx
    let p : Block := ⟨fun k => x k - h x, fun k => by
      have h1 := hx (k, 1)
      have h2 := hx (k, -1)
      simp only [g, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h1 h2
      constructor <;> linarith [abs_nonneg (h x)], by
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring⟩
    have hp : b p = |h x| := le_antisymm ((hb p j).trans (sub_eq_zero.1 hj).le)
      (Finset.le_inf' _ _ fun j _ => sub_nonneg.1 (hx j))
    have hpx : ∀ ε : ℤˣ, (ε : ℤ) * |h x| = h x → F ε p = y := fun ε hε => Subtype.ext (by
      refine Eq.trans (congrArg Φ ?_) hxy
      ext k
      simp only [f, hp, hε, p]
      ring)
    rcases le_total 0 (h x) with h1 | h1
    · exact .inl ⟨p, hpx 1 (by simp [abs_of_nonneg h1])⟩
    · exact .inr ⟨p, hpx (-1) (by simp [abs_of_nonpos h1])⟩
  · rw [or_iff_right (by decide)]
    constructor
    · intro h1
      obtain ⟨⟨k, s⟩, hj⟩ := hb' p
      rw [h1] at hj
      refine ⟨k, ?_⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      · left
        simp [r] at hj
        linarith
      · right
        simp [r] at hj
        linarith
    · rintro ⟨k, h1 | h1⟩
      · refine le_antisymm ((hb p (k, 1)).trans ?_) (hb0 p)
        simp [r, h1]
      · refine le_antisymm ((hb p (k, -1)).trans ?_) (hb0 p)
        norm_num [r, h1]

end FundamentalShadowLink
