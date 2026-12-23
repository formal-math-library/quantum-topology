/-
The two rims of a segment of a family of pieces.
-/
import Canon.Lemmas.Surface.FlatCover.Germs
import Canon.Lemmas.Surface.FlatCover.Parity.Count
import Mathlib.Topology.Compactness.Compact

/-!
# Rims

Along the interior of a piece through which no other passage runs there are two thin open
rims off the family. A side function is constant on each of them and takes opposite values on
the two. Where a horizontal and a vertical piece start at one point the rim to the left of the
horizontal one and the rim to the right of the vertical one have the same value.

## Main results

* `Surface.FlatCover.ends_eq_sum`, `IsPieces.ends_eq_zero`, `IsPieces.multiplicity_eq_one`:
  counting at the ends and at the inner points of pieces.
* `Surface.FlatCover.IsSideOn.exists_rim`: the rims of a segment.
* `Surface.FlatCover.rim_eq`: the rims at a corner.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {g : ι → ℝ → X} {a : ι → ℝ} {f : X → ℤˣ} {u v : ℂ}

open scoped Classical in
omit [TopologicalSpace X] in
/-- The ends at a point, counted over the pieces. -/
theorem ends_eq_sum {ι : Type*} [Fintype ι] {g : ι → ℝ → X} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : X) : ends g a x =
      ∑ i, ((if g i 0 = x then 1 else 0) + if g i (a i) = x then 1 else 0) := by
  have key : ∀ φ : ι → ℝ, (∀ i, φ i ∈ Icc 0 (a i)) →
      {p ∈ passages g a x | p.2 = φ p.1}.ncard = ∑ i, if g i (φ i) = x then 1 else 0 := by
    intro φ hφ
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    symm
    refine Set.ncard_congr (fun i _ => (i, φ i)) (fun i hi => ?_) (fun i j _ _ h => ?_) ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨hφ i, hi⟩, rfl⟩
    · exact (Prod.ext_iff.1 h).1
    · rintro ⟨i, t⟩ ⟨⟨-, hx⟩, ht⟩
      obtain rfl : t = φ i := ht
      exact ⟨i, by simpa using hx, rfl⟩
  rw [ends, key (fun _ => 0) fun i => ⟨le_rfl, ha i⟩, key a fun i => ⟨ha i, le_rfl⟩,
    Finset.sum_add_distrib]

/-- No piece ends at an inner point of a piece which is met only there. -/
theorem IsPieces.ends_eq_zero [T2Space X] (hP : D.IsPieces g a) {i : ι} {y : ℝ}
    (hy : y ∈ Ioo 0 (a i)) (h : ∀ j, ∀ r ∈ Icc 0 (a j), g j r = g i y → j = i ∧ r = y) :
    ends g a (g i y) = 0 := by
  have hfin := hP.finite_passages (g i y)
  rw [ends, add_eq_zero, Set.ncard_eq_zero (hfin.subset (sep_subset _ _)),
    Set.ncard_eq_zero (hfin.subset (sep_subset _ _)), eq_empty_iff_forall_notMem,
    eq_empty_iff_forall_notMem]
  constructor <;> rintro ⟨j, r⟩ ⟨⟨hr, he⟩, h0⟩ <;> obtain ⟨hji, hry⟩ := h j r hr he <;>
    simp only [hji, hry] at h0
  exacts [hy.1.ne' h0, hy.2.ne h0]

omit [TopologicalSpace X] in
/-- An inner point of a piece which is met only there has one passage. -/
theorem IsPieces.multiplicity_eq_one {i : ι} {y : ℝ} (hy : y ∈ Icc 0 (a i))
    (h : ∀ j, ∀ r ∈ Icc 0 (a j), g j r = g i y → j = i ∧ r = y) :
    multiplicity g a (g i y) = 1 := by
  refine Set.ncard_eq_one.2 ⟨(i, y), Subset.antisymm ?_ ?_⟩
  · rintro ⟨j, r⟩ ⟨hr, he⟩
    exact Prod.ext_iff.2 (h j r hr he)
  · rintro _ rfl
    exact ⟨hy, rfl⟩

/-- In the coordinates along and across a segment the family lies, near each point, on the two
axes, and near a point with one passage and no end only on the segment. -/
theorem IsPieces.eventually_axes [T2Space X] (hP : D.IsPieces g a)
    (huv : u = I ∧ v = 1 ∨ u = 1 ∧ v = I) {F : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (hF : IsNatural D.charts F U) {y : ℝ} (hy : (y : ℂ) * u ∈ U) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, y), F (p.1 * v + p.2 * u) ∈ pieceSet g a → (p.1 = 0 ∨ p.2 = y) ∧
      (ends g a (F (y * u)) = 0 → multiplicity g a (F (y * u)) = 1 →
        (∀ᶠ t : ℝ in 𝓝[>] y, F (t * u) ∈ pieceSet g a) → p.1 = 0) := by
  obtain ⟨e, he, σ, c, hs, hev⟩ := hF.eventually_nhds hU hy
  set x₀ := F (y * u)
  obtain ⟨ρ, m, hρ, -, -, hcount, hon, hint⟩ := hP.exists_model he hs
  have hx₀ : e x₀ = ((σ : ℤ) : ℂ) * (y * u) + c := hev.self_of_nhds.2
  have hlim : Tendsto (fun p : ℝ × ℝ => (p.1 : ℂ) * v + p.2 * u) (𝓝 (0, y))
      (𝓝 ((y : ℂ) * u)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hball : ∀ᶠ z in 𝓝 ((y : ℂ) * u), F z ∈ e.source ∧
      e (F z) = ((σ : ℤ) : ℂ) * z + c ∧ e (F z) ∈ Metric.ball (e x₀) ρ := by
    have hd : Tendsto (fun z => ((σ : ℤ) : ℂ) * z + c) (𝓝 ((y : ℂ) * u)) (𝓝 (e x₀)) :=
      Continuous.tendsto' (by fun_prop) _ _ hx₀.symm
    filter_upwards [hev, hd.eventually (Metric.ball_mem_nhds _ hρ)] with z hz hz'
    exact ⟨hz.1, hz.2, hz.2 ▸ hz'⟩
  have hσ : ((σ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast σ.ne_zero
  -- a point of the family gives a half axis with passages
  have key : ∀ p : ℝ × ℝ, F (p.1 * v + p.2 * u) ∈ e.source →
      e (F (p.1 * v + p.2 * u)) = ((σ : ℤ) : ℂ) * (p.1 * v + p.2 * u) + c →
      e (F (p.1 * v + p.2 * u)) ∈ Metric.ball (e x₀) ρ →
      F (p.1 * v + p.2 * u) ∈ pieceSet g a → (p.1 = 0 ∧ p.2 = y) ∨
        ∃ (k : Fin 4) (r : ℝ), m k ≠ 0 ∧ r ≠ 0 ∧
          ((σ : ℤ) : ℂ) * ((p.1 : ℂ) * v + ((p.2 - y : ℝ) : ℂ) * u) = r * I ^ (k : ℕ) := by
    intro p h1 h2 h3 h4
    have hdiff : e (F (p.1 * v + p.2 * u)) - e x₀ =
        ((σ : ℤ) : ℂ) * ((p.1 : ℂ) * v + ((p.2 - y : ℝ) : ℂ) * u) := by
      rw [h2, hx₀]
      push_cast
      ring
    by_cases hne : F (p.1 * v + p.2 * u) = x₀
    · left
      rw [hne, sub_self, eq_comm, mul_eq_zero, or_iff_right hσ] at hdiff
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Complex.ext_iff] at hdiff <;>
        exact ⟨by linarith, by linarith⟩
    · obtain ⟨k, r, hr, hey⟩ := hon _ h1 h3 h4 hne
      refine Or.inr ⟨k, r, ?_, hr.ne', by rw [← hdiff, hey, add_sub_cancel_left]⟩
      have hrρ : r < ρ := by
        rwa [Metric.mem_ball, dist_eq_norm, hey, add_sub_cancel_left, norm_mul_I_pow,
          abs_of_pos hr] at h3
      rw [← hcount k r hr hrρ, ← hey, e.left_inv h1]
      exact hP.mem_pieceSet_iff.1 h4
  filter_upwards [hlim.eventually hball] with p ⟨h1, h2, h3⟩ h4
  refine ⟨?_, fun hend hone hL => ?_⟩
  · rcases key p h1 h2 h3 h4 with h | ⟨k, r, -, -, hk⟩
    · exact Or.inl h.1
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases k <;> simp [Complex.ext_iff, pow_succ] at hk <;>
        first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  · obtain ⟨t, ⟨hty, ht⟩, ⟨ht1, ht2, ht3⟩⟩ := ((eventually_nhdsWithin_of_forall
      (fun t (ht : t ∈ Ioi y) => mem_Ioi.1 ht)).and hL |>.and
        (((Continuous.tendsto' (f := fun t : ℝ => (t : ℂ) * u) (by fun_prop) y _
          rfl).mono_left nhdsWithin_le_nhds).eventually hball)).exists
    rcases key (0, t) (by simpa using ht1) (by simpa using ht2) (by simpa using ht3)
      (by simpa using ht) with ⟨-, h⟩ | ⟨k', r', hk', hr', e'⟩
    · exact absurd h hty.ne'
    rcases key p h1 h2 h3 h4 with h | ⟨k, r, hk, hr, e''⟩
    · exact h.1
    obtain h7 | h7 : k = k' ∨ k = k' + 2 := by
      have h5 := (hint hend k).2
      have h6 := (hint hend (k + 1)).1
      rw [hone] at h5
      have hcases : k = k' ∨ k = k' + 2 ∨ k' = k + 1 ∨ k' = k + 1 + 2 :=
        (by decide : ∀ i j : Fin 4, i = j ∨ i = j + 2 ∨ j = i + 1 ∨ j = i + 1 + 2) k k'
      rcases hcases with h | h | rfl | rfl
      exacts [Or.inl h, Or.inr h, absurd h5 (by omega), absurd h5 (by omega)]
    all_goals
      rw [h7] at e''
      simp only [ofReal_zero, zero_mul, zero_add] at e'
      rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases k' <;> simp [Complex.ext_iff, pow_succ] at e' e'' <;> linarith

/-- **The rims.** Along a segment through whose inner points no other passage runs there is a
strip in which the family is the segment, and a side function takes one value on each half of it,
the values being opposite. -/
theorem IsSideOn.exists_rim [T2Space X] (hP : D.IsPieces g a) (hf : D.IsSideOn g a f univ)
    (huv : u = I ∧ v = 1 ∨ u = 1 ∧ v = I) {F : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (hF : IsNatural D.charts F U) {l : ℝ} (hl : 0 < l) (hUl : ∀ y ∈ Icc 0 l, (y : ℂ) * u ∈ U)
    (hL : ∀ y ∈ Icc 0 l, F (y * u) ∈ pieceSet g a)
    (hone : ∀ y ∈ Ioo 0 l, ends g a (F (y * u)) = 0 ∧ multiplicity g a (F (y * u)) = 1) :
    ∃ w > 0, ∃ R : ℤˣ, ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 l →
      F (x * v + y * u) ∉ pieceSet g a ∧ f (F (x * v + y * u)) = if 0 < x then R else -R := by
  have hΦ : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * v + p.2 * u := by fun_prop
  have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ y ∈ Icc 0 l, (x : ℂ) * v + y * u ∈ U ∧
      (F (x * v + y * u) ∈ pieceSet g a → y ∈ Ioo 0 l → x = 0) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hin : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, y), (p.1 : ℂ) * v + p.2 * u ∈ U :=
      hΦ.continuousAt.eventually (hU.mem_nhds (by simpa using hUl y hy))
    refine hin.and ?_
    filter_upwards [hP.eventually_axes huv hU hF (hUl y hy)] with p hp hpL hpI
    obtain ⟨hp1, hp2⟩ := hp hpL
    rcases hp1 with h | h
    · exact h
    rw [h] at hpI
    refine hp2 (hone y hpI).1 (hone y hpI).2 ?_
    filter_upwards [Ioo_mem_nhdsGT hpI.2] with t ht
    exact hL t ⟨(hpI.1.trans ht.1).le, ht.2.le⟩
  obtain ⟨w, hw, hwev⟩ := Metric.eventually_nhds_iff.1 hev
  have hoff : ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 l →
      (x : ℂ) * v + y * u ∈ U ∧ F (x * v + y * u) ∉ pieceSet g a := fun x y hx hxw hy => by
    obtain ⟨h1, h2⟩ := hwev (by simpa [Real.dist_eq] using hxw) y (Ioo_subset_Icc_self hy)
    exact ⟨h1, fun h => hx (h2 h hy)⟩
  -- constant on either half
  have hconst : ∀ s : Set ℝ, IsPreconnected s → (∀ x ∈ s, x ≠ 0 ∧ |x| < w) →
      ∀ p ∈ s ×ˢ Ioo 0 l, ∀ q ∈ s ×ˢ Ioo 0 l,
        f (F ((p.1 : ℂ) * v + p.2 * u)) = f (F ((q.1 : ℂ) * v + q.2 * u)) := by
    intro s hs hsw p hp q hq
    refine (hs.prod isPreconnected_Ioo).constant
      (f := fun p : ℝ × ℝ => f (F ((p.1 : ℂ) * v + p.2 * u))) (fun z hz => ?_) hp hq
    obtain ⟨hzU, hzL⟩ := hoff z.1 z.2 (hsw _ hz.1).1 (hsw _ hz.1).2 hz.2
    refine tendsto_nhds_of_eventually_eq (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    exact (((hF.continuousOn.continuousAt (hU.mem_nhds hzU)).comp
      hΦ.continuousAt (x := z))).eventually (hf.eventually_eq _ trivial hzL)
  -- the two halves differ
  set η := w / 2
  set y₀ := l / 2
  have hy₀ : y₀ ∈ Ioo 0 l := ⟨half_pos hl, half_lt_self hl⟩
  have hη : 0 < η ∧ η < w := ⟨half_pos hw, half_lt_self hw⟩
  have habs : ∀ r ∈ Icc (-η) η, |r| < w := fun r hr =>
    abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hseg : D.IsHSeg (fun r => F (r * v + y₀ * u)) (Icc (-η) η) ∨
      D.IsVSeg (fun r => F (r * v + y₀ * u)) (Icc (-η) η) := by
    have hmem : ∀ r ∈ Icc (-η) η, (r : ℂ) * v + y₀ * u ∈ U := fun r hr => by
      exact (hwev (by simpa [Real.dist_eq] using habs r hr) y₀ (Ioo_subset_Icc_self hy₀)).1
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      simpa using isHSeg_comp hF 1 ((y₀ : ℂ) * I) (s := Icc (-η) η) fun r hr => by
        simpa using hmem r hr
    · right
      simpa using isVSeg_comp hF 1 (y₀ : ℂ) (s := Icc (-η) η) fun r hr => by
        simpa using hmem r hr
  have hset : {r ∈ Icc (-η) η | F ((r : ℂ) * v + y₀ * u) ∈ pieceSet g a} = {0} := by
    refine Subset.antisymm (fun r ⟨hr, hrL⟩ => ?_) ?_
    · by_contra h0
      exact (hoff r y₀ h0 (habs r hr) hy₀).2 hrL
    · rintro _ rfl
      exact ⟨⟨by linarith, hη.1.le⟩, by simpa using hL y₀ (Ioo_subset_Icc_self hy₀)⟩
  have hfin : {r ∈ Icc (-η) η | F ((r : ℂ) * v + y₀ * u) ∈ pieceSet g a}.Finite :=
    hset ▸ finite_singleton 0
  have hflip := hf.apply_eq_mul hP (by linarith) hseg (fun _ _ => trivial) hfin
    (hoff _ y₀ (neg_ne_zero.2 hη.1.ne') (habs _ ⟨le_rfl, by linarith⟩) hy₀).2
    (hoff _ y₀ hη.1.ne' (habs _ ⟨by linarith, le_rfl⟩) hy₀).2 fun r hr hrL => by
      obtain rfl : r = 0 := hset.subset ⟨hr, hrL⟩
      simpa using (hone y₀ hy₀).1
  have hT : hfin.toFinset = {0} :=
    Finset.coe_injective (by rw [hfin.coe_toFinset, hset, Finset.coe_singleton])
  rw [hT, Finset.sum_singleton] at hflip
  simp only [ofReal_zero, zero_mul, zero_add, (hone y₀ hy₀).2, pow_one, neg_one_mul] at hflip
  refine ⟨w, hw, f (F ((η : ℂ) * v + y₀ * u)), fun x y hx hxw hy =>
    ⟨(hoff x y hx hxw hy).2, ?_⟩⟩
  rw [abs_lt] at hxw
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [if_neg hneg.not_gt, hflip, neg_neg]
    exact hconst (Ioo (-w) 0) isPreconnected_Ioo (fun r hr =>
      ⟨hr.2.ne, abs_lt.2 ⟨hr.1, hr.2.trans hw⟩⟩) (x, y) ⟨⟨hxw.1, hneg⟩, hy⟩ (-η, y₀)
      ⟨⟨by linarith, by linarith⟩, hy₀⟩
  · rw [if_pos hpos]
    exact hconst (Ioo 0 w) isPreconnected_Ioo (fun r hr =>
      ⟨hr.1.ne', abs_lt.2 ⟨by linarith [hr.1], hr.2⟩⟩) (x, y) ⟨⟨hpos, hxw.2⟩, hy⟩ (η, y₀)
      ⟨hη, hy₀⟩

/-- **The rims at a corner.** Where a vertical and a horizontal segment start at one point the
right rim of the first and the left rim of the second carry one value. -/
theorem rim_eq {F H : ℂ → X} {U V : Set ℂ} (hF : IsNatural D.charts F U) (hU : U ∈ 𝓝 0)
    (hH : IsNatural D.charts H V) (hV : V ∈ 𝓝 0) (h0 : H 0 = F 0) {w w' l l' : ℝ} (hw : 0 < w)
    (hw' : 0 < w') (hl : 0 < l) (hl' : 0 < l') {R S : ℤˣ}
    (hR : ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 l →
      f (F (x + y * I)) = if 0 < x then R else -R)
    (hS : ∀ x y : ℝ, x ≠ 0 → |x| < w' → y ∈ Ioo 0 l' →
      f (H (x * I + y)) = if 0 < x then S else -S) : R = S := by
  obtain ⟨σ, hσ⟩ := exists_affine_eq hH hF hU (mem_of_mem_nhds hV) h0
  rw [nhdsWithin_eq_nhds.2 hV] at hσ
  set s : ℝ := ((σ : ℤ) : ℝ)
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) + ((s * t : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ⟨htw, htw', htl, htl'⟩, ht0⟩ := ((hlim.eventually hσ).and
    ((Eventually.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hw))
      (Eventually.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hw'))
      (Eventually.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hl))
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hl'))))).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)))).exists
  have ht0 : 0 < t := ht0
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have h1 := hR t t ht0.ne' (by rwa [abs_of_pos ht0]) ⟨ht0, htl⟩
    have h2 := hS t t ht0.ne' (by rwa [abs_of_pos ht0]) ⟨ht0, htl'⟩
    rw [if_pos ht0] at h1 h2
    rw [← h1, ← h2]
    simp [s] at ht
    rw [add_comm _ (t : ℂ), ht]
  · have h1 := hR (-t) t (neg_ne_zero.2 ht0.ne') (by rwa [abs_neg, abs_of_pos ht0]) ⟨ht0, htl⟩
    have h2 := hS (-t) t (neg_ne_zero.2 ht0.ne') (by rwa [abs_neg, abs_of_pos ht0]) ⟨ht0, htl'⟩
    rw [if_neg (by linarith)] at h1 h2
    refine neg_injective ?_
    rw [← h1, ← h2]
    simp [s] at ht
    push_cast
    rw [show -(t : ℂ) * I + t = t + -((t : ℂ) * I) by ring, ht]
    congr 2
    ring

end Surface.FlatCover
