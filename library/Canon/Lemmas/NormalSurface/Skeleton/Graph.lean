/-
Radial graphs in a face are corner arcs, among them the two arcs of an octagon.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Face

/-!
# Radial graphs over a straight arc

An arc which meets every ray from the corner `b` of a face once, at most halfway, is a corner
arc: the rays are rescaled.  The curve in which an octagon meets a face consists of two such
arcs.

* `NormalSurface.isCornerArc_radialGraph`: radial graphs are corner arcs.
* `NormalSurface.isCornerArc_octagon_branch`: the branches of the curve of an octagon.
-/

open Set Filter
open scoped Topology

namespace NormalSurface

/-- **A radial graph is a corner arc.** -/
theorem isCornerArc_radialGraph {a b c : Fin 4} (hba : b ≠ a) (hcb : c ≠ b) {ρ : ℝ → ℝ}
    (hρc : ContinuousOn ρ (Icc 0 1)) (hρ0 : ∀ p ∈ Icc (0 : ℝ) 1, 0 < ρ p)
    (hρ1 : ∀ p ∈ Icc (0 : ℝ) 1, ρ p ≤ 1 / 2) :
    IsCornerArc a b {x ∈ faceSet a | 1 - (x : Fin 4 → ℝ) b =
      ρ ((x : Fin 4 → ℝ) c / (1 - (x : Fin 4 → ℝ) b))} := by
  classical
  let lam : stdSimplex ℝ (Fin 4) → ℝ := fun x => 1 - (x : Fin 4 → ℝ) b
  let dir : stdSimplex ℝ (Fin 4) → ℝ := fun x => (x : Fin 4 → ℝ) c / lam x
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => sub_nonneg.2 (coord_le_one x b)
  have hlam1 : ∀ x, lam x ≤ 1 := fun x => sub_le_self _ (coord_nonneg x b)
  have hrest : ∀ x : stdSimplex ℝ (Fin 4),
      ∑ i ∈ Finset.univ.erase b, (x : Fin 4 → ℝ) i = lam x := fun x => by
    have := coord_sum x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at this
    simp only [lam]
    linarith
  have hle : ∀ (x : stdSimplex ℝ (Fin 4)) i, i ≠ b → (x : Fin 4 → ℝ) i ≤ lam x :=
    fun x i hi => hrest x ▸
      Finset.single_le_sum (fun j _ => coord_nonneg x j)
        (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  have hdir : ∀ x, dir x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨div_nonneg (coord_nonneg x c) (hlam0 x),
      div_le_one_of_le₀ (hle x c hcb) (hlam0 x)⟩
  -- the factor along each ray
  let k : stdSimplex ℝ (Fin 4) → ℝ := fun x =>
    if lam x = 0 then 1
    else max (2 * ρ (dir x)) (2 - 2 * ρ (dir x) - (1 - 2 * ρ (dir x)) / lam x)
  have hk0 : ∀ x, 0 < k x := fun x => by
    by_cases h : lam x = 0
    · simp [k, h]
    · simp only [k, h, if_false]
      exact lt_max_of_lt_left (by linarith [hρ0 _ (hdir x)])
  have hk1 : ∀ x, k x ≤ 1 := fun x => by
    by_cases h : lam x = 0
    · simp [k, h]
    · simp only [k, h, if_false]
      refine max_le (by linarith [hρ1 _ (hdir x)]) ?_
      have h1 : 1 - 2 * ρ (dir x) ≤ (1 - 2 * ρ (dir x)) / lam x :=
        le_div_self (by linarith [hρ1 _ (hdir x)]) ((hlam0 x).lt_of_ne (Ne.symm h)) (hlam1 x)
      linarith
  let v : stdSimplex ℝ (Fin 4) → Fin 4 → ℝ := fun x i =>
    if i = b then 1 - k x * lam x else k x * (x : Fin 4 → ℝ) i
  have hv : ∀ x, v x ∈ stdSimplex ℝ (Fin 4) := fun x => by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = b
      · simp only [v, hi, if_true, sub_nonneg]
        exact (mul_le_of_le_one_left (hlam0 x) (hk1 x)).trans (hlam1 x)
      · simp only [v, hi, if_false]
        exact mul_nonneg (hk0 x).le (coord_nonneg x i)
    · show ∑ i, v x i = 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.sum_congr rfl fun i hi =>
        show v x i = k x * (x : Fin 4 → ℝ) i by simp [v, (Finset.mem_erase.1 hi).1],
        ← Finset.mul_sum, hrest]
      simp [v]
  let ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun x => ⟨v x, hv x⟩
  have hlamψ : ∀ x, lam (ψ x) = k x * lam x := fun x => by
    show 1 - v x b = _
    simp [v]
  have hψi : ∀ x i, i ≠ b → (ψ x : Fin 4 → ℝ) i = k x * (x : Fin 4 → ℝ) i := fun x i hi => by
    show v x i = _
    simp [v, hi]
  have hdirψ : ∀ x, dir (ψ x) = dir x := fun x => by
    simp only [dir, hlamψ, hψi x c hcb]
    exact mul_div_mul_left _ _ (hk0 x).ne'
  have hcont : Continuous ψ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hlc : Continuous lam :=
      continuous_const.sub ((continuous_apply b).comp continuous_subtype_val)
    have hxc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    have hkc : ∀ x, lam x ≠ 0 → ContinuousAt k x := fun x hx => by
      have hd : ContinuousAt (fun y => ρ (dir y)) x :=
        (hρc.comp ((hxc c).continuousOn.div hlc.continuousOn fun y (hy : lam y ≠ 0) => hy)
          fun y _ => hdir y).continuousAt ((isOpen_ne.preimage hlc).mem_nhds hx)
      refine ContinuousAt.congr (f := fun y =>
        max (2 * ρ (dir y)) (2 - 2 * ρ (dir y) - (1 - 2 * ρ (dir y)) / lam y)) ?_ ?_
      · exact ((continuousAt_const.mul hd).max (((continuousAt_const.sub
          (continuousAt_const.mul hd))).sub ((continuousAt_const.sub
            (continuousAt_const.mul hd)).div hlc.continuousAt hx)))
      · filter_upwards [(isOpen_ne.preimage hlc).mem_nhds hx] with y hy
        simp only [k, if_neg (show lam y ≠ 0 from hy)]
    have hsq : ∀ {F : stdSimplex ℝ (Fin 4) → ℝ}, Continuous F →
        (∀ x, lam x = 0 → F x = 0) → Continuous fun x => k x * F x := fun {F} hF hF0 =>
      continuous_iff_continuousAt.2 fun x => by
        by_cases hx : lam x = 0
        · rw [ContinuousAt, hF0 x hx, mul_zero]
          refine squeeze_zero_norm (fun y => ?_) (hF.norm.tendsto' x 0 (by simp [hF0 x hx]))
          rw [norm_mul, Real.norm_of_nonneg (hk0 y).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (hk1 y)
        · exact (hkc x hx).mul hF.continuousAt
    by_cases hi : i = b
    · simp only [v, hi, if_true]
      exact continuous_const.sub (hsq hlc fun x h => h)
    · simp only [v, hi, if_false]
      exact hsq (hxc i) fun x h =>
        le_antisymm (h ▸ hle x i hi) (coord_nonneg x i)
  -- the factor is monotone along the rays
  have hg : ∀ x, lam x ≠ 0 → k x * lam x =
      max (2 * ρ (dir x) * lam x) ((2 - 2 * ρ (dir x)) * lam x - (1 - 2 * ρ (dir x))) :=
    fun x h => by
    simp only [k, h, if_false, max_mul_of_nonneg _ _ (hlam0 x), sub_mul,
      div_mul_cancel₀ _ h]
  have hface : MapsTo ψ (faceSet a) (faceSet a) := fun x hx => by
    show (ψ x : Fin 4 → ℝ) a = 0
    rw [hψi x a hba.symm, show (x : Fin 4 → ℝ) a = 0 from hx, mul_zero]
  have hmap : IsFaceMap a ψ := by
    refine ⟨hcont.continuousOn, ⟨hface, fun x _ y _ e => ?_, fun y hy => ?_⟩, fun x hx i => ?_⟩
    · have hl : k x * lam x = k y * lam y := by rw [← hlamψ, ← hlamψ, e]
      by_cases hx0 : lam x = 0
      · have hy0 : lam y = 0 := by
          rw [hx0, mul_zero] at hl
          exact (mul_eq_zero.1 hl.symm).resolve_left (hk0 y).ne'
        refine DFunLike.ext _ _ fun i => ?_
        by_cases hi : i = b
        · subst hi
          simp only [lam] at hx0 hy0
          linarith
        · rw [le_antisymm (hx0 ▸ hle x i hi) (coord_nonneg x i),
            le_antisymm (hy0 ▸ hle y i hi) (coord_nonneg y i)]
      · have hy0 : lam y ≠ 0 := fun h => by
          rw [h, mul_zero] at hl
          exact mul_ne_zero (hk0 x).ne' hx0 hl
        have hd : dir x = dir y := by rw [← hdirψ, e, hdirψ]
        rw [hg x hx0, hg y hy0, hd] at hl
        have hr0 := hρ0 _ (hdir y)
        have hr1 := hρ1 _ (hdir y)
        have hlxy : lam x = lam y := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact hl.not_lt (max_lt_max (by gcongr) (by
              have : (2 - 2 * ρ (dir y)) * lam x < (2 - 2 * ρ (dir y)) * lam y :=
                mul_lt_mul_of_pos_left h (by linarith)
              linarith))
          · exact hl.symm.not_lt (max_lt_max (by gcongr) (by
              have : (2 - 2 * ρ (dir y)) * lam y < (2 - 2 * ρ (dir y)) * lam x :=
                mul_lt_mul_of_pos_left h (by linarith)
              linarith))
        refine DFunLike.ext _ _ fun i => ?_
        by_cases hi : i = b
        · subst hi
          simp only [lam] at hlxy
          linarith
        · have hk : k x = k y := mul_right_cancel₀ hx0 <| by
            rw [hg x hx0, hd, hl, ← hg y hy0, hlxy]
          have := congrArg (fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) i) e
          simp only [hψi x i hi, hψi y i hi, hk] at this
          exact mul_left_cancel₀ (hk0 y).ne' this
    · by_cases h0 : lam y = 0
      · refine ⟨y, hy, DFunLike.ext _ _ fun i => ?_⟩
        show v y i = _
        by_cases hi : i = b
        · simp only [v, hi, if_true, h0, mul_zero, sub_zero]
          simp only [lam, sub_eq_zero] at h0
          exact h0
        · simp [v, hi, le_antisymm (h0 ▸ hle y i hi) (coord_nonneg y i)]
      -- the preimage along the ray
      have hr0 := hρ0 _ (hdir y)
      have hr1 := hρ1 _ (hdir y)
      set r := ρ (dir y) with hr
      set m := min (lam y / (2 * r)) ((lam y + (1 - 2 * r)) / (2 - 2 * r)) with hm
      have hly : 0 < lam y := (hlam0 y).lt_of_ne (Ne.symm h0)
      have hm0 : 0 < m := lt_min (div_pos hly (by linarith))
        (div_pos (by linarith) (by linarith))
      have hm1 : m ≤ 1 := (min_le_right _ _).trans (by
        rw [div_le_one (by linarith)]
        linarith [hlam1 y])
      have hmval : max (2 * r * m) ((2 - 2 * r) * m - (1 - 2 * r)) = lam y := by
        rcases le_total (lam y / (2 * r)) ((lam y + (1 - 2 * r)) / (2 - 2 * r)) with h | h
        · rw [hm, min_eq_left h, mul_div_cancel₀ _ (by linarith : (2 : ℝ) * r ≠ 0), max_eq_left]
          rw [le_div_iff₀ (by linarith)] at h
          linarith
        · rw [hm, min_eq_right h, mul_div_cancel₀ _ (by linarith : (2 : ℝ) - 2 * r ≠ 0),
            add_sub_cancel_right, max_eq_right]
          rw [le_div_iff₀ (by linarith)] at h
          linarith
      let x₀ : Fin 4 → ℝ := fun i => if i = b then 1 - m else m / lam y * (y : Fin 4 → ℝ) i
      have hx₀ : x₀ ∈ stdSimplex ℝ (Fin 4) := by
        refine ⟨fun i => ?_, ?_⟩
        · by_cases hi : i = b
          · simp [x₀, hi, hm1]
          · simp only [x₀, hi, if_false]
            exact mul_nonneg (div_nonneg hm0.le hly.le) (coord_nonneg y i)
        · show ∑ i, x₀ i = 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.sum_congr rfl fun i hi =>
            show x₀ i = m / lam y * (y : Fin 4 → ℝ) i by simp [x₀, (Finset.mem_erase.1 hi).1],
            ← Finset.mul_sum, hrest, div_mul_cancel₀ _ h0]
          simp [x₀]
      set x : stdSimplex ℝ (Fin 4) := ⟨x₀, hx₀⟩
      have hlx : lam x = m := by
        show 1 - x₀ b = m
        simp [x₀]
      have hdx : dir x = dir y := by
        show x₀ c / lam x = _
        rw [hlx]
        simp only [x₀, hcb, if_false, dir]
        field_simp
      have hkx : k x * m = lam y := by
        have := hg x (by rw [hlx]; exact hm0.ne')
        rw [hlx, hdx] at this
        rw [this, hmval]
      refine ⟨x, ?_, DFunLike.ext _ _ fun i => ?_⟩
      · show x₀ a = 0
        simp [x₀, hba.symm, show (y : Fin 4 → ℝ) a = 0 from hy]
      · show v x i = _
        by_cases hi : i = b
        · simp only [v, hi, if_true, hlx, hkx]
          simp [lam]
        · simp only [v, hi, if_false]
          show k x * x₀ i = _
          simp only [x₀, hi, if_false]
          rw [← mul_assoc, mul_div_assoc', hkx, div_self h0, one_mul]
    · by_cases hi : i = b
      · subst hi
        have h1 : (ψ x : Fin 4 → ℝ) i = 1 - k x * lam x := by
          show v x i = _
          simp [v]
        rw [h1, sub_eq_zero]
        constructor
        · intro h
          have hl : lam x = 1 := le_antisymm (hlam1 x)
            (h.le.trans (mul_le_of_le_one_left (hlam0 x) (hk1 x)))
          simp only [lam] at hl
          linarith
        · intro h
          have hl : lam x = 1 := by simp [lam, h]
          have := hg x (by simp [hl])
          rw [hl] at this ⊢
          rw [this, mul_one, mul_one, max_eq_right (by linarith [hρ1 _ (hdir x)])]
          ring
      · rw [hψi x i hi, mul_eq_zero, or_iff_right (hk0 x).ne']
  refine ⟨hba, ψ, fun i => if i = b then -1 else 1, hmap, by simp, fun i _ hi => by simp [hi], ?_⟩
  have hval : ∀ x : stdSimplex ℝ (Fin 4),
      affineValue (fun i => if i = b then (-1 : ℝ) else 1) x = 2 * lam x - 1 := fun x => by
    rw [affineValue, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.sum_congr rfl
      fun i hi => show (if i = b then (-1 : ℝ) else 1) * (x : Fin 4 → ℝ) i = (x : Fin 4 → ℝ) i by
        simp [(Finset.mem_erase.1 hi).1], hrest]
    simp only [lam, if_true]
    ring
  ext y
  constructor
  · rintro ⟨hy, hye⟩
    obtain ⟨x, hx, rfl⟩ := hmap.bijOn.surjOn hy
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hye' : k x * lam x = ρ (dir x) := by rw [← hlamψ, ← hdirψ x]; exact hye
    have hx0 : lam x ≠ 0 := fun h => by
      rw [h, mul_zero] at hye'
      exact (hρ0 _ (hdir x)).ne hye'
    rw [hg x hx0] at hye'
    show affineValue _ x = 0
    rw [hval]
    have h0 := hρ0 _ (hdir x)
    have h1 := hρ1 _ (hdir x)
    rcases lt_trichotomy (lam x) (1 / 2) with h | h | h
    · exact absurd hye' (max_lt (by nlinarith) (by nlinarith)).ne
    · rw [h]; norm_num
    · exact absurd hye'
        (lt_max_of_lt_left (show ρ (dir x) < 2 * ρ (dir x) * lam x by nlinarith)).ne'
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨hface hx, ?_⟩
    rw [mem_ofPred_eq, hval] at hx0
    have hl : lam x = 1 / 2 := by linarith
    show lam (ψ x) = ρ (dir (ψ x))
    rw [hlamψ, hdirψ, hg x (by rw [hl]; norm_num), hl]
    rw [max_eq_left (by linarith [hρ1 _ (hdir x)])]
    ring

/-- **The branches of the curve in which an octagon meets a face.** -/
theorem isCornerArc_octagon_branch {a b c m : Fin 4} (hba : b ≠ a) (hca : c ≠ a) (hma : m ≠ a)
    (hbc : c ≠ b) (hbm : m ≠ b) (hcm : m ≠ c) :
    IsCornerArc a b {x ∈ faceSet a |
      (x : Fin 4 → ℝ) b ^ 2 + (x : Fin 4 → ℝ) c ^ 2 - 3 * ((x : Fin 4 → ℝ) b * (x : Fin 4 → ℝ) c)
          - (x : Fin 4 → ℝ) m ^ 2 = 0 ∧ 2 / 5 < (x : Fin 4 → ℝ) b} := by
  let D : ℝ → ℝ := fun p => √(4 - 8 * p + 9 * p ^ 2)
  let ρ : ℝ → ℝ := fun p => 2 / (2 + 3 * p + D p)
  have hD : ∀ p, D p ^ 2 = 4 - 8 * p + 9 * p ^ 2 := fun p =>
    Real.sq_sqrt (by nlinarith [sq_nonneg (3 * p - 4 / 3)])
  have hden : ∀ p ∈ Icc (0 : ℝ) 1, 4 ≤ 2 + 3 * p + D p := fun p hp => by
    have h0 : 0 ≤ D p := Real.sqrt_nonneg _
    by_contra hlt
    push Not at hlt
    nlinarith [hD p, hp.1]
  have hroot : ∀ p ∈ Icc (0 : ℝ) 1, 5 * p * ρ p ^ 2 - (2 + 3 * p) * ρ p + 1 = 0 := fun p hp => by
    have h4 := hden p hp
    have hne : 2 + 3 * p + D p ≠ 0 := by linarith
    have hE : ρ p * (2 + 3 * p + D p) = 2 := div_mul_cancel₀ 2 hne
    refine (mul_eq_zero.1 (?_ : _ * (2 + 3 * p + D p) ^ 2 = 0)).resolve_right (pow_ne_zero 2 hne)
    linear_combination
      (5 * p * (ρ p * (2 + 3 * p + D p) + 2) - (2 + 3 * p) * (2 + 3 * p + D p)) * hE + hD p
  have hρ : ∀ p ∈ Icc (0 : ℝ) 1, 0 < ρ p ∧ ρ p ≤ 1 / 2 := fun p hp => by
    have h4 := hden p hp
    exact ⟨div_pos two_pos (by linarith), by
      rw [div_le_iff₀ (by linarith)]
      linarith⟩
  have h := isCornerArc_radialGraph (a := a) (c := c) hba hbc (ρ := ρ) (continuousOn_const.div
    ((by fun_prop : Continuous fun p => 2 + 3 * p + D p)).continuousOn fun p hp => by
      have := hden p hp
      linarith) (fun p hp => (hρ p hp).1) fun p hp => (hρ p hp).2
  convert h using 1
  ext x
  refine and_congr_right fun hx => ?_
  have hsum : (x : Fin 4 → ℝ) m = 1 - (x : Fin 4 → ℝ) b - (x : Fin 4 → ℝ) c := by
    have h1 := coord_sum x
    have huniv : (Finset.univ : Finset (Fin 4)) = {a, b, c, m} := by
      refine (Finset.eq_univ_of_card _ ?_).symm
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hba.symm, hca.symm, hma.symm, hbc.symm, hbm.symm, hcm.symm, Fintype.card_fin]
    rw [huniv, Finset.sum_insert (by simp [hba.symm, hca.symm, hma.symm]),
      Finset.sum_insert (by simp [hbc.symm, hbm.symm]), Finset.sum_pair hcm.symm,
      show (x : Fin 4 → ℝ) a = 0 from hx] at h1
    linarith
  have hm0 := coord_nonneg x m
  have hb0 := coord_nonneg x b
  have hc0 := coord_nonneg x c
  rw [hsum] at hm0
  rw [hsum]
  set l := 1 - (x : Fin 4 → ℝ) b with hl
  set u := (x : Fin 4 → ℝ) c
  rw [show (x : Fin 4 → ℝ) b = 1 - l by rw [hl]; ring] at hb0 ⊢
  have hp : ∀ {w : ℝ}, 0 < w → u ≤ w → u / w ∈ Icc (0 : ℝ) 1 := fun hw hu =>
    ⟨div_nonneg hc0 hw.le, div_le_one_of_le₀ hu hw.le⟩
  constructor
  · rintro ⟨hq, hb⟩
    rcases (show 0 ≤ l by linarith).eq_or_lt with h0 | hlpos
    · exfalso
      nlinarith
    have hI := hp hlpos (by linarith)
    set p := u / l with hpdef
    have hu : u = p * l := by rw [hpdef, div_mul_cancel₀ _ hlpos.ne']
    have hql : 5 * p * l ^ 2 - (2 + 3 * p) * l + 1 = 0 := by
      rw [hu] at hq
      linear_combination hq
    have hc25 : u < 2 / 5 := by nlinarith
    by_contra hne
    have hfac : (l - ρ p) * (5 * p * (l + ρ p) - 2 - 3 * p) = 0 := by
      linear_combination hql - hroot p hI
    rcases mul_eq_zero.1 hfac with h | h
    · exact hne (by linarith)
    · nlinarith [(hρ p hI).2, hI.1, hI.2]
  · intro hl'
    rcases eq_or_lt_of_le (show 0 ≤ l by linarith) with h0 | hlpos
    · rw [← h0, div_zero] at hl'
      exact absurd hl' (hρ 0 ⟨le_rfl, zero_le_one⟩).1.ne
    have hI := hp hlpos (by linarith)
    set p := u / l with hpdef
    have hu : u = p * l := by rw [hpdef, div_mul_cancel₀ _ hlpos.ne']
    have := hroot p hI
    rw [← hl'] at this
    refine ⟨by rw [hu]; linear_combination this, ?_⟩
    have := (hρ p hI).2
    linarith

end NormalSurface
