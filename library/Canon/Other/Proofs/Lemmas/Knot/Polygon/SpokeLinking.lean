import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.Knot.Polygon.TurnedSpokes

/-!
# The linking number of a polygon with its shift along turned spokes

Shifting every vertex a little along its spoke gives a polygon disjoint from the first. When the
rounded polygon is a component of a link with a diagram, the linking number of the two is the sum
of the signs of the crossings of that component with itself plus the turns of the spokes.

## Main results

* `Canon.Polygon.IsTurnedSpokes.exists_loopLinking_pushOff`
-/

noncomputable section

open Set Filter Function Complex
open scoped Topology Real

namespace Canon.Polygon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The rounded hinge rises with a slope between zero and one. -/
lemma smoothedMax_slope {δ : ℝ} (hδ : 0 < δ) {x h : ℝ} (hh : h ≠ 0) :
    (smoothedMax δ (x + h) - smoothedMax δ x) / h ∈ Icc (0 : ℝ) 1 := by
  have hd := hasDerivAt_smoothedMax hδ.ne'
  have hmono : Monotone (smoothedMax δ) := monotone_of_deriv_nonneg
    (fun y => (hd y).differentiableAt) fun y => by
      rw [(hd y).deriv]; exact Real.smoothTransition.nonneg _
  have hmono' : Monotone fun y => y - smoothedMax δ y := monotone_of_deriv_nonneg
    (fun y => ((hasDerivAt_id' y).fun_sub (hd y)).differentiableAt) fun y => by
      rw [((hasDerivAt_id' y).fun_sub (hd y)).deriv, sub_nonneg]
      exact Real.smoothTransition.le_one _
  rcases hh.lt_or_gt with hh | hh
  · have h1 := hmono (show x + h ≤ x by linarith)
    have h2 := hmono' (show x + h ≤ x by linarith)
    simp only at h2
    exact ⟨div_nonneg_of_nonpos (by linarith) hh.le, (div_le_one_of_neg hh).2 (by linarith)⟩
  · have h1 := hmono (show x ≤ x + h by linarith)
    have h2 := hmono' (show x ≤ x + h by linarith)
    simp only at h2
    exact ⟨div_nonneg (by linarith) hh.le, (div_le_one hh).2 (by linarith)⟩

variable {m : ℕ} {p W : ℕ → Space} {q : ℕ → ℤ} {k : ℤ}

/-- The rounded polygon moves at each time with a velocity of the turn at the nearest vertex. -/
lemma IsTimed.exists_hasDerivAt_smoothed (hp : IsTimed m p (uniformTime m)) {δ : ℝ} (hδ : 0 < δ)
    (hgap : 2 * δ < 1 / m) (t : ℝ) : ∃ (j : ℕ) (n : ℤ) (x a : ℝ), j < m ∧
      t = n + (uniformTime m j + x) ∧ |x| ≤ 1 / m ∧ a ∈ Icc (0 : ℝ) 1 ∧
      (δ ≤ x → a = 1) ∧ (x ≤ -δ → a = 0) ∧
      HasDerivAt (curve m p (uniformTime m) (smoothedMax δ)) (cornerVelocity m p j a) t := by
  have hgap' : ∀ i < m, 2 * δ < uniformTime m (i + 1) - uniformTime m i := fun i _ => by
    simpa [uniformTime, ← sub_div] using hgap
  obtain ⟨j, n, x, hj, ht, hdom⟩ := hp.exists_inDomain hgap' t
  refine ⟨j, n, x, Braiding.rampSlope (x / δ), hj, ht, ?_,
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun hx => ?_, fun hx => ?_,
    ?_⟩
  · obtain ⟨i, -, e⟩ := hp.exists_prev_gap hj
    have e' : uniformTime m (j + 1) - uniformTime m j = 1 / m := by
      simp [uniformTime, ← sub_div]
    have e'' : uniformTime m (i + 1) - uniformTime m i = 1 / m := by
      simp [uniformTime, ← sub_div]
    rw [abs_le]
    constructor <;> linarith [hdom.1, hdom.2]
  · refine Real.smoothTransition.one_of_one_le ?_
    have : 1 ≤ x / δ := (one_le_div hδ).2 hx
    linarith
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have : x / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  have hsh : HasDerivAt (fun t' : ℝ => t' - n - uniformTime m j) 1 t :=
    ((hasDerivAt_id' t).sub_const (n : ℝ)).sub_const (uniformTime m j)
  have hxt : t - n - uniformTime m j = x := by rw [ht]; ring
  have hc : HasDerivAt (corner m p (uniformTime m) (smoothedMax δ) j)
      (cornerVelocity m p j (Braiding.rampSlope (x / δ))) x := by
    exact ((((hasDerivAt_id' x).smul_const _).const_add (p j)).fun_add
      ((hasDerivAt_smoothedMax hδ.ne' x).smul_const (bend m p (uniformTime m) j))).congr_deriv
        (by simp [cornerVelocity])
  have hd := HasDerivAt.scomp_of_eq t hc hsh hxt.symm
  rw [one_smul] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hlo : n + (prevTime m (uniformTime m) j + δ) < t := by linarith [hdom.1]
  have hhi : t < n + (uniformTime m (j + 1) - δ) := by linarith [hdom.2]
  filter_upwards [Ioo_mem_nhds hlo hhi] with t' ht'
  have := hp.curve_eq_corner (isHinge_smoothedMax hδ) hj (x := t' - n - uniformTime m j)
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ n
  rwa [show (n : ℝ) + (uniformTime m j + (t' - n - uniformTime m j)) = t' by ring] at this

namespace IsTurnedSpokes

variable (h : IsTurnedSpokes m p W q k) (hp : IsEmbedded m p)
include h hp

/-- The curves between a polygon and its roundings miss their small shifts along the field. -/
theorem exists_forall_ne_pushOff {ρ : ℝ} (hρ : 0 < ρ) (hρm : 2 * ρ < 1 / m)
    (hT : ∀ j < m, ∀ (n : ℤ) (x a : ℝ), |x| ≤ 1 / m → a ∈ Icc (0 : ℝ) 1 → (ρ ≤ x → a = 1) →
      (x ≤ -ρ → a = 0) →
      spokeCoord m W q k (cornerVelocity m p j a) (n + (uniformTime m j + x)) ∈ slitPlane) :
    ∃ δ₁ > (0 : ℝ), ∃ s₁ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₁, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc 0 s₁, ∀ a b,
      (1 - u) • curve m p (uniformTime m) (max · 0) a +
          u • curve m p (uniformTime m) (smoothedMax δ) a ≠
        (1 - u) • curve m p (uniformTime m) (max · 0) b +
          u • curve m p (uniformTime m) (smoothedMax δ) b + s • spokeField m W b := by
  have hτ := isTimed_uniformTime hp.pos hp.closed
  set P := curve m p (uniformTime m) (max · 0)
  set w := spokeField m W
  have hPp : Periodic P 1 := curve_periodic _
  have hwp : Periodic w 1 := curve_periodic _
  obtain ⟨d, hd0, hd⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).inter_right
      (isClosed_le (continuous_const (y := ρ / 4)) continuous_abs))).exists_forall_le' (a := 0)
    (f := fun z : ℝ × ℝ => ‖P (z.1 + z.2) - P z.1‖)
    ((hτ.continuous_curve.comp (continuous_fst.add continuous_snd)).sub
      (hτ.continuous_curve.comp continuous_fst)).norm.continuousOn
    fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
      have hz2 : z.2 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := hz.2.1
      have hz3 : ρ / 4 ≤ |z.2| := hz.2.2
      obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1
        (QuotientAddGroup.eq.1 (hp.coe_eq_of_curve_max_eq hτ e.symm))
      simp only [zsmul_eq_mul, mul_one, neg_add_cancel_left] at hl
      have h1 : |l| < 1 := by
        have : |(l : ℝ)| < 1 := by rw [hl]; linarith [abs_le.2 ⟨hz2.1, hz2.2⟩]
        exact_mod_cast this
      rw [Int.abs_lt_one_iff] at h1
      rw [← hl, h1] at hz3
      simp at hz3
      linarith)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_spokeField hp.pos).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  have hCw : ∀ t, ‖w t‖ ≤ C := fun t => by
    have := hC (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simpa [w, spokeField, curve] using this
  set B := ∑ l ∈ Finset.range (m + 1), ‖bend m p (uniformTime m) l‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨min (ρ / 4) (d / (4 * (B + 1))), lt_min (by positivity) (by positivity),
    d / (4 * (C + 1)), by positivity, fun δ ⟨hδ0, hδ1⟩ u hu s ⟨hs0, hs1⟩ a b e => ?_⟩
  have hδρ : δ < ρ / 4 := hδ1.trans_le (min_le_left _ _)
  set R := curve m p (uniformTime m) (smoothedMax δ)
  -- move the first time to within half a period of the second
  set y := a - b - round (a - b)
  have hy : |y| ≤ 1 / 2 := abs_sub_round (a - b)
  have hab : ∀ {f : ℝ → Space}, Periodic f 1 → f a = f (b + y) := fun hf => by
    rw [show b + y = a - (round (a - b) : ℤ) * 1 by simp only [y]; ring, hf.sub_int_mul_eq]
  rw [hab hPp, hab (f := R) (curve_periodic _)] at e
  rcases le_or_gt |y| (ρ / 4) with hnear | hfar
  · obtain ⟨j, n, x, hj, hb, hlo, hhi⟩ := hτ.exists_near_vertex b
    have hg : ∀ i < m, 1 / (m : ℝ) ≤ uniformTime m (i + 1) - uniformTime m i := fun i _ => by
      simp [uniformTime, ← sub_div]
    have hsum : ρ / 4 + δ < 1 / (m : ℝ) / 2 := by linarith
    have h0 := hτ.inDomain_of_near hg hsum hj hlo hhi (y := x)
      (by simpa using (show 0 ≤ ρ / 4 by positivity))
    have h1 := hτ.inDomain_of_near hg hsum hj hlo hhi (y := x + y) (by simpa using hnear)
    have hx : |x| ≤ 1 / (m : ℝ) := by
      obtain ⟨i, -, e'⟩ := hτ.exists_prev_gap hj
      have hu' : ∀ i, uniformTime m (i + 1) - uniformTime m i = 1 / m := fun i => by
        simp [uniformTime, ← sub_div]
      rw [abs_le]
      have : (0 : ℝ) ≤ 1 / m := by positivity
      constructor <;> linarith [hu' i, hu' j]
    have hne : ∀ a' ∈ Icc (0 : ℝ) 1, (ρ ≤ x → a' = 1) → (x ≤ -ρ → a' = 0) →
        ∀ c : ℝ, w b ≠ c • cornerVelocity m p j a' := fun a' ha' h1' h2' =>
      ne_smul_of_shadowNormalCoord_ne_zero fun e0 => by
        have := slitPlane_ne_zero (hT j hj n x a' hx ha' h1' h2')
        rw [← hb] at this
        exact this (by simp [spokeCoord, show shadowNormalCoord _ (spokeField m W b) = 0 from e0])
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp only [hy0, add_zero, left_eq_add, smul_eq_zero] at e
      refine hne (if 0 ≤ x then 1 else 0) (by split_ifs <;> simp)
        (fun hx' => if_pos (by linarith)) (fun hx' => if_neg (by linarith)) 0 ?_
      simpa using e.resolve_left hs0.ne'
    have eP : ∀ z, InDomain m (uniformTime m) δ j z → P (n + (uniformTime m j + z)) =
        corner m p (uniformTime m) (max · 0) j z :=
      fun z hz => hτ.curve_eq_corner (isHinge_max hδ0.le) hj hz n
    have eR : ∀ z, InDomain m (uniformTime m) δ j z → R (n + (uniformTime m j + z)) =
        corner m p (uniformTime m) (smoothedMax δ) j z :=
      fun z hz => hτ.curve_eq_corner (isHinge_smoothedMax hδ0) hj hz n
    set a₁ := (max (x + y) 0 - max x 0) / y
    set a₂ := (smoothedMax δ (x + y) - smoothedMax δ x) / y
    have ha₁ : a₁ ∈ Icc (0 : ℝ) 1 := by
      have habs := abs_le.1 (abs_max_sub_max_le_abs (x + y) x 0)
      rw [add_sub_cancel_left] at habs
      rcases hy0.lt_or_gt with h' | h'
      · rw [abs_of_neg h'] at habs
        have := max_le_max (show x + y ≤ x by linarith) (le_refl (0 : ℝ))
        exact ⟨div_nonneg_of_nonpos (by linarith) h'.le, (div_le_one_of_neg h').2 (by linarith)⟩
      · rw [abs_of_pos h'] at habs
        have := max_le_max (show x ≤ x + y by linarith) (le_refl (0 : ℝ))
        exact ⟨div_nonneg (by linarith) h'.le, (div_le_one h').2 (by linarith)⟩
    have ha₂ : a₂ ∈ Icc (0 : ℝ) 1 := smoothedMax_slope hδ0 hy0
    have hyabs := abs_le.1 hnear
    have hr := isHinge_smoothedMax hδ0
    refine hne ((1 - u) * a₁ + u * a₂)
      ⟨by nlinarith [ha₁.1, ha₂.1, hu.1, hu.2], by nlinarith [ha₁.2, ha₂.2, hu.1, hu.2]⟩
      (fun hx' => ?_) (fun hx' => ?_) (y / s) ?_
    · simp only [a₁, a₂, hr.eq_self x (by linarith), hr.eq_self (x + y) (by linarith),
        max_eq_left (show (0 : ℝ) ≤ x by linarith), max_eq_left (show (0 : ℝ) ≤ x + y by linarith)]
      field_simp
      ring
    · simp only [a₁, a₂, hr.eq_zero x (by linarith), hr.eq_zero (x + y) (by linarith),
        max_eq_right (show x ≤ (0 : ℝ) by linarith),
        max_eq_right (show x + y ≤ (0 : ℝ) by linarith)]
      ring
    rw [show b + y = n + (uniformTime m j + (x + y)) by rw [hb]; ring, eP _ h1, eR _ h1] at e
    rw [hb, eP _ h0, eR _ h0] at e
    rw [hb, div_eq_inv_mul, ← smul_smul, eq_inv_smul_iff₀ hs0.ne']
    have e₁ : max (x + y) 0 = max x 0 + y * a₁ := by simp only [a₁]; field_simp; ring
    have e₂ : smoothedMax δ (x + y) = smoothedMax δ x + y * a₂ := by
      simp only [a₂]; field_simp; ring
    simp only [corner, e₁, e₂] at e
    simp only [cornerVelocity]
    linear_combination (norm := module) -e
  · have hb' := hd (Int.fract b, y) ⟨⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩,
      abs_le.1 hy, hfar.le⟩
    have hfr : ∀ z, P (Int.fract b + z) = P (b + z) := fun z => by
      rw [show Int.fract b + z = b + z - (⌊b⌋ : ℤ) * 1 by rw [Int.fract]; ring,
        hPp.sub_int_mul_eq]
    have hb0 : P (Int.fract b) = P b := by simpa using hfr 0
    rw [hfr, hb0] at hb'
    have hcl : ∀ t, ‖R t - P t‖ ≤ δ * B := IsTimed.norm_curve_smoothedMax_sub_le hδ0
    have key : P (b + y) - P b =
        s • w b + (u • (R b - P b) - u • (R (b + y) - P (b + y))) := by
      linear_combination (norm := module) e
    have hn : ∀ t, ‖u • (R t - P t)‖ ≤ δ * B := fun t => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hcl t)
    rw [key] at hb'
    have hsw : ‖s • w b‖ ≤ s * C := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (hCw b) hs0.le
    have hb₁ := hn b
    have hb₂ := hn (b + y)
    have hle : d ≤ s * C + 2 * (δ * B) := by
      linarith [norm_add_le (s • w b) (u • (R b - P b) - u • (R (b + y) - P (b + y))),
        norm_sub_le (u • (R b - P b)) (u • (R (b + y) - P (b + y)))]
    have hB4 : 0 < 4 * (B + 1) := by linarith
    have hC4 : 0 < 4 * (C + 1) := by linarith
    have h2 : δ * (4 * (B + 1)) < d := by
      have := hδ1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hB4] at this
    have h3 : s * (4 * (C + 1)) ≤ d := by rwa [le_div_iff₀ hC4] at hs1
    nlinarith

/-- The field along a rounded polygon winds as often as the quarter turns add up to. -/
theorem hasLogShift_smoothed {δ : ℝ} (hδ : 0 < δ) {ρ : ℝ} (hδρ : δ ≤ ρ) (hρm : 2 * ρ < 1 / m)
    (hT : ∀ j < m, ∀ (n : ℤ) (x a : ℝ), |x| ≤ 1 / m → a ∈ Icc (0 : ℝ) 1 → (ρ ≤ x → a = 1) →
      (x ≤ -ρ → a = 0) →
      spokeCoord m W q k (cornerVelocity m p j a) (n + (uniformTime m j + x)) ∈ slitPlane)
    {γ : ℝ → Space} (hγ : IsShadowImmersed γ)
    (hγp : γ = curve m p (uniformTime m) (smoothedMax δ)) :
    HasLogShift (fun t => shadowNormalCoord (deriv γ t) (spokeField m W t)) k := by
  have hexp : HasLogShift (fun t => exp (turnAngle m q k t * I)) k :=
    ⟨fun t => turnAngle m q k t * I,
      (continuous_ofReal.comp (h.continuous_turnAngle hp.pos)).mul continuous_const,
      fun _ => rfl, fun t => by
        simp only [turnAngle, curve_periodic _ t]
        push_cast
        ring⟩
  have := hexp.mul_slitPlane (g := fun t => spokeCoord m W q k (deriv γ t) t)
    ((h.continuous_spokeCoord hp.pos).comp (hγ.contDiff_deriv.continuous.prodMk continuous_id))
    (fun t => by
      show spokeCoord m W q k (deriv γ (t + 1)) (t + 1) = spokeCoord m W q k (deriv γ t) t
      rw [hγ.periodic_deriv]
      exact_mod_cast spokeCoord_add_int (deriv γ t) t 1)
    fun t => ?_
  · simpa [spokeCoord, mul_assoc, ← exp_add, neg_mul, neg_add_cancel] using this
  obtain ⟨j, n, x, a, hj, ht, hx, ha, h1, h2, hd⟩ :=
    (isTimed_uniformTime hp.pos hp.closed).exists_hasDerivAt_smoothed hδ (by linarith) t
  rw [hγp, hd.deriv, ht]
  exact hT j hj n x a hx ha (fun h' => h1 (by linarith)) fun h' => h2 (by linarith)

/-- For all short spokes the shifted polygon misses the polygon. When a small rounding of the
polygon is a component of a link with a diagram, their linking number is the sum of the signs of
the crossings of that component with itself plus the whole turns of the spokes. -/
theorem exists_loopLinking_pushOff : ∃ δ₁ > (0 : ℝ), ∃ s₁ > (0 : ℝ),
    (∀ s ∈ Ioc 0 s₁, ∀ a b, curve m p (uniformTime m) (max · 0) a ≠
      curve m (fun j => p j + s • W j) (uniformTime m) (max · 0) b) ∧
    ∀ δ ∈ Ioo 0 δ₁, ∀ (L : Link) (D : LinkDiagram) (V : D.Visits L) (i : Fin L.numComponents),
      L.curve i = curve m p (uniformTime m) (smoothedMax δ) → ∀ s ∈ Ioc 0 s₁,
        loopLinking (curve m p (uniformTime m) (max · 0))
            (curve m (fun j => p j + s • W j) (uniformTime m) (max · 0)) =
          (∑ c, if (V.strand (c, true)).1 = i ∧ (V.strand (c, false)).1 = i then D.sign c else 0)
            + k := by
  obtain ⟨ρ, hρ, hρm, hT⟩ := h.exists_margin hp.pos
  obtain ⟨δ₁, hδ₁, s₁, hs₁, hne⟩ := h.exists_forall_ne_pushOff hp hρ hρm hT
  have hshift : ∀ s, curve m (fun j => p j + s • W j) (uniformTime m) (max · 0) =
      fun t => curve m p (uniformTime m) (max · 0) t + s • spokeField m W t := fun s =>
    funext fun t => curve_add_smul_spoke _ s t
  simp only [hshift]
  refine ⟨min δ₁ ρ, lt_min hδ₁ hρ, s₁, hs₁, fun s hs a b => ?_, fun δ hδ L D V i hL s hs => ?_⟩
  · simpa using hne (δ₁ / 2) ⟨by linarith, by linarith⟩ 0 (left_mem_Icc.2 zero_le_one) s hs a b
  have hδ' : δ ∈ Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  set P := curve m p (uniformTime m) (max · 0)
  set w := spokeField m W
  set γ := L.curve i
  have hγ : IsShadowImmersed γ := Link.isShadowImmersed V.generic.immersed i
  obtain ⟨t₀, ht₀⟩ := V.generic.exists_simple_parameter i
  have hK : HasPushOffLinking γ (blackboardField γ) _ :=
    (L.blackboard V.generic.immersed).hasPushOffLinking_framingNumber i
  rw [V.framingNumber_blackboard i] at hK
  have hwc := h.continuous_spokeField hp.pos
  have hwp : Periodic w 1 := curve_periodic _
  have hPc := (isTimed_uniformTime hp.pos hp.closed).continuous_curve
  have hPp : Periodic P 1 := curve_periodic _
  have hev := hγ.eventually_loopLinking_pushOff (fun s t e => (L.eq_imp i i s t e).2) (t₀ := t₀)
    (fun s e0 e1 => ht₀ s (Prod.ext e0 e1)) hK hwc hwp
    (h.hasLogShift_smoothed hp hδ.1 (hδ.2.le.trans (min_le_right _ _)) hρm hT hγ hL)
  obtain ⟨ε, hε, hεs⟩ := (hev.and (Ioc_mem_nhdsGT hs₁)).exists
  rw [← hε]
  trans loopLinking γ fun t => γ t + s • w t
  · let Γ : ℝ → ℝ → Space := fun u t => (1 - u) • P t + u • γ t
    have hΓc : Continuous (uncurry Γ) := ((continuous_const.sub continuous_fst).smul
      (hPc.comp continuous_snd)).add (continuous_fst.smul ((L.smooth i).continuous.comp
        continuous_snd))
    have hΓp : ∀ u, Periodic (Γ u) 1 := fun u t => by simp [Γ, hPp t, γ, L.periodic i t]
    have := loopLinking_eq_of_homotopy (Γ := Γ) (Δ := fun u t => Γ u t + s • w t) hΓc
      (hΓc.add ((hwc.comp continuous_snd).const_smul s)) hΓp
      (fun u t => by simp [hΓp u t, hwp t])
      fun u hu a b => by simpa [Γ, hL, γ] using hne δ hδ' u hu s hs a b
    simpa [Γ] using this
  · let σ : ℝ → ℝ := fun u => (1 - u) * s + u * ε
    have := loopLinking_eq_of_homotopy (Γ := fun _ => γ) (Δ := fun u t => γ t + σ u • w t)
      ((L.smooth i).continuous.comp continuous_snd)
      (((L.smooth i).continuous.comp continuous_snd).add
        ((show Continuous fun z : ℝ × ℝ => σ z.1 by fun_prop).smul (hwc.comp continuous_snd)))
      (fun _ => L.periodic i) (fun u t => by simp [hwp t, γ, L.periodic i t]) fun u hu a b => by
        have hσ : σ u ∈ Ioc 0 s₁ := by
          refine ⟨?_, by nlinarith [hu.1, hu.2, hs.2, hεs.2]⟩
          rcases hu.1.eq_or_lt with rfl | hu0
          · simpa [σ] using hs.1
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) hs.1.le)
              (mul_pos hu0 hεs.1)
        simpa [hL, γ] using hne δ hδ' 1 (right_mem_Icc.2 zero_le_one) (σ u) hσ a b
    simpa [σ] using this

end IsTurnedSpokes

end Canon.Polygon
