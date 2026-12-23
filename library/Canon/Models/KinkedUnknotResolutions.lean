import Canon.Models.KinkedUnknotCircles

noncomputable section

namespace KinkedUnknotModel

open Set Real Khovanov

/-- `±1` as a real number.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def kSgn (b : Bool) : ℝ := if b then 1 else -1

/-- `(±1)² = 1`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kSgn_mul_self (b : Bool) : kSgn b * kSgn b = 1 := by cases b <;> norm_num [kSgn]

/-- `(±1)² = 1`, as a square.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kSgn_sq (b : Bool) : kSgn b ^ 2 = 1 := by rw [pow_two, kSgn_mul_self]

/-- The closed disc `x² + y² ≤ 369/625` about the crossing of the kink.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def kinkDisc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 369 / 625}

/-- The disc as the preimage of a closed ball of `ℂ`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDisc_eq : kinkDisc = Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹'
    Metric.closedBall 0 √(369 / 625) := by
  ext p
  simp only [kinkDisc, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rw [show (Complex.equivRealProdCLM.toHomeomorph.symm p) = (p.1 : ℂ) + p.2 * Complex.I from
    Complex.equivRealProdCLM_symm_apply p, Real.le_sqrt (norm_nonneg _) (by norm_num),
    Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The interior of the disc is the open disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem mem_interior_kinkDisc {p : ℝ × ℝ} :
    p ∈ interior kinkDisc ↔ p.1 ^ 2 + p.2 ^ 2 < 369 / 625 := by
  rw [kinkDisc_eq, ← Homeomorph.preimage_interior, interior_closedBall _ (by positivity)]
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [show (Complex.equivRealProdCLM.toHomeomorph.symm p) = (p.1 : ℂ) + p.2 * Complex.I from
    Complex.equivRealProdCLM_symm_apply p, Real.lt_sqrt (norm_nonneg _),
    Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The rim of the disc is the circle.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem mem_frontier_kinkDisc {p : ℝ × ℝ} :
    p ∈ frontier kinkDisc ↔ p.1 ^ 2 + p.2 ^ 2 = 369 / 625 := by
  rw [kinkDisc_eq, ← Homeomorph.preimage_frontier, frontier_closedBall _ (by positivity)]
  simp only [mem_preimage, mem_sphere_iff_norm, sub_zero]
  rw [show (Complex.equivRealProdCLM.toHomeomorph.symm p) = (p.1 : ℂ) + p.2 * Complex.I from
    Complex.equivRealProdCLM_symm_apply p, ← Complex.normSq_add_mul_I, ← Complex.sq_norm]
  constructor <;> intro h
  · rw [h, sq_sqrt (by norm_num)]
  · rw [← h, sqrt_sq (norm_nonneg _)]

/-- The disc is a closed disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem isClosedDisc_kinkDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) kinkDisc := by
  set ρ := √(369 / 625 : ℝ)
  have hρ : 0 < ρ := by positivity
  let E : ℂ ≃ₜ ℝ × ℝ := (Homeomorph.smulOfNeZero ρ hρ.ne').trans
    Complex.equivRealProdCLM.toHomeomorph
  refine ⟨fun z => E z, E.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  ext p
  rw [kinkDisc_eq]
  simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right, mem_preimage]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [E, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_nonneg z]
  · intro hp
    refine ⟨ρ⁻¹ • Complex.equivRealProdCLM.toHomeomorph.symm p, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_le_iff₀ hρ, mul_one]
      exact hp
    · simp only [E, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, smul_smul,
        mul_inv_cancel₀ hρ.ne', one_smul, Homeomorph.apply_symm_apply]

/-- The points of the picture of the kink, by the angle.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem mem_kink_image {c : ℝ} {hc : c ≠ 0} {p : ℝ × ℝ} :
    p ∈ (kinkDiagram c hc).image ↔ ∃ θ, (sin θ * cos θ, sin θ) = p := by
  rw [mem_kinkDiagram_image]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨2 * π * t, rfl⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨θ / (2 * π), ?_⟩
    have h : 2 * π * (θ / (2 * π)) = θ := by field_simp
    simp only [kinkPt, h]

/-- `(sin θ cos θ)² + sin² θ = sin² θ (2 - sin² θ)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_sq (θ : ℝ) : (sin θ * cos θ) ^ 2 + sin θ ^ 2 = sin θ ^ 2 * (2 - sin θ ^ 2) := by
  rw [mul_pow, cos_sq']
  ring

/-- `sin² θ ≤ 1`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem sin_sq_le_one'' (θ : ℝ) : sin θ ^ 2 ≤ 1 := by
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]

/-- A point of the kink lies in the disc iff `sin² θ ≤ 9/25`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_mem_kinkDisc (θ : ℝ) :
    (sin θ * cos θ, sin θ) ∈ kinkDisc ↔ sin θ ^ 2 ≤ 9 / 25 := by
  show (sin θ * cos θ) ^ 2 + sin θ ^ 2 ≤ 369 / 625 ↔ _
  have := sin_sq_le_one'' θ
  rw [kink_sq]
  constructor <;> intro h <;> nlinarith

/-- A point of the kink lies in the open disc iff `sin² θ < 9/25`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_mem_interior (θ : ℝ) :
    (sin θ * cos θ, sin θ) ∈ interior kinkDisc ↔ sin θ ^ 2 < 9 / 25 := by
  rw [mem_interior_kinkDisc]
  have := sin_sq_le_one'' θ
  simp only
  rw [kink_sq]
  constructor <;> intro h <;> nlinarith

/-- A point of the kink lies on the rim iff `sin² θ = 9/25`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_mem_frontier (θ : ℝ) :
    (sin θ * cos θ, sin θ) ∈ frontier kinkDisc ↔ sin θ ^ 2 = 9 / 25 := by
  rw [mem_frontier_kinkDisc]
  have := sin_sq_le_one'' θ
  simp only
  rw [kink_sq]
  constructor <;> intro h
  · have : (sin θ ^ 2 - 9 / 25) * (sin θ ^ 2 - 41 / 25) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h' | h' <;> nlinarith
  · rw [h]; norm_num

/-- The points `(±r √(1 - r²), ±r)` lie on the kink.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_point_mem {c : ℝ} {hc : c ≠ 0} (b d : Bool) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (kSgn b * (r * √(1 - r ^ 2)), kSgn d * r) ∈ (kinkDiagram c hc).image := by
  rw [mem_kink_image]
  have hs := sin_arcsin (by linarith : -1 ≤ r) hr1
  have hcs := cos_arcsin r
  cases b <;> cases d
  · exact ⟨-arcsin r, by rw [sin_neg, cos_neg, hs, hcs]; ext <;> simp only [kSgn] <;> norm_num⟩
  · exact ⟨π - arcsin r, by
      rw [sin_pi_sub, cos_pi_sub, hs, hcs]; ext <;> simp only [kSgn] <;> norm_num⟩
  · exact ⟨arcsin r + π, by
      rw [sin_add_pi, cos_add_pi, hs, hcs]; ext <;> simp only [kSgn] <;> norm_num⟩
  · exact ⟨arcsin r, by rw [hs, hcs]; ext <;> simp only [kSgn] <;> norm_num⟩

/-- A sign read off a square root.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem eq_kSgn_mul {X Y : ℝ} (b : Bool) (hY : 0 ≤ Y) (hsq : X ^ 2 = Y ^ 2)
    (hX : 0 < kSgn b * X) : X = kSgn b * Y := by
  cases b <;> simp only [kSgn, Bool.false_eq_true, ↓reduceIte] at hX ⊢
  · have := (pow_left_inj₀ (by linarith : 0 ≤ -X) hY two_ne_zero).1 (by rw [neg_sq]; exact hsq)
    linarith
  · have := (pow_left_inj₀ hX.le hY two_ne_zero).1 (by simpa only [one_mul] using hsq)
    linarith

/-- The open quadrant of signs `(b, d)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def quadrant (bd : Bool × Bool) : Set (ℝ × ℝ) :=
  {p | 0 < kSgn bd.1 * p.1 ∧ 0 < kSgn bd.2 * p.2}

/-- The sign of a nonzero real, as a `kSgn`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kSgn_decide_pos {x : ℝ} (hx : x ≠ 0) : 0 < kSgn (decide (0 < x)) * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [decide_eq_false (by linarith : ¬ (0 < x))]
    simp only [kSgn, Bool.false_eq_true, ↓reduceIte]
    linarith
  · rw [decide_eq_true h]
    simp only [kSgn, ↓reduceIte]
    linarith

/-- The picture of the kink in the disc, less the crossing, has four components: one a quadrant.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_ncomp {c : ℝ} {hc : c ≠ 0} :
    CurveDiagram.ncomp (((kinkDiagram c hc).image ∩ kinkDisc) \ {((0 : ℝ), (0 : ℝ))}) = 4 := by
  rw [ncomp_eq_of_open_cover quadrant]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  · intro bd
    exact (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  · rintro ⟨b, d⟩ ⟨b', d'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨h1, h2⟩ ⟨h3, h4⟩
    cases b <;> cases b' <;> cases d <;> cases d' <;>
      simp only [kSgn, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        at h1 h2 h3 h4 hne <;>
      linarith
  · rintro p ⟨⟨hp, hK⟩, h0⟩
    obtain ⟨θ, rfl⟩ := mem_kink_image.1 hp
    rw [kink_mem_kinkDisc] at hK
    have hs : sin θ ≠ 0 := fun h => h0 (by simp only [h, zero_mul, mem_singleton_iff])
    have hcs : cos θ ≠ 0 := fun h => by nlinarith [sin_sq_add_cos_sq θ]
    exact mem_iUnion.2 ⟨(decide (0 < sin θ * cos θ), decide (0 < sin θ)),
      kSgn_decide_pos (mul_ne_zero hs hcs), kSgn_decide_pos hs⟩
  · rintro ⟨b, d⟩
    have hI : IsConnected (Ioc (0 : ℝ) (3 / 5)) := isConnected_Ioc (by norm_num)
    convert hI.image (fun r => (kSgn b * (r * √(1 - r ^ 2)), kSgn d * r))
      (by fun_prop) using 1
    ext p
    constructor
    · rintro ⟨⟨⟨hp, hK⟩, h0⟩, hq1, hq2⟩
      obtain ⟨θ, rfl⟩ := mem_kink_image.1 hp
      rw [kink_mem_kinkDisc] at hK
      simp only at hq1 hq2
      refine ⟨kSgn d * sin θ, ⟨hq2, ?_⟩, ?_⟩
      · nlinarith [kSgn_mul_self d]
      · have hr : (kSgn d * sin θ) ^ 2 = sin θ ^ 2 := by
          rw [mul_pow, kSgn_sq, one_mul]
        have h1 : 1 - (kSgn d * sin θ) ^ 2 = cos θ ^ 2 := by rw [hr, cos_sq']
        refine Prod.ext ?_ ?_
        · simp only
          rw [eq_comm]
          refine eq_kSgn_mul b (mul_nonneg hq2.le (sqrt_nonneg _)) ?_ hq1
          rw [mul_pow, mul_pow, sq_sqrt (by rw [h1]; positivity), h1, hr]
        · simp only
          rw [← mul_assoc, kSgn_mul_self, one_mul]
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      have hsq : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith)
      have hsq2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt (by nlinarith)
      refine ⟨⟨⟨kink_point_mem b d hr0.le (by linarith), ?_⟩, ?_⟩, ?_, ?_⟩
      · show (kSgn b * (r * √(1 - r ^ 2))) ^ 2 + (kSgn d * r) ^ 2 ≤ 369 / 625
        rw [mul_pow, kSgn_sq, one_mul, mul_pow, hsq2, mul_pow, kSgn_sq, one_mul]
        have h9 : r ^ 2 ≤ 9 / 25 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 h9) (by nlinarith : (0 : ℝ) ≤ 41 / 25 - r ^ 2)]
      · intro h
        have h2 := congrArg Prod.snd (mem_singleton_iff.1 h)
        simp only at h2
        cases d <;> simp only [kSgn, Bool.false_eq_true, ↓reduceIte] at h2 <;> linarith
      · show 0 < kSgn b * (kSgn b * (r * √(1 - r ^ 2)))
        rw [← mul_assoc, kSgn_mul_self, one_mul]
        positivity
      · show 0 < kSgn d * (kSgn d * r)
        rw [← mul_assoc, kSgn_mul_self, one_mul]
        exact hr0

/-- `√(1 - (3/5)²) = 4/5`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem sqrt_sixteen' : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- The kink meets the rim of the disc in the four points `(±12/25, ±3/5)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_rim {c : ℝ} {hc : c ≠ 0} : (kinkDiagram c hc).image ∩ frontier kinkDisc =
    {(12 / 25, 3 / 5), (-(12 / 25), 3 / 5), (12 / 25, -(3 / 5)), (-(12 / 25), -(3 / 5))} := by
  ext p
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hF⟩
    obtain ⟨θ, rfl⟩ := mem_kink_image.1 hp
    rw [kink_mem_frontier] at hF
    have hcs : cos θ ^ 2 = 16 / 25 := by rw [cos_sq']; linarith
    have hs' : (sin θ - 3 / 5) * (sin θ + 3 / 5) = 0 := by nlinarith
    have hc' : (cos θ - 4 / 5) * (cos θ + 4 / 5) = 0 := by nlinarith
    have e1 : sin θ = 3 / 5 ∨ sin θ = -(3 / 5) := by
      rcases mul_eq_zero.1 hs' with h | h
      · left; linarith
      · right; linarith
    have e2 : cos θ = 4 / 5 ∨ cos θ = -(4 / 5) := by
      rcases mul_eq_zero.1 hc' with h | h
      · left; linarith
      · right; linarith
    rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · have key : ∀ b d : Bool,
        (kSgn b * (12 / 25), kSgn d * (3 / 5)) ∈ (kinkDiagram c hc).image ∩ frontier kinkDisc :=
      fun b d => by
        have h := kink_point_mem (hc := hc) b d (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)
        rw [sqrt_sixteen', show (3 / 5 : ℝ) * (4 / 5) = 12 / 25 by norm_num] at h
        refine ⟨h, mem_frontier_kinkDisc.2 ?_⟩
        simp only [mul_pow, kSgn_sq, one_mul]
        norm_num
    rintro (rfl | rfl | rfl | rfl)
    · simpa only [mem_inter_iff, kSgn, ↓reduceIte, one_mul] using key true true
    · simpa only [mem_inter_iff, kSgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] using
        key false true
    · simpa only [mem_inter_iff, kSgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] using
        key true false
    · simpa only [mem_inter_iff, kSgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] using
        key false false

/-- The kink meets the rim of the disc in four points.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_rim_ncard {c : ℝ} {hc : c ≠ 0} :
    ((kinkDiagram c hc).image ∩ frontier kinkDisc).ncard = 4 := by
  rw [kink_rim, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
  · simp only [ne_eq, Prod.mk.injEq]; norm_num
  · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]; norm_num
  · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]; norm_num

/-- The angle `arcsin (3/5)` at which a leg of the kink leaves the disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def exitAngle : ℝ := arcsin (3 / 5)

/-- `sin (arcsin (3/5)) = 3/5`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem sin_exitAngle : sin exitAngle = 3 / 5 := sin_arcsin (by norm_num) (by norm_num)

/-- `cos (arcsin (3/5)) = 4/5`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem cos_exitAngle : cos exitAngle = 4 / 5 := by
  rw [exitAngle, cos_arcsin, sqrt_sixteen']

/-- The exit angle is positive.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exitAngle_pos : 0 < exitAngle := arcsin_pos.2 (by norm_num)

/-- The parameter time a leg of the kink takes to leave the disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def exitTime : ℝ := exitAngle / (2 * π)

/-- `2π · exitTime = exitAngle`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem two_pi_exitTime : 2 * π * exitTime = exitAngle := by
  rw [exitTime]; field_simp

/-- The exit time is positive.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exitTime_pos : 0 < exitTime := div_pos exitAngle_pos (by positivity)

/-- A leg of the kink from a parameter over the crossing leaves the disc at the exit time.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_legExit {c : ℝ} {hc : c ≠ 0} (p : ℝ) (hp : sin (2 * π * p) = 0) (e : SignType)
    (he : e = 1 ∨ e = -1) :
    (kinkDiagram c hc).LegExit kinkDisc (0 : Fin 1) p e (kinkPt (p + e * exitTime)) := by
  have hcs : cos (2 * π * p) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (2 * π * p)]
  have key : ∀ u, sin (2 * π * (p + e * u)) ^ 2 = sin (2 * π * u) ^ 2 := fun u => by
    rcases he with rfl | rfl
    · rw [SignType.coe_one, one_mul, mul_add, sin_add, hp, zero_mul, zero_add, mul_pow, hcs,
        one_mul]
    · rw [SignType.coe_neg_one, neg_one_mul, ← sub_eq_add_neg, mul_sub, sin_sub, hp, zero_mul,
        zero_sub, neg_sq, mul_pow, hcs, one_mul]
  refine ⟨exitTime, exitTime_pos, rfl, ?_, fun δ hδ => ?_⟩
  · show (sin (2 * π * (p + e * exitTime)) * cos (2 * π * (p + e * exitTime)),
      sin (2 * π * (p + e * exitTime))) ∉ interior kinkDisc
    rw [kink_mem_interior, key, two_pi_exitTime, sin_exitAngle]
    norm_num
  · show (sin (2 * π * (p + e * δ)) * cos (2 * π * (p + e * δ)),
      sin (2 * π * (p + e * δ))) ∈ interior kinkDisc
    rw [kink_mem_interior, key]
    have h0 : 0 < 2 * π * δ := by nlinarith [pi_pos, hδ.1]
    have h1 : 2 * π * δ < exitAngle := by
      rw [← two_pi_exitTime]; nlinarith [pi_pos, hδ.2]
    have hs0 : 0 < sin (2 * π * δ) :=
      sin_pos_of_pos_of_lt_pi h0
        (h1.trans_le ((arcsin_le_pi_div_two _).trans (by linarith [pi_pos])))
    have hs1 : sin (2 * π * δ) < 3 / 5 := by
      rw [← sin_exitAngle]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (arcsin_le_pi_div_two _) h1
    nlinarith

/-- The forward exit of the leg at `0`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exit_zero_one : kinkPt (0 + ((1 : SignType) : ℝ) * exitTime) = (12 / 25, 3 / 5) := by
  simp only [kinkPt, SignType.coe_one, one_mul, zero_add, two_pi_exitTime, sin_exitAngle,
    cos_exitAngle]
  norm_num

/-- The backward exit of the leg at `0`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exit_zero_neg :
    kinkPt (0 + ((-1 : SignType) : ℝ) * exitTime) = (-(12 / 25), -(3 / 5)) := by
  simp only [kinkPt, SignType.coe_neg_one, neg_one_mul, zero_add, mul_neg, two_pi_exitTime,
    sin_neg, cos_neg, sin_exitAngle, cos_exitAngle]
  norm_num

/-- The forward exit of the leg at `1/2`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exit_half_one :
    kinkPt (1 / 2 + ((1 : SignType) : ℝ) * exitTime) = (12 / 25, -(3 / 5)) := by
  have h : 2 * π * (1 / 2 + ((1 : SignType) : ℝ) * exitTime) = exitAngle + π := by
    rw [SignType.coe_one, one_mul, mul_add, two_pi_exitTime]; ring
  simp only [kinkPt, h, sin_add_pi, cos_add_pi, sin_exitAngle, cos_exitAngle]
  norm_num

/-- The backward exit of the leg at `1/2`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exit_half_neg :
    kinkPt (1 / 2 + ((-1 : SignType) : ℝ) * exitTime) = (-(12 / 25), 3 / 5) := by
  have h : 2 * π * (1 / 2 + ((-1 : SignType) : ℝ) * exitTime) = π - exitAngle := by
    rw [SignType.coe_neg_one, neg_one_mul, mul_add, mul_neg, two_pi_exitTime]; ring
  simp only [kinkPt, h, sin_pi_sub, cos_pi_sub, sin_exitAngle, cos_exitAngle]
  norm_num

/-- A point of a straight segment, by coordinates.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem segment_apply_eq' (a b : ℝ × ℝ) (t : unitInterval) :
    Path.segment a b t = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  rfl

/-- A segment between two points of the box `|x| ≤ 12/25`, `|y| ≤ 3/5` lies in the disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem segment_mem_kinkDisc {a b : ℝ × ℝ} (ha : a.1 ^ 2 ≤ 144 / 625 ∧ a.2 ^ 2 ≤ 9 / 25)
    (hb : b.1 ^ 2 ≤ 144 / 625 ∧ b.2 ^ 2 ≤ 9 / 25) (t : unitInterval) :
    Path.segment a b t ∈ kinkDisc := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hm : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg ht0 (by linarith)
  have cvx : ∀ u v : ℝ, ((1 - t) * u + t * v) ^ 2 ≤ (1 - t) * u ^ 2 + t * v ^ 2 := fun u v => by
    nlinarith [mul_nonneg hm (sq_nonneg (u - v))]
  show ((Path.segment a b t).1) ^ 2 + ((Path.segment a b t).2) ^ 2 ≤ 369 / 625
  rw [segment_apply_eq']
  nlinarith [cvx a.1 b.1, cvx a.2 b.2]

/-- The exit angle is below `π/2`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exitAngle_lt : exitAngle < π / 2 :=
  lt_of_le_of_ne (arcsin_le_pi_div_two _) fun h => by
    have := cos_exitAngle
    rw [h, cos_pi_div_two] at this
    norm_num at this

/-- `|u| ≤ exitAngle` gives `sin² u ≤ 9/25`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem sin_sq_le_of_abs_le {u : ℝ} (hu : |u| ≤ exitAngle) : sin u ^ 2 ≤ 9 / 25 := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hle : exitAngle ≤ π / 2 := arcsin_le_pi_div_two _
  have h1 : sin u ≤ 3 / 5 := by
    rw [← sin_exitAngle]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hu2
  have h2 : -(3 / 5) ≤ sin u := by
    rw [← sin_exitAngle, ← sin_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hu1
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ sin u + 3 / 5)]

/-- `|u| < exitAngle` gives `sin² u < 9/25`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem sin_sq_lt_of_abs_lt {u : ℝ} (hu : |u| < exitAngle) : sin u ^ 2 < 9 / 25 := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  have hle : exitAngle ≤ π / 2 := arcsin_le_pi_div_two _
  have h1 : sin u < 3 / 5 := by
    rw [← sin_exitAngle]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle hu2
  have h2 : -(3 / 5) < sin u := by
    rw [← sin_exitAngle, ← sin_neg]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hu1
  nlinarith [mul_pos (sub_pos.2 h1) (by linarith : (0 : ℝ) < sin u + 3 / 5)]

/-- On the arc about `h`, the angle from `h` is at most the exit angle.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_arc_abs {h t : ℝ} (ht : t ∈ Icc (h - exitTime) (h + exitTime)) :
    |2 * π * (t - h)| ≤ exitAngle := by
  have h1 : 0 ≤ 2 * π * (t - h + exitTime) :=
    mul_nonneg (by positivity) (by linarith [ht.1])
  have h2 : 0 ≤ 2 * π * (h + exitTime - t) :=
    mul_nonneg (by positivity) (by linarith [ht.2])
  have e := two_pi_exitTime
  rw [abs_le]
  constructor <;> nlinarith

/-- Inside the arc about `h`, the angle from `h` is below the exit angle.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_arc_abs_lt {h t : ℝ} (ht : t ∈ Ioo (h - exitTime) (h + exitTime)) :
    |2 * π * (t - h)| < exitAngle := by
  have h1 : 0 < 2 * π * (t - h + exitTime) :=
    mul_pos (by positivity) (by linarith [ht.1])
  have h2 : 0 < 2 * π * (h + exitTime - t) :=
    mul_pos (by positivity) (by linarith [ht.2])
  have e := two_pi_exitTime
  rw [abs_lt]
  constructor <;> nlinarith

/-- The projected kink near a parameter `h` over the crossing, in the angle from `h`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkPt_arc {h : ℝ} (hh : sin (2 * π * h) = 0) (t : ℝ) :
    kinkPt t = (sin (2 * π * (t - h)) * cos (2 * π * (t - h)),
      cos (2 * π * h) * sin (2 * π * (t - h))) := by
  have e : 2 * π * t = 2 * π * h + 2 * π * (t - h) := by ring
  have hc : cos (2 * π * h) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (2 * π * h)]
  show (sin (2 * π * t) * cos (2 * π * t), sin (2 * π * t)) = _
  rw [e, sin_add, cos_add, hh, Prod.mk.injEq]
  constructor
  · linear_combination (sin (2 * π * (t - h)) * cos (2 * π * (t - h))) * hc
  · ring

/-- `sin² 2πt = sin² 2π(t - h)` for `h` over the crossing.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_sin_sq {h : ℝ} (hh : sin (2 * π * h) = 0) (t : ℝ) :
    sin (2 * π * t) ^ 2 = sin (2 * π * (t - h)) ^ 2 := by
  have hc : cos (2 * π * h) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (2 * π * h)]
  have e : 2 * π * t = 2 * π * h + 2 * π * (t - h) := by ring
  rw [e, sin_add, hh, zero_mul, zero_add, mul_pow, hc, one_mul]

/-- The arc about `h` lies in the picture and in the disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_arc_mem {c : ℝ} {hc : c ≠ 0} {h : ℝ} (hh : sin (2 * π * h) = 0) {t : ℝ}
    (ht : t ∈ Icc (h - exitTime) (h + exitTime)) :
    kinkPt t ∈ (kinkDiagram c hc).image ∩ kinkDisc := by
  refine ⟨mem_kinkDiagram_image.2 ⟨t, rfl⟩, ?_⟩
  show (sin (2 * π * t) * cos (2 * π * t), sin (2 * π * t)) ∈ kinkDisc
  rw [kink_mem_kinkDisc, kink_sin_sq hh]
  exact sin_sq_le_of_abs_le (kink_arc_abs ht)

/-- The inside of the arc about `h` lies in the open disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_arc_mem_interior {h : ℝ} (hh : sin (2 * π * h) = 0) {t : ℝ}
    (ht : t ∈ Ioo (h - exitTime) (h + exitTime)) : kinkPt t ∈ interior kinkDisc := by
  show (sin (2 * π * t) * cos (2 * π * t), sin (2 * π * t)) ∈ interior kinkDisc
  rw [kink_mem_interior, kink_sin_sq hh]
  exact sin_sq_lt_of_abs_lt (kink_arc_abs_lt ht)

/-- Every angle within the exit angle is reached on the arc about `h`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_arc_exists {h : ℝ} (hh : sin (2 * π * h) = 0) {u : ℝ} (hu : |u| ≤ exitAngle) :
    ∃ t ∈ Icc (h - exitTime) (h + exitTime),
      kinkPt t = (sin u * cos u, cos (2 * π * h) * sin u) := by
  obtain ⟨t, e⟩ : ∃ t, 2 * π * (t - h) = u :=
    ⟨h + u / (2 * π), by rw [add_sub_cancel_left]; field_simp⟩
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hT := two_pi_exitTime
  have h2 : (0 : ℝ) < 2 * π := by positivity
  refine ⟨t, ⟨le_of_mul_le_mul_left ?_ h2, le_of_mul_le_mul_left ?_ h2⟩, ?_⟩
  · nlinarith
  · nlinarith
  · rw [kinkPt_arc hh t, e]

/-- The projected kink is injective on the arc about `h`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_injOn_arc {h : ℝ} (hh : sin (2 * π * h) = 0) :
    InjOn kinkPt (Icc (h - exitTime) (h + exitTime)) := by
  intro s hs t ht hst
  have hst' : kinkPt s = kinkPt t := hst
  rw [kinkPt_arc hh s, kinkPt_arc hh t, Prod.mk.injEq] at hst'
  have h2 := hst'.2
  have hc : cos (2 * π * h) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (2 * π * h)]
  have h3 : sin (2 * π * (s - h)) = sin (2 * π * (t - h)) := by
    linear_combination cos (2 * π * h) * h2 -
      (sin (2 * π * (s - h)) - sin (2 * π * (t - h))) * hc
  have hmem : ∀ {r : ℝ}, r ∈ Icc (h - exitTime) (h + exitTime) →
      2 * π * (r - h) ∈ Icc (-(π / 2)) (π / 2) := fun hr => by
    obtain ⟨hr1, hr2⟩ := abs_le.1 (kink_arc_abs hr)
    exact ⟨by linarith [exitAngle_lt], by linarith [exitAngle_lt]⟩
  have h4 := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)
    (injOn_sin (hmem hs) (hmem ht) h3)
  linarith

/-- `sin 2π·0 = 0`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem sin_two_pi_zero : sin (2 * π * 0) = 0 := by rw [mul_zero, sin_zero]

/-- `sin 2π·(1/2) = 0`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem sin_two_pi_half : sin (2 * π * (1 / 2)) = 0 := by
  rw [show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi]

/-- The picture of the kink in the disc is its two arcs about `0` and `1/2`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_image_inter_kinkDisc {c : ℝ} {hc : c ≠ 0} : (kinkDiagram c hc).image ∩ kinkDisc =
    kinkPt '' Icc (0 - exitTime) (0 + exitTime) ∪
      kinkPt '' Icc (1 / 2 - exitTime) (1 / 2 + exitTime) := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro P ⟨hP, hK⟩
    obtain ⟨θ, rfl⟩ := mem_kink_image.1 hP
    rw [kink_mem_kinkDisc] at hK
    have hs1 : sin θ ≤ 3 / 5 := by nlinarith [sq_nonneg (sin θ - 3 / 5)]
    have hs2 : -(3 / 5) ≤ sin θ := by nlinarith [sq_nonneg (sin θ + 3 / 5)]
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = arcsin (sin θ) := ⟨_, rfl⟩
    have hsin : sin φ = sin θ := by
      rw [hφ]
      exact sin_arcsin (by linarith) (by linarith)
    have habs : |φ| ≤ exitAngle := by
      rw [abs_le, hφ]
      refine ⟨?_, monotone_arcsin hs1⟩
      rw [exitAngle, ← arcsin_neg]
      exact monotone_arcsin hs2
    have hsq : cos θ ^ 2 = cos φ ^ 2 := by
      have h1 := sin_sq_add_cos_sq θ
      have h2 := sin_sq_add_cos_sq φ
      rw [hsin] at h2
      linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hc' | hc'
    · left
      obtain ⟨t, ht, e⟩ := kink_arc_exists sin_two_pi_zero habs
      refine ⟨t, ht, ?_⟩
      rw [e, mul_zero, cos_zero, one_mul, hsin, hc']
    · right
      have habs' : |-φ| ≤ exitAngle := by rwa [abs_neg]
      obtain ⟨t, ht, e⟩ := kink_arc_exists sin_two_pi_half habs'
      refine ⟨t, ht, ?_⟩
      rw [e, show 2 * π * (1 / 2 : ℝ) = π by ring, cos_pi, sin_neg, cos_neg, hc', hsin,
        Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact kink_arc_mem sin_two_pi_zero ht
  · rintro _ ⟨t, ht, rfl⟩
    exact kink_arc_mem sin_two_pi_half ht

/-- The two arcs meet only at the crossing.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_arcs_inter :
    kinkPt '' Icc (0 - exitTime) (0 + exitTime) ∩
      kinkPt '' Icc (1 / 2 - exitTime) (1 / 2 + exitTime) = {((0 : ℝ), (0 : ℝ))} := by
  have z0 : kinkPt 0 = (0, 0) := (kinkPt_eq_zero_iff 0).2 sin_two_pi_zero
  have z1 : kinkPt (1 / 2) = (0, 0) := (kinkPt_eq_zero_iff (1 / 2)).2 sin_two_pi_half
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, ?_, z0⟩, ⟨1 / 2, ?_, z1⟩⟩)
  · rintro P ⟨⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
    rw [kinkPt_arc sin_two_pi_half t, kinkPt_arc sin_two_pi_zero s,
      show 2 * π * (1 / 2 : ℝ) = π by ring, cos_pi, mul_zero, cos_zero, Prod.mk.injEq] at hts
    obtain ⟨e1, e2⟩ := hts
    obtain ⟨hu1, hu2⟩ := abs_le.1 (kink_arc_abs hs)
    obtain ⟨hv1, hv2⟩ := abs_le.1 (kink_arc_abs ht)
    have hcu : 0 < cos (2 * π * (s - 0)) :=
      cos_pos_of_mem_Ioo ⟨by linarith [exitAngle_lt], by linarith [exitAngle_lt]⟩
    have hcv : 0 < cos (2 * π * (t - 1 / 2)) :=
      cos_pos_of_mem_Ioo ⟨by linarith [exitAngle_lt], by linarith [exitAngle_lt]⟩
    have hprod : sin (2 * π * (s - 0)) *
        (cos (2 * π * (s - 0)) + cos (2 * π * (t - 1 / 2))) = 0 := by
      linear_combination -e1 - cos (2 * π * (t - 1 / 2)) * e2
    have hsu : sin (2 * π * (s - 0)) = 0 := by
      rcases mul_eq_zero.1 hprod with h | h
      · exact h
      · linarith
    rw [mem_singleton_iff, kinkPt_arc sin_two_pi_zero s, hsu]
    simp only [zero_mul, mul_zero]
  · exact ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩
  · exact ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩

/-- The four ends of the two arcs are the four points of the kink on the rim.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_rim_ends {c : ℝ} {hc : c ≠ 0} : (kinkDiagram c hc).image ∩ frontier kinkDisc =
    {kinkPt (0 - exitTime), kinkPt (0 + exitTime), kinkPt (1 / 2 - exitTime),
      kinkPt (1 / 2 + exitTime)} := by
  have e1 : kinkPt (0 - exitTime) = (-(12 / 25), -(3 / 5)) := by
    have h := exit_zero_neg
    rw [SignType.coe_neg_one, neg_one_mul, ← sub_eq_add_neg] at h
    exact h
  have e2 : kinkPt (0 + exitTime) = (12 / 25, 3 / 5) := by
    have h := exit_zero_one
    rw [SignType.coe_one, one_mul] at h
    exact h
  have e3 : kinkPt (1 / 2 - exitTime) = (-(12 / 25), 3 / 5) := by
    have h := exit_half_neg
    rw [SignType.coe_neg_one, neg_one_mul, ← sub_eq_add_neg] at h
    exact h
  have e4 : kinkPt (1 / 2 + exitTime) = (12 / 25, -(3 / 5)) := by
    have h := exit_half_one
    rw [SignType.coe_one, one_mul] at h
    exact h
  rw [kink_rim, e1, e2, e3, e4]
  ext P
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- A point of a chord of the disc that lies on the rim is one of the two ends of the chord.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem segment_frontier {a b : ℝ × ℝ} (ha : a ∈ frontier kinkDisc) (hb : b ∈ frontier kinkDisc)
    (t : unitInterval) (ht : Path.segment a b t ∈ frontier kinkDisc) :
    Path.segment a b t = a ∨ Path.segment a b t = b := by
  rw [mem_frontier_kinkDisc] at ha hb ht
  rw [segment_apply_eq'] at ht ⊢
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have key : (t : ℝ) * (1 - t) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) = 0 := by
    simp only at ht
    nlinarith
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left
      rw [h]
      ext <;> simp
    · right
      have : (t : ℝ) = 1 := by linarith
      rw [this]
      ext <;> simp
  · have e1 : a.1 = b.1 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    have e2 : a.2 = b.2 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    left
    ext
    · simp only
      rw [← e1]
      ring
    · simp only
      rw [← e2]
      ring

/-- A smoothing in the disc by chords gives a resolution: keep the picture off the disc.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exists_isResolution_of_smoothing {c : ℝ} {hc : c ≠ 0} {L : Finset (ℝ × ℝ)}
    (hL : ↑L ⊆ (kinkDiagram c hc).crossings) {b : Bool} (hb : ((0 : ℝ), (0 : ℝ)) ∈ L ↔ b = true)
    {C₀ : Set (ℝ × ℝ)} (hsub : C₀ ⊆ kinkDisc)
    (hS : (kinkDiagram c hc).IsSmoothingAt (0, 0) b kinkDisc C₀)
    (hrim : (kinkDiagram c hc).image ∩ frontier kinkDisc ⊆ C₀)
    (hbd : C₀ \ interior kinkDisc ⊆ (kinkDiagram c hc).image) :
    ∃ C, (kinkDiagram c hc).IsResolution L C := by
  have hKc : IsClosed kinkDisc := isClosed_le (by fun_prop) continuous_const
  refine ⟨((kinkDiagram c hc).image \ interior kinkDisc) ∪ C₀, hL, fun _ => kinkDisc, ?_, ?_, ?_⟩
  · rw [kinkDiagram_crossings]
    exact pairwiseDisjoint_singleton _ _
  · rw [kinkDiagram_crossings, biUnion_singleton]
    ext P
    constructor
    · rintro ⟨hP | hP, hPi⟩
      · exact hP
      · exact ⟨hbd ⟨hP, hPi⟩, hPi⟩
    · rintro ⟨hP, hPi⟩
      exact ⟨Or.inl ⟨hP, hPi⟩, hPi⟩
  · intro x hx
    rw [kinkDiagram_crossings, mem_singleton_iff] at hx
    subst hx
    rw [show ∀ d : Decidable (((0 : ℝ), (0 : ℝ)) ∈ L), @decide _ d = b from fun d => by
      cases b <;> simpa using hb]
    obtain ⟨h1, h2, h3, h4, h5, i, p, j, q, hx, y, z, γ, hγ, hd, hCK, rest⟩ := hS
    refine ⟨h1, h2, h3, h4, h5, i, p, j, q, hx, y, z, γ, hγ, hd, ?_, rest⟩
    rw [← hCK, inter_eq_left.2 hsub]
    ext P
    constructor
    · rintro ⟨⟨hP, hPi⟩ | hP, hPK⟩
      · exact hrim ⟨hP, hKc.frontier_eq ▸ ⟨hPK, hPi⟩⟩
      · exact hP
    · intro hP
      exact ⟨Or.inr hP, hsub hP⟩

/-- The kink with `0 < c` (over at `t = 0`, a negative crossing) has both smoothings at its crossing
in the disc: two chords joining its four exits, vertical for `b = false`, horizontal for `b = true`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_isSmoothingAt_of_pos {c : ℝ} (hc : 0 < c) (b : Bool) :
    ∃ C₀, C₀ ⊆ kinkDisc ∧ (kinkDiagram c hc.ne').IsSmoothingAt (0, 0) b kinkDisc C₀ ∧
      (kinkDiagram c hc.ne').image ∩ frontier kinkDisc ⊆ C₀ ∧
      C₀ \ interior kinkDisc ⊆ (kinkDiagram c hc.ne').image := by
  let y : SignType → ℝ × ℝ := fun e => ((e : ℝ) * (12 / 25), (e : ℝ) * (3 / 5))
  let z : SignType → ℝ × ℝ := fun e => if b then (-(e : ℝ) * (12 / 25), (e : ℝ) * (3 / 5))
    else ((e : ℝ) * (12 / 25), -(e : ℝ) * (3 / 5))
  let γ : ∀ e, Path (y e) (z e) := fun e => Path.segment (y e) (z e)
  have hbox : ∀ e : SignType, e = 1 ∨ e = -1 →
      ((y e).1 ^ 2 ≤ 144 / 625 ∧ (y e).2 ^ 2 ≤ 9 / 25) ∧
      ((z e).1 ^ 2 ≤ 144 / 625 ∧ (z e).2 ^ 2 ≤ 9 / 25) := by
    rintro e (rfl | rfl) <;> cases b <;>
      simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte] <;>
      norm_num
  have hsub : range (γ 1) ∪ range (γ (-1)) ⊆ kinkDisc := union_subset
    (range_subset_iff.2 (segment_mem_kinkDisc (hbox 1 (Or.inl rfl)).1 (hbox 1 (Or.inl rfl)).2))
    (range_subset_iff.2 (segment_mem_kinkDisc (hbox (-1) (Or.inr rfl)).1
      (hbox (-1) (Or.inr rfl)).2))
  have hfr : ∀ e : SignType, e = 1 ∨ e = -1 → y e ∈ frontier kinkDisc ∧ z e ∈ frontier kinkDisc :=
    by
    rintro e (rfl | rfl) <;> cases b <;>
      simp only [mem_frontier_kinkDisc, y, z, SignType.coe_one, SignType.coe_neg_one,
        Bool.false_eq_true, ↓reduceIte] <;> norm_num
  have hrimy : ∀ e : SignType, e = 1 ∨ e = -1 →
      y e ∈ (kinkDiagram c hc.ne').image ∧ z e ∈ (kinkDiagram c hc.ne').image := by
    intro e he
    have hr : ∀ P ∈ ({(12 / 25, 3 / 5), (-(12 / 25), 3 / 5), (12 / 25, -(3 / 5)),
        (-(12 / 25), -(3 / 5))} : Set (ℝ × ℝ)), P ∈ (kinkDiagram c hc.ne').image := fun P hP => by
      rw [← kink_rim] at hP
      exact hP.1
    rcases he with rfl | rfl <;> cases b <;> refine ⟨hr _ ?_, hr _ ?_⟩ <;>
      simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte,
        mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] <;> norm_num
  refine ⟨range (γ 1) ∪ range (γ (-1)), hsub, ⟨isClosedDisc_kinkDisc,
    mem_interior_kinkDisc.2 (by norm_num), ?_, kink_rim_ncard, kink_ncomp, (0 : Fin 1), 0,
    (0 : Fin 1), 1 / 2, kinkDiagram_isCrossing_of_pos hc, y, z, γ, ?_, ?_, inter_eq_left.2 hsub,
    0 - exitTime, 0 + exitTime, 1 / 2 - exitTime, 1 / 2 + exitTime,
    ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩,
    ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩,
    kink_image_inter_kinkDisc, kink_injOn_arc sin_two_pi_zero, kink_injOn_arc sin_two_pi_half,
    fun t ht => kink_arc_mem_interior sin_two_pi_zero ht,
    fun t ht => kink_arc_mem_interior sin_two_pi_half ht, kink_arcs_inter, kink_rim_ends⟩, ?_, ?_⟩
  · rw [kinkDiagram_crossings]
    exact inter_eq_left.2 (singleton_subset_iff.2
      (show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 369 / 625 by norm_num))
  · intro e he
    rw [kinkDiagram_crossingSign (kinkDiagram_isCrossing_of_pos hc), sign_pos hc]
    simp only [mem_insert_iff, mem_singleton_iff] at he
    refine ⟨?_, ?_, Path.segment_injective_of_ne ?_⟩
    · rcases he with rfl | rfl
      · have h := kink_legExit (hc := hc.ne') 0 sin_two_pi_zero 1 (Or.inl rfl)
        rwa [exit_zero_one, show (12 / 25, 3 / 5) = y 1 by
          simp only [y, SignType.coe_one, one_mul]] at h
      · have h := kink_legExit (hc := hc.ne') 0 sin_two_pi_zero (-1) (Or.inr rfl)
        rwa [exit_zero_neg, show (-(12 / 25), -(3 / 5)) = y (-1) by
          simp only [y, SignType.coe_neg_one, neg_one_mul]] at h
    · rcases he with rfl | rfl <;> cases b
      · have h := kink_legExit (hc := hc.ne') (1 / 2) sin_two_pi_half 1 (Or.inl rfl)
        rwa [exit_half_one, show (12 / 25, -(3 / 5)) = z 1 by
          simp only [z, SignType.coe_one, one_mul, neg_mul, Bool.false_eq_true,
            ↓reduceIte]] at h
      · have h := kink_legExit (hc := hc.ne') (1 / 2) sin_two_pi_half (-1) (Or.inr rfl)
        rwa [exit_half_neg, show (-(12 / 25), 3 / 5) = z 1 by
          simp only [z, SignType.coe_one, one_mul, neg_mul, ↓reduceIte]] at h
      · have h := kink_legExit (hc := hc.ne') (1 / 2) sin_two_pi_half (-1) (Or.inr rfl)
        rwa [exit_half_neg, show (-(12 / 25), 3 / 5) = z (-1) by
          simp only [z, SignType.coe_neg_one, one_mul, neg_mul, neg_neg, Bool.false_eq_true,
            ↓reduceIte]] at h
      · have h := kink_legExit (hc := hc.ne') (1 / 2) sin_two_pi_half 1 (Or.inl rfl)
        rwa [exit_half_one, show (12 / 25, -(3 / 5)) = z (-1) by
          simp only [z, SignType.coe_neg_one, one_mul, neg_mul, neg_neg, ↓reduceIte]] at h
    · rcases he with rfl | rfl <;> cases b <;>
        simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte,
          ne_eq, Prod.mk.injEq] <;> norm_num
  · rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    rw [segment_apply_eq', segment_apply_eq'] at hu
    have h1 := congrArg Prod.fst hu
    have h2 := congrArg Prod.snd hu
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    cases b <;>
      simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte]
        at h1 h2 <;> nlinarith
  · rw [kink_rim]
    have m1 : y 1 ∈ range (γ 1) := ⟨0, (γ 1).source⟩
    have m2 : y (-1) ∈ range (γ (-1)) := ⟨0, (γ (-1)).source⟩
    have m3 : z 1 ∈ range (γ 1) := ⟨1, (γ 1).target⟩
    have m4 : z (-1) ∈ range (γ (-1)) := ⟨1, (γ (-1)).target⟩
    rintro P (rfl | rfl | rfl | rfl)
    · exact Or.inl (by simpa [y] using m1)
    · cases b
      · exact Or.inr (by simpa [z] using m4)
      · exact Or.inl (by simpa [z] using m3)
    · cases b
      · exact Or.inl (by simpa [z] using m3)
      · exact Or.inr (by simpa [z] using m4)
    · exact Or.inr (by simpa [y] using m2)
  · rintro P ⟨hP | hP, hPi⟩
    · obtain ⟨t, rfl⟩ := hP
      have hK := hsub (Or.inl ⟨t, rfl⟩ : γ 1 t ∈ range (γ 1) ∪ range (γ (-1)))
      have hKc : IsClosed kinkDisc := isClosed_le (by fun_prop) continuous_const
      have hF : γ 1 t ∈ frontier kinkDisc := hKc.frontier_eq ▸ ⟨hK, hPi⟩
      rcases segment_frontier (hfr 1 (Or.inl rfl)).1 (hfr 1 (Or.inl rfl)).2 t hF with h | h
      · rw [show (γ 1) t = y 1 from h]
        exact (hrimy 1 (Or.inl rfl)).1
      · rw [show (γ 1) t = z 1 from h]
        exact (hrimy 1 (Or.inl rfl)).2
    · obtain ⟨t, rfl⟩ := hP
      have hK := hsub (Or.inr ⟨t, rfl⟩ : γ (-1) t ∈ range (γ 1) ∪ range (γ (-1)))
      have hKc : IsClosed kinkDisc := isClosed_le (by fun_prop) continuous_const
      have hF : γ (-1) t ∈ frontier kinkDisc := hKc.frontier_eq ▸ ⟨hK, hPi⟩
      rcases segment_frontier (hfr (-1) (Or.inr rfl)).1 (hfr (-1) (Or.inr rfl)).2 t hF with
        h | h
      · rw [show (γ (-1)) t = y (-1) from h]
        exact (hrimy (-1) (Or.inr rfl)).1
      · rw [show (γ (-1)) t = z (-1) from h]
        exact (hrimy (-1) (Or.inr rfl)).2

/-- The kink with `c < 0` (over at `t = 1/2`, a positive crossing) has both smoothings at its
crossing in the disc: two chords joining its four exits, vertical for `b = true`, horizontal for
`b = false`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_isSmoothingAt_of_neg {c : ℝ} (hc : c < 0) (b : Bool) :
    ∃ C₀, C₀ ⊆ kinkDisc ∧ (kinkDiagram c hc.ne).IsSmoothingAt (0, 0) b kinkDisc C₀ ∧
      (kinkDiagram c hc.ne).image ∩ frontier kinkDisc ⊆ C₀ ∧
      C₀ \ interior kinkDisc ⊆ (kinkDiagram c hc.ne).image := by
  let y : SignType → ℝ × ℝ := fun e => ((e : ℝ) * (12 / 25), -(e : ℝ) * (3 / 5))
  let z : SignType → ℝ × ℝ := fun e => if b then ((e : ℝ) * (12 / 25), (e : ℝ) * (3 / 5))
    else (-(e : ℝ) * (12 / 25), -(e : ℝ) * (3 / 5))
  let γ : ∀ e, Path (y e) (z e) := fun e => Path.segment (y e) (z e)
  have hbox : ∀ e : SignType, e = 1 ∨ e = -1 →
      ((y e).1 ^ 2 ≤ 144 / 625 ∧ (y e).2 ^ 2 ≤ 9 / 25) ∧
      ((z e).1 ^ 2 ≤ 144 / 625 ∧ (z e).2 ^ 2 ≤ 9 / 25) := by
    rintro e (rfl | rfl) <;> cases b <;>
      simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte] <;>
      norm_num
  have hsub : range (γ 1) ∪ range (γ (-1)) ⊆ kinkDisc := union_subset
    (range_subset_iff.2 (segment_mem_kinkDisc (hbox 1 (Or.inl rfl)).1 (hbox 1 (Or.inl rfl)).2))
    (range_subset_iff.2 (segment_mem_kinkDisc (hbox (-1) (Or.inr rfl)).1
      (hbox (-1) (Or.inr rfl)).2))
  have hfr : ∀ e : SignType, e = 1 ∨ e = -1 → y e ∈ frontier kinkDisc ∧ z e ∈ frontier kinkDisc :=
    by
    rintro e (rfl | rfl) <;> cases b <;>
      simp only [mem_frontier_kinkDisc, y, z, SignType.coe_one, SignType.coe_neg_one,
        Bool.false_eq_true, ↓reduceIte] <;> norm_num
  have hrimy : ∀ e : SignType, e = 1 ∨ e = -1 →
      y e ∈ (kinkDiagram c hc.ne).image ∧ z e ∈ (kinkDiagram c hc.ne).image := by
    intro e he
    have hr : ∀ P ∈ ({(12 / 25, 3 / 5), (-(12 / 25), 3 / 5), (12 / 25, -(3 / 5)),
        (-(12 / 25), -(3 / 5))} : Set (ℝ × ℝ)), P ∈ (kinkDiagram c hc.ne).image := fun P hP => by
      rw [← kink_rim] at hP
      exact hP.1
    rcases he with rfl | rfl <;> cases b <;> refine ⟨hr _ ?_, hr _ ?_⟩ <;>
      simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte,
        mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] <;> norm_num
  have himg : (kinkDiagram c hc.ne).image ∩ kinkDisc =
      kinkPt '' Icc (1 / 2 - exitTime) (1 / 2 + exitTime) ∪
        kinkPt '' Icc (0 - exitTime) (0 + exitTime) := by
    rw [kink_image_inter_kinkDisc, union_comm]
  have harcs : kinkPt '' Icc (1 / 2 - exitTime) (1 / 2 + exitTime) ∩
      kinkPt '' Icc (0 - exitTime) (0 + exitTime) = {((0 : ℝ), (0 : ℝ))} := by
    rw [inter_comm, kink_arcs_inter]
  have hends : (kinkDiagram c hc.ne).image ∩ frontier kinkDisc =
      {kinkPt (1 / 2 - exitTime), kinkPt (1 / 2 + exitTime), kinkPt (0 - exitTime),
        kinkPt (0 + exitTime)} := by
    rw [kink_rim_ends]
    ext P
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  refine ⟨range (γ 1) ∪ range (γ (-1)), hsub, ⟨isClosedDisc_kinkDisc,
    mem_interior_kinkDisc.2 (by norm_num), ?_, kink_rim_ncard, kink_ncomp, (0 : Fin 1), 1 / 2,
    (0 : Fin 1), 0, kinkDiagram_isCrossing_of_neg hc, y, z, γ, ?_, ?_, inter_eq_left.2 hsub,
    1 / 2 - exitTime, 1 / 2 + exitTime, 0 - exitTime, 0 + exitTime,
    ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩,
    ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩,
    himg, kink_injOn_arc sin_two_pi_half, kink_injOn_arc sin_two_pi_zero,
    fun t ht => kink_arc_mem_interior sin_two_pi_half ht,
    fun t ht => kink_arc_mem_interior sin_two_pi_zero ht, harcs, hends⟩, ?_, ?_⟩
  · rw [kinkDiagram_crossings]
    exact inter_eq_left.2 (singleton_subset_iff.2
      (show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 369 / 625 by norm_num))
  · intro e he
    rw [kinkDiagram_crossingSign (kinkDiagram_isCrossing_of_neg hc), sign_neg hc, neg_neg]
    simp only [mem_insert_iff, mem_singleton_iff] at he
    refine ⟨?_, ?_, Path.segment_injective_of_ne ?_⟩
    · rcases he with rfl | rfl
      · have h := kink_legExit (hc := hc.ne) (1 / 2) sin_two_pi_half 1 (Or.inl rfl)
        rwa [exit_half_one, show (12 / 25, -(3 / 5)) = y 1 by norm_num [y]] at h
      · have h := kink_legExit (hc := hc.ne) (1 / 2) sin_two_pi_half (-1) (Or.inr rfl)
        rwa [exit_half_neg, show (-(12 / 25), 3 / 5) = y (-1) by norm_num [y]] at h
    · rcases he with rfl | rfl <;> cases b
      · have h := kink_legExit (hc := hc.ne) 0 sin_two_pi_zero (-1) (Or.inr rfl)
        rwa [exit_zero_neg, show (-(12 / 25), -(3 / 5)) = z 1 by norm_num [z]] at h
      · have h := kink_legExit (hc := hc.ne) 0 sin_two_pi_zero 1 (Or.inl rfl)
        rwa [exit_zero_one, show (12 / 25, 3 / 5) = z 1 by norm_num [z]] at h
      · have h := kink_legExit (hc := hc.ne) 0 sin_two_pi_zero 1 (Or.inl rfl)
        rwa [exit_zero_one, show (12 / 25, 3 / 5) = z (-1) by norm_num [z]] at h
      · have h := kink_legExit (hc := hc.ne) 0 sin_two_pi_zero (-1) (Or.inr rfl)
        rwa [exit_zero_neg, show (-(12 / 25), -(3 / 5)) = z (-1) by norm_num [z]] at h
    · rcases he with rfl | rfl <;> cases b <;>
        simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte,
          ne_eq, Prod.mk.injEq] <;> norm_num
  · rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    rw [segment_apply_eq', segment_apply_eq'] at hu
    have h1 := congrArg Prod.fst hu
    have h2 := congrArg Prod.snd hu
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    cases b <;>
      simp only [y, z, SignType.coe_one, SignType.coe_neg_one, Bool.false_eq_true, ↓reduceIte]
        at h1 h2 <;> nlinarith
  · rw [kink_rim]
    have m1 : y 1 ∈ range (γ 1) := ⟨0, (γ 1).source⟩
    have m2 : y (-1) ∈ range (γ (-1)) := ⟨0, (γ (-1)).source⟩
    have m3 : z 1 ∈ range (γ 1) := ⟨1, (γ 1).target⟩
    have m4 : z (-1) ∈ range (γ (-1)) := ⟨1, (γ (-1)).target⟩
    rintro P (rfl | rfl | rfl | rfl)
    · cases b
      · exact Or.inr (by simpa [z] using m4)
      · exact Or.inl (by simpa [z] using m3)
    · exact Or.inr (by simpa [y] using m2)
    · exact Or.inl (by simpa [y] using m1)
    · cases b
      · exact Or.inl (by simpa [z] using m3)
      · exact Or.inr (by simpa [z] using m4)
  · rintro P ⟨hP | hP, hPi⟩
    · obtain ⟨t, rfl⟩ := hP
      have hK := hsub (Or.inl ⟨t, rfl⟩ : γ 1 t ∈ range (γ 1) ∪ range (γ (-1)))
      have hKc : IsClosed kinkDisc := isClosed_le (by fun_prop) continuous_const
      have hF : γ 1 t ∈ frontier kinkDisc := hKc.frontier_eq ▸ ⟨hK, hPi⟩
      rcases segment_frontier (hfr 1 (Or.inl rfl)).1 (hfr 1 (Or.inl rfl)).2 t hF with h | h
      · rw [show (γ 1) t = y 1 from h]
        exact (hrimy 1 (Or.inl rfl)).1
      · rw [show (γ 1) t = z 1 from h]
        exact (hrimy 1 (Or.inl rfl)).2
    · obtain ⟨t, rfl⟩ := hP
      have hK := hsub (Or.inr ⟨t, rfl⟩ : γ (-1) t ∈ range (γ 1) ∪ range (γ (-1)))
      have hKc : IsClosed kinkDisc := isClosed_le (by fun_prop) continuous_const
      have hF : γ (-1) t ∈ frontier kinkDisc := hKc.frontier_eq ▸ ⟨hK, hPi⟩
      rcases segment_frontier (hfr (-1) (Or.inr rfl)).1 (hfr (-1) (Or.inr rfl)).2 t hF with
        h | h
      · rw [show (γ (-1)) t = y (-1) from h]
        exact (hrimy (-1) (Or.inr rfl)).1
      · rw [show (γ (-1)) t = z (-1) from h]
        exact (hrimy (-1) (Or.inr rfl)).2

/-- The circle count of a state of the kink, once a resolution of that state exists: `1` when
`(±1 for the state) · (-sign c) = 1`, else `2`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_numCircles {c : ℝ} {hc : c ≠ 0} {L : Finset (ℝ × ℝ)} {b : Bool}
    (hb : ((0 : ℝ), (0 : ℝ)) ∈ L ↔ b = true) (hex : ∃ C, (kinkDiagram c hc).IsResolution L C) :
    (kinkDiagram c hc).numCircles L =
      if (if b then (1 : SignType) else -1) * -SignType.sign c = 1 then 1 else 2 := by
  rw [PlaneDiagram.numCircles]
  obtain ⟨-, Kf, -, hdiff, hsm⟩ := Classical.epsilon_spec hex
  rw [kinkDiagram_crossings, biUnion_singleton] at hdiff
  have hs := hsm ((0 : ℝ), (0 : ℝ)) (by rw [kinkDiagram_crossings]; rfl)
  rw [show ∀ d : Decidable (((0 : ℝ), (0 : ℝ)) ∈ L), @decide _ d = b from fun d => by
    cases b <;> simpa using hb] at hs
  exact ncomp_of_isSmoothingAt hs hdiff

/-- Every state of the kink with `0 < c` has a resolution.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_exists_isResolution_of_pos {c : ℝ} (hc : 0 < c) {L : Finset (ℝ × ℝ)}
    (hL : ↑L ⊆ (kinkDiagram c hc.ne').crossings) :
    ∃ C, (kinkDiagram c hc.ne').IsResolution L C := by
  obtain ⟨C₀, h1, h2, h3, h4⟩ :=
    kinkDiagram_isSmoothingAt_of_pos hc (decide (((0 : ℝ), (0 : ℝ)) ∈ L))
  exact exists_isResolution_of_smoothing hL (by simp) h1 h2 h3 h4

/-- Every state of the kink with `c < 0` has a resolution.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_exists_isResolution_of_neg {c : ℝ} (hc : c < 0) {L : Finset (ℝ × ℝ)}
    (hL : ↑L ⊆ (kinkDiagram c hc.ne).crossings) :
    ∃ C, (kinkDiagram c hc.ne).IsResolution L C := by
  obtain ⟨C₀, h1, h2, h3, h4⟩ :=
    kinkDiagram_isSmoothingAt_of_neg hc (decide (((0 : ℝ), (0 : ℝ)) ∈ L))
  exact exists_isResolution_of_smoothing hL (by simp) h1 h2 h3 h4

/-- The circle counts of the negative kink, absolute: `1` circle in the state `∅` and `2` in the
state of its crossing.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem negKink_numCircles :
    negKink.numCircles ∅ = 1 ∧ negKink.numCircles {((0 : ℝ), (0 : ℝ))} = 2 := by
  have hL0 : ↑(∅ : Finset (ℝ × ℝ)) ⊆ negKink.crossings := by simp
  have hL1 : ↑({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ)) ⊆ negKink.crossings := by
    rw [negKink, kinkDiagram_crossings]
    simp
  constructor
  · rw [negKink, kinkDiagram_numCircles (b := false) (by simp)
      (kinkDiagram_exists_isResolution_of_pos one_pos hL0), sign_pos one_pos]
    rfl
  · rw [negKink, kinkDiagram_numCircles (b := true) (by simp)
      (kinkDiagram_exists_isResolution_of_pos one_pos hL1), sign_pos one_pos]
    rfl

/-- The circle counts of the positive kink, absolute: `2` circles in the state `∅` and `1` in the
state of its crossing.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem posKink_numCircles :
    posKink.numCircles ∅ = 2 ∧ posKink.numCircles {((0 : ℝ), (0 : ℝ))} = 1 := by
  have hn : (-1 : ℝ) < 0 := by norm_num
  have hL0 : ↑(∅ : Finset (ℝ × ℝ)) ⊆ posKink.crossings := by simp
  have hL1 : ↑({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ)) ⊆ posKink.crossings := by
    rw [posKink, kinkDiagram_crossings]
    simp
  constructor
  · rw [posKink, kinkDiagram_numCircles (b := false) (by simp)
      (kinkDiagram_exists_isResolution_of_neg hn hL0), sign_neg hn]
    rfl
  · rw [posKink, kinkDiagram_numCircles (b := true) (by simp)
      (kinkDiagram_exists_isResolution_of_neg hn hL1), sign_neg hn]
    rfl

/-- The Kauffman bracket of the positive kink, absolute: `⟨D⟩ = -A³ (-A² - A⁻²)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem posKink_kauffmanBracket : posKink.kauffmanBracket =
    -LaurentPolynomial.T 3 * (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) :=
  kauffmanBracket_of_counts_two_one _ _ posKink_numCircles.1 posKink_numCircles.2

/-- The Kauffman bracket of the negative kink, absolute: `⟨D⟩ = -A⁻³ (-A² - A⁻²)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem negKink_kauffmanBracket : negKink.kauffmanBracket =
    -LaurentPolynomial.T (-3) * (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) :=
  kauffmanBracket_of_counts_one_two _ _ negKink_numCircles.1 negKink_numCircles.2

end KinkedUnknotModel
