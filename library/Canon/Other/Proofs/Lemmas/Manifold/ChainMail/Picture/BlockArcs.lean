import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockSurface
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Strand

/-!
# The six arcs of the model of a block

The pictures of the rings round the edges of a tetrahedron, as smooth curves: each runs straight
in along a leg, turns from the place of its strand into the plane of the two legs, crosses there
and runs out along the other leg. A curve of directions, lifted to the surface of height `1/2`,
gives it.

## Main definitions

* `Canon.ChainMail.surfacePoint`: the point of height `1/2` in a direction;
* `Canon.ChainMail.middleDir`: the place of a strand in its leg while it turns;
* `Canon.ChainMail.coreArc`: the six arcs.

## Main results

* `Canon.ChainMail.contDiff_coreArc`, `Canon.ChainMail.coreArc_start`,
  `Canon.ChainMail.coreArc_finish`: the arcs are smooth and straight at their ends.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of height `1/2` in the direction of `X`. -/
def surfacePoint (X : E3) : E3 := (2 * blockGauge X)⁻¹ • X

/-- The share of the disc in the direction of an arc at the distance `s` along a leg. -/
def turnShare (s : ℝ) : ℝ := if s ≤ 1 / 2 then 0 else discShare (1 / s - 1 / 2)

/-- The turned middle of a side before it is pushed down, in the coordinates (towards the arc's
other leg, up): a side of a middle hole, the middle and the outer side of an outer hole, and the
side on top. -/
def middleTurn : Fin 4 → ℝ → ℝ × ℝ :=
  ![fun t => (1 / 2, t / 3),
    fun t => ((2 - t - t ^ 2) / 4, -(t * (5 - t) / 6)),
    fun t => ((2 - t + t ^ 2) / 4, t * (1 + t) / 6),
    fun t => (3 / 4 * t * (1 - t / 3), (1 - t / 2) * (1 - t / 3))]

/-- The middle pushed down. -/
def middleArm (c : Fin 4) (t : ℝ) : ℝ × ℝ :=
  ((middleTurn c t).1, (middleTurn c t).2 - 3 / 4 * t * planeLength (middleTurn c t))

/-- The place of a strand in its leg, as a unit vector, at the share `t` of the disc. -/
def middleDir (c : Fin 4) (t : ℝ) : ℝ × ℝ := (planeLength (middleArm c t))⁻¹ • middleArm c t

/-- The coordinate along the nearer leg, less the one it settles at. -/
def arcFall (τ : ℝ) : ℝ :=
  (1 - smoothTransition ((τ - 14 / 25) / (1 / 10))) *
    ((1 - smoothTransition ((τ - 17 / 50) / (1 / 10))) * (31 - 64 * τ) +
      smoothTransition ((τ - 17 / 50) / (1 / 10)) * (4 * (67 / 100 - τ)))

/-- The coordinates along the leg left and along the leg reached and the upright one of an arc
between neighbouring legs, by the kinds of its two ends. -/
def sideCoord (cL cR : Fin 4) (τ : ℝ) : ℝ × ℝ × ℝ :=
  (arcFall τ + (middleDir cR (turnShare (4 * τ - 2))).1,
    arcFall (1 - τ) + (middleDir cL (turnShare (2 - 4 * τ))).1,
    (middleDir cL (turnShare (2 - 4 * τ))).2 + (middleDir cR (turnShare (4 * τ - 2))).2)

/-- The directions of the six arcs of a positive block. -/
def arcVector : Fin 6 → ℝ → E3 :=
  ![fun τ => !₂[(sideCoord 0 2 τ).2.1, -(sideCoord 0 2 τ).1, (sideCoord 0 2 τ).2.2],
    fun τ => !₂[0, 64 * τ - 32, -1],
    fun τ => !₂[-(sideCoord 0 2 τ).2.1, -(sideCoord 0 2 τ).1, (sideCoord 0 2 τ).2.2],
    fun τ => !₂[-(sideCoord 1 0 τ).1, (sideCoord 1 0 τ).2.1, (sideCoord 1 0 τ).2.2],
    fun τ => !₂[(sideCoord 0 1 τ).2.1, (sideCoord 0 1 τ).1, (sideCoord 0 1 τ).2.2],
    fun τ => !₂[64 * τ - 32, (middleDir 3 (turnShare (2 - 4 * τ) + turnShare (4 * τ - 2))).1,
      (middleDir 3 (turnShare (2 - 4 * τ) + turnShare (4 * τ - 2))).2]]

/-- The arc of a positive block whose mirror image is an arc of a negative one. -/
def mirrorArc : Fin 6 → Fin 6 := ![2, 1, 0, 4, 3, 5]

/-- Whether that mirror image runs against the arc. -/
def mirrorReverse : Fin 6 → Bool := ![false, false, false, true, true, true]

/-- The six arcs of a block. -/
def coreArc (positive : Bool) (n : Fin 6) (τ : ℝ) : E3 :=
  if positive then surfacePoint (arcVector n τ)
  else mirrorPoint (surfacePoint (arcVector (mirrorArc n) (if mirrorReverse n then 1 - τ else τ)))

/-! ### The turn -/

lemma turnShare_mem (s : ℝ) : turnShare s ∈ Icc (0 : ℝ) 1 := by
  rw [turnShare]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact discShare_mem _

lemma discShare_eq_zero {g : ℝ} (h : 89 / 100 ≤ g) : discShare g = 0 := by
  rw [discShare, smoothTransition.one_of_one_le (by linarith), sub_self]

lemma discShare_eq_one {g : ℝ} (h : g ≤ 81 / 100) : discShare g = 1 := by
  rw [discShare, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero]

lemma turnShare_eq_zero {s : ℝ} (h : s ≤ 71 / 100) : turnShare s = 0 := by
  rw [turnShare]
  split_ifs with h'
  · rfl
  · refine discShare_eq_zero ?_
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    linarith

lemma turnShare_eq_one {s : ℝ} (h : 77 / 100 ≤ s) : turnShare s = 1 := by
  rw [turnShare, if_neg (by linarith)]
  refine discShare_eq_one ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith

lemma contDiff_turnShare : ContDiff ℝ ∞ turnShare := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s (71 / 100) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    exact turnShare_eq_zero hx.le
  · have hs : s ≠ 0 := by linarith
    have : ContDiffAt ℝ ∞ (fun x : ℝ => discShare (1 / x - 1 / 2)) s := by
      unfold discShare
      exact contDiffAt_const.sub (smoothTransition.contDiffAt.comp s
        ((((contDiffAt_const.div contDiffAt_id hs).sub contDiffAt_const).sub
          contDiffAt_const).div_const _))
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show (1 / 2 : ℝ) < s by linarith)] with x hx
    rw [turnShare, if_neg (not_le.2 hx)]

/-- The four turned middles are not zero and their pushed images point down, but for the one on
top. -/
lemma middle_props (c : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    middleTurn c t ≠ 0 ∧ middleArm c t ≠ 0 ∧ 0 ≤ (middleArm c t).1 ∧
      (c ≠ 3 → (middleArm c t).2 ≤ 0 ∧ (0 < t → (middleArm c t).2 < 0)) := by
  obtain ⟨t0, t1⟩ := ht
  have h0 : middleTurn c t ≠ 0 := by
    intro e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    fin_cases c <;> simp [middleTurn] at e1 e2 <;>
      first | nlinarith | skip
    all_goals rcases e2 with e2 | e2 <;> first | linarith | nlinarith
  have hl := planeLength_pos h0
  have hl1 := abs_fst_le_planeLength (middleTurn c t)
  have hl2 := abs_snd_le_planeLength (middleTurn c t)
  have hdown : c ≠ 3 → (middleArm c t).2 ≤ 0 ∧ (0 < t → (middleArm c t).2 < 0) := by
    intro hc
    have hk : ∃ k < 0, (middleArm c t).2 ≤ t * k := by
      fin_cases c <;> simp [middleArm, middleTurn] at hl hl1 hl2 hc ⊢
      · exact ⟨-(1 / 24), by norm_num, by nlinarith⟩
      · exact ⟨-(2 / 3), by norm_num, by nlinarith⟩
      · obtain ⟨-, h⟩ := abs_le.1 hl1
        refine ⟨(1 + t) / 6 - 3 / 16 * (2 - t + t ^ 2), ?_, by nlinarith⟩
        nlinarith [sq_nonneg (t - 17 / 18)]
    obtain ⟨k, hk, hle⟩ := hk
    exact ⟨hle.trans (mul_nonpos_of_nonneg_of_nonpos t0 hk.le),
      fun h => hle.trans_lt (mul_neg_of_pos_of_neg h hk)⟩
  have hfst : 0 ≤ (middleArm c t).1 := by
    fin_cases c <;> simp [middleArm, middleTurn] <;> nlinarith
  refine ⟨h0, fun e => ?_, hfst, hdown⟩
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [middleArm, Prod.fst_zero, Prod.snd_zero] at e1 e2
  have hu : planeLength (middleTurn c t) = |(middleTurn c t).2| := by
    rw [planeLength, e1]; simp [sqrt_sq_eq_abs]
  rw [hu] at e2
  rcases abs_choice (middleTurn c t).2 with h | h <;> rw [h] at e2 hu <;> nlinarith

lemma planeLength_middleDir (c : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    planeLength (middleDir c t) = 1 := by
  have h := planeLength_pos (middle_props c ht).2.1
  rw [middleDir, planeLength_smul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']

lemma middleDir_signs (c : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (middleDir c t).1 ∧ (c ≠ 3 → (middleDir c t).2 ≤ 0 ∧
      (0 < t → (middleDir c t).2 < 0)) := by
  obtain ⟨-, ha, h1, h2⟩ := middle_props c ht
  have h := inv_pos.2 (planeLength_pos ha)
  simp only [middleDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨mul_nonneg h.le h1, fun hc => ⟨mul_nonpos_of_nonneg_of_nonpos h.le (h2 hc).1,
    fun ht' => mul_neg_of_pos_of_neg h ((h2 hc).2 ht')⟩⟩

lemma contDiffAt_middleDir (c : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (middleDir c) t := by
  obtain ⟨hu, ha, -, -⟩ := middle_props c ht
  have hlen : ∀ {f : ℝ → ℝ × ℝ}, ContDiffAt ℝ ∞ f t → f t ≠ 0 →
      ContDiffAt ℝ ∞ (fun s => planeLength (f s)) t := fun {f} hf h0 => by
    refine ((hf.fst.pow 2).add (hf.snd.pow 2)).sqrt ?_
    have := planeLength_sq (f t)
    intro e
    rw [e] at this
    exact h0 (by
      by_contra h
      nlinarith [planeLength_pos h])
  have hT : ContDiff ℝ ∞ (middleTurn c) := by
    fin_cases c <;> simp [middleTurn] <;> fun_prop
  have hA : ContDiffAt ℝ ∞ (middleArm c) t :=
    hT.contDiffAt.fst.prodMk (hT.contDiffAt.snd.sub
      ((contDiffAt_const.mul contDiffAt_id).mul (hlen hT.contDiffAt hu)))
  exact ((hlen hA ha).inv (planeLength_pos ha).ne').smul hA

/-! ### Directions off the axes -/

lemma arcFall_eq_line {τ : ℝ} (h : τ ≤ 17 / 50) : arcFall τ = 31 - 64 * τ := by
  rw [arcFall, smoothTransition.zero_of_nonpos (x := (τ - 14 / 25) / (1 / 10))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma arcFall_eq_zero {τ : ℝ} (h : 33 / 50 ≤ τ) : arcFall τ = 0 := by
  rw [arcFall, smoothTransition.one_of_one_le (x := (τ - 14 / 25) / (1 / 10)) (by linarith),
    sub_self, zero_mul]

lemma arcFall_nonneg (τ : ℝ) : 0 ≤ arcFall τ := by
  rcases le_or_gt (33 / 50) τ with h | h
  · rw [arcFall_eq_zero h]
  rcases le_or_gt τ (17 / 50) with h' | h'
  · rw [arcFall_eq_line h']; linarith
  have a0 := smoothTransition.nonneg ((τ - 17 / 50) / (1 / 10))
  have a1 := smoothTransition.le_one ((τ - 17 / 50) / (1 / 10))
  refine mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) ?_
  rcases le_or_gt τ (44 / 100) with h'' | h''
  · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg a0 (by linarith))
  · rw [smoothTransition.one_of_one_le (by linarith)]
    linarith

lemma contDiff_arcFall : ContDiff ℝ ∞ arcFall :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))).mul
    (((contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop)).add
      ((smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))))

lemma middleDir_zero {c : Fin 4} (hc : c ≠ 3) : middleDir c 0 = (1, 0) := by
  have h : middleTurn c 0 = (1 / 2, 0) := by
    fin_cases c <;> simp [middleTurn] at hc ⊢ <;> norm_num
  have ha : middleArm c 0 = (1 / 2, 0) := by simp [middleArm, h]
  have hl : planeLength ((1 / 2, 0) : ℝ × ℝ) = 1 / 2 := by
    rw [planeLength, zero_pow two_ne_zero, add_zero, sqrt_sq (by norm_num)]
  rw [middleDir, ha, hl]
  norm_num

lemma middleDir_three_zero : middleDir 3 0 = (0, 1) := by
  have h : middleTurn 3 0 = (0, 1) := by simp [middleTurn]
  have ha : middleArm 3 0 = (0, 1) := by simp [middleArm, h]
  simp [middleDir, ha, planeLength]

/-- The coordinates of an arc between neighbours: on the equator in the middle, and positive
there. -/
lemma sideCoord_props {cL cR : Fin 4} (hL : cL ≠ 3) (hR : cR ≠ 3) (τ : ℝ) :
    0 ≤ (sideCoord cL cR τ).1 ∧ 0 ≤ (sideCoord cL cR τ).2.1 ∧ (sideCoord cL cR τ).2.2 ≤ 0 ∧
      ((sideCoord cL cR τ).2.2 = 0 →
        1 ≤ (sideCoord cL cR τ).1 ∧ 1 ≤ (sideCoord cL cR τ).2.1) := by
  obtain ⟨aL, bL⟩ := middleDir_signs cL (turnShare_mem (2 - 4 * τ))
  obtain ⟨aR, bR⟩ := middleDir_signs cR (turnShare_mem (4 * τ - 2))
  obtain ⟨bL, bL'⟩ := bL hL
  obtain ⟨bR, bR'⟩ := bR hR
  have f1 := arcFall_nonneg τ
  have f2 := arcFall_nonneg (1 - τ)
  refine ⟨add_nonneg f1 aR, add_nonneg f2 aL, add_nonpos bL bR, fun h => ?_⟩
  simp only [sideCoord] at h ⊢
  have hz : ∀ c : Fin 4, ∀ s, (middleDir c (turnShare s)).2 = 0 →
      (∀ h : 0 < turnShare s, (middleDir c (turnShare s)).2 < 0) → turnShare s = 0 :=
    fun c s e hneg => le_antisymm (not_lt.1 fun hpos => (hneg hpos).ne e) (turnShare_mem s).1
  have tL := hz cL _ (by linarith) bL'
  have tR := hz cR _ (by linarith) bR'
  rw [tL, middleDir_zero hL, tR, middleDir_zero hR]
  constructor <;> linarith

/-- No direction of an arc is along the axis of a leg. -/
lemma arcVector_off (n : Fin 6) (τ : ℝ) :
    0 < arcVector n τ 1 ^ 2 + arcVector n τ 2 ^ 2 ∧
      0 < arcVector n τ 0 ^ 2 + arcVector n τ 2 ^ 2 := by
  have key : ∀ x y z : ℝ, z ≤ 0 → (z = 0 → 1 ≤ x ∧ 1 ≤ y) →
      0 < y ^ 2 + z ^ 2 ∧ 0 < x ^ 2 + z ^ 2 := fun x y z hz h => by
    rcases hz.lt_or_eq with h' | h'
    · constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · obtain ⟨a, b⟩ := h h'
      constructor <;> nlinarith [sq_nonneg z]
  obtain ⟨-, -, z₁, w₁⟩ := sideCoord_props (show (0 : Fin 4) ≠ 3 by decide)
    (show (2 : Fin 4) ≠ 3 by decide) τ
  obtain ⟨-, -, z₂, w₂⟩ := sideCoord_props (show (1 : Fin 4) ≠ 3 by decide)
    (show (0 : Fin 4) ≠ 3 by decide) τ
  obtain ⟨-, -, z₃, w₃⟩ := sideCoord_props (show (0 : Fin 4) ≠ 3 by decide)
    (show (1 : Fin 4) ≠ 3 by decide) τ
  fin_cases n <;> simp [arcVector]
  · exact (key _ _ _ z₁ w₁).symm
  · positivity
  · exact (key _ _ _ z₁ w₁).symm
  · exact key _ _ _ z₂ w₂
  · exact (key _ _ _ z₃ w₃).symm
  · set T := turnShare (2 - 4 * τ) + turnShare (4 * τ - 2) with hT
    have hmem : T ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨a0, a1⟩ := turnShare_mem (2 - 4 * τ)
      obtain ⟨b0, b1⟩ := turnShare_mem (4 * τ - 2)
      rcases le_or_gt τ (1 / 2) with h | h
      · rw [hT, turnShare_eq_zero (s := 4 * τ - 2) (by linarith), add_zero]; exact ⟨a0, a1⟩
      · rw [hT, turnShare_eq_zero (s := 2 - 4 * τ) (by linarith), zero_add]; exact ⟨b0, b1⟩
    have hl := planeLength_sq (middleDir 3 T)
    rw [planeLength_middleDir 3 hmem] at hl
    refine ⟨by linarith, ?_⟩
    rcases eq_or_ne τ (1 / 2) with h | h
    · have : middleDir 3 T = (0, 1) := by
        rw [hT, h, turnShare_eq_zero (by norm_num), turnShare_eq_zero (by norm_num), add_zero,
          middleDir_three_zero]
      rw [this]
      nlinarith
    · have : 64 * τ - 32 ≠ 0 := fun e => h (by linarith)
      positivity

lemma blockGauge_arcVector_pos (n : Fin 6) (τ : ℝ) : 0 < blockGauge (arcVector n τ) := by
  obtain ⟨h1, h2⟩ := arcVector_off n τ
  refine div_pos (norm_pos_iff.2 fun e => ?_) (zero_lt_one.trans_le (one_le_blockShape h1 h2))
  rw [e] at h1
  simp at h1

lemma contDiff_arcVector (n : Fin 6) : ContDiff ℝ ∞ (arcVector n) := by
  have ht : ∀ {c : Fin 4} {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun τ => middleDir c (turnShare (f τ)) := fun {c f} hf =>
    contDiff_iff_contDiffAt.2 fun τ =>
      ContDiffAt.comp (f := fun τ => turnShare (f τ)) τ (contDiffAt_middleDir c (turnShare_mem _))
        (contDiff_turnShare.comp hf).contDiffAt
  have hside : ∀ cL cR, ContDiff ℝ ∞ (sideCoord cL cR) := fun cL cR =>
    (contDiff_arcFall.add (ht (by fun_prop)).fst).prodMk
      (((contDiff_arcFall.comp (by fun_prop)).add (ht (by fun_prop)).fst).prodMk
        ((ht (by fun_prop)).snd.add (ht (by fun_prop)).snd))
  have hu : ContDiff ℝ ∞ fun τ =>
      middleDir 3 (turnShare (2 - 4 * τ) + turnShare (4 * τ - 2)) := by
    refine contDiff_iff_contDiffAt.2 fun τ => ?_
    refine ContDiffAt.comp (f := fun τ => turnShare (2 - 4 * τ) + turnShare (4 * τ - 2)) τ
      (contDiffAt_middleDir 3 ?_) ((contDiff_turnShare.comp (by fun_prop)).add
        (contDiff_turnShare.comp (by fun_prop))).contDiffAt
    obtain ⟨a0, a1⟩ := turnShare_mem (2 - 4 * τ)
    obtain ⟨b0, b1⟩ := turnShare_mem (4 * τ - 2)
    rcases le_or_gt τ (1 / 2) with h | h
    · rw [turnShare_eq_zero (s := 4 * τ - 2) (by linarith), add_zero]; exact ⟨a0, a1⟩
    · rw [turnShare_eq_zero (s := 2 - 4 * τ) (by linarith), zero_add]; exact ⟨b0, b1⟩
  have hf : ∀ cL cR, ContDiff ℝ ∞ fun τ => (sideCoord cL cR τ).1 := fun cL cR => (hside cL cR).fst
  have hg : ∀ cL cR, ContDiff ℝ ∞ fun τ => (sideCoord cL cR τ).2.1 := fun cL cR =>
    (hside cL cR).snd.fst
  have hh : ∀ cL cR, ContDiff ℝ ∞ fun τ => (sideCoord cL cR τ).2.2 := fun cL cR =>
    (hside cL cR).snd.snd
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases n <;> fin_cases k <;> simp [arcVector] <;>
    first | fun_prop | exact hf _ _ | exact hg _ _ | exact hh _ _ | exact (hf _ _).neg |
      exact (hg _ _).neg | exact hu.fst | exact hu.snd

lemma contDiff_surfacePoint_arcVector (n : Fin 6) :
    ContDiff ℝ ∞ fun τ => surfacePoint (arcVector n τ) := by
  refine contDiff_iff_contDiffAt.2 fun τ => ?_
  have h := blockGauge_arcVector_pos n τ
  have hX : ContDiffAt ℝ ∞ (arcVector n) τ := (contDiff_arcVector n).contDiffAt
  exact ((contDiffAt_const.mul ((contDiffAt_blockGauge h).comp τ hX)).inv
    (by positivity)).smul hX

/-- The arcs are smooth. -/
theorem contDiff_coreArc (positive : Bool) (n : Fin 6) : ContDiff ℝ ∞ (coreArc positive n) := by
  cases positive
  · have hm : ContDiff ℝ ∞ mirrorPoint := by
      refine contDiff_euclidean.2 fun k => ?_
      fin_cases k <;> simp [mirrorPoint] <;> fun_prop
    show ContDiff ℝ ∞ fun τ => mirrorPoint _
    refine hm.comp ((contDiff_surfacePoint_arcVector (mirrorArc n)).comp ?_)
    split_ifs <;> fun_prop
  · exact contDiff_surfacePoint_arcVector n

/-! ### Straight ends -/

/-- Near the axis of a leg the gauge is eight times the distance from it. -/
lemma blockGauge_cylinder {x : E3} {a : Fin 3} (ha : a = 0 ∨ a = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ 2 + x a ^ 2 = ‖x‖ ^ 2) (hthin : 99 * ρ ^ 2 ≤ x a ^ 2) : blockGauge x = 8 * ρ := by
  have hn2 : 0 < ‖x‖ ^ 2 := by nlinarith
  have hn : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hs : √(ρ ^ 2 / ‖x‖ ^ 2) = ρ / ‖x‖ := by rw [← div_pow, sqrt_sq (by positivity)]
  have hsmall : ρ / ‖x‖ ≤ 1 / 10 := by
    rw [div_le_iff₀ hn]
    nlinarith
  have hb : legBulge (ρ ^ 2 / ‖x‖ ^ 2) = ‖x‖ / (8 * ρ) - 1 := by
    rw [legBulge, hs, legShare, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
    field_simp
    ring
  have hlarge : ∀ v, x a ^ 2 ≤ v → legBulge (v / ‖x‖ ^ 2) = 0 := fun v hv =>
    legBulge_of_large (by rw [le_div_iff₀ hn2]; nlinarith)
  have hQ : blockShape x = ‖x‖ / (8 * ρ) := by
    rcases ha with rfl | rfl
    · rw [blockShape, show x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2 by linarith, hb,
        hlarge _ (by nlinarith [sq_nonneg (x 2)])]
      ring
    · rw [blockShape, show x 0 ^ 2 + x 2 ^ 2 = ρ ^ 2 by linarith, hb,
        hlarge _ (by nlinarith [sq_nonneg (x 2)])]
      ring
  rw [blockGauge, hQ]
  field_simp

lemma middleDir_one : middleDir 0 1 = (-(16 * (strandDisc 0).1), 16 * (strandDisc 0).2) ∧
    middleDir 1 1 = (0, -1) ∧ middleDir 2 1 = middleDir 0 1 ∧ middleDir 3 1 = middleDir 0 1 := by
  have hu : middleTurn 0 1 = (1 / 2, 1 / 3) ∧ middleTurn 2 1 = (1 / 2, 1 / 3) ∧
      middleTurn 3 1 = (1 / 2, 1 / 3) ∧ middleTurn 1 1 = (0, -2 / 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [middleTurn] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · set l := planeLength ((-1 / 4 : ℝ), (1 / 6 : ℝ)) with hl
    set a : ℝ × ℝ := (-1 / 4, 1 / 6 - 3 / 4 * l) with ha
    have hd : strandDisc 0 = (1 / 16 : ℝ) • ((planeLength a)⁻¹ • a) := by
      have hg : faceGauge 0 (middleWeights 0 0 - middleWeights 0 1,
          2 / 3 * (2 * middleWeights 0 2 - middleWeights 0 0 - middleWeights 0 1)) = 1 / 2 := by
        simp [middleWeights, faceGauge, apexSign]; norm_num
      have hs : discShare 0 = 1 := discShare_eq_one (by norm_num)
      simp only [strandDisc, faceDisc, hg, cellDirection, cellArm, hs, cellTurn, ha, hl]
      ext <;> simp [middleWeights] <;> norm_num
    have hdouble : planeLength ((1 / 2 : ℝ), (1 / 3 : ℝ)) = 2 * l := by
      rw [hl, ← planeLength_smul zero_le_two]
      norm_num [planeLength]
    have hm : middleArm 0 1 = (-(2 * a.1), 2 * a.2) := by
      rw [middleArm, hu.1, hdouble, ha]
      ext <;> simp <;> ring
    have hlen : planeLength (middleArm 0 1) = 2 * planeLength a := by
      rw [hm, ← planeLength_smul zero_le_two]
      simp [planeLength]
    rw [middleDir, hlen, hm, hd]
    ext <;> simp <;> ring
  · have h₁ : planeLength ((0 : ℝ), (-2 / 3 : ℝ)) = 2 / 3 := by
      rw [planeLength, show (0 : ℝ) ^ 2 + (-2 / 3) ^ 2 = (2 / 3) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    have ha : middleArm 1 1 = (0, -7 / 6) := by
      rw [middleArm, hu.2.2.2, h₁]; norm_num
    have h₂ : planeLength ((0 : ℝ), (-7 / 6 : ℝ)) = 7 / 6 := by
      rw [planeLength, show (0 : ℝ) ^ 2 + (-7 / 6) ^ 2 = (7 / 6) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    rw [middleDir, ha, h₂]
    norm_num
  · simp only [middleDir, middleArm, hu.1, hu.2.1]
  · simp only [middleDir, middleArm, hu.1, hu.2.2.1]

/-- A direction that is far out along a leg is lifted to a straight line in it. -/
lemma surfacePoint_far {a : ℝ} (ha : 10 ≤ a) {p : ℝ × ℝ} (hp : planeLength p = 1) (k : Fin 4) :
    surfacePoint (axisPoint k a p.1 p.2) = axisPoint k (a / 16) (p.1 / 16) (p.2 / 16) := by
  have hl := planeLength_sq p
  rw [hp] at hl
  have hg : blockGauge (axisPoint k a p.1 p.2) = 8 * 1 := by
    refine blockGauge_cylinder (a := ![1, 0, 1, 0] k) ?_ one_pos ?_ ?_
    · fin_cases k <;> simp
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases k <;> simp [axisPoint, axisDirection] <;> linarith
    · fin_cases k <;> simp [axisPoint, axisDirection] <;> nlinarith
  rw [surfacePoint, hg]
  ext l
  fin_cases k <;> fin_cases l <;> simp [axisPoint, axisDirection] <;> ring

/-- The two ends of a positive arc. -/
lemma surfacePoint_arcVector_ends (n : Fin 6) (τ : ℝ) :
    (τ ≤ 1 / 4 → surfacePoint (arcVector n τ) = axisPoint (blockArcEnds n).1.1 (2 - 4 * τ)
      (strandDisc (blockArcEnds n).1.2).1 (strandDisc (blockArcEnds n).1.2).2) ∧
    (3 / 4 ≤ τ → surfacePoint (arcVector n τ) = axisPoint (blockArcEnds n).2.1 (4 * τ - 2)
      (strandDisc (blockArcEnds n).2.2).1 (strandDisc (blockArcEnds n).2.2).2) := by
  obtain ⟨e0, e1, e2, e3⟩ := middleDir_one
  obtain ⟨s1, -, s2, s2', -, s16⟩ := strandDisc_props
  have h1 : (strandDisc 1).2 = -(1 / 16) := by
    have := s16 1
    rw [s1] at this
    nlinarith [(strandDisc_props.2.2.2.2.1 1)]
  have far : ∀ (k : Fin 4) (m : Fin 3) (b : ℝ) (X : E3), 1 ≤ b →
      X = axisPoint k (16 * b) (16 * (strandDisc m).1) (16 * (strandDisc m).2) →
      surfacePoint X = axisPoint k b (strandDisc m).1 (strandDisc m).2 := by
    rintro k m b _ hb rfl
    have := surfacePoint_far (a := 16 * b) (by linarith)
      (p := (16 * (strandDisc m).1, 16 * (strandDisc m).2)) (by
        rw [planeLength, sqrt_eq_one]
        linear_combination (256 : ℝ) * s16 m) k
    simpa using this
  have hz : middleDir 0 0 = (1, 0) ∧ middleDir 1 0 = (1, 0) ∧ middleDir 2 0 = (1, 0) :=
    ⟨middleDir_zero (by decide), middleDir_zero (by decide), middleDir_zero (by decide)⟩
  constructor <;> intro hτ
  · refine far _ _ _ _ (by linarith) ?_
    have f := arcFall_eq_line (τ := τ) (by linarith)
    have f' := arcFall_eq_zero (τ := 1 - τ) (by linarith)
    have tl : turnShare (2 - 4 * τ) = 1 := turnShare_eq_one (by linarith)
    have tr : turnShare (4 * τ - 2) = 0 := turnShare_eq_zero (by linarith)
    ext l
    fin_cases n <;> fin_cases l <;>
      simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tl, tr, hz.1,
        hz.2.1, hz.2.2, e0, e1, e3, s1, s2, s2', h1] <;>
      ring
  · refine far _ _ _ _ (by linarith) ?_
    have f := arcFall_eq_zero (τ := τ) (by linarith)
    have f' := arcFall_eq_line (τ := 1 - τ) (by linarith)
    have tl : turnShare (2 - 4 * τ) = 0 := turnShare_eq_zero (by linarith)
    have tr : turnShare (4 * τ - 2) = 1 := turnShare_eq_one (by linarith)
    ext l
    fin_cases n <;> fin_cases l <;>
      simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tl, tr, hz.1,
        hz.2.1, e0, e1, e2, e3, s1, s2, s2', h1] <;>
      ring

/-- An arc starts straight along a leg. -/
theorem coreArc_start (positive : Bool) (n : Fin 6) {τ : ℝ} (h : τ ≤ 1 / 4) :
    coreArc positive n τ = axisPoint (blockArcEnds n).1.1 (2 - 4 * τ)
      (strandDisc (blockArcEnds n).1.2).1 (strandDisc (blockArcEnds n).1.2).2 := by
  cases positive
  swap; · exact (surfacePoint_arcVector_ends n τ).1 h
  obtain ⟨s1, -, s2, s2', -, -⟩ := strandDisc_props
  have a := (surfacePoint_arcVector_ends (mirrorArc n) τ).1 h
  have b := (surfacePoint_arcVector_ends (mirrorArc n) (1 - τ)).2 (by linarith)
  rw [coreArc, if_neg Bool.false_ne_true]
  rw [show 4 * (1 - τ) - 2 = 2 - 4 * τ by ring] at b
  ext l
  fin_cases n <;> simp [mirrorArc, mirrorReverse] at a b ⊢ <;> (first | rw [a] | rw [b]) <;>
    fin_cases l <;>
    simp [mirrorPoint, axisPoint, axisDirection, blockArcEnds, s1, s2, s2']

/-- An arc ends straight along a leg. -/
theorem coreArc_finish (positive : Bool) (n : Fin 6) {τ : ℝ} (h : 3 / 4 ≤ τ) :
    coreArc positive n τ = axisPoint (blockArcEnds n).2.1 (4 * τ - 2)
      (strandDisc (blockArcEnds n).2.2).1 (strandDisc (blockArcEnds n).2.2).2 := by
  cases positive
  swap; · exact (surfacePoint_arcVector_ends n τ).2 h
  obtain ⟨s1, -, s2, s2', -, -⟩ := strandDisc_props
  have a := (surfacePoint_arcVector_ends (mirrorArc n) τ).2 h
  have b := (surfacePoint_arcVector_ends (mirrorArc n) (1 - τ)).1 (by linarith)
  rw [coreArc, if_neg Bool.false_ne_true]
  rw [show 2 - 4 * (1 - τ) = 4 * τ - 2 by ring] at b
  ext l
  fin_cases n <;> simp [mirrorArc, mirrorReverse] at a b ⊢ <;> (first | rw [a] | rw [b]) <;>
    fin_cases l <;>
    simp [mirrorPoint, axisPoint, axisDirection, blockArcEnds, s1, s2, s2']

end Canon.ChainMail

end
