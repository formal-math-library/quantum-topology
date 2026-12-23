import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.BowlGraph
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The corner onto the bowl

The shift across the corner, read in the coordinates `(y, z, v)`: a bijection, the identity outside
a box away from the axis, a local diffeomorphism off the corner circle, carrying the corner onto the
bowl.

## Main definitions

* `Canon.DottedBirth.cornerMap R`: the map;
* `Canon.DottedBirth.corner R`: the corner.

## Main results

* `Canon.DottedBirth.cornerMap_mem_bowl_iff`: the corner goes onto the bowl;
* `Canon.DottedBirth.contDiffAt_cornerMap`, `Canon.DottedBirth.injective_fderiv_cornerMap`: it is
  smooth and immersive off the corner circle.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology Manifold

namespace Canon.DottedBirth

variable (R : ℝ)

/-- The amount by which a point is moved across the corner. -/
def cornerShift (p : Space) : ℝ := shift (bowlGraph R) (diagA R p) (diagB R p) p.2.1

/-- The shift in the coordinates `(y, z, v)`. -/
def cornerMap (p : Space) : Space :=
  (p.1 + cornerShift R p / 2, p.2.1, (1 - cornerShift R p / (2 * ‖p.2.2‖)) • p.2.2)

/-- The plateau up to the rim and the cylinder above it. -/
def corner : Set Space :=
  {p | p.2.1 = 0 ∧ (p.1 = -1 ∧ ‖p.2.2‖ ≤ rimRadius R ∨ ‖p.2.2‖ = rimRadius R ∧ -1 ≤ p.1)}

/-- The circle where the corner bends. -/
def cornerCircle : Set Space := {p | p.1 = -1 ∧ p.2.1 = 0 ∧ ‖p.2.2‖ = rimRadius R}

theorem mem_corner_iff (p : Space) :
    p ∈ corner R ↔ p.2.1 = 0 ∧ diagB R p = |diagA R p| := by
  refine and_congr_right fun _ => ?_
  simp only [diagA, diagB]
  constructor
  · rintro (⟨hy, hv⟩ | ⟨hv, hy⟩)
    · rw [hy, abs_of_nonpos (by linarith)]
      ring
    · rw [hv, abs_of_nonneg (by linarith)]
      ring
  · intro h
    rcases le_total 0 (p.1 + 1 + (‖p.2.2‖ - rimRadius R)) with ha | ha
    · rw [abs_of_nonneg ha] at h
      exact .inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos ha] at h
      exact .inl ⟨by linarith, by linarith⟩

variable {R}

theorem bowlGraph_le_six (hR : 0 < R) : ∀ a, |a| ≤ 6 → |bowlGraph R a| ≤ 6 := fun a =>
  (bowlGraph_bounds R hR a).2

/-- Points that move keep their distance from the axis. -/
theorem far_of_cornerShift_ne_zero (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) {p : Space}
    (h : cornerShift R p ≠ 0) : 1 < ‖p.2.2‖ ∧ 1 < ‖p.2.2‖ - cornerShift R p / 2 := by
  have hz := mt (shift_eq_zero (bowlGraph R) (a := diagA R p) (b := diagB R p) (z := p.2.1)) h
  simp only [not_or, not_le] at hz
  have hw : 0 ≤ shiftWidth := sqrt_nonneg _
  obtain ⟨ha, -⟩ := abs_lt.1 hz.1
  obtain ⟨-, hb⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq
    (show diagB R p ^ 2 < shiftWidth ^ 2 by nlinarith) hw)
  have hb' : diagB R p + cornerShift R p < shiftWidth := by
    have h0 : shift (bowlGraph R) (diagA R p) shiftWidth p.2.1 = 0 :=
      shift_eq_zero _ (.inr (by nlinarith))
    have := strictMono_add_shift (contDiff_bowlGraph R hR).continuous (bowlGraph_le_six hR)
      (diagA R p) p.2.1 hb
    simpa [h0, cornerShift] using this
  have := le_rimRadius R hR
  simp only [diagA] at ha
  simp only [diagB] at hb hb'
  constructor <;> linarith

theorem cornerMap_eq_self {p : Space} (h : cornerShift R p = 0) : cornerMap R p = p := by
  simp [cornerMap, h]

theorem norm_cornerMap (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) (p : Space) :
    ‖(cornerMap R p).2.2‖ = ‖p.2.2‖ - cornerShift R p / 2 := by
  rcases eq_or_ne (cornerShift R p) 0 with h | h
  · simp [cornerMap_eq_self h, h]
  obtain ⟨h1, h2⟩ := far_of_cornerShift_ne_zero hR hW h
  have e : (1 - cornerShift R p / (2 * ‖p.2.2‖)) =
      (‖p.2.2‖ - cornerShift R p / 2) / ‖p.2.2‖ := by field_simp
  rw [cornerMap, norm_smul, e, norm_div, norm_norm, div_mul_cancel₀ _ (by linarith),
    norm_of_nonneg (by linarith)]

theorem diag_cornerMap (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) (p : Space) :
    diagA R (cornerMap R p) = diagA R p ∧
      diagB R (cornerMap R p) = diagB R p + cornerShift R p := by
  simp only [diagA, diagB, norm_cornerMap hR hW p]
  simp only [cornerMap]
  constructor <;> ring

/-- The corner goes onto the bowl. -/
theorem cornerMap_mem_bowl_iff (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) (p : Space) :
    cornerMap R p ∈ bowl R ↔ p ∈ corner R := by
  rw [mem_bowl_iff_graph R hR, mem_corner_iff]
  refine and_congr_right fun hz => ?_
  obtain ⟨ha, hb⟩ := diag_cornerMap hR hW p
  rw [ha, hb, cornerShift, show p.2.1 = 0 from hz]
  exact add_shift_eq_iff (contDiff_bowlGraph R hR).continuous (bowlGraph_le_six hR)
    (fun a => (bowlGraph_bounds R hR a).1) _ _

theorem cornerMap_injective (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) :
    Function.Injective (cornerMap R) := by
  intro p q h
  obtain ⟨ha, hb⟩ := diag_cornerMap hR hW p
  obtain ⟨ha', hb'⟩ := diag_cornerMap hR hW q
  have hz : (cornerMap R p).2.1 = (cornerMap R q).2.1 := congrArg (fun u : Space => u.2.1) h
  change p.2.1 = q.2.1 at hz
  have hA : diagA R p = diagA R q := by rw [← ha, ← ha', h]
  have hB : diagB R p = diagB R q := by
    refine (strictMono_add_shift (contDiff_bowlGraph R hR).continuous (bowlGraph_le_six hR)
      (diagA R p) p.2.1).injective ?_
    change diagB R p + cornerShift R p = diagB R q + shift _ (diagA R p) (diagB R q) p.2.1
    rw [← hb, h, hb', hA, hz]
    rfl
  have hS : cornerShift R p = cornerShift R q := by rw [cornerShift, cornerShift, hA, hB, hz]
  simp only [diagA, diagB] at hA hB
  have hy : p.1 = q.1 := by linarith
  have hn : ‖p.2.2‖ = ‖q.2.2‖ := by linarith
  refine Prod.ext hy (Prod.ext hz ?_)
  rcases eq_or_ne (cornerShift R q) 0 with h0 | h0
  · rw [cornerMap_eq_self (hS.trans h0), cornerMap_eq_self h0] at h
    exact congrArg (fun u : Space => u.2.2) h
  obtain ⟨h1, h2⟩ := far_of_cornerShift_ne_zero hR hW h0
  have e : (1 - cornerShift R q / (2 * ‖q.2.2‖)) =
      (‖q.2.2‖ - cornerShift R q / 2) / ‖q.2.2‖ := by field_simp
  have hv := congrArg (fun u : Space => u.2.2) h
  simp only [cornerMap, hS, hn] at hv
  exact smul_right_injective ℂ (e ▸ div_ne_zero (by linarith) (by linarith)) hv

theorem cornerMap_surjective (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) :
    Function.Surjective (cornerMap R) := by
  intro q
  have hg := (contDiff_bowlGraph R hR).continuous
  set a := diagA R q with ha'
  set z := q.2.1 with hz'
  have hc : Continuous fun b => b + shift (bowlGraph R) a b z :=
    continuous_id.add ((continuous_shift _ hg).comp (by fun_prop : Continuous fun b => (a, b, z)))
  have hid : ∀ b, shiftWidth ≤ |b| → shift (bowlGraph R) a b z = 0 := fun b hb =>
    shift_eq_zero _ (.inr (by nlinarith [sq_abs b, sqrt_nonneg (exp (2 / shiftRate)),
      show shiftWidth = √(exp (2 / shiftRate)) from rfl]))
  obtain ⟨b, hb⟩ := hc.surjective
    (tendsto_id.congr' ((eventually_ge_atTop shiftWidth).mono fun b hb => by
      simp [hid b (hb.trans (le_abs_self b))]))
    (tendsto_id.congr' ((eventually_le_atBot (-shiftWidth)).mono fun b hb => by
      simp [hid b ((le_neg_of_le_neg hb).trans (neg_le_abs b))])) (diagB R q)
  simp only at hb
  set S := shift (bowlGraph R) a b z with hS'
  rcases eq_or_ne S 0 with h0 | h0
  · refine ⟨q, cornerMap_eq_self ?_⟩
    rw [h0, add_zero] at hb
    rw [cornerShift, ← hb]
    exact h0
  have hr : 1 < ‖q.2.2‖ := by
    have hz := mt (shift_eq_zero (bowlGraph R)) h0
    simp only [not_or, not_le] at hz
    have hw : 0 ≤ shiftWidth := sqrt_nonneg _
    obtain ⟨ha, -⟩ := abs_lt.1 hz.1
    obtain ⟨-, hb2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq (show b ^ 2 < shiftWidth ^ 2 by nlinarith) hw)
    have hlt : diagB R q < shiftWidth := by
      have h3 := strictMono_add_shift hg (bowlGraph_le_six hR) a z hb2
      simp only [hid shiftWidth (le_abs_self _), add_zero, ← hS', hb] at h3
      exact h3
    have := le_rimRadius R hR
    rw [ha'] at ha
    simp only [diagA] at ha
    simp only [diagB] at hlt
    linarith
  have hrb : 1 < ‖q.2.2‖ + S / 2 := by
    have hz := mt (shift_eq_zero (bowlGraph R)) h0
    simp only [not_or, not_le] at hz
    obtain ⟨ha, -⟩ := abs_lt.1 hz.1
    obtain ⟨-, hb2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq (show b ^ 2 < shiftWidth ^ 2 by nlinarith)
      (sqrt_nonneg _ : 0 ≤ shiftWidth))
    have := le_rimRadius R hR
    rw [ha'] at ha
    simp only [diagA] at ha
    simp only [diagB] at hb
    linarith
  let p : Space := (q.1 - S / 2, z, (1 + S / (2 * ‖q.2.2‖)) • q.2.2)
  have hn : ‖p.2.2‖ = ‖q.2.2‖ + S / 2 := by
    have e : (1 + S / (2 * ‖q.2.2‖)) = (‖q.2.2‖ + S / 2) / ‖q.2.2‖ := by field_simp
    rw [show p.2.2 = (1 + S / (2 * ‖q.2.2‖)) • q.2.2 from rfl, norm_smul, e, norm_div, norm_norm,
      div_mul_cancel₀ _ (by linarith), norm_of_nonneg (by linarith)]
  have hpa : diagA R p = a := by simp only [diagA, hn, ha', p]; ring
  have hpb : diagB R p = b := by
    simp only [diagB, hn, p] at hb ⊢
    linarith
  have hpS : cornerShift R p = S := by rw [cornerShift, hpa, hpb]
  refine ⟨p, Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · change q.1 - S / 2 + cornerShift R p / 2 = q.1
    rw [hpS]
    ring
  · change (1 - cornerShift R p / (2 * ‖p.2.2‖)) • p.2.2 = q.2.2
    rw [hpS, hn, show p.2.2 = (1 + S / (2 * ‖q.2.2‖)) • q.2.2 from rfl, smul_smul]
    convert one_smul ℝ q.2.2
    have h1 : ‖q.2.2‖ ≠ 0 := by linarith
    have h2 : ‖q.2.2‖ * 2 + S ≠ 0 := by linarith
    rw [show 2 * (‖q.2.2‖ + S / 2) = ‖q.2.2‖ * 2 + S by ring]
    field_simp
    ring

theorem cornerMap_bijective (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) :
    Function.Bijective (cornerMap R) :=
  ⟨cornerMap_injective hR hW, cornerMap_surjective hR hW⟩

theorem diag_ne_zero {p : Space} (hp : p ∉ cornerCircle R) :
    ((diagA R p, diagB R p, p.2.1) : ℝ × ℝ × ℝ) ≠ 0 := fun h => by
  simp only [Prod.mk_eq_zero, diagA, diagB] at h
  exact hp ⟨by linarith, h.2.2, by linarith⟩

theorem contDiffAt_cornerShift (hR : 0 < R) {p : Space} (hp : p ∉ cornerCircle R)
    (hv : p.2.2 ≠ 0) : ContDiffAt ℝ ∞ (cornerShift R) p := by
  have hn : ContDiffAt ℝ ∞ (fun q : Space => ‖q.2.2‖) p := contDiffAt_snd.snd.norm ℝ hv
  have ha : ContDiffAt ℝ ∞ (fun q : Space => (diagA R q, diagB R q, q.2.1)) p :=
    ((contDiffAt_fst.add contDiffAt_const).add (hn.sub contDiffAt_const)).prodMk
      (((contDiffAt_fst.add contDiffAt_const).sub (hn.sub contDiffAt_const)).prodMk
        contDiffAt_snd.fst)
  exact (contDiffAt_shift _ (contDiff_bowlGraph R hR) (diag_ne_zero hp)).comp p ha

/-- Near the axis nothing moves. -/
theorem cornerMap_eq_near_axis (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) {p : Space}
    (hv : ‖p.2.2‖ < 1) : cornerMap R =ᶠ[𝓝 p] id := by
  filter_upwards [(continuous_snd.snd.norm.continuousAt (x := p)).eventually
    (eventually_lt_nhds hv)] with q hq
  exact cornerMap_eq_self (by_contra fun h => (far_of_cornerShift_ne_zero hR hW h).1.not_gt hq)

theorem contDiffAt_cornerMap (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) {p : Space}
    (hp : p ∉ cornerCircle R) : ContDiffAt ℝ ∞ (cornerMap R) p := by
  rcases eq_or_ne p.2.2 0 with hv | hv
  · exact contDiffAt_id.congr_of_eventuallyEq (cornerMap_eq_near_axis hR hW (by simp [hv]))
  have hS := contDiffAt_cornerShift hR hp hv
  exact (contDiffAt_fst.add (hS.div_const 2)).prodMk (contDiffAt_snd.fst.prodMk
    ((contDiffAt_const.sub (hS.div (contDiffAt_const.mul (contDiffAt_snd.snd.norm ℝ hv))
      (by simpa using hv))).smul contDiffAt_snd.snd))

theorem injective_fderiv_cornerMap (hR : 0 < R) (hW : shiftWidth + 8 ≤ R) {p : Space}
    (hp : p ∉ cornerCircle R) : Function.Injective (fderiv ℝ (cornerMap R) p) := by
  rcases eq_or_ne p.2.2 0 with hv | hv
  · rw [(cornerMap_eq_near_axis hR hW (show ‖p.2.2‖ < 1 by simp [hv])).fderiv_eq, fderiv_id]
    exact Function.injective_id
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hF : HasFDerivAt (cornerMap R) (fderiv ℝ (cornerMap R) p) p :=
    ((contDiffAt_cornerMap hR hW hp).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (cornerMap R) p
  have hz : w.2.1 = 0 := by
    have h1 := (hF.snd.fst).unique ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst)
    simpa [hw] using (DFunLike.congr_fun h1 w).symm
  have hn : DifferentiableAt ℝ (fun q : Space => ‖q.2.2‖) p :=
    differentiableAt_snd.snd.norm ℝ hv
  obtain ⟨N, hN⟩ : ∃ N, HasFDerivAt (fun q : Space => ‖q.2.2‖) N p := ⟨_, hn.hasFDerivAt⟩
  have hS : HasFDerivAt (cornerShift R) (fderiv ℝ (cornerShift R) p) p :=
    ((contDiffAt_cornerShift hR hp hv).differentiableAt (by simp)).hasFDerivAt
  set S' := fderiv ℝ (cornerShift R) p
  -- the height, the radius and the shift
  have h1 : w.1 + S' w / 2 = 0 := by
    have h : HasFDerivAt (fun q : Space => (cornerMap R q).1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ) + (2 : ℝ)⁻¹ • S') p := by
      simp only [cornerMap, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      exact hasFDerivAt_fst.add (hS.const_mul _)
    have := DFunLike.congr_fun (hF.fst.unique h) w
    simp [hw] at this
    linarith
  have h2 : N w - S' w / 2 = 0 := by
    have hcomp : HasFDerivAt (fun q => ‖(cornerMap R q).2.2‖) (N - (2 : ℝ)⁻¹ • S') p := by
      simp only [norm_cornerMap hR hW, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      exact hN.sub (hS.const_mul _)
    have hne : (cornerMap R p).2.2 ≠ 0 := by
      rw [← norm_pos_iff, norm_cornerMap hR hW]
      rcases eq_or_ne (cornerShift R p) 0 with h | h
      · simpa [h] using hv
      · linarith [(far_of_cornerShift_ne_zero hR hW h).2]
    obtain ⟨N', hN'⟩ : ∃ N', HasFDerivAt (fun q : Space => ‖q.2.2‖) N' (cornerMap R p) :=
      ⟨_, (differentiableAt_snd.snd.norm ℝ hne).hasFDerivAt⟩
    have := DFunLike.congr_fun ((hN'.comp p hF).unique hcomp) w
    simp [hw] at this
    linarith
  have h3 : S' w = 0 := by
    set q : ℝ × ℝ × ℝ := (diagA R p, diagB R p, p.2.1) with hq
    have hshift : HasFDerivAt (fun u : ℝ × ℝ × ℝ => shift (bowlGraph R) u.1 u.2.1 u.2.2)
        (fderiv ℝ (fun u : ℝ × ℝ × ℝ => shift (bowlGraph R) u.1 u.2.1 u.2.2) q) q :=
      ((contDiffAt_shift _ (contDiff_bowlGraph R hR) (diag_ne_zero hp)).differentiableAt
        (by simp)).hasFDerivAt
    set G := fderiv ℝ (fun u : ℝ × ℝ × ℝ => shift (bowlGraph R) u.1 u.2.1 u.2.2) q
    have hc : HasFDerivAt (fun u : Space => (diagA R u, diagB R u, u.2.1))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ) + N).prod
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ) - N).prod
            ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))))) p :=
      ((hasFDerivAt_fst.add_const 1).add (hN.sub_const _)).prodMk
        (((hasFDerivAt_fst.add_const 1).sub (hN.sub_const _)).prodMk
          (hasFDerivAt_snd (p := p)).fst)
    have hS2 := DFunLike.congr_fun (hS.unique (show HasFDerivAt (cornerShift R) _ p from
      HasFDerivAt.comp (g := fun u : ℝ × ℝ × ℝ => shift (bowlGraph R) u.1 u.2.1 u.2.2) p hshift
          hc)) w
    simp at hS2
    rw [hz, show w.1 + N w = 0 by linarith, show w.1 - N w = -(S' w) by linarith] at hS2
    have hth : 0 < q.2.1 ^ 2 + q.2.2 ^ 2 ∨ 0 < q.1 ^ 2 := by
      by_contra h
      simp only [not_or, not_lt] at h
      exact diag_ne_zero hp (Prod.ext
        ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h.2 (sq_nonneg _)))
        (Prod.ext (by simp [hq] at h ⊢; nlinarith) (by simp [hq] at h ⊢; nlinarith)))
    obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_shift (bowlGraph_le_six hR) hth
    have hGd : G (0, 1, 0) = d := by
      have hline : HasDerivAt (fun b : ℝ => ((q.1, b, q.2.2) : ℝ × ℝ × ℝ)) (0, 1, 0) q.2.1 :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
      exact (HasFDerivAt.comp_hasDerivAt (l := fun u : ℝ × ℝ × ℝ =>
        shift (bowlGraph R) u.1 u.2.1 u.2.2) q.2.1 hshift hline).unique hD
    rw [show ((0 : ℝ), -(S' w), (0 : ℝ)) = -(S' w) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp,
      map_smul, hGd, smul_eq_mul] at hS2
    rcases mul_eq_zero.1 (show S' w * (1 + d) = 0 by linarith) with h | h
    · exact h
    · linarith
  -- the plane of the disc
  have h4 : w.2.2 = 0 := by
    have h : HasFDerivAt (fun q : Space => (cornerMap R q).2.2) _ p :=
      (((hS.mul ((hasDerivAt_inv (by simpa using hv : 2 * ‖p.2.2‖ ≠ 0)).comp_hasFDerivAt p
          (hN.const_mul 2)))).const_sub 1).smul
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd)
    have := DFunLike.congr_fun (hF.snd.snd.unique h) w
    simp [hw, h3, show N w = 0 by linarith] at this
    refine this.resolve_left fun he' => ?_
    have he : (1 : ℝ) - cornerShift R p * (‖p.2.2‖⁻¹ * 2⁻¹) = 0 := by
      simpa using congrArg Complex.re he'
    rcases eq_or_ne (cornerShift R p) 0 with h | h
    · simp [h] at he
    obtain ⟨-, hlt⟩ := far_of_cornerShift_ne_zero hR hW h
    have hvp := norm_pos_iff.2 hv
    field_simp at he
    linarith
  exact Prod.ext (by simp; linarith) (Prod.ext hz h4)

end Canon.DottedBirth

end
