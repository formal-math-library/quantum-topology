/-
The banded loop of the annulus with a forked stick to two univalent vertices.
-/
import Canon.Lemmas.Skein.RingGraph
import Canon.Skein.StripGraph
import Canon.Topology.DeformationRetract

/-!
# A loop with a fork

From the right half ring of the annulus a strip goes radially outwards to a trapezoid, and from
this two narrower strips go on to two triangular tips.  With the two half rings this is a banded
graph with a loop, two trivalent vertices and two univalent ones, onto which the annulus retracts
by deformation along the radii.  The strip from the loop to the trapezoid parts the univalent
vertices from the loop without being at one of them.

The parameters of a point are those of the right half ring: the angle, here measured from its
middle `1/2`, and the radial parameter.

## Main results

* `Skein.ForkGraph.graph`: the banded graph.
* `Skein.ForkGraph.isDeformationRetract_support`: the annulus retracts by deformation onto it.
-/

open scoped Manifold ContDiff
open Set Skein.RingGraph

noncomputable section

namespace Skein.ForkGraph

/-- The rectangle of the parameters of a strip. -/
abbrev rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

/-- A radial strip around the angle `1/2 + c`, from the radial parameter `h`, of half width
`(n - t) / k` at `t`, in the parameters of the right half ring. -/
def radialParam (c k n h : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + c + q.2 * (n - q.1) / k, h + q.1)

/-- The first parameters of a radial strip. -/
theorem radialParam_mem {c k n h : ℝ} (hk : 0 < k) (hn : 1 ≤ n) {q : ℝ × ℝ} (hq : q ∈ rect) :
    |(radialParam c k n h q).1 - 1 / 2 - c| ≤ (n - q.1) / k ∧
      (radialParam c k n h q).2 = h + q.1 := by
  obtain ⟨⟨-, h₂⟩, h₃, h₄⟩ := hq
  refine ⟨?_, rfl⟩
  rw [show (radialParam c k n h q).1 - 1 / 2 - c = q.2 * (n - q.1) / k by
      simp only [radialParam]; ring,
    abs_div, abs_mul, abs_of_pos hk, abs_of_nonneg (show 0 ≤ n - q.1 by linarith)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by linarith) (abs_le.2 ⟨h₃, h₄⟩)) hk.le

/-- A radial strip in the annulus. -/
def radial (c k n h : ℝ) (q : ℝ × ℝ) : region := half true (radialParam c k n h q)

/-- A radial strip is smooth. -/
theorem contMDiff_radial (c k n h : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (radial c k n h) :=
  (contMDiff_half true).comp
    (show ContDiff ℝ ∞ (radialParam c k n h) by unfold radialParam; fun_prop).contMDiff

/-- A radial strip is immersed. -/
theorem mfderivWithin_radial_injective {c k n h : ℝ} (hk : 0 < k) (hn : 1 < n) :
    ∀ q ∈ rect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (radial c k n h) rect q) := by
  intro q hq
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) rect q :=
    ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (radial c k n h) q :=
    (contMDiff_radial c k n h q).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : region → _) (radial c k n h q) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [mfderivWithin_eq_mfderiv hu hd]
  refine Function.Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : region → _) _) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp q hval hd]
  show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (halfPlane true ∘ radialParam c k n h) q)
  rw [mfderiv_eq_fderiv]
  have hp : HasFDerivAt (radialParam c k n h)
      ((((n - q.1) / k) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (q.2 / k) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_fst.const_add h)
    convert! (((hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
      ((hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_sub n)).mul_const
        (1 / k)).const_add (1 / 2 + c) using 1
    · ext p; simp [div_eq_mul_inv]
    · ext <;> simp <;> ring
  rw [fderiv_comp q ((contMDiff_halfPlane true).contDiff.differentiable (by simp) _)
    hp.differentiableAt, hp.fderiv]
  refine (fderiv_halfPlane_injective true (radialParam c k n h q)).comp ?_
  intro (u : ℝ × ℝ) (v : ℝ × ℝ) huv
  have h₁ : (n - q.1) / k * u.2 - q.2 / k * u.1 = (n - q.1) / k * v.2 - q.2 / k * v.1 :=
    congrArg Prod.fst huv
  have h₂ : u.1 = v.1 := congrArg Prod.snd huv
  rw [h₂] at h₁
  exact Prod.ext h₂ (mul_left_cancel₀
    (div_pos (show 0 < n - q.1 by linarith [hq.1.2]) hk).ne' (by linarith))

/-- The parameters of a radial strip are injective. -/
theorem radialParam_injOn {c k n h : ℝ} (hk : 0 < k) (hn : 1 < n) :
    InjOn (radialParam c k n h) rect := fun q _ q' hq' he => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  have h₂' : q.1 = q'.1 := add_left_cancel h₂
  refine Prod.ext h₂' ?_
  rw [h₂', add_right_inj, div_left_inj' hk.ne'] at h₁
  exact mul_right_cancel₀ (show n - q'.1 ≠ 0 by linarith [hq'.1.2]) h₁

/-- A radial piece of a tent around the angle `1/2 + c`, in the parameters of the right half ring:
between the radial parameters `h` and `h'` and below `m - k |angle - 1/2 - c|`. -/
def tentSet (c k m h h' : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 ∈ Icc h h' ∧ x 1 + k * |x 0 - 1 / 2 - c| ≤ m}

/-- A piece of a tent which reaches above its bottom is a closed disc. -/
theorem tentSet_homeomorph {c k m h h' : ℝ} (hk : 0 < k) (hh : h < h') (hm : h < m)
    (hlo : -1 / 2 ≤ c - (m - h) / k) (hhi : c + (m - h) / k ≤ 1 / 2) :
    Nonempty ((fun x : EuclideanSpace ℝ (Fin 2) => half true (x 0, x 1)) '' tentSet c k m h h' ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  have hab : ∀ x ∈ tentSet c k m h h', |x 0 - 1 / 2 - c| ≤ (m - h) / k := fun x hx => by
    rw [le_div_iff₀ hk]; linarith [hx.1.1, hx.2]
  have hsub : tentSet c k m h h' ⊆
      LadderGraph.box (1 / 2 + c - (m - h) / k) (1 / 2 + c + (m - h) / k) h h' := fun x hx =>
    ⟨⟨by linarith [abs_le.1 (hab x hx)], by linarith [abs_le.1 (hab x hx)]⟩, hx.1.1, hx.1.2⟩
  have hclosed : IsClosed (tentSet c k m h h') :=
    (isClosed_Icc.preimage hc1).inter
      (isClosed_le (hc1.add (continuous_const.mul
        ((hc0.sub continuous_const).sub continuous_const).abs)) continuous_const)
  have hcomp : IsCompact (tentSet c k m h h') :=
    (LadderGraph.isCompact_box _ _ _ _).of_isClosed_subset hclosed hsub
  have hconv : Convex ℝ (tentSet c k m h h') := by
    intro x hx y hy a b ha hb hab'
    obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
    obtain ⟨⟨hy₁, hy₂⟩, hy₃⟩ := hy
    simp only [tentSet, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linear_combination mul_le_mul_of_nonneg_left hx₁ ha + mul_le_mul_of_nonneg_left hy₁ hb -
        h * hab'
    · linear_combination mul_le_mul_of_nonneg_left hx₂ ha + mul_le_mul_of_nonneg_left hy₂ hb +
        h' * hab'
    have habs := abs_add_le (a * (x 0 - 1 / 2 - c)) (b * (y 0 - 1 / 2 - c))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at habs
    rw [show a * x 0 + b * y 0 - 1 / 2 - c = a * (x 0 - 1 / 2 - c) + b * (y 0 - 1 / 2 - c) by
      linear_combination (1 / 2 + c) * hab']
    linear_combination mul_le_mul_of_nonneg_left habs hk.le + mul_le_mul_of_nonneg_left hx₃ ha +
      mul_le_mul_of_nonneg_left hy₃ hb + m * hab'
  have hint : (interior (tentSet c k m h h')).Nonempty := by
    refine ⟨!₂[1 / 2 + c, (h + min h' m) / 2], mem_interior.2
      ⟨{x | x 1 ∈ Ioo h h' ∧ x 1 + k * |x 0 - 1 / 2 - c| < m},
        fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.le⟩,
        (isOpen_Ioo.preimage hc1).inter (isOpen_lt (hc1.add (continuous_const.mul
          ((hc0.sub continuous_const).sub continuous_const).abs)) continuous_const), ?_⟩⟩
    have h₁ : h < min h' m := lt_min hh hm
    have h₂ := min_le_left h' m
    have h₃ := min_le_right h' m
    simp only [mem_ofPred_eq, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith
  obtain ⟨e, -, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hcomp.isBounded
  rw [hclosed.closure_eq] at hcl
  have : CompactSpace (tentSet c k m h h') := isCompact_iff_compactSpace.1 hcomp
  have hunit : ∀ x ∈ tentSet c k m h h', x 0 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    constructor <;> linarith [abs_le.1 (hab x hx)]
  have hinj : InjOn (fun x : EuclideanSpace ℝ (Fin 2) => half true (x 0, x 1))
      (tentSet c k m h h') := fun x hx y hy he => by
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj (half_eq_half (hunit x hx) (hunit y hy) he).1
    ext i; fin_cases i <;> assumption
  let f : tentSet c k m h h' ≃ₜ _ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn _ _ hinj)
    ((((contMDiff_half true).continuous.comp (hc0.prodMk hc1)).comp
      continuous_subtype_val).subtype_mk _)
  exact ⟨f.symm.trans ((e.image _).trans (Homeomorph.setCongr hcl))⟩

/-! ### The graph -/

/-- The angle of a prong, measured from the middle: `±1/16`. -/
def prong (b : Bool) : ℝ := sign b / 16

/-- The trunk in the parameters. -/
def trunkParam : ℝ × ℝ → ℝ × ℝ := radialParam 0 16 4 1

/-- A prong of the fork in the parameters. -/
def prongParam (b : Bool) : ℝ × ℝ → ℝ × ℝ := radialParam (prong b) 64 2 3

/-- The trivalent vertex of the fork in the parameters: a trapezoid. -/
def crotchSet : Set (EuclideanSpace ℝ (Fin 2)) := tentSet 0 16 5 2 3

/-- A tip in the parameters: a triangle. -/
def tipSet (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) := tentSet (prong b) 64 5 4 5

/-- The ends of the loop, the trunk and the prongs. -/
def ends : Fin 4 → Bool → Fin 4
  | 0, _ => 0
  | 1, b => if b then 1 else 0
  | 2, b => if b then 2 else 1
  | 3, b => if b then 3 else 1

/-- The strips other than the loop, in the parameters. -/
def param : Fin 4 → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | 1 => trunkParam
  | 2 => prongParam false
  | 3 => prongParam true

/-- The strips: the left half ring, the trunk and the two prongs. -/
def strip : Fin 4 → ℝ × ℝ → region
  | 0 => half false
  | 1 => radial 0 16 4 1
  | 2 => radial (prong false) 64 2 3
  | 3 => radial (prong true) 64 2 3

/-- The vertices in the parameters. -/
def paramDisc : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1}
  | 1 => crotchSet
  | 2 => tipSet false
  | 3 => tipSet true

/-- The discs: the right half ring, the trapezoid and the tips. -/
def disc (v : Fin 4) : Set region :=
  (fun x : EuclideanSpace ℝ (Fin 2) => half true (x 0, x 1)) '' paramDisc v

/-- The first disc is the right half ring. -/
theorem disc_zero : disc 0 = half true '' rect := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y 0, y 1), hy, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := hq
    exact ⟨!₂[q.1, q.2], ⟨by simpa using h₁, by simpa using h₂⟩, by simp⟩

/-- Where the parameters of the strips other than the loop lie. -/
theorem param_mem {e : Fin 4} {q : ℝ × ℝ} (he : e ≠ 0) (hq : q ∈ rect) :
    |(param e q).1 - 1 / 2| ≤ 1 / 4 ∧
    (e = 1 ∧ (param e q).2 = 1 + q.1 ∧ (param e q).2 + 16 * |(param e q).1 - 1 / 2| ≤ 5 ∨
      ∃ b, e = (if b then 3 else 2) ∧ (param e q).2 = 3 + q.1 ∧
        (param e q).2 + 64 * |(param e q).1 - 1 / 2 - prong b| ≤ 5) := by
  have h0 : |(trunkParam q).1 - 1 / 2| ≤ (4 - q.1) / 16 := by
    simpa [trunkParam] using
      (radialParam_mem (c := 0) (h := 1) (by norm_num : (0 : ℝ) < 16) (by norm_num : (1 : ℝ) ≤ 4)
        hq).1
  have hb : ∀ b, |(prongParam b q).1 - 1 / 2 - prong b| ≤ (2 - q.1) / 64 := fun b =>
    (radialParam_mem (c := prong b) (h := 3) (by norm_num : (0 : ℝ) < 64)
      (by norm_num : (1 : ℝ) ≤ 2) hq).1
  have hq0 := hq.1.1
  fin_cases e
  · exact absurd rfl he
  · exact ⟨h0.trans (by linarith), Or.inl ⟨rfl, rfl, by
      show 1 + q.1 + 16 * |(trunkParam q).1 - 1 / 2| ≤ 5
      linarith⟩⟩
  all_goals first
    | refine ⟨?_, Or.inr ⟨false, rfl, rfl, ?_⟩⟩
      · have h := abs_le.1 (hb false)
        show |(prongParam false q).1 - 1 / 2| ≤ 1 / 4
        simp [prong, sign] at h
        rw [abs_le]; constructor <;> linarith
      · show 3 + q.1 + 64 * |(prongParam false q).1 - 1 / 2 - prong false| ≤ 5
        linarith [hb false]
    | refine ⟨?_, Or.inr ⟨true, rfl, rfl, ?_⟩⟩
      · have h := abs_le.1 (hb true)
        show |(prongParam true q).1 - 1 / 2| ≤ 1 / 4
        simp [prong, sign] at h
        rw [abs_le]; constructor <;> linarith
      · show 3 + q.1 + 64 * |(prongParam true q).1 - 1 / 2 - prong true| ≤ 5
        linarith [hb true]

/-- The two prongs are apart. -/
theorem prong_disjoint {b b' : Bool} {u : ℝ} (h : |u - prong b| ≤ 1 / 32)
    (h' : |u - prong b'| ≤ 1 / 32) (hne : b ≠ b') : False := by
  have h₁ := abs_le.1 h
  have h₂ := abs_le.1 h'
  cases b <;> cases b' <;> simp [prong, sign] at hne h₁ h₂ <;> linarith

/-- A strip other than the loop is the image of its parameters in the right half ring. -/
theorem strip_eq {e : Fin 4} (he : e ≠ 0) (q : ℝ × ℝ) : strip e q = half true (param e q) := by
  fin_cases e <;> first | exact absurd rfl he | rfl

/-- The angle of a strip other than the loop is strictly inside that of the half ring. -/
theorem param_unit {e : Fin 4} {q : ℝ × ℝ} (he : e ≠ 0) (hq : q ∈ rect) :
    (param e q).1 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h := abs_le.1 (param_mem he hq).1
  constructor <;> linarith

/-- The parameters of a vertex. -/
theorem paramDisc_mem {v : Fin 4} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ paramDisc v) :
    x 0 ∈ Icc (0 : ℝ) 1 ∧
    (v = 0 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∨
      v = 1 ∧ x 1 ∈ Icc (2 : ℝ) 3 ∧ x 1 + 16 * |x 0 - 1 / 2| ≤ 5 ∨
      ∃ b, v = (if b then 3 else 2) ∧ x 1 ∈ Icc (4 : ℝ) 5 ∧
        x 1 + 64 * |x 0 - 1 / 2 - prong b| ≤ 5) := by
  have htip : ∀ b, x ∈ tipSet b → x 0 ∈ Icc (0 : ℝ) 1 := fun b hb => by
    have h := abs_le.1 (show |x 0 - 1 / 2 - prong b| ≤ 1 / 64 by linarith [hb.1.1, hb.2])
    cases b <;> simp [prong, sign] at h <;> constructor <;> linarith
  fin_cases v
  · exact ⟨hx.1, Or.inl ⟨rfl, hx.2⟩⟩
  · obtain ⟨h₁, h₂⟩ := hx
    rw [sub_zero] at h₂
    have h := abs_le.1 (show |x 0 - 1 / 2| ≤ 3 / 16 by linarith [h₁.1])
    exact ⟨⟨by linarith, by linarith⟩, Or.inr (Or.inl ⟨rfl, h₁, h₂⟩)⟩
  · exact ⟨htip false hx, Or.inr (Or.inr ⟨false, rfl, hx.1, hx.2⟩)⟩
  · exact ⟨htip true hx, Or.inr (Or.inr ⟨true, rfl, hx.1, hx.2⟩)⟩

/-- A point of a strip other than the loop in a disc is at an end of the strip there. -/
theorem end_of_mem_disc {e v : Fin 4} {q : ℝ × ℝ} (he : e ≠ 0) (hq : q ∈ rect)
    (hx : strip e q ∈ disc v) : ∃ b, ends e b = v ∧ q.1 = if b then 1 else 0 := by
  obtain ⟨y, hy, hyq⟩ := hx
  rw [strip_eq he] at hyq
  obtain ⟨hy0, hyv⟩ := paramDisc_mem hy
  obtain ⟨hu, hv⟩ := param_unit he hq, (param_mem he hq).2
  have hp := (half_eq_half hy0 ⟨by linarith [hu.1], by linarith [hu.2]⟩ hyq).1
  have h₀ : y 0 = (param e q).1 := congrArg Prod.fst hp
  have h₁ : y 1 = (param e q).2 := congrArg Prod.snd hp
  have hq1 := hq.1
  rcases hv with ⟨rfl, hs, hw⟩ | ⟨b, rfl, hs, hw⟩ <;>
    rcases hyv with ⟨rfl, hy1⟩ | ⟨rfl, hy1, hy2⟩ | ⟨c, rfl, hy1, hy2⟩
  · exact ⟨false, rfl, show q.1 = 0 from le_antisymm (by linarith [hy1.2]) hq1.1⟩
  · exact ⟨true, rfl, show q.1 = 1 from le_antisymm hq1.2 (by linarith [hy1.1])⟩
  · linarith [hy1.1, hq1.2]
  · linarith [hy1.2, hq1.1]
  · refine ⟨false, ?_, show q.1 = 0 from le_antisymm (by linarith [hy1.2]) hq1.1⟩
    cases b <;> rfl
  · obtain rfl : b = c := by
      by_contra hne
      refine prong_disjoint (u := y 0 - 1 / 2) ?_ ?_ hne
      · rw [h₀]; linarith [hq1.1]
      · linarith [hy1.1]
    refine ⟨true, ?_, show q.1 = 1 from le_antisymm hq1.2 (by linarith [hy1.1])⟩
    cases b <;> rfl

/-- The end of a strip lies in the disc of its vertex. -/
theorem end_mem_disc {e : Fin 4} (he : e ≠ 0) (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    strip e (if b then 1 else 0, s) ∈ disc (ends e b) := by
  have hq : ((if b then 1 else 0 : ℝ), s) ∈ rect :=
    ⟨by cases b <;> simp, hs⟩
  obtain ⟨-, hm⟩ := param_mem he hq
  have hu := param_unit he hq
  refine ⟨!₂[(param e (if b then 1 else 0, s)).1, (param e (if b then 1 else 0, s)).2], ?_,
    by simp [strip_eq he]⟩
  rcases hm with ⟨rfl, h₁, h₂⟩ | ⟨c, rfl, h₁, h₂⟩
  · cases b <;> simp only [if_true, if_false, Bool.false_eq_true] at h₁ h₂ hu ⊢
    · exact ⟨⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩, by simp [h₁], by simp [h₁]⟩
    · exact ⟨⟨by simp [h₁]; norm_num, by simp [h₁]; norm_num⟩, by simpa using h₂⟩
  · cases b <;> simp only [if_true, if_false, Bool.false_eq_true] at h₁ h₂ hu ⊢
    · have h := abs_le.1 (show |(param (if c then 3 else 2) (0, s)).1 - 1 / 2 - prong c| ≤ 1 / 32 by
        linarith)
      have : ends (if c then 3 else 2) false = 1 := by cases c <;> rfl
      rw [this]
      refine ⟨⟨by simp [h₁]; norm_num, by simp [h₁]⟩, ?_⟩
      have h' : |(param (if c then 3 else 2) (0, s)).1 - 1 / 2| ≤ 1 / 8 := by
        cases c <;> simp [prong, sign] at h ⊢ <;> rw [abs_le] <;> constructor <;> linarith
      simp [h₁] at h' ⊢
      linarith
    · have : ends (if c then 3 else 2) true = (if c then 3 else 2) := by cases c <;> rfl
      rw [this]
      cases c <;>
        exact ⟨⟨by simp at h₁ ⊢; linarith, by simp at h₁ ⊢; linarith⟩, by simpa using h₂⟩

/-- The strips other than the loop avoid the left half ring. -/
theorem half_ne_strip {e : Fin 4} (he : e ≠ 0) {q q' : ℝ × ℝ} (hq : q ∈ rect) (hq' : q' ∈ rect) :
    half false q ≠ strip e q' := fun h => by
  rw [strip_eq he] at h
  have hp := param_unit he hq'
  obtain ⟨hqq, hend⟩ := half_eq_half hq.1 ⟨by linarith [hp.1], by linarith [hp.2]⟩ h
  rcases hend (by simp) with h0 | h0 <;> linarith [congrArg Prod.fst hqq, hp.1, hp.2]

/-- Two points of the strips are equal only with equal edges and parameters. -/
theorem strip_injective {e e' : Fin 4} {q q' : ℝ × ℝ} (hq : q ∈ rect) (hq' : q' ∈ rect)
    (h : strip e q = strip e' q') : e = e' ∧ q = q' := by
  rcases eq_or_ne e 0 with rfl | he <;> rcases eq_or_ne e' 0 with rfl | he'
  · exact ⟨rfl, (half_eq_half hq.1 hq'.1 h).1⟩
  · exact absurd h (half_ne_strip he' hq hq')
  · exact absurd h.symm (half_ne_strip he hq' hq)
  rw [strip_eq he, strip_eq he'] at h
  have hu := param_unit he hq
  have hu' := param_unit he' hq'
  obtain ⟨hp, -⟩ := half_eq_half ⟨by linarith [hu.1], by linarith [hu.2]⟩
    ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ h
  have hσ := congrArg Prod.snd hp
  have hee : e = e' := by
    rcases (param_mem he hq).2 with ⟨rfl, h₁, h₂⟩ | ⟨b, rfl, h₁, h₂⟩ <;>
      rcases (param_mem he' hq').2 with ⟨rfl, h₁', h₂'⟩ | ⟨b', rfl, h₁', h₂'⟩
    · rfl
    · linarith [hq.1.2, hq'.1.1]
    · linarith [hq.1.1, hq'.1.2]
    · rcases eq_or_ne b b' with rfl | hne
      · rfl
      rw [← hp] at h₂'
      exact (prong_disjoint (u := (param (if b then 3 else 2) q).1 - 1 / 2) (by linarith [hq.1.1])
        (by linarith [hq.1.1]) hne).elim
  subst hee
  refine ⟨rfl, ?_⟩
  fin_cases e
  · exact absurd rfl he
  all_goals exact radialParam_injOn (by norm_num) (by norm_num) hq hq' hp

/-- The loop with a fork: the vertices `0` and `1` are trivalent, `2` and `3` univalent. -/
def graph : StripGraph region 4 4 where
  ends := ends
  disc := disc
  strip := strip
  valence_le := by decide
  disc_homeomorph v := by
    fin_cases v
    · exact disc_zero ▸ nonempty_homeomorph_image_half true
    · exact tentSet_homeomorph (c := 0) (k := 16) (m := 5) (h := 2) (h' := 3) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact tentSet_homeomorph (c := prong false) (k := 64) (m := 5) (h := 4) (h' := 5)
          (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [prong, sign]) (by norm_num [prong, sign])
    · exact tentSet_homeomorph (c := prong true) (k := 64) (m := 5) (h := 4) (h' := 5) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [prong, sign]) (by norm_num [prong, sign])
  disjoint_disc v w hvw := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    obtain ⟨hx0, hxv⟩ := paramDisc_mem hx
    obtain ⟨hy0, hyw⟩ := paramDisc_mem hy
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj (half_eq_half hy0 hx0 h).1
    rcases hxv with ⟨rfl, hx1⟩ | ⟨rfl, hx1, -⟩ | ⟨b, rfl, hx1, hx2⟩ <;>
      rcases hyw with ⟨rfl, hy1⟩ | ⟨rfl, hy1, -⟩ | ⟨c, rfl, hy1, hy2⟩ <;>
      first
        | exact hvw rfl
        | linarith [hx1.1, hx1.2, hy1.1, hy1.2]
        | (rw [h₀] at hy2
           exact prong_disjoint (b := b) (b' := c) (u := x 0 - 1 / 2) (by linarith [hx1.1])
             (by linarith [hy1.1]) fun hbc => hvw (by rw [hbc]))
  contMDiffOn_strip e := by
    fin_cases e
    · exact (contMDiff_half false).contMDiffOn
    all_goals exact (contMDiff_radial _ _ _ _).contMDiffOn
  mfderivWithin_strip_injective e := by
    fin_cases e
    · exact mfderivWithin_half_injective false
    all_goals exact mfderivWithin_radial_injective (by norm_num) (by norm_num)
  strip_injective _ _ _ hq _ hq' h := strip_injective hq hq' h
  strip_inter_disc e v := by
    rcases eq_or_ne e 0 with rfl | he
    · rcases eq_or_ne v 0 with rfl | hv
      · rw [disc_zero]
        refine image_half_inter.trans ?_
        simp [ends, strip]
      · refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨q, hq, rfl⟩, y, hy, h⟩
          obtain ⟨hy0, hyv⟩ := paramDisc_mem hy
          have hσ := congrArg Prod.snd (half_eq_half hy0 hq.1 h).1
          dsimp at hσ
          rcases hyv with ⟨rfl, -⟩ | ⟨rfl, h₁, -⟩ | ⟨b, rfl, h₁, -⟩
          · exact absurd rfl hv
          all_goals linarith [hq.2.2, h₁.1]
        · rintro x ⟨b, hb, -⟩
          exact absurd hb.symm hv
    · ext x
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hx⟩
        obtain ⟨b, hb, hq1⟩ := end_of_mem_disc he hq hx
        exact ⟨b, hb, q.2, hq.2, by rw [← hq1]⟩
      · rintro ⟨b, rfl, s, hs, rfl⟩
        exact ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, end_mem_disc he b hs⟩

/-! ### The retraction -/

/-- The height of the fork over the angle `1/2 + u`, in the radial parameter beyond the ring. -/
def profile (u : ℝ) : ℝ :=
  max 0 (min 2 (4 - 16 * |u|)) + max 0 (2 - 64 * |u - prong false|) +
    max 0 (2 - 64 * |u - prong true|)

/-- Over a prong only that prong adds to the height of the trapezoid. -/
theorem profile_eq {b : Bool} {u : ℝ} (h : |u - prong b| ≤ 1 / 32) :
    profile u = 4 - 64 * |u - prong b| := by
  have ha := abs_le.1 h
  have hu : |u| ≤ 3 / 32 := by
    cases b <;> simp [prong, sign] at ha <;> rw [abs_le] <;> constructor <;> linarith
  have hoth : ∀ c, c ≠ b → max 0 (2 - 64 * |u - prong c|) = 0 := fun c hc => by
    refine max_eq_left ?_
    by_contra! hlt
    exact prong_disjoint h (by linarith) hc.symm
  cases b
  · rw [profile, hoth true (by simp), min_eq_left (by linarith), max_eq_right zero_le_two,
      max_eq_right (by linarith)]
    ring
  · rw [profile, hoth false (by simp), min_eq_left (by linarith), max_eq_right zero_le_two,
      max_eq_right (by linarith)]
    ring

/-- What is below the profile: the trapezoid with its trunk, and the prongs. -/
theorem le_profile_iff {u s : ℝ} (hs : 0 < s) :
    s ≤ profile u ↔ s ≤ 2 ∧ s + 16 * |u| ≤ 4 ∨
      2 < s ∧ ∃ b, s + 64 * |u - prong b| ≤ 4 := by
  by_cases hb : ∃ b, |u - prong b| ≤ 1 / 32
  · obtain ⟨b, hb⟩ := hb
    rw [profile_eq hb]
    have hu : |u| ≤ 3 / 32 := by
      have ha := abs_le.1 hb
      cases b <;> simp [prong, sign] at ha <;> rw [abs_le] <;> constructor <;> linarith
    constructor
    · intro h
      rcases le_or_gt s 2 with h2 | h2
      · exact Or.inl ⟨h2, by linarith⟩
      · exact Or.inr ⟨h2, b, by linarith⟩
    · rintro (⟨h2, -⟩ | ⟨h2, c, hc⟩)
      · linarith
      · obtain rfl : b = c := by
          by_contra hne
          exact prong_disjoint hb (by linarith) hne
        linarith
  · push Not at hb
    rw [profile, max_eq_left (show 2 - 64 * |u - prong false| ≤ 0 by linarith [hb false]),
      max_eq_left (show 2 - 64 * |u - prong true| ≤ 0 by linarith [hb true]), add_zero, add_zero,
      le_max_iff, le_min_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact Or.inl ⟨h.1, by linarith [h.2]⟩
    · rintro (h | ⟨h2, c, hc⟩)
      · exact Or.inr ⟨h.1, by linarith [h.2]⟩
      · linarith [hb c]

/-- The height of the fork never exceeds four. -/
theorem profile_le (u : ℝ) : profile u ≤ 4 := by
  by_cases h : 2 < profile u
  · obtain ⟨h₁, -⟩ | ⟨-, b, hb⟩ := (le_profile_iff (by linarith)).1 (le_refl (profile u))
    · linarith
    · linarith [abs_nonneg (u - prong b)]
  · linarith

/-- How far the graph reaches outwards over a point of the annulus, in the radial parameter
beyond the ring. -/
def reach (x : region) : ℝ :=
  max 0 (min (profile (Real.arccos (x.1 1 / ‖x.1‖) / Real.pi - 1 / 2)) (8 * x.1 0 / ‖x.1‖))

/-- The reach over a point given by parameters of the fork. -/
theorem reach_half {τ σ : ℝ} (hτ : τ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    reach (half true (τ, σ)) = profile (τ - 1 / 2) := by
  have hπ := Real.pi_pos
  have hr : radius σ ≠ 0 := (zero_lt_one.trans (radius_mem_Ioo σ).1).ne'
  have hsin : 1 / 2 ≤ Real.sin (Real.pi * τ) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs, ← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> nlinarith [hτ.1, hτ.2]
  have hp0 : 0 ≤ profile (τ - 1 / 2) :=
    add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  show max 0 (min (profile (Real.arccos (halfPlane true (τ, σ) 1 / ‖halfPlane true (τ, σ)‖) /
    Real.pi - 1 / 2)) (8 * halfPlane true (τ, σ) 0 / ‖halfPlane true (τ, σ)‖)) = _
  rw [norm_halfPlane, halfPlane_apply_zero, halfPlane_apply_one, mul_div_cancel_left₀ _ hr,
    Real.arccos_cos (mul_nonneg hπ.le (by linarith [hτ.1])) (by nlinarith [hτ.2]),
    mul_div_cancel_left₀ _ hπ.ne', show sign true = 1 from rfl, one_mul,
    mul_div_assoc, mul_div_cancel_left₀ _ hr,
    min_eq_left (by linarith [profile_le (τ - 1 / 2)]), max_eq_right hp0]

/-- The graph consists of the points between the radius `3/2` and the reach. -/
theorem support_graph : graph.support =
    {x : region | ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach x))} := by
  have hr0 : ∀ x, 0 ≤ reach x := fun x => le_max_left _ _
  have h52 : radius 1 = 5 / 2 := by
    rw [radius, Real.arctan_one]; field_simp; ring
  have hring : ∀ x : region, ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (5 / 2) →
      ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach x)) := fun x hx =>
    ⟨hx.1, hx.2.trans (h52 ▸ radius_strictMono.monotone (by linarith [hr0 x]))⟩
  have htab : ∀ τ σ : ℝ, τ ∈ Icc (1 / 4 : ℝ) (3 / 4) → 1 ≤ σ →
      (σ ≤ 3 ∧ σ + 16 * |τ - 1 / 2| ≤ 5 ∨ 3 ≤ σ ∧ ∃ b, σ + 64 * |τ - 1 / 2 - prong b| ≤ 5) →
      ‖(half true (τ, σ)).1‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach (half true (τ, σ)))) := by
    intro τ σ hτ hσ h
    rw [reach_half hτ, show ‖(half true (τ, σ)).1‖ = radius σ from norm_halfPlane true (τ, σ)]
    refine ⟨by linarith [h52 ▸ radius_strictMono.monotone hσ], radius_strictMono.monotone ?_⟩
    rcases hσ.eq_or_lt with rfl | hσ
    · exact le_add_of_nonneg_right
        (add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    suffices σ - 1 ≤ profile (τ - 1 / 2) by linarith
    rw [le_profile_iff (by linarith)]
    rcases h with h | ⟨h3, b, hb⟩
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · rcases h3.eq_or_lt with rfl | h3
      · refine Or.inl ⟨by norm_num, ?_⟩
        have ha := abs_le.1 (show |τ - 1 / 2 - prong b| ≤ 1 / 32 by linarith)
        have : |τ - 1 / 2| ≤ 3 / 32 := by
          cases b <;> simp [prong, sign] at ha <;> rw [abs_le] <;> constructor <;> linarith
        linarith
      · exact Or.inr ⟨by linarith, b, by linarith⟩
  ext x
  constructor
  · rintro (h | h)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      obtain ⟨y, hy, rfl⟩ := hv
      obtain ⟨hy0, ⟨rfl, hy1⟩ | ⟨rfl, hy1, hy2⟩ | ⟨b, rfl, hy1, hy2⟩⟩ := paramDisc_mem hy
      · exact hring _ (image_union.subset (Or.inl ⟨(y 0, y 1), ⟨hy0, hy1⟩, rfl⟩))
      · have ha := abs_le.1 (show |y 0 - 1 / 2| ≤ 1 / 4 by linarith [hy1.1])
        exact htab _ _ ⟨by linarith, by linarith⟩ (by linarith [hy1.1]) (Or.inl ⟨hy1.2, hy2⟩)
      · have ha := abs_le.1 (show |y 0 - 1 / 2 - prong b| ≤ 1 / 32 by linarith [hy1.1])
        refine htab _ _ ?_ (by linarith [hy1.1]) (Or.inr ⟨by linarith [hy1.1], b, hy2⟩)
        cases b <;> simp [prong, sign] at ha <;> constructor <;> linarith
    · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_ne e 0 with rfl | he
      · exact hring _ (image_union.subset (Or.inr (mem_image_of_mem _ hq)))
      · show _ ∈ Icc _ _
        rw [show graph.strip e q = half true ((param e q).1, (param e q).2) from strip_eq he q]
        refine htab _ _ (param_unit he hq) ?_ ?_
        · rcases (param_mem he hq).2 with ⟨-, h₁, -⟩ | ⟨b, -, h₁, -⟩ <;> linarith [hq.1.1]
        · rcases (param_mem he hq).2 with ⟨-, h₁, h₂⟩ | ⟨b, -, h₁, h₂⟩
          · exact Or.inl ⟨by linarith [hq.1.2], h₂⟩
          · exact Or.inr ⟨by linarith [hq.1.1], b, h₂⟩
  · rintro ⟨hlo, hhi⟩
    by_cases hx : ‖x.1‖ ≤ 5 / 2
    · rcases image_union.superset (show x ∈ {x : region | ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)} from
        ⟨hlo, hx⟩) with h | h
      · exact Or.inl (mem_iUnion.2 ⟨0, show x ∈ disc 0 by rwa [disc_zero]⟩)
      · exact Or.inr (mem_iUnion.2 ⟨0, h⟩)
    push Not at hx
    have hπ := Real.pi_pos
    have hpos : 0 < ‖x.1‖ := zero_lt_one.trans x.2.1
    have hreach : 0 < reach x := by
      rcases (hr0 x).eq_or_lt with h | h
      · rw [← h, add_zero, h52] at hhi; linarith
      · exact h
    obtain ⟨hprof, hright⟩ := lt_min_iff.1 ((lt_max_iff.1 hreach).resolve_left (lt_irrefl 0))
    have h0 : 0 ≤ x.1 0 := by
      have := (div_pos_iff.1 hright).resolve_right (fun h => hpos.le.not_gt h.2)
      linarith [this.1]
    set σ := Real.tan (Real.pi / 2 * (‖x.1‖ - 2)) with hσdef
    have hrad : radius σ = ‖x.1‖ := by
      rw [radius, hσdef, Real.arctan_tan (by nlinarith) (by nlinarith [x.2.2])]
      field_simp; ring
    set τ := Real.arccos (x.1 1 / ‖x.1‖) / Real.pi with hτdef
    have hτ : τ ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      obtain ⟨-, h⟩ | ⟨h2, b, h⟩ := (le_profile_iff hprof).1 (le_refl _)
      · constructor <;> linarith [abs_le.1 (show |τ - 1 / 2| ≤ 1 / 4 by linarith)]
      · have ha := abs_le.1 (show |τ - 1 / 2 - prong b| ≤ 1 / 16 by linarith)
        cases b <;> simp [prong, sign] at ha <;> constructor <;> linarith
    have hsum : (x.1 0) ^ 2 + (x.1 1) ^ 2 = ‖x.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hc : -1 ≤ x.1 1 / ‖x.1‖ ∧ x.1 1 / ‖x.1‖ ≤ 1 := by
      constructor
      · rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg (x.1 0)]
      · rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (x.1 0)]
    have hxeq : half true (τ, σ) = x := by
      apply Subtype.ext
      show halfPlane true (τ, σ) = x.1
      have hπτ : Real.pi * τ = Real.arccos (x.1 1 / ‖x.1‖) := mul_div_cancel₀ _ hπ.ne'
      ext i
      fin_cases i
      · show halfPlane true (τ, σ) 0 = x.1 0
        rw [halfPlane_apply_zero, hrad, show sign true = 1 from rfl, one_mul, hπτ, Real.sin_arccos]
        rw [show 1 - (x.1 1 / ‖x.1‖) ^ 2 = (x.1 0 / ‖x.1‖) ^ 2 by field_simp; linarith,
          Real.sqrt_sq (div_nonneg h0 hpos.le), mul_div_cancel₀ _ hpos.ne']
      · show halfPlane true (τ, σ) 1 = x.1 1
        rw [halfPlane_apply_one, hrad, hπτ, Real.cos_arccos hc.1 hc.2, mul_div_cancel₀ _ hpos.ne']
    have hσ1 : 1 < σ := radius_strictMono.lt_iff_lt.1 (by rw [hrad, h52]; exact hx)
    have hσP : σ - 1 ≤ profile (τ - 1 / 2) := by
      have hle := radius_strictMono.le_iff_le.1 (hrad.symm ▸ hhi : radius σ ≤ _)
      rw [← hxeq, reach_half hτ] at hle
      linarith
    rw [← hxeq]
    rcases (le_profile_iff (by linarith)).1 hσP with ⟨h2, h⟩ | ⟨h2, b, h⟩
    · rcases le_total 2 σ with h' | h'
      · refine Or.inl (mem_iUnion.2 ⟨1, !₂[τ, σ], ⟨⟨?_, ?_⟩, ?_⟩, by simp⟩) <;> simp <;> linarith
      · have hd : 0 < 5 - σ := by linarith
        refine Or.inr (mem_iUnion.2 ⟨1, (σ - 1, 16 * (τ - 1 / 2) / (5 - σ)),
          ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩)
        · rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_pos hd, div_le_one hd]
          norm_num at h ⊢
          linarith
        · show half true (radialParam 0 16 4 1 _) = _
          congr 1
          refine Prod.ext ?_ ?_
          · simp only [radialParam]; field_simp; ring
          · simp [radialParam]
    · rcases le_total 4 σ with h' | h'
      · refine Or.inl (mem_iUnion.2 ⟨if b then 3 else 2, !₂[τ, σ], ?_, by simp⟩)
        cases b <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp at h ⊢ <;>
          linarith [abs_nonneg (τ - 1 / 2 - prong false), abs_nonneg (τ - 1 / 2 - prong true)]
      · have hd : 0 < 5 - σ := by linarith
        refine Or.inr (mem_iUnion.2 ⟨if b then 3 else 2,
          (σ - 3, 64 * (τ - 1 / 2 - prong b) / (5 - σ)), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩)
        · rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_pos hd, div_le_one hd]
          norm_num at h ⊢
          linarith
        · have key : radial (prong b) 64 2 3 (σ - 3, 64 * (τ - 1 / 2 - prong b) / (5 - σ)) =
              half true (τ, σ) := by
            show half true (radialParam _ _ _ _ _) = _
            congr 1
            refine Prod.ext ?_ ?_
            · simp only [radialParam]; field_simp; ring
            · simp [radialParam]
          cases b <;> exact key

/-- The annulus retracts by deformation onto the loop with the fork: along the radii. -/
theorem isDeformationRetract_support : Topology.IsDeformationRetract graph.support := by
  rw [support_graph]
  have hpos : ∀ x : region, 0 < ‖x.1‖ := fun x => zero_lt_one.trans x.2.1
  have hreach : Continuous reach := by
    have h0 : Continuous fun x : region => x.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have h1 : Continuous fun x : region => x.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have hn : Continuous fun x : region => ‖x.1‖ := continuous_norm.comp continuous_subtype_val
    have hp : Continuous profile := by unfold profile; fun_prop
    exact continuous_const.max ((hp.comp (((Real.continuous_arccos.comp
      (h1.div hn fun x => (hpos x).ne')).div_const _).sub continuous_const)).min
        ((continuous_const.mul h0).div hn fun x => (hpos x).ne'))
  let top : region → ℝ := fun x => radius (1 + reach x)
  have htop : Continuous top := by
    show Continuous fun x => radius (1 + reach x)
    unfold radius
    fun_prop
  have h52 : radius 1 = 5 / 2 := by
    rw [radius, Real.arctan_one]; field_simp; ring
  have htop' : ∀ x, top x ∈ Ico (5 / 2 : ℝ) 3 := fun x =>
    ⟨h52 ▸ radius_strictMono.monotone (le_add_of_nonneg_right (le_max_left _ _)),
      (radius_mem_Ioo _).2⟩
  let cl : region → ℝ := fun x => max (3 / 2) (min (top x) ‖x.1‖)
  have hcl : ∀ x, cl x ∈ Icc (3 / 2 : ℝ) (top x) := fun x =>
    ⟨le_max_left _ _, max_le (by linarith [(htop' x).1]) (min_le_left _ _)⟩
  let ρ : unitInterval × region → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * cl p.2
  have hρ : ∀ p, ρ p ∈ Ioo (1 : ℝ) 3 := fun p =>
    convex_Ioo (1 : ℝ) 3 p.2.2
      ⟨by linarith [(hcl p.2).1], by linarith [(hcl p.2).2, (htop' p.2).2]⟩
      (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  let f : unitInterval × region → EuclideanSpace ℝ (Fin 2) := fun p => (ρ p / ‖p.2.1‖) • p.2.1
  have hnorm : ∀ p, ‖f p‖ = ρ p := fun p => by
    simp only [f, norm_smul, norm_div, Real.norm_eq_abs, abs_norm]
    rw [abs_of_pos (zero_lt_one.trans (hρ p).1), div_mul_cancel₀ _ (hpos p.2).ne']
  have hρc : Continuous ρ := by
    show Continuous fun p : unitInterval × region =>
      (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * max (3 / 2) (min (top p.2) ‖p.2.1‖)
    fun_prop
  have hfc : Continuous f := (hρc.div (by fun_prop) fun p => (hpos p.2).ne').smul (by fun_prop)
  let H : C(unitInterval × region, region) :=
    ⟨fun p => ⟨f p, show 1 < ‖f p‖ ∧ ‖f p‖ < 3 by rw [hnorm]; exact hρ p⟩, hfc.subtype_mk _⟩
  -- the reach depends on the direction only
  have hdir : ∀ p, reach (H p) = reach p.2 := fun p => by
    have hc : 0 < ρ p / ‖p.2.1‖ := div_pos (zero_lt_one.trans (hρ p).1) (hpos p.2)
    show max 0 (min (profile (Real.arccos (f p 1 / ‖f p‖) / Real.pi - 1 / 2))
      (8 * f p 0 / ‖f p‖)) = _
    simp only [f, norm_smul, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc]
    rw [mul_div_mul_left _ _ hc.ne', mul_left_comm, mul_div_mul_left _ _ hc.ne']
    rfl
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), fun x => ?_,
    ⟨{ toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl,
       prop' := fun t x hx => ?_ }⟩⟩
  · show ‖f (1, x)‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach (H (1, x))))
    rw [hnorm, hdir]; simpa [ρ] using hcl x
  · apply Subtype.ext
    show f (0, x) = x.1
    simp [f, ρ, (hpos x).ne']
  · apply Subtype.ext
    have hc : cl x = ‖x.1‖ := by
      show max _ _ = _
      rw [min_eq_right hx.2, max_eq_right hx.1]
    show f (t, x) = x.1
    simp only [f, ρ, hc]
    rw [show (1 - (t : ℝ)) * ‖x.1‖ + (t : ℝ) * ‖x.1‖ = ‖x.1‖ by ring,
      div_self (hpos x).ne', one_smul]

end Skein.ForkGraph

end
