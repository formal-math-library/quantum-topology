/-
Two half rings in the open round annulus, for examples of banded loops.
-/
import Canon.Lemmas.Skein.LadderGraph
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Half rings

The open annulus `1 < ‖x‖ < 3` contains the closed ring `3/2 ≤ ‖x‖ ≤ 5/2`, which is made of two
half rings: parametrised over `[0, 1] × [-1, 1]`, one is a disc and the other a smooth strip with
both ends on it, so that they form a banded loop.

## Main results

* `Skein.RingGraph.half_eq_half`: the half rings are embedded and share their ends only.
* `Skein.RingGraph.nonempty_homeomorph_image_half`: a half ring is a closed disc.
* `Skein.RingGraph.image_union`: the two half rings make the ring.
* `Skein.RingGraph.isDeformationRetract_ring`: the annulus retracts onto the ring.
* `Skein.RingGraph.nonempty_homeomorph_region`: the annulus is an open disc with one hole.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RingGraph

/-- The open annulus of the points of the plane with norm between `1` and `3`. -/
def region : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 1 < ‖x‖ ∧ ‖x‖ < 3},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- The radius `2 + 2 arctan s / π` of the parameter `s` across a half ring. -/
def radius (s : ℝ) : ℝ := 2 + 2 / Real.pi * Real.arctan s

/-- The radii lie between `1` and `3`. -/
theorem radius_mem_Ioo (s : ℝ) : radius s ∈ Ioo (1 : ℝ) 3 := by
  have hπ := Real.pi_pos
  have h : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
  constructor <;> unfold radius
  · nlinarith [Real.neg_pi_div_two_lt_arctan s, div_pos two_pos hπ]
  · nlinarith [Real.arctan_lt_pi_div_two s, div_pos two_pos hπ]

/-- The radius is strictly increasing. -/
theorem radius_strictMono : StrictMono radius :=
  (Real.arctan_strictMono.const_mul (div_pos two_pos Real.pi_pos)).const_add 2

/-- The radii of the parameters in `[-1, 1]` are those between `3/2` and `5/2`. -/
theorem image_radius : radius '' Icc (-1) 1 = Icc (3 / 2) (5 / 2) := by
  have hc : Continuous radius := by unfold radius; fun_prop
  have h₁ : radius 1 = 5 / 2 := by
    rw [radius, Real.arctan_one]; field_simp; ring
  have h₀ : radius (-1) = 3 / 2 := by
    rw [radius, Real.arctan_neg, Real.arctan_one]; field_simp; ring
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨h₀ ▸ radius_strictMono.monotone hs.1, h₁ ▸ radius_strictMono.monotone hs.2⟩
  · rw [← h₀, ← h₁]
    exact intermediate_value_Icc (by norm_num) hc.continuousOn

/-- The sign of a half ring: `1` for the right one and `-1` for the left one. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The half ring in the plane: at `(t, s)` the point with the radius of `s` and the angle `π t`
from the upper half of the vertical axis, to the right or to the left. -/
def halfPlane (b : Bool) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (radius q.2 * (sign b * Real.sin (Real.pi * q.1))) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (radius q.2 * Real.cos (Real.pi * q.1)) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The first coordinate on a half ring. -/
theorem halfPlane_apply_zero (b : Bool) (q : ℝ × ℝ) :
    halfPlane b q 0 = radius q.2 * (sign b * Real.sin (Real.pi * q.1)) := by
  simp [halfPlane]

/-- The second coordinate on a half ring. -/
theorem halfPlane_apply_one (b : Bool) (q : ℝ × ℝ) :
    halfPlane b q 1 = radius q.2 * Real.cos (Real.pi * q.1) := by
  simp [halfPlane]

/-- The norm on a half ring is the radius. -/
theorem norm_halfPlane (b : Bool) (q : ℝ × ℝ) : ‖halfPlane b q‖ = radius q.2 := by
  have hr : 0 ≤ radius q.2 := (zero_lt_one.trans (radius_mem_Ioo _).1).le
  have hs : sign b ^ 2 = 1 := by cases b <;> simp [sign]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, halfPlane_apply_zero, halfPlane_apply_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    show (radius q.2 * (sign b * Real.sin (Real.pi * q.1))) ^ 2 +
        (radius q.2 * Real.cos (Real.pi * q.1)) ^ 2 = radius q.2 ^ 2 by
      linear_combination radius q.2 ^ 2 * Real.sin (Real.pi * q.1) ^ 2 * hs +
        radius q.2 ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * q.1)]
  exact Real.sqrt_sq hr

/-- The half ring in the annulus. -/
def half (b : Bool) (q : ℝ × ℝ) : region :=
  ⟨halfPlane b q, by
    show 1 < ‖halfPlane b q‖ ∧ ‖halfPlane b q‖ < 3
    rw [norm_halfPlane]; exact radius_mem_Ioo _⟩

/-- Half rings are smooth in the plane. -/
theorem contMDiff_halfPlane (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (halfPlane b) := by
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => radius q.2 :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  exact (((hr.mul (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_fst)))).smul contDiff_const).add
    ((hr.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).smul
      contDiff_const)).contMDiff

/-- Half rings are smooth. -/
theorem contMDiff_half (b : Bool) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (half b) := fun q =>
  (ContMDiffWithinAt.subtypeVal_comp_iff region (half b) univ q).1 (contMDiff_halfPlane b q)

/-- The differential of a half ring in the plane is injective. -/
theorem fderiv_halfPlane_injective (b : Bool) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (halfPlane b) q) := by
  set θ := Real.pi * q.1 with hθ
  have hr : HasFDerivAt (fun p : ℝ × ℝ => radius p.2)
      ((2 / Real.pi * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((Real.hasDerivAt_arctan q.2).const_mul (2 / Real.pi)).const_add 2).comp_hasFDerivAt q
      hasFDerivAt_snd
  have hl : HasFDerivAt (fun p : ℝ × ℝ => Real.pi * p.1)
      (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst.const_mul _
  have h₀ := (hr.mul (hl.sin.const_mul (sign b))).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
  have h₁ := (hr.mul hl.cos).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  have hder : fderiv ℝ (halfPlane b) q = _ := (h₀.add h₁).fderiv
  rw [hder]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
  have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
  simp at e₀ e₁
  have hs : sign b ^ 2 = 1 := by cases b <;> simp [sign]
  have hrpos : (0 : ℝ) < radius q.2 := zero_lt_one.trans (radius_mem_Ioo _).1
  have hsc := Real.sin_sq_add_cos_sq θ
  have hk : 2 / Real.pi * (1 + q.2 ^ 2)⁻¹ ≠ 0 :=
    (mul_pos (div_pos two_pos Real.pi_pos) (inv_pos.2 (by positivity))).ne'
  have k₁ : radius q.2 * Real.pi * v.1 = 0 := by
    linear_combination sign b * Real.cos θ * e₀ - Real.sin θ * e₁ -
      (radius q.2 * Real.pi * v.1) * hsc -
      (Real.cos θ ^ 2 * radius q.2 * Real.pi * v.1 +
        Real.cos θ * Real.sin θ * (2 / Real.pi * (1 + q.2 ^ 2)⁻¹) * v.2) * hs
  have k₂ : 2 / Real.pi * (1 + q.2 ^ 2)⁻¹ * v.2 = 0 := by
    linear_combination sign b * Real.sin θ * e₀ + Real.cos θ * e₁ -
      (2 / Real.pi * (1 + q.2 ^ 2)⁻¹ * v.2) * hsc -
      (Real.sin θ ^ 2 * (2 / Real.pi * (1 + q.2 ^ 2)⁻¹) * v.2 +
        Real.cos θ * Real.sin θ * radius q.2 * Real.pi * v.1) * hs
  exact Prod.ext (by simpa [hrpos.ne', Real.pi_ne_zero] using k₁)
    ((mul_eq_zero.1 k₂).resolve_left hk)

/-- Half rings are immersed. -/
theorem mfderivWithin_half_injective (b : Bool) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (half b) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  intro q hq
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (half b) q :=
    (contMDiff_half b q).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : region → _) (half b q) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [mfderivWithin_eq_mfderiv hu hd]
  refine Function.Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : region → _) _) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp q hval hd]
  show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (halfPlane b) q)
  rw [mfderiv_eq_fderiv]
  exact fderiv_halfPlane_injective b q

/-- Two points of half rings are equal only with equal parameters, and on different half rings
only at their ends. -/
theorem half_eq_half {b b' : Bool} {q q' : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1)
    (hq' : q'.1 ∈ Icc (0 : ℝ) 1) (h : half b q = half b' q') :
    q = q' ∧ (b ≠ b' → q.1 = 0 ∨ q.1 = 1) := by
  have hval : halfPlane b q = halfPlane b' q' := congrArg Subtype.val h
  have hr : radius q.2 = radius q'.2 := by rw [← norm_halfPlane b, hval, norm_halfPlane]
  have hrpos : radius q'.2 ≠ 0 := (zero_lt_one.trans (radius_mem_Ioo _).1).ne'
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hval
  simp only [halfPlane_apply_one, hr] at h1
  have hπ := Real.pi_pos
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, Real.pi * t ∈ Icc (0 : ℝ) Real.pi := fun t ht =>
    ⟨mul_nonneg hπ.le ht.1, mul_le_of_le_one_right hπ.le ht.2⟩
  have ht : q.1 = q'.1 := mul_left_cancel₀ hπ.ne'
    (Real.injOn_cos (hmem _ hq) (hmem _ hq') (mul_left_cancel₀ hrpos h1))
  refine ⟨Prod.ext ht (radius_strictMono.injective hr), fun hb => ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hval
  simp only [halfPlane_apply_zero, hr, ← ht] at h0
  have hsin : Real.sin (Real.pi * q.1) = 0 := by
    have := mul_left_cancel₀ hrpos h0
    cases b <;> cases b' <;> simp [sign] at hb this <;> linarith
  rcases hq.1.eq_or_lt with h₀ | h₀
  · exact Or.inl h₀.symm
  rcases hq.2.eq_or_lt with h₁ | h₁
  · exact Or.inr h₁
  exact absurd hsin
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ h₀) (by nlinarith)).ne'

/-- The two half rings agree at their ends. -/
theorem half_end (b b' e : Bool) (s : ℝ) :
    half b (if e then 1 else 0, s) = half b' (if e then 1 else 0, s) := by
  apply Subtype.ext
  cases e <;> simp [half, halfPlane]

/-- The left half ring meets the right one exactly in its two ends. -/
theorem image_half_inter :
    half false '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ half true '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      {x | ∃ e : Bool, ∃ s ∈ Icc (-1 : ℝ) 1, half false (if e then 1 else 0, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, q', hq', h⟩
    rcases (half_eq_half hq.1 hq'.1 h.symm).2 (by simp) with h0 | h1
    · exact ⟨false, q.2, hq.2, by rw [← h0]; rfl⟩
    · exact ⟨true, q.2, hq.2, by rw [← h1]; rfl⟩
  · rintro ⟨e, s, hs, rfl⟩
    have : ((if e then 1 else 0 : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨by cases e <;> simp, hs⟩
    exact ⟨mem_image_of_mem _ this, ⟨_, this, half_end true false e s⟩⟩

/-- A half ring is a closed disc. -/
theorem nonempty_homeomorph_image_half (b : Bool) :
    Nonempty (half b '' (Icc 0 1 ×ˢ Icc (-1) 1) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := LadderGraph.box_homeomorph (a₀ := 0) (a₁ := 1) (b₀ := -1) (b₁ := 1)
    one_pos (by norm_num)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set _) :=
    isCompact_iff_compactSpace.1 hK
  have hi : InjOn (half b) (Icc 0 1 ×ˢ Icc (-1) 1) := fun q hq q' hq' h =>
    (half_eq_half hq.1 hq'.1 h).1
  let h₁ : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set _) ≃ₜ half b '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn _ _ hi)
      (((contMDiff_half b).continuous.comp continuous_subtype_val).subtype_mk _)
  let h₂ : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set _) ≃ₜ LadderGraph.box 0 1 (-1) 1 :=
    { toFun := fun q => ⟨!₂[q.1.1, q.1.2], by simpa [LadderGraph.box, mem_prod] using (mem_prod.1 q.2)⟩
      invFun := fun x => ⟨(x.1 0, x.1 1), x.2⟩
      left_inv := fun q => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by ext i; fin_cases i <;> simp)
      continuous_toFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => ?_)) _
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun :=
        (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).prodMk
          ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)).subtype_mk _ }
  exact ⟨h₁.symm.trans (h₂.trans e)⟩

/-- The two half rings make the closed ring `3/2 ≤ ‖x‖ ≤ 5/2`. -/
theorem image_union :
    half true '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ half false '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      {x : region | ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)} := by
  ext x
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;>
      exact show ‖halfPlane _ q‖ ∈ _ from
        (norm_halfPlane _ q).symm ▸ image_radius ▸ mem_image_of_mem _ hq.2
  · intro hx
    obtain ⟨s, hs, hsr⟩ := image_radius.symm ▸ hx
    set r := ‖(x : EuclideanSpace ℝ (Fin 2))‖ with hr
    have hrpos : 0 < r := zero_lt_one.trans x.2.1
    have hsum : (x.1 0) ^ 2 + (x.1 1) ^ 2 = r ^ 2 := by
      rw [hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hc : -1 ≤ x.1 1 / r ∧ x.1 1 / r ≤ 1 := by
      constructor
      · rw [le_div_iff₀ hrpos]; nlinarith [sq_nonneg (x.1 0)]
      · rw [div_le_iff₀ hrpos]; nlinarith [sq_nonneg (x.1 0)]
    have hπ := Real.pi_pos
    let t := Real.arccos (x.1 1 / r) / Real.pi
    have hπt : Real.pi * t = Real.arccos (x.1 1 / r) := mul_div_cancel₀ _ hπ.ne'
    have htm : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.arccos_nonneg _) hπ.le, (div_le_one hπ).2 (Real.arccos_le_pi _)⟩
    have hsin : r * Real.sin (Real.pi * t) = |x.1 0| := by
      rw [hπt, Real.sin_arccos, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrpos.le,
        ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hrpos.le]
      congr 1
      field_simp
      linarith
    have hcos : r * Real.cos (Real.pi * t) = x.1 1 := by
      rw [hπt, Real.cos_arccos hc.1 hc.2]; field_simp
    have key : ∀ b, sign b * |x.1 0| = x.1 0 → half b (t, s) = x := by
      intro b hb
      apply Subtype.ext
      show halfPlane b (t, s) = x.1
      ext i
      fin_cases i
      · show halfPlane b (t, s) 0 = x.1 0
        rw [← hb, ← hsin, halfPlane_apply_zero, hsr]; ring
      · show halfPlane b (t, s) 1 = x.1 1
        rw [← hcos, halfPlane_apply_one, hsr]
    rcases le_total 0 (x.1 0) with h0 | h0
    · exact Or.inl ⟨(t, s), ⟨htm, hs⟩, key true (by simp [sign, abs_of_nonneg h0])⟩
    · exact Or.inr ⟨(t, s), ⟨htm, hs⟩, key false (by simp [sign, abs_of_nonpos h0])⟩

/-- The core circle `‖x‖ = 2` of the ring. -/
def core : Set region := {x | ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 2}

/-- The radius in the middle of a half ring is `2`. -/
theorem radius_zero : radius 0 = 2 := by simp [radius]

/-- The core circle is the middle line of the right half ring run through twice as far. -/
theorem range_core : range (fun s : ℝ => half true (2 * s, 0)) = core := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    show ‖halfPlane true (2 * s, 0)‖ = 2
    rw [norm_halfPlane, radius_zero]
  · intro hx
    have hx' : x ∈ {y : region | ‖(y : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)} := by
      show ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)
      rw [show ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 2 from hx]; norm_num
    rw [← image_union] at hx'
    have hzero : ∀ (b : Bool) (q : ℝ × ℝ), half b q = x → q.2 = 0 := fun b q h =>
      radius_strictMono.injective (by
        rw [← norm_halfPlane b q, radius_zero, ← show ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 2 from hx,
          ← h]; rfl)
    rcases hx' with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
    · exact ⟨q.1 / 2, Subtype.ext (by simp [half, halfPlane, hzero true q rfl, mul_div_cancel₀])⟩
    · refine ⟨-q.1 / 2, Subtype.ext ?_⟩
      show halfPlane true (2 * (-q.1 / 2), 0) = halfPlane false q
      rw [show q = (q.1, 0) from Prod.ext rfl (hzero false q rfl)]
      simp [halfPlane, sign, mul_div_cancel₀, mul_neg]

/-- Vertical bands over the core circle are a framed link. -/
theorem exists_framedLink_core :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (region × ℝ),
      (L : Set (region × ℝ)) = core ×ˢ Icc (-1) 1 := by
  let γ : Fin 1 → ℝ → region := fun _ s => half true (2 * s, 0)
  have hl : ContDiff ℝ ∞ fun s : ℝ => ((2 * s, 0) : ℝ × ℝ) :=
    (contDiff_const.mul contDiff_id).prodMk contDiff_const
  have hper : ∀ i, Function.Periodic (γ i) 1 := fun _ s => by
    apply Subtype.ext
    show halfPlane true (2 * (s + 1), 0) = halfPlane true (2 * s, 0)
    simp only [halfPlane]
    rw [show Real.pi * (2 * (s + 1)) = Real.pi * (2 * s) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  have himm : ∀ i s, mfderiv 𝓘(ℝ) (𝓡 2) (γ i) s ≠ 0 := fun _ s h => by
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (γ 0) s :=
      ((contMDiff_half true).comp hl.contMDiff s).mdifferentiableAt (by simp)
    have hcomp : fderiv ℝ (fun u : ℝ => halfPlane true (2 * u, 0)) s 1 = 0 := by
      rw [← mfderiv_eq_fderiv]
      have := mfderiv_comp s ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero :
        MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : region → _) (γ 0 s)) hd
      rw [show (fun u : ℝ => halfPlane true (2 * u, 0)) = Subtype.val ∘ γ 0 from rfl, this,
        show mfderiv 𝓘(ℝ) (𝓡 2) (γ 0) s = 0 from h, ContinuousLinearMap.comp_zero]
      rfl
    have hl' : HasFDerivAt (fun u : ℝ => ((2 * u, 0) : ℝ × ℝ))
        (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod 0) s :=
      ((hasFDerivAt_id s).const_mul 2).prodMk (hasFDerivAt_const _ _)
    have hf : fderiv ℝ (fun u : ℝ => halfPlane true (2 * u, 0)) s =
        (fderiv ℝ (halfPlane true) (2 * s, 0)).comp
          (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      (((contMDiff_halfPlane true).contDiff.differentiable (by simp) _).hasFDerivAt.comp s
        hl').fderiv
    rw [hf, ContinuousLinearMap.comp_apply] at hcomp
    have := fderiv_halfPlane_injective true (2 * s, 0) (hcomp.trans (map_zero _).symm)
    simpa using congrArg Prod.fst this
  have hinj : ∀ i t t', γ i t = γ i t' → ∃ k : ℤ, t' = t + k := fun _ t t' h => by
    have hv : halfPlane true (2 * t, 0) = halfPlane true (2 * t', 0) := congrArg Subtype.val h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp [halfPlane_apply_zero, halfPlane_apply_one, radius_zero, sign] at h0 h1
    have hc : Real.cos (Real.pi * (2 * t') - Real.pi * (2 * t)) = 1 := by
      rw [Real.cos_sub, h0, h1]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (2 * t'))]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
    exact ⟨n, mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne' (by linarith)⟩
  obtain ⟨k, β, hβ, hb⟩ := exists_isBandFamily_iUnion_prod_Icc (I := 𝓡 2) (γ := γ)
    (a := fun _ => -1) (b := fun _ => 1) (fun _ => by norm_num)
    (fun _ => (contMDiff_half true).comp hl.contMDiff) hper himm hinj
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i t => BoundarylessManifold.isInteriorPoint (x := γ i t))
  refine ⟨⟨core ×ˢ Icc (-1) 1, k, β, hβ, ?_⟩, rfl⟩
  rw [← hb, show (⋃ i, range (γ i) ×ˢ Icc (-1 : ℝ) 1) = ⋃ _ : Fin 1,
    range (fun s : ℝ => half true (2 * s, 0)) ×ˢ Icc (-1 : ℝ) 1 from rfl, iUnion_const,
    range_core]

/-- The radius to which the annulus is pushed: the nearest one between `3/2` and `5/2`. -/
def clamp (r : ℝ) : ℝ := max (3 / 2) (min (5 / 2) r)

/-- The open annulus retracts by deformation onto the closed ring. -/
theorem isDeformationRetract_ring : Topology.IsDeformationRetract
    {x : region | ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)} := by
  set R : Set region := {x | ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)}
  have hclamp : ∀ r : ℝ, clamp r ∈ Icc (3 / 2 : ℝ) (5 / 2) := fun r =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let ρ : unitInterval × region → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ +
      (p.1 : ℝ) * clamp ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖
  have hρ : ∀ p, ρ p ∈ Ioo (1 : ℝ) 3 := fun p =>
    convex_Ioo (1 : ℝ) 3 p.2.2 ⟨by linarith [(hclamp ‖p.2.1‖).1], by linarith [(hclamp ‖p.2.1‖).2]⟩
      (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  let f : unitInterval × region → EuclideanSpace ℝ (Fin 2) := fun p =>
    (ρ p / ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖) • (p.2 : EuclideanSpace ℝ (Fin 2))
  have hpos : ∀ x : region, 0 < ‖(x : EuclideanSpace ℝ (Fin 2))‖ := fun x =>
    zero_lt_one.trans x.2.1
  have hnorm : ∀ p, ‖f p‖ = ρ p := fun p => by
    simp only [f, norm_smul, norm_div, Real.norm_eq_abs, abs_norm]
    rw [abs_of_pos (zero_lt_one.trans (hρ p).1), div_mul_cancel₀ _ (hpos p.2).ne']
  have hρc : Continuous ρ := by simp only [ρ, clamp]; fun_prop
  have hfc : Continuous f := (hρc.div (by fun_prop) fun p => (hpos p.2).ne').smul (by fun_prop)
  let H : C(unitInterval × region, region) :=
    ⟨fun p => ⟨f p, show 1 < ‖f p‖ ∧ ‖f p‖ < 3 by rw [hnorm]; exact hρ p⟩, hfc.subtype_mk _⟩
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), fun x => ?_,
    ⟨{ toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl,
       prop' := fun t x hx => ?_ }⟩⟩
  · show ‖f (1, x)‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)
    rw [hnorm]; simpa [ρ] using hclamp _
  · apply Subtype.ext
    show f (0, x) = (x : EuclideanSpace ℝ (Fin 2))
    simp [f, ρ, (hpos x).ne']
  · apply Subtype.ext
    have hc : clamp ‖(x : EuclideanSpace ℝ (Fin 2))‖ = ‖(x : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [clamp, min_eq_right hx.2, max_eq_right hx.1]
    show f (t, x) = (x : EuclideanSpace ℝ (Fin 2))
    simp only [f, ρ, hc]
    rw [show (1 - (t : ℝ)) * ‖(x : EuclideanSpace ℝ (Fin 2))‖ +
      (t : ℝ) * ‖(x : EuclideanSpace ℝ (Fin 2))‖ = ‖(x : EuclideanSpace ℝ (Fin 2))‖ by ring,
      div_self (hpos x).ne', one_smul]

/-- The open annulus is an open disc with one hole. -/
theorem nonempty_homeomorph_region :
    Nonempty (region ≃ₜ interior (Manifold3.discWithHoles 1)) := by
  let J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hI : ∀ z : ℂ, z ∈ interior (Manifold3.discWithHoles 1) ↔ 1 / 4 < ‖z‖ ∧ ‖z‖ < 2 := by
    intro z
    rw [Manifold3.interior_discWithHoles]
    simp [and_comm]; norm_num
  let u : region → ℂ := fun x =>
    ((7 / 8 * (‖(x : EuclideanSpace ℝ (Fin 2))‖ - 1) + 1 / 4) /
      ‖(x : EuclideanSpace ℝ (Fin 2))‖) • J x
  let w : interior (Manifold3.discWithHoles 1) → EuclideanSpace ℝ (Fin 2) := fun z =>
    ((8 / 7 * (‖(z : ℂ)‖ - 1 / 4) + 1) / ‖(z : ℂ)‖) • J.symm z
  have hxpos : ∀ x : region, 0 < ‖(x : EuclideanSpace ℝ (Fin 2))‖ := fun x =>
    zero_lt_one.trans x.2.1
  have hzpos : ∀ z : interior (Manifold3.discWithHoles 1), 0 < ‖(z : ℂ)‖ := fun z =>
    lt_trans (by norm_num) ((hI z).1 z.2).1
  have hu : ∀ x : region,
      ‖u x‖ = 7 / 8 * (‖(x : EuclideanSpace ℝ (Fin 2))‖ - 1) + 1 / 4 := fun x => by
    simp only [u, norm_smul, LinearIsometryEquiv.norm_map, norm_div, Real.norm_eq_abs, abs_norm]
    rw [abs_of_pos (by linarith [x.2.1]), div_mul_cancel₀ _ (hxpos x).ne']
  have hw : ∀ z, ‖w z‖ = 8 / 7 * (‖(z : ℂ)‖ - 1 / 4) + 1 := fun z => by
    simp only [w, norm_smul, LinearIsometryEquiv.norm_map, norm_div, Real.norm_eq_abs, abs_norm]
    rw [abs_of_pos (by linarith [((hI z).1 z.2).1]), div_mul_cancel₀ _ (hzpos z).ne']
  have hum : ∀ x, u x ∈ interior (Manifold3.discWithHoles 1) := fun x =>
    (hI _).2 (by rw [hu]; constructor <;> linarith [x.2.1, x.2.2])
  have hwm : ∀ z, w z ∈ region := fun z => by
    show 1 < ‖w z‖ ∧ ‖w z‖ < 3
    rw [hw]; constructor <;> linarith [((hI z).1 z.2).1, ((hI z).1 z.2).2]
  refine ⟨⟨⟨fun x => ⟨u x, hum x⟩, fun z => ⟨w z, hwm z⟩, fun x => ?_, fun z => ?_⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    show ((8 / 7 * (‖u x‖ - 1 / 4) + 1) / ‖u x‖) • J.symm (u x) = (x : EuclideanSpace ℝ (Fin 2))
    rw [hu]
    simp only [u, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]
    convert one_smul ℝ (x : EuclideanSpace ℝ (Fin 2)) using 2
    have := hxpos x
    have : 7 / 8 * (‖(x : EuclideanSpace ℝ (Fin 2))‖ - 1) + 1 / 4 ≠ 0 := by linarith [x.2.1]
    rw [show 8 / 7 * (7 / 8 * (‖(x : EuclideanSpace ℝ (Fin 2))‖ - 1) + 1 / 4 - 1 / 4) + 1 =
      ‖(x : EuclideanSpace ℝ (Fin 2))‖ by ring, div_mul_div_comm, mul_comm]
    exact div_self (mul_ne_zero this (hxpos x).ne')
  · apply Subtype.ext
    show ((7 / 8 * (‖w z‖ - 1) + 1 / 4) / ‖w z‖) • J (w z) = (z : ℂ)
    rw [hw]
    simp only [w, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
    convert one_smul ℝ (z : ℂ) using 2
    have := hzpos z
    have : 8 / 7 * (‖(z : ℂ)‖ - 1 / 4) + 1 ≠ 0 := by linarith [((hI z).1 z.2).1]
    rw [show 7 / 8 * (8 / 7 * (‖(z : ℂ)‖ - 1 / 4) + 1 - 1) + 1 / 4 = ‖(z : ℂ)‖ by ring,
      div_mul_div_comm, mul_comm]
    exact div_self (mul_ne_zero this (hzpos z).ne')
  · exact ((Continuous.div (by fun_prop) (by fun_prop) fun x : region => (hxpos x).ne').smul
      (J.continuous.comp continuous_subtype_val)).subtype_mk _
  · exact ((Continuous.div (by fun_prop) (by fun_prop)
      fun z : interior (Manifold3.discWithHoles 1) => (hzpos z).ne').smul
        (J.symm.continuous.comp continuous_subtype_val)).subtype_mk _

end Skein.RingGraph
