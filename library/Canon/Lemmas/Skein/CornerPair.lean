/-
Two parallel arcs around the puncture of the half-plane without the origin.
-/
import Canon.Lemmas.Skein.BoundaryOrder

/-!
# Two parallel arcs around a boundary puncture

In the closed half-plane without the origin the arc of parabola `4 x₀ = 1 - x₁²` goes around the
puncture at the origin, and so does its image under the dilation `x ↦ 2 x`, the arc
`8 x₀ = 4 - x₁²`.  The two arcs are disjoint and parallel.

## Main definitions and statements

* `Skein.PuncturedBoundary.dil`: the dilation `x ↦ 2 x` of the closed half-plane.
* `Skein.PuncturedBoundary.isOrientedCorner_incl_comp_dil`: the dilation is an
  orientation-preserving chart at the puncture of the half-plane without the origin.
* `Skein.PuncturedBoundary.image_ne_of_mul_neg`: a set with boundary points on both half-lines
  of the boundary is not the image of a set under a chart at a boundary point.
* `Skein.PuncturedBoundary.cornerPair μ ν`: the stated tangle of the two arcs, the inner one
  with the label `μ` at both ends and the outer one with the label `ν` at both ends, with
  heights increasing along the two boundary edges.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.PuncturedBoundary

open Skein.PuncturedHalfPlane Skein.HalfPlaneBoundary

/-! ### The dilation of the half-plane -/

/-- The dilation `y ↦ 2 y` of the plane. -/
def dilPlane : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero

/-- The value of the dilation of the plane. -/
theorem dilPlane_apply (y : EuclideanSpace ℝ (Fin 2)) : dilPlane y = (2 : ℝ) • y :=
  rfl

/-- The dilation `x ↦ 2 x` of the closed half-plane. -/
def dil : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 :=
  Surface.HalfSpace.restrict dilPlane fun y => by
    rw [dilPlane_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith

/-- The coordinates of the image of a point under the dilation. -/
theorem dil_val (x : EuclideanHalfSpace 2) (i : Fin 2) : (dil x).val i = 2 * x.val i := by
  change (dilPlane x.1) i = 2 * x.val i
  rw [dilPlane_apply, PiLp.smul_apply, smul_eq_mul]

/-- The dilation sends no point other than the origin to the origin. -/
theorem dil_ne_zero {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : dil x ≠ 0 := by
  rcases val_ne_zero_of_ne hx with h | h
  · exact ne_zero_of_val (Or.inl (by rw [dil_val]; exact mul_ne_zero two_ne_zero h))
  · exact ne_zero_of_val (Or.inr (by rw [dil_val]; exact mul_ne_zero two_ne_zero h))

/-- The dilation fixes the origin. -/
theorem dil_zero : dil 0 = 0 := by
  have h0 : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).val i = 0 := fun i => rfl
  exact ext_val (by rw [dil_val, h0, mul_zero]) (by rw [dil_val, h0, mul_zero])

/-- The dilation of the closed half-plane is smooth. -/
theorem contMDiff_dil : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ dil :=
  Surface.HalfSpace.contMDiff_restrict _ _ (contDiff_const_smul (2 : ℝ))

/-- The dilation of the closed half-plane preserves the standard orientation. -/
theorem preserves_dil : halfPlaneOrientation.Preserves halfPlaneOrientation dil := by
  have hd : ∀ y : EuclideanSpace ℝ (Fin 2), HasFDerivAt (dilPlane : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      y := fun y => (hasFDerivAt_id y).const_smul (2 : ℝ)
  refine (Surface.HalfSpace.preserves_restrict_iff _ _ _ fun y => (hd y).differentiableAt).2
    fun x => ?_
  rw [(hd x.1).fderiv, det_eq]
  simp

/-- The standard half-disc is closed. -/
theorem isClosed_standardHalfDisc : IsClosed standardHalfDisc := by
  have h : standardHalfDisc = ⋂ k : Fin 2, {x : EuclideanHalfSpace 2 | |x.1 k| ≤ 3} := by
    ext x
    simp [standardHalfDisc]
  rw [h]
  exact isClosed_iInter fun k => isClosed_le
    (continuous_abs.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
    continuous_const

/-! ### Sets that meet both boundary edges -/

/-- A subset of the half-plane without the origin that contains boundary points of both
half-lines of the boundary is not the image of any set under a continuous map of the half-plane
that sends exactly the boundary line to the boundary: such a map sends the boundary line into
one of the two half-lines. -/
theorem image_ne_of_mul_neg {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane} (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0)
    (C : Set (EuclideanHalfSpace 2)) {A : Set puncturedHalfPlane} {p q : puncturedHalfPlane}
    (hp : p ∈ A) (hq : q ∈ A) (hp0 : (p : EuclideanHalfSpace 2).val 0 = 0)
    (hq0 : (q : EuclideanHalfSpace 2).val 0 = 0)
    (hpq : (p : EuclideanHalfSpace 2).val 1 * (q : EuclideanHalfSpace 2).val 1 < 0) :
    ψ '' C ≠ A := by
  intro he
  rw [← he] at hp hq
  obtain ⟨a, -, rfl⟩ := hp
  obtain ⟨b, -, rfl⟩ := hq
  have ha : a = bd (a.val 1) :=
    ext_val (by simpa [bd] using (hb a).1 ((mem_boundary_iff _).2 hp0)) (by simp [bd])
  have hb' : b = bd (b.val 1) :=
    ext_val (by simpa [bd] using (hb b).1 ((mem_boundary_iff _).2 hq0)) (by simp [bd])
  have hpos := val_one_mul_pos hc hb (a.val 1) (b.val 1)
  rw [← ha, ← hb'] at hpos
  exact lt_asymm hpos hpq

/-! ### The dilation as a chart at the puncture -/

/-- The identity of the half-plane, as a map to the half-plane without the origin, is an
orientation-preserving chart at the puncture: the image of the standard curve, the arc of
parabola `4 x₀ = 1 - x₁²`, joins the two half-lines of the boundary and cuts off no
half-disc. -/
theorem isOrientedCorner_incl :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens puncturedHalfPlane) incl := by
  refine ⟨contMDiffOn_incl, fun x hx => preservesAt_incl _ hx,
    isClosedEmbedding_incl isClosed_standardHalfDisc, fun x hx => incl_mem_boundary_iff hx, ?_⟩
  rintro ⟨ψ', hψ', he⟩
  exact image_ne_image_of_boundary_iff hψ'.1.continuous hψ'.2.2.2 he

/-- The dilation `x ↦ 2 x`, as a map to the half-plane without the origin, is an
orientation-preserving chart at the puncture: the image of the standard curve, the arc of
parabola `8 x₀ = 4 - x₁²`, is a corner arc at the origin. -/
theorem isOrientedCorner_incl_comp_dil :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (incl ∘ dil) := by
  refine ⟨?_, fun x hx => ?_, ?_, fun x hx => ?_, ?_⟩
  · exact contMDiffOn_incl.comp contMDiff_dil.contMDiffOn fun x hx => dil_ne_zero hx
  · have h1 := preservesAt_incl halfPlaneOrientation (dil_ne_zero hx)
    have h2 : halfPlaneOrientation.PreservesAt halfPlaneOrientation dil x := preserves_dil x
    exact Manifold.Orientation.PreservesAt.comp h1 h2
      (((contMDiffOn_incl _ (dil_ne_zero hx)).contMDiffAt
        (isOpen_compl_zero.mem_nhds (dil_ne_zero hx))).mdifferentiableAt (by simp))
      (contMDiff_dil.mdifferentiableAt (by simp))
  · have hval : (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ∘
        (standardHalfDisc \ {0}).domRestrict (incl ∘ dil) = dil ∘ Subtype.val := by
      funext x
      exact coe_incl (dil_ne_zero x.2.2)
    have hcont : Continuous ((standardHalfDisc \ {0}).domRestrict (incl ∘ dil)) := by
      refine continuous_induced_rng.2 ?_
      rw [hval]
      exact dil.continuous.comp continuous_subtype_val
    refine ⟨Topology.IsEmbedding.of_comp hcont continuous_subtype_val ?_, ?_⟩
    · rw [hval]
      exact dil.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    · have hr : range ((standardHalfDisc \ {0}).domRestrict (incl ∘ dil)) =
          (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ⁻¹'
            (dil '' standardHalfDisc) := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x, x.2.1, (coe_incl (dil_ne_zero x.2.2)).symm⟩
        · rintro ⟨x, hx, hxy⟩
          have hx0 : x ≠ 0 := by
            rintro rfl
            refine y.2 ?_
            rw [← hxy]
            exact dil_zero
          refine ⟨⟨x, hx, hx0⟩, Subtype.ext ?_⟩
          exact (coe_incl (dil_ne_zero hx0)).trans hxy
      rw [hr]
      exact (dil.isClosed_image.2 isClosed_standardHalfDisc).preimage continuous_subtype_val
  · change incl (dil x) ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0
    rw [incl_mem_boundary_iff (dil_ne_zero hx), dil_val]
    constructor <;> intro h <;> linarith
  · rintro ⟨ψ', hψ', he⟩
    have hmem : ∀ b : ℝ, b ^ 2 = 1 → incl (dil (bd b)) ∈ (incl ∘ dil) '' cornerCurve := by
      intro b hb
      refine mem_image_of_mem (incl ∘ dil) ?_
      change 4 * (bd b).val 0 = 1 - (bd b).val 1 ^ 2
      simp only [bd, pt_val_zero, pt_val_one, hb]
      norm_num
    have hcoe : ∀ b : ℝ, b ≠ 0 → (incl (dil (bd b)) : EuclideanHalfSpace 2) = dil (bd b) :=
      fun b hb => coe_incl (dil_ne_zero (ne_zero_of_val (Or.inr (by simpa [bd] using hb))))
    refine image_ne_of_mul_neg hψ'.1.continuous hψ'.2.2.2 cornerCurve (hmem 1 (by norm_num))
      (hmem (-1) (by norm_num)) ?_ ?_ ?_ he
    · rw [hcoe 1 one_ne_zero, dil_val]
      simp [bd]
    · rw [hcoe (-1) (by norm_num), dil_val]
      simp [bd]
    · rw [hcoe 1 one_ne_zero, hcoe (-1) (by norm_num), dil_val, dil_val]
      simp [bd]

/-! ### The two curves around the origin -/

/-- The outer curve around the origin: the arc of parabola `t ↦ (2 t (1 - t), 4 t - 2)`, the
image under the dilation of the curve around the origin.  It runs from the boundary point
`(0, -2)` through the point `(1/2, 0)` to the boundary point `(0, 2)`. -/
def outerCurve (t : ℝ) : puncturedHalfPlane :=
  ⟨dil (arch (fun t => 2 * t - 1) t), dil_ne_zero (arch_ne_zero t)⟩

/-- The outer curve is the image of the curve around the origin under the dilation. -/
theorem outerCurve_eq (t : ℝ) : outerCurve t = (incl ∘ dil) (arch (fun t => 2 * t - 1) t) :=
  (incl_coe (outerCurve t)).symm

/-- The first coordinate of a point of the curve around the origin. -/
theorem curve_val_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve t : EuclideanHalfSpace 2).val 0 = t * (1 - t) := by
  change (arch (fun t => 2 * t - 1) t).val 0 = t * (1 - t)
  rw [arch_val_zero, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]

/-- The second coordinate of a point of the curve around the origin. -/
theorem curve_val_one (t : ℝ) : (curve t : EuclideanHalfSpace 2).val 1 = 2 * t - 1 :=
  rfl

/-- The first coordinate of a point of the outer curve. -/
theorem outerCurve_val_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (outerCurve t : EuclideanHalfSpace 2).val 0 = 2 * (t * (1 - t)) := by
  change (dil (arch (fun t => 2 * t - 1) t)).val 0 = 2 * (t * (1 - t))
  rw [dil_val, arch_val_zero, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]

/-- The second coordinate of a point of the outer curve. -/
theorem outerCurve_val_one (t : ℝ) :
    (outerCurve t : EuclideanHalfSpace 2).val 1 = 2 * (2 * t - 1) := by
  change (dil (arch (fun t => 2 * t - 1) t)).val 1 = 2 * (2 * t - 1)
  rw [dil_val, arch_val_one]

/-- The outer curve is injective. -/
theorem injective_outerCurve : Function.Injective outerCurve := by
  intro t t' e
  have h := congrArg (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) e
  simp only [outerCurve_val_one] at h
  linarith

/-- The curve around the origin and the outer curve do not meet. -/
theorem curve_ne_outerCurve {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    curve t ≠ outerCurve t' := by
  intro e
  have h0 := congrArg (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 0) e
  have h1 := congrArg (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) e
  simp only [curve_val_zero ht, outerCurve_val_zero ht', curve_val_one, outerCurve_val_one]
    at h0 h1
  have ht2 : t = 2 * t' - 1 / 2 := by linarith
  rw [ht2] at h0
  nlinarith [sq_nonneg (t' - 1 / 2)]

/-- The outer curve is smooth on `[0, 1]`. -/
theorem contMDiffOn_outerCurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ outerCurve (Icc 0 1) := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  exact fun t ht => contMDiffWithinAt_of_coe
    ((contMDiff_dil.comp_contMDiffOn (contMDiffOn_arch hg)) t ht)

/-- The outer curve meets the boundary exactly at its two ends. -/
theorem outerCurve_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    outerCurve t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1 := by
  rw [← curve_mem_boundary_iff ht, mem_boundary_iff, mem_boundary_iff, outerCurve_val_zero ht,
    curve_val_zero ht]
  constructor <;> intro h <;> linarith

/-- The inner arc joins the two half-lines of the boundary: it is not the image of any set
under a continuous map of the half-plane that sends exactly the boundary line to the
boundary. -/
theorem image_ne_innerArc {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane} (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0)
    (C : Set (EuclideanHalfSpace 2)) : ψ '' C ≠ curve '' Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine image_ne_of_mul_neg hc hb C (p := curve 0) (q := curve 1) ⟨0, h0, rfl⟩ ⟨1, h1, rfl⟩
    ?_ ?_ ?_
  · rw [curve_val_zero h0]
    norm_num
  · rw [curve_val_zero h1]
    norm_num
  · rw [curve_val_one, curve_val_one]
    norm_num

/-- The outer arc joins the two half-lines of the boundary: it is not the image of any set
under a continuous map of the half-plane that sends exactly the boundary line to the
boundary. -/
theorem image_ne_outerArc {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane} (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0)
    (C : Set (EuclideanHalfSpace 2)) : ψ '' C ≠ outerCurve '' Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine image_ne_of_mul_neg hc hb C (p := outerCurve 0) (q := outerCurve 1) ⟨0, h0, rfl⟩
    ⟨1, h1, rfl⟩ ?_ ?_ ?_
  · rw [outerCurve_val_zero h0]
    norm_num
  · rw [outerCurve_val_zero h1]
    norm_num
  · rw [outerCurve_val_one, outerCurve_val_one]
    norm_num

/-- The two curves around the origin: the inner one and the outer one. -/
def pairCurve : Fin 2 → ℝ → puncturedHalfPlane :=
  ![curve, outerCurve]

/-- The heights of the two curves: the inner one rises from `0` to `1`, and the outer one from
`2/5` to `3/5`. -/
def pairHeight : Fin 2 → ℝ → ℝ :=
  ![fun t => t, fun t => (2 + t) / 5]

/-- The half-widths of the bands over the two curves. -/
def pairWidth : Fin 2 → ℝ :=
  ![1 / 4, 1 / 20]

/-- The vertical bands over the two curves around the origin form a boundary tangle of the
thickened half-plane without the origin. -/
theorem isTangleParam_cornerPair :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) (fun i : Fin 0 => i.elim0)
      (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (pairWidth j)) := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ curve (Icc 0 1) := fun t ht =>
    contMDiffWithinAt_of_coe (contMDiffOn_arch hg t ht)
  have hπ : ∀ y : puncturedHalfPlane, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
      (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) y := fun y =>
    (Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp _
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  refine isTangleParam_verticalArcs (isBandFamily_fin_zero _ _) ?_
    (Fin.forall_fin_two.2 ⟨hsm, contMDiffOn_outerCurve⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨contDiffOn_id, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_
    (Fin.forall_fin_two.2 ⟨fun t ht => curve_mem_boundary_iff ht,
      fun t ht => outerCurve_mem_boundary_iff ht⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro t ht
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 2) (hπ _)
      (hsm.mdifferentiableOn (by simp) t ht) (uniqueDiffOn_Icc zero_lt_one t ht) ?_ two_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).sub_const 1
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  · intro t ht
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 4) (hπ _)
      (contMDiffOn_outerCurve.mdifferentiableOn (by simp) t ht)
      (uniqueDiffOn_Icc zero_lt_one t ht) ?_ four_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => 2 * (2 * s - 1)) (2 * (2 * 1)) t :=
      (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul 2
    have h2 : (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) ∘ pairCurve 1 =
        fun s : ℝ => 2 * (2 * s - 1) := funext outerCurve_val_one
    have e : (2 * (2 * 1) : ℝ) = 4 := by norm_num
    rw [e] at h1
    rw [h2]
    exact h1.hasDerivWithinAt
  · exact (contDiff_const.add contDiff_id).div_const 5 |>.contDiffOn
  · change (0 : ℝ) < 1 / 4
    norm_num
  · change (0 : ℝ) < 1 / 20
    norm_num
  · intro j j' t ht t' ht' h
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, injective_curve h⟩
    · exact absurd h (curve_ne_outerCurve ht ht')
    · exact absurd h.symm (curve_ne_outerCurve ht' ht)
    · exact Or.inl ⟨rfl, injective_outerCurve h⟩
  · exact ⟨(curve_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (curve_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · exact ⟨(outerCurve_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (outerCurve_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · intro j j' t ht t' ht' _
    rw [lt_abs]
    fin_cases j <;> fin_cases j' <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      norm_num [pairWidth, pairHeight]

/-! ### The two arcs as a stated tangle -/

section CornerPair

variable {L : Type*} (μ ν : L)

/-- The two parallel arcs around the origin of the half-plane without the origin, as a stated
tangle.  The inner arc is the vertical ribbon of half-width `1/4` over the arc of parabola
`4 x₀ = 1 - x₁²`, rising from the height `0` over `(0, -1)` to the height `1` over `(0, 1)`, with
the label `μ` at both ends.  The outer arc is the vertical ribbon of half-width `1/20` over the
arc of parabola `8 x₀ = 4 - x₁²`, rising from the height `2/5` over `(0, -2)` to the height `3/5`
over `(0, 2)`, with the label `ν` at both ends. -/
def cornerPair : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (pairWidth j)),
    bandEnds (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (pairWidth j))
      (fun j _ => ![μ, ν] j)),
    ⟨0, 2, fun i => i.elim0,
      fun j => verticalBand (pairCurve j) (pairHeight j) (pairWidth j), fun j _ => ![μ, ν] j,
      isTangleParam_cornerPair, rfl, rfl⟩⟩

/-- The points of the two arcs: those over a point `curve t` of the inner curve whose height
differs from `t` by at most `1/4`, and those over a point `outerCurve t` of the outer curve
whose height differs from `(2 + t) / 5` by at most `1/20`. -/
theorem mem_cornerPair_bands (p : puncturedHalfPlane × ℝ) :
    p ∈ (cornerPair μ ν).1.1 ↔
      (∃ t ∈ Icc (0 : ℝ) 1, p.1 = curve t ∧ |p.2 - t| ≤ 1 / 4) ∨
        ∃ t ∈ Icc (0 : ℝ) 1, p.1 = outerCurve t ∧ |p.2 - (2 + t) / 5| ≤ 1 / 20 := by
  change p ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
    (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (pairWidth j)) ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion, Fin.exists_fin_two]
  refine or_congr ?_ ?_
  · change p ∈ verticalBand curve (fun t => t) (1 / 4) '' bandRect ↔ _
    rw [image_verticalBand_bandRect _ _ (by norm_num)]
    rfl
  · change p ∈ verticalBand outerCurve (fun t => (2 + t) / 5) (1 / 20) '' bandRect ↔ _
    rw [image_verticalBand_bandRect _ _ (by norm_num)]
    rfl

/-- The end of the inner arc over the boundary point `(0, -1)`, at the height `0`, has the
label `μ`. -/
theorem inner_mem_cornerPair_ends :
    ((curve 0, (0 : ℝ)) : puncturedHalfPlane × ℝ) ∈ (cornerPair μ ν).1.2 μ :=
  ⟨0, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, Prod.ext rfl (by simp [pairHeight])⟩⟩

/-- The end of the outer arc over the boundary point `(0, -2)`, at the height `2/5`, has the
label `ν`. -/
theorem outer_mem_cornerPair_ends :
    ((outerCurve 0, (2 / 5 : ℝ)) : puncturedHalfPlane × ℝ) ∈ (cornerPair μ ν).1.2 ν :=
  ⟨1, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, Prod.ext rfl (by simp [pairHeight])⟩⟩

/-- An end of the two arcs, when all four ends carry the same label, has this label. -/
theorem eq_of_mem_cornerPair_ends (ε : L) {l : L} {p : puncturedHalfPlane × ℝ}
    (hp : p ∈ (cornerPair ε ε).1.2 l) : l = ε := by
  obtain ⟨j, s, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hp <;> fin_cases j <;> exact h.symm

/-- An end of the two arcs with the label `l` lies over the inner curve and `μ = l`, or over
the outer curve and `ν = l`. -/
theorem cases_of_mem_cornerPair_ends {l : L} {p : puncturedHalfPlane × ℝ}
    (hp : p ∈ (cornerPair μ ν).1.2 l) :
    (μ = l ∧ p.1 ∈ curve '' Icc (0 : ℝ) 1) ∨ (ν = l ∧ p.1 ∈ outerCurve '' Icc (0 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨j, s, -, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := hp <;> fin_cases j
  · exact Or.inl ⟨h, 0, h0, rfl⟩
  · exact Or.inr ⟨h, 0, h0, rfl⟩
  · exact Or.inl ⟨h, 1, h1, rfl⟩
  · exact Or.inr ⟨h, 1, h1, rfl⟩

/-- The two arcs stand over the union of the two curves around the origin. -/
theorem fst_image_cornerPair :
    Prod.fst '' (cornerPair μ ν).1.1 = curve '' Icc (0 : ℝ) 1 ∪ outerCurve '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_cornerPair_bands μ ν p).1 hp with ⟨t, ht, e, -⟩ | ⟨t, ht, e, -⟩
    · exact Or.inl ⟨t, ht, e.symm⟩
    · exact Or.inr ⟨t, ht, e.symm⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨(curve t, t), (mem_cornerPair_bands μ ν _).2 (Or.inl ⟨t, ht, rfl, ?_⟩), rfl⟩
      rw [sub_self, abs_zero]
      norm_num
    · refine ⟨(outerCurve t, (2 + t) / 5),
        (mem_cornerPair_bands μ ν _).2 (Or.inr ⟨t, ht, rfl, ?_⟩), rfl⟩
      rw [sub_self, abs_zero]
      norm_num

/-- The points of the two arcs over one point of the surface form an interval of the vertical
line. -/
theorem ordConnected_cornerPair (z : puncturedHalfPlane) :
    {h : ℝ | (z, h) ∈ (cornerPair μ ν).1.1}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  rcases (mem_cornerPair_bands μ ν _).1 ha with ⟨t, ht, e, ha'⟩ | ⟨t, ht, e, ha'⟩ <;>
    rcases (mem_cornerPair_bands μ ν _).1 hb with ⟨t', ht', e', hb'⟩ | ⟨t', ht', e', hb'⟩
  · have htt : t = t' := injective_curve (e.symm.trans e')
    subst htt
    refine (mem_cornerPair_bands μ ν _).2 (Or.inl ⟨t, ht, e, ?_⟩)
    rw [abs_le] at ha' hb' ⊢
    exact ⟨by linarith [ha'.1, hc.1], by linarith [hb'.2, hc.2]⟩
  · exact absurd (e.symm.trans e') (curve_ne_outerCurve ht ht')
  · exact absurd (e'.symm.trans e) (curve_ne_outerCurve ht' ht)
  · have htt : t = t' := injective_outerCurve (e.symm.trans e')
    subst htt
    refine (mem_cornerPair_bands μ ν _).2 (Or.inr ⟨t, ht, e, ?_⟩)
    rw [abs_le] at ha' hb' ⊢
    exact ⟨by linarith [ha'.1, hc.1], by linarith [hb'.2, hc.2]⟩

/-- A point of the two arcs over a boundary point lies in one of the four ends: over `(0, -1)`
at a height in `[-1/4, 1/4]`, over `(0, 1)` at a height in `[3/4, 5/4]`, over `(0, -2)` at a
height in `[7/20, 9/20]`, or over `(0, 2)` at a height in `[11/20, 13/20]`. -/
theorem cases_of_mem_cornerPair {p : puncturedHalfPlane × ℝ} (hp : p ∈ (cornerPair μ ν).1.1)
    (hp0 : (p.1 : EuclideanHalfSpace 2).val 0 = 0) :
    ((p.1 : EuclideanHalfSpace 2).val 1 = -1 ∧ |p.2| ≤ 1 / 4) ∨
      ((p.1 : EuclideanHalfSpace 2).val 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4) ∨
      ((p.1 : EuclideanHalfSpace 2).val 1 = -2 ∧ |p.2 - 2 / 5| ≤ 1 / 20) ∨
      ((p.1 : EuclideanHalfSpace 2).val 1 = 2 ∧ |p.2 - 3 / 5| ≤ 1 / 20) := by
  rcases (mem_cornerPair_bands μ ν p).1 hp with ⟨t, ht, e, h⟩ | ⟨t, ht, e, h⟩
  · rw [e, curve_val_zero ht] at hp0
    rw [e, curve_val_one]
    rcases mul_eq_zero.1 hp0 with h0 | h0
    · subst h0
      exact Or.inl ⟨by norm_num, by simpa using h⟩
    · have h1 : t = 1 := by linarith
      subst h1
      exact Or.inr (Or.inl ⟨by norm_num, h⟩)
  · rw [e, outerCurve_val_zero ht] at hp0
    rw [e, outerCurve_val_one]
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hp0).resolve_left two_ne_zero) with h0 | h0
    · subst h0
      refine Or.inr (Or.inr (Or.inl ⟨by norm_num, ?_⟩))
      have e2 : ((2 : ℝ) + 0) / 5 = 2 / 5 := by norm_num
      rwa [e2] at h
    · have h1 : t = 1 := by linarith
      subst h1
      refine Or.inr (Or.inr (Or.inr ⟨by norm_num, ?_⟩))
      have e2 : ((2 : ℝ) + 1) / 5 = 3 / 5 := by norm_num
      rwa [e2] at h

/-- **The heights of the two arcs increase along both boundary edges.**  Let two points of the
two arcs lie over boundary points of the same half-line of the boundary, the first over the
higher boundary point.  Then the first point is lower than the second: on the half-line
`x₁ > 0` the end of the outer arc is below the end of the inner arc, and on the half-line
`x₁ < 0` the end of the inner arc is below the end of the outer arc. -/
theorem snd_lt_snd_of_mem_cornerPair {p q : puncturedHalfPlane × ℝ}
    (hp : p ∈ (cornerPair μ ν).1.1) (hq : q ∈ (cornerPair μ ν).1.1)
    (hp0 : (p.1 : EuclideanHalfSpace 2).val 0 = 0) (hq0 : (q.1 : EuclideanHalfSpace 2).val 0 = 0)
    (hpos : 0 < (p.1 : EuclideanHalfSpace 2).val 1 * (q.1 : EuclideanHalfSpace 2).val 1)
    (hlt : (q.1 : EuclideanHalfSpace 2).val 1 < (p.1 : EuclideanHalfSpace 2).val 1) :
    p.2 < q.2 := by
  rcases cases_of_mem_cornerPair μ ν hp hp0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases cases_of_mem_cornerPair μ ν hq hq0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3] at hpos hlt <;> rw [abs_le] at h2 h4 <;> linarith [h2.1, h2.2, h4.1, h4.2]

end CornerPair

/-! ### The components of the union of the two curves -/

/-- If `A` and `B` are disjoint closed sets and `A` is connected, then `A` is the connected
component in `A ∪ B` of each of its points. -/
theorem connectedComponentIn_union_left {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsPreconnected A) (hAc : IsClosed A) (hBc : IsClosed B) (hAB : Disjoint A B) {x : X}
    (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  refine Subset.antisymm (fun y hy => ?_) (hA.subset_connectedComponentIn hx subset_union_left)
  have hsub : connectedComponentIn (A ∪ B) x ⊆ A ∪ B := connectedComponentIn_subset _ _
  rcases hsub hy with h | h
  · exact h
  · obtain ⟨z, -, hzA, hzB⟩ := (isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn)
      A B hAc hBc hsub ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩ ⟨y, hy, h⟩
    exact absurd hzB (disjoint_left.1 hAB hzA)

/-- The outer curve is continuous on `[0, 1]`. -/
theorem continuousOn_outerCurve : ContinuousOn outerCurve (Icc 0 1) :=
  contMDiffOn_outerCurve.continuousOn

/-- The inner arc is connected. -/
theorem isPreconnected_innerArc : IsPreconnected (curve '' Icc (0 : ℝ) 1) :=
  isPreconnected_Icc.image _ continuousOn_curve

/-- The outer arc is connected. -/
theorem isPreconnected_outerArc : IsPreconnected (outerCurve '' Icc (0 : ℝ) 1) :=
  isPreconnected_Icc.image _ continuousOn_outerCurve

/-- The inner arc is closed. -/
theorem isClosed_innerArc : IsClosed (curve '' Icc (0 : ℝ) 1) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact (isCompact_Icc.image_of_continuousOn continuousOn_curve).isClosed

/-- The outer arc is closed. -/
theorem isClosed_outerArc : IsClosed (outerCurve '' Icc (0 : ℝ) 1) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact (isCompact_Icc.image_of_continuousOn continuousOn_outerCurve).isClosed

/-- The inner arc and the outer arc are disjoint. -/
theorem disjoint_arcs : Disjoint (curve '' Icc (0 : ℝ) 1) (outerCurve '' Icc (0 : ℝ) 1) := by
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  exact curve_ne_outerCurve ht ht' e.symm

/-- The component of a point of the inner arc in the union of the two arcs is the inner arc. -/
theorem connectedComponentIn_pair_inner {x : puncturedHalfPlane}
    (hx : x ∈ curve '' Icc (0 : ℝ) 1) :
    connectedComponentIn (curve '' Icc (0 : ℝ) 1 ∪ outerCurve '' Icc (0 : ℝ) 1) x =
      curve '' Icc (0 : ℝ) 1 :=
  connectedComponentIn_union_left isPreconnected_innerArc isClosed_innerArc isClosed_outerArc
    disjoint_arcs hx

/-- The component of a point of the outer arc in the union of the two arcs is the outer arc. -/
theorem connectedComponentIn_pair_outer {x : puncturedHalfPlane}
    (hx : x ∈ outerCurve '' Icc (0 : ℝ) 1) :
    connectedComponentIn (curve '' Icc (0 : ℝ) 1 ∪ outerCurve '' Icc (0 : ℝ) 1) x =
      outerCurve '' Icc (0 : ℝ) 1 := by
  rw [union_comm]
  exact connectedComponentIn_union_left isPreconnected_outerArc isClosed_outerArc
    isClosed_innerArc disjoint_arcs.symm hx

/-- The outer arc is the image of the arc of parabola `4 x₀ = 1 - x₁²` under the dilation. -/
theorem image_cornerCurve_dil : (incl ∘ dil) '' cornerCurve = outerCurve '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : incl x ∈ curve '' Icc (0 : ℝ) 1 := by
      rw [← image_cornerCurve_eq]
      exact mem_image_of_mem _ hx
    obtain ⟨t, ht, e⟩ := h1
    have hx' : arch (fun t => 2 * t - 1) t = x := by
      have h2 := congrArg (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) e
      rwa [coe_incl (ne_zero_of_mem_cornerCurve hx)] at h2
    exact ⟨t, ht, by rw [outerCurve_eq, hx']⟩
  · rintro ⟨t, ht, rfl⟩
    rw [outerCurve_eq]
    refine mem_image_of_mem _ ?_
    have h1 : curve t ∈ incl '' cornerCurve := by
      rw [image_cornerCurve_eq]
      exact ⟨t, ht, rfl⟩
    obtain ⟨x, hx, e⟩ := h1
    have hx' : x = arch (fun t => 2 * t - 1) t := by
      have h2 := congrArg (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) e
      rwa [coe_incl (ne_zero_of_mem_cornerCurve hx)] at h2
    rw [← hx']
    exact hx

/-- The union of the two arcs around the origin is a system of two disjoint properly embedded
arcs of the half-plane without the origin. -/
theorem exists_isRelMulticurve_pair :
    ∃ P : Set puncturedHalfPlane, Surface.IsRelMulticurve (𝓡∂ 2) P
      (curve '' Icc (0 : ℝ) 1 ∪ outerCurve '' Icc (0 : ℝ) 1) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set γ : Fin 2 → unitInterval → puncturedHalfPlane :=
    ![fun t => curve t, fun t => outerCurve t] with hγ
  have hemb : ∀ j, Topology.IsEmbedding (γ j) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ((continuousOn_iff_continuous_domRestrict.1 continuousOn_curve).isClosedEmbedding
        fun t t' h => Subtype.ext (injective_curve h)).isEmbedding
    · exact ((continuousOn_iff_continuous_domRestrict.1
        continuousOn_outerCurve).isClosedEmbedding
        fun t t' h => Subtype.ext (injective_outerCurve h)).isEmbedding
  have hb : ∀ j t, γ j t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1 := by
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · change curve t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1
      rw [curve_mem_boundary_iff t.2]
      exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
        (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
    · change outerCurve t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1
      rw [outerCurve_mem_boundary_iff t.2]
      exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
        (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  have hr0 : range (γ 0) = curve '' Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hr1 : range (γ 1) = outerCurve '' Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨{x | ∃ j, γ j 0 = x ∨ γ j 1 = x}, 0, 2, Fin.elim0, γ, fun i => i.elim0,
    fun j => ⟨hemb j, hb j⟩, fun i => i.elim0, ?_, fun i => i.elim0, ?_, rfl⟩
  · intro j j' hjj'
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hjj'
    · change Disjoint (range (γ 0)) (range (γ 1))
      rw [hr0, hr1]
      exact disjoint_arcs
    · change Disjoint (range (γ 1)) (range (γ 0))
      rw [hr0, hr1]
      exact disjoint_arcs.symm
    · exact absurd rfl hjj'
  · rw [iUnion_of_empty, empty_union]
    ext z
    rw [mem_iUnion, Fin.exists_fin_two, hr0, hr1]
    rfl

/-! ### The direction of the boundary -/

/-- An orientation-preserving chart of the half-plane without the origin at a boundary point
is, followed by the inclusion, such a chart of the closed half-plane. -/
theorem isOrientedHalfDisc_val_comp {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}
    (hψ : IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ψ) :
    IsOrientedHalfDisc halfPlaneOrientation (Subtype.val ∘ ψ) := by
  refine ⟨contMDiff_subtype_val.comp hψ.1, fun x => ?_,
    fun x hx y hy h => hψ.2.2.1 hx hy (Subtype.ext h), fun x => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.restrictOpens_preserves halfPlaneOrientation puncturedHalfPlane (ψ x))
      (hψ.2.1 x) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hψ.1.mdifferentiableAt (by simp))
  · change (ψ x : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0
    rw [Surface.HalfSpace.mem_boundary_iff, ← PuncturedHalfPlane.mem_boundary_iff, hψ.2.2.2 x]

/-- The boundary of the half-plane without the origin runs in the direction of decreasing
second coordinate: an orientation-preserving chart at a boundary point sends the lower of two
points of the boundary line to the lower of their images. -/
theorem val_one_lt_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}
    (hψ : IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ψ)
    {x y : EuclideanHalfSpace 2} (hx : x.1 0 = 0) (hy : y.1 0 = 0) (hyx : y.1 1 < x.1 1) :
    (ψ y : EuclideanHalfSpace 2).val 1 < (ψ x : EuclideanHalfSpace 2).val 1 :=
  snd_lt_snd_of_isOrientedHalfDisc (isOrientedHalfDisc_val_comp hψ) hx hy hyx

end Skein.PuncturedBoundary
