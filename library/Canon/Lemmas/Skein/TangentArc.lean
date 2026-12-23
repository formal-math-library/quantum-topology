/-
An arc of the closed half-plane that touches the boundary line at its two end points.
-/
import Canon.Lemmas.Skein.TwoPunctures

/-!
# An arc that touches the boundary

A stated tangle may meet the boundary of the thickened surface tangentially, so its projection
to the surface may touch the boundary at an end point.  Here is the simplest example in the
closed half-plane `{x₀ ≥ 0}`: the arc `x₀ = (x₁ (1 - x₁))²`, `0 ≤ x₁ ≤ 1`, which touches the
boundary line at both of its end points and cuts off a half-disc.  It is the image of the arc of
parabola `x₀ = x₁ (1 - x₁)` under the map `(x₀, x₁) ↦ (x₀², x₁)`, a homeomorphism of the closed
half-plane that keeps every boundary point; the differential of this map at a boundary point is
not invertible, so it is no chart of the half-plane as a smooth surface.

## Main definitions and statements

* `Skein.TangentArc.sq`: the map `(x₀, x₁) ↦ (x₀², x₁)` of the closed half-plane; it is
  continuous and injective and sends exactly the boundary points to boundary points.
* `Skein.TangentArc.tangentCurve`: the curve `t ↦ ((t (1 - t))², t)`;
  `Skein.TangentArc.tangentArc`: its image for `0 ≤ t ≤ 1`.
* `Skein.TangentArc.image_cornerCurve_eq_tangentArc`: the arc is the image of the standard curve
  `4 x₀ = 1 - x₁²` under the map `(x₀, x₁) ↦ (x₀², (x₁ + 1) / 2)`.
* `Skein.TangentArc.exists_isRelMulticurve_tangentArc`: the arc is a properly embedded arc.
* `Skein.TangentArc.image_cornerCurve_ne_tangentArc`: no smooth map of the half-plane to itself
  with injective differential that sends exactly the boundary line to the boundary line carries
  the standard curve onto the arc.
* `Skein.TangentArc.tangentTangle h₀ h₁ hh ε₀ ε₁`: the stated tangle of the vertical band over
  the arc, from the height `h₀` with the label `ε₀` to the height `h₁` with the label `ε₁`; it
  stands vertically over the arc, and it is positively ordered when `h₁ < h₀`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.TangentArc

open Skein.HalfPlaneBoundary Skein.PuncturedHalfPlane Skein.TwoPunctures

/-! ### The map `(x₀, x₁) ↦ (x₀², x₁)` -/

/-- The map `(x₀, x₁) ↦ (x₀², x₁)` of the closed half-plane. -/
def sq (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  pt (x.val 0 ^ 2) (x.val 1) (sq_nonneg _)

/-- The first coordinate of `Skein.TangentArc.sq x`. -/
theorem sq_val_zero (x : EuclideanHalfSpace 2) : (sq x).val 0 = x.val 0 ^ 2 :=
  pt_val_zero _ _ _

/-- The second coordinate of `Skein.TangentArc.sq x`. -/
theorem sq_val_one (x : EuclideanHalfSpace 2) : (sq x).val 1 = x.val 1 :=
  pt_val_one _ _ _

/-- The first coordinate of a point of the half-plane depends continuously on the point. -/
theorem continuous_val_zero : Continuous fun x : EuclideanHalfSpace 2 => x.val 0 :=
  (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val

/-- The map `(x₀, x₁) ↦ (x₀², x₁)` is continuous. -/
theorem continuous_sq : Continuous sq :=
  continuous_pt (continuous_val_zero.pow 2) continuous_val_one _

/-- The map `(x₀, x₁) ↦ (x₀², x₁)` of the closed half-plane is injective. -/
theorem injective_sq : Function.Injective sq := by
  intro x y h
  have h0 : x.val 0 ^ 2 = y.val 0 ^ 2 := by
    rw [← sq_val_zero x, ← sq_val_zero y, h]
  have h1 : x.val 1 = y.val 1 := by
    rw [← sq_val_one x, ← sq_val_one y, h]
  exact ext_val (by nlinarith [x.2, y.2]) h1

/-- The map `(x₀, x₁) ↦ (x₀², x₁)` sends exactly the boundary points of the half-plane to
boundary points. -/
theorem sq_mem_boundary_iff (x : EuclideanHalfSpace 2) :
    sq x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.val 0 = 0 := by
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff, sq_val_zero]
  exact sq_eq_zero_iff

/-! ### The arc -/

/-- The curve `t ↦ ((t (1 - t))², t)` of the closed half-plane, which for `0 ≤ t ≤ 1` runs from
the boundary point `(0, 0)` to the boundary point `(0, 1)` and touches the boundary line at
both. -/
def tangentCurve (t : ℝ) : EuclideanHalfSpace 2 :=
  pt ((t * (1 - t)) ^ 2) t (sq_nonneg _)

/-- The first coordinate of `Skein.TangentArc.tangentCurve t`. -/
theorem tangentCurve_val_zero (t : ℝ) : (tangentCurve t).val 0 = (t * (1 - t)) ^ 2 :=
  pt_val_zero _ _ _

/-- The second coordinate of `Skein.TangentArc.tangentCurve t`. -/
theorem tangentCurve_val_one (t : ℝ) : (tangentCurve t).val 1 = t :=
  pt_val_one _ _ _

/-- The curve is the image of the U-turn `t ↦ (t (1 - t), t)` under the map
`(x₀, x₁) ↦ (x₀², x₁)`. -/
theorem sq_arch {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sq (arch id t) = tangentCurve t := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  refine ext_val ?_ ?_
  · rw [sq_val_zero, arch_val_zero, max_eq_left h0, tangentCurve_val_zero]
  · rw [sq_val_one, arch_val_one, tangentCurve_val_one]
    rfl

/-- The arc `x₀ = (x₁ (1 - x₁))²`, `0 ≤ x₁ ≤ 1`, of the closed half-plane. -/
def tangentArc : Set (EuclideanHalfSpace 2) :=
  tangentCurve '' Icc (0 : ℝ) 1

/-- The arc is the image of the arc of parabola `x₀ = x₁ (1 - x₁)` under the map
`(x₀, x₁) ↦ (x₀², x₁)`. -/
theorem sq_image_parabola : sq '' parabola = tangentArc := by
  rw [← arch_image_eq_parabola, image_image]
  exact image_congr fun t ht => sq_arch ht

/-- The arc is the image of the standard curve `4 x₀ = 1 - x₁²` under the map
`(x₀, x₁) ↦ (x₀², (x₁ + 1) / 2)`. -/
theorem image_cornerCurve_eq_tangentArc :
    (sq ∘ stretch (1 / 2) (1 / 2)) '' cornerCurve = tangentArc := by
  rw [image_comp, stretch_image_cornerCurve, sq_image_parabola]

/-- The curve is injective. -/
theorem injective_tangentCurve : Function.Injective tangentCurve := by
  intro t t' h
  rw [← tangentCurve_val_one t, ← tangentCurve_val_one t', h]

/-- The curve is continuous. -/
theorem continuous_tangentCurve : Continuous tangentCurve :=
  continuous_pt (by fun_prop) continuous_id _

/-- The arc is connected. -/
theorem isPreconnected_tangentArc : IsPreconnected tangentArc :=
  isPreconnected_Icc.image _ continuous_tangentCurve.continuousOn

/-- The boundary point `(0, 0)` lies on the arc. -/
theorem tangentCurve_zero_mem : tangentCurve 0 ∈ tangentArc :=
  ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩

/-- The curve is smooth on `[0, 1]`. -/
theorem contMDiffOn_tangentCurve :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ tangentCurve (Icc 0 1) := by
  apply Manifold.contMDiffOn_of_model_comp
  rw [contMDiffOn_iff_contDiffOn]
  have h : ContDiff ℝ ∞
      (fun t : ℝ => (!₂[(t * (1 - t)) ^ 2, t] : EuclideanSpace ℝ (Fin 2))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simp; fun_prop
    · simp; fun_prop
  exact h.contDiffOn

/-- The curve has nonzero velocity on `[0, 1]`: its second coordinate is the parameter. -/
theorem mfderivWithin_tangentCurve_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) tangentCurve (Icc 0 1) t ≠ 0 := by
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1)
    (π := fun y : EuclideanHalfSpace 2 => y.val 1)
    (Manifold.mdifferentiableAt_halfSpace_coord 1 _)
    (contMDiffOn_tangentCurve.mdifferentiableOn (by simp) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_ one_ne_zero
  exact (hasDerivWithinAt_id t _).congr (fun s _ => tangentCurve_val_one s)
    (tangentCurve_val_one t)

/-- The curve meets the boundary of the half-plane exactly at `t = 0` and `t = 1`. -/
theorem tangentCurve_mem_boundary_iff (t : ℝ) :
    tangentCurve t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := by
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff, tangentCurve_val_zero, sq_eq_zero_iff,
    mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

/-- The arc that touches the boundary is a properly embedded arc of the closed half-plane: it
meets the boundary line exactly in its two end points. -/
theorem exists_isRelMulticurve_tangentArc :
    ∃ P : Set (EuclideanHalfSpace 2), Surface.IsRelMulticurve (𝓡∂ 2) P tangentArc := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set γ : unitInterval → EuclideanHalfSpace 2 := fun t => tangentCurve (t : ℝ) with hγdef
  have hcont : Continuous γ := continuous_tangentCurve.comp continuous_subtype_val
  have hinj : Function.Injective γ := fun t t' h => Subtype.ext (injective_tangentCurve h)
  have hemb : Topology.IsEmbedding γ := (hcont.isClosedEmbedding hinj).isEmbedding
  have hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := fun t => by
    rw [hγdef, tangentCurve_mem_boundary_iff]
    exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
      (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  have hrange : range γ = tangentArc := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨{x | ∃ _ : Fin 1, γ 0 = x ∨ γ 1 = x}, 0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0,
    fun _ => ⟨hemb, hb⟩, fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i => i.elim0, ?_, rfl⟩
  rw [iUnion_of_empty, empty_union, iUnion_const, hrange]

/-! ### The arc is not cut off through a smooth chart -/

/-- No smooth map `ψ` of the closed half-plane to itself with injective differential which sends
exactly the boundary line to the boundary line carries the standard curve `4 x₀ = 1 - x₁²` onto
the arc that touches the boundary.  At the end `(0, 1)` of the standard curve, which crosses the
boundary line, the differential of `ψ` would send both the direction of the curve and the
direction of the boundary line into the boundary line. -/
theorem image_cornerCurve_ne_tangentArc {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hbd : ∀ x, ψ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0) :
    ψ '' cornerCurve ≠ tangentArc := by
  intro himg
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm
    with hF
  set a : EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) (bpt 1) with ha
  set D := fderivWithin ℝ F (range (𝓡∂ 2)) a with hDdef
  have hD : HasFDerivWithinAt F D (range (𝓡∂ 2)) a := hasFDerivWithinAt_model hψ (bpt 1)
  have hDinj : Function.Injective D := by
    have h := hinj (bpt 1)
    rwa [Manifold.mfderiv_modelSpace_eq_fderivWithin (hψ.mdifferentiableAt (by simp))] at h
  obtain ⟨h10, -⟩ := fderivWithin_boundary_fst hψ hbd 1
  -- the standard curve near its end `(0, 1)`
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₀
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => ((2 * s - s ^ 2) / 4) • e₀ + (1 - s) • e₁
    with hc
  have hc0 : c 0 = a := by
    rw [ha, model_bpt]
    simp [hc, he₁]
  have hcd : HasDerivAt c ((1 / 2 : ℝ) • e₀ + (-1 : ℝ) • e₁) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (2 * s - s ^ 2) / 4) (1 / 2) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (0 : ℝ))).div_const 4
      exact h.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub 1
    exact (h1.smul_const e₀).add (h2.smul_const e₁)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ range (𝓡∂ 2) := fun s hs => by
    refine mem_range_model ?_
    have h0 : c s 0 = (2 * s - s ^ 2) / 4 := by simp [hc, he₀, he₁]
    rw [h0]
    nlinarith [hs.1, hs.2]
  have hcomp : HasDerivWithinAt (F ∘ c) (D ((1 / 2 : ℝ) • e₀ + (-1 : ℝ) • e₁)) (Icc 0 1) 0 := by
    have hD' : HasFDerivWithinAt F D (range (𝓡∂ 2)) (c 0) := by
      rw [hc0]
      exact hD
    exact hD'.comp_hasDerivWithinAt 0 hcd.hasDerivWithinAt hmaps
  -- along the standard curve the image lies on the arc `x₀ = (x₁ (1 - x₁))²`
  have harc : ∀ s ∈ Icc (0 : ℝ) 1, F (c s) 0 = (F (c s) 1 * (1 - F (c s) 1)) ^ 2 := by
    intro s hs
    have hval : ((𝓡∂ 2) ((𝓡∂ 2).symm (c s)) : EuclideanSpace ℝ (Fin 2)) = c s :=
      (𝓡∂ 2).right_inv (hmaps s hs)
    have hmem : (𝓡∂ 2).symm (c s) ∈ cornerCurve := by
      change 4 * ((𝓡∂ 2) ((𝓡∂ 2).symm (c s)) : EuclideanSpace ℝ (Fin 2)) 0 =
        1 - ((𝓡∂ 2) ((𝓡∂ 2).symm (c s)) : EuclideanSpace ℝ (Fin 2)) 1 ^ 2
      rw [hval]
      simp only [hc, he₀, he₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
      simp
      ring
    have h1 : ψ ((𝓡∂ 2).symm (c s)) ∈ tangentArc := by
      rw [← himg]
      exact mem_image_of_mem ψ hmem
    obtain ⟨t, -, ht⟩ := h1
    change (ψ ((𝓡∂ 2).symm (c s))).1 0 =
      ((ψ ((𝓡∂ 2).symm (c s))).1 1 * (1 - (ψ ((𝓡∂ 2).symm (c s))).1 1)) ^ 2
    rw [← ht, tangentCurve_val_zero, tangentCurve_val_one]
  -- the two coordinates of the image of the curve
  have hp0 : HasDerivWithinAt (fun s => F (c s) 0)
      (D ((1 / 2 : ℝ) • e₀ + (-1 : ℝ) • e₁) 0) (Icc 0 1) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hcomp
  have hp1 : HasDerivWithinAt (fun s => F (c s) 1)
      (D ((1 / 2 : ℝ) • e₀ + (-1 : ℝ) • e₁) 1) (Icc 0 1) 0 :=
    (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hcomp
  have hFa0 : F (c 0) 0 = 0 := by
    rw [hc0]
    have h1 : (𝓡∂ 2).symm a = bpt 1 := (𝓡∂ 2).left_inv (bpt 1)
    have h2 := (Surface.HalfSpace.mem_boundary_iff (ψ (bpt 1))).1
      ((hbd (bpt 1)).2 (bpt_val_zero 1))
    change (ψ ((𝓡∂ 2).symm a)).1 0 = 0
    rw [h1]
    exact h2
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hprod : F (c 0) 1 * (1 - F (c 0) 1) = 0 := by
    have h := harc 0 h0mem
    rw [hFa0] at h
    exact sq_eq_zero_iff.1 h.symm
  have hq : HasDerivWithinAt (fun s => (F (c s) 1 * (1 - F (c s) 1)) ^ 2) 0 (Icc 0 1) 0 := by
    have h := (hp1.mul (hp1.const_sub 1)).pow 2
    refine h.congr_deriv ?_
    simp [hprod]
  have hp0' : HasDerivWithinAt (fun s => F (c s) 0) 0 (Icc 0 1) 0 :=
    hq.congr (fun s hs => harc s hs) (harc 0 h0mem)
  have hzero : D ((1 / 2 : ℝ) • e₀ + (-1 : ℝ) • e₁) 0 = 0 :=
    (uniqueDiffOn_Icc zero_lt_one 0 h0mem).eq_deriv _ hp0 hp0'
  have h10' : D e₁ 0 = 0 := h10
  have h00 : D e₀ 0 = 0 := by
    rw [map_add, map_smul, map_smul] at hzero
    have h : (1 / 2 : ℝ) * D e₀ 0 + (-1) * D e₁ 0 = 0 := hzero
    rw [h10'] at h
    linarith
  -- the differential is not injective
  have hw : D (D e₁ 1 • e₀ - D e₀ 1 • e₁) = D 0 := by
    rw [map_zero, map_sub, map_smul, map_smul]
    ext i
    fin_cases i
    · change D e₁ 1 * D e₀ 0 - D e₀ 1 * D e₁ 0 = 0
      rw [h00, h10']
      ring
    · change D e₁ 1 * D e₀ 1 - D e₀ 1 * D e₁ 1 = 0
      ring
  have hw0 := hDinj hw
  have hβ0 : D e₁ 1 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hw0
    simpa [he₀, he₁] using h
  have hα0 : D e₀ 1 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hw0
    simpa [he₀, he₁] using h
  have hDe : D e₀ = D 0 := by
    rw [map_zero]
    ext i
    fin_cases i
    · exact h00
    · exact hα0
  have he : e₀ = 0 := hDinj hDe
  have h1 : e₀ 0 = 1 := by simp [he₀]
  rw [he] at h1
  simp at h1

/-! ### The tangle over the arc -/

/-- The vertical band over the curve `t ↦ ((t (1 - t))², t)`, with heights going linearly from
`h₀` to `h₁` and half-width `1 / 2`, is a boundary tangle when `1 < |h₀ - h₁|`, although it
touches the boundary. -/
theorem isTangleParam_tangent {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand tangentCurve (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) := by
  refine isTangleParam_verticalArc _ contMDiffOn_tangentCurve
    (fun t ht => mfderivWithin_tangentCurve_ne_zero ht) (by fun_prop) (by norm_num)
    injective_tangentCurve.injOn (fun t _ => tangentCurve_mem_boundary_iff t)
    ((tangentCurve_mem_boundary_iff 0).2 (Or.inl rfl))
    ((tangentCurve_mem_boundary_iff 1).2 (Or.inr rfl)) fun _ => ?_
  have e : h₀ + (h₁ - h₀) * 0 - (h₀ + (h₁ - h₀) * 1) = h₀ - h₁ := by ring
  rw [e]
  linarith

/-- The stated tangle of the thickened half-plane over the arc that touches the boundary: the
vertical arc over the curve `t ↦ ((t (1 - t))², t)`, from the boundary point `(0, 0)` at the
height `h₀`, with the label `ε₀`, to the boundary point `(0, 1)` at the height `h₁`, with the
label `ε₁`. -/
def tangentTangle {L : Type*} (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle (isTangleParam_tangent hh) ε₀ ε₁

section TangleB

variable {L : Type*} {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L)

/-- The points of the tangle: those over a point `tangentCurve t`, `0 ≤ t ≤ 1`, whose height
differs from `h₀ + (h₁ - h₀) t` by at most `1 / 2`. -/
theorem mem_tangentTangle_iff (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (tangentTangle h₀ h₁ hh ε₀ ε₁).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, p.1 = tangentCurve t ∧ |p.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2 := by
  rw [tangentTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  rfl

/-- The tangle stands over the arc. -/
theorem fst_image_tangentTangle :
    Prod.fst '' (tangentTangle h₀ h₁ hh ε₀ ε₁).1.1 = tangentArc := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, ht, e, -⟩ := (mem_tangentTangle_iff hh ε₀ ε₁ p).1 hp
    exact ⟨t, ht, e.symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(tangentCurve t, h₀ + (h₁ - h₀) * t),
      (mem_tangentTangle_iff hh ε₀ ε₁ _).2 ⟨t, ht, rfl, ?_⟩, rfl⟩
    rw [sub_self, abs_zero]
    norm_num

/-- The points of the tangle over one point of the half-plane form an interval of the vertical
line. -/
theorem ordConnected_tangentTangle (z : EuclideanHalfSpace 2) :
    {h : ℝ | (z, h) ∈ (tangentTangle h₀ h₁ hh ε₀ ε₁).1.1}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  obtain ⟨t, ht, e, ha'⟩ := (mem_tangentTangle_iff hh ε₀ ε₁ _).1 ha
  obtain ⟨t', -, e', hb'⟩ := (mem_tangentTangle_iff hh ε₀ ε₁ _).1 hb
  have htt : t' = t := injective_tangentCurve (e'.symm.trans e)
  subst htt
  refine (mem_tangentTangle_iff hh ε₀ ε₁ _).2 ⟨t', ht, e, ?_⟩
  rw [abs_le] at ha' hb' ⊢
  exact ⟨by linarith [hc.1, ha'.1], by linarith [hc.2, hb'.2]⟩

/-- When `h₁ < h₀`, the end of the tangle over the boundary point `(0, 1)` lies below its end
over `(0, 0)`: of two of its points over boundary points, the one over the higher point of the
boundary line is the lower one. -/
theorem snd_lt_snd_of_mem_tangentTangle (hlt : h₁ < h₀) {p q : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ (tangentTangle h₀ h₁ hh ε₀ ε₁).1.1) (hq : q ∈ (tangentTangle h₀ h₁ hh ε₀ ε₁).1.1)
    (hp0 : p.1.1 0 = 0) (hq0 : q.1.1 0 = 0) (hqp : q.1.1 1 < p.1.1 1) : p.2 < q.2 := by
  obtain ⟨t, ht, e, hpt⟩ := (mem_tangentTangle_iff hh ε₀ ε₁ p).1 hp
  obtain ⟨t', ht', e', hqt⟩ := (mem_tangentTangle_iff hh ε₀ ε₁ q).1 hq
  have e0a : (t * (1 - t)) ^ 2 = 0 := by
    rw [← tangentCurve_val_zero, ← e]
    exact hp0
  have e0b : (t' * (1 - t')) ^ 2 = 0 := by
    rw [← tangentCurve_val_zero, ← e']
    exact hq0
  have hlt' : t' < t := by
    have h := hqp
    rw [e, e'] at h
    rwa [show (tangentCurve t').1 1 = t' from tangentCurve_val_one t',
      show (tangentCurve t).1 1 = t from tangentCurve_val_one t] at h
  have ht1 : t = 1 := by
    rcases mul_eq_zero.1 (sq_eq_zero_iff.1 e0a) with h | h
    · rw [h] at hlt'
      linarith [ht'.1]
    · linarith
  have ht0 : t' = 0 := by
    rcases mul_eq_zero.1 (sq_eq_zero_iff.1 e0b) with h | h
    · exact h
    · rw [ht1] at hlt'
      linarith
  have hd : 1 < h₀ - h₁ := by
    rw [abs_of_pos (by linarith)] at hh
    exact hh
  rw [ht1] at hpt
  rw [ht0] at hqt
  rw [abs_le] at hpt hqt
  linarith [hpt.2, hqt.1]

/-- An end of the tangle whose two ends carry the same label has this label. -/
theorem eq_of_mem_tangentTangle_ends (ε : L) {l : L} {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ (tangentTangle h₀ h₁ hh ε ε).1.2 l) : l = ε := by
  obtain ⟨s, -, h | h⟩ := (mem_arcTangle_ends (isTangleParam_tangent hh) ε ε l p).1 hp
  · exact h.1.symm
  · exact h.1.symm

end TangleB

end Skein.TangentArc
