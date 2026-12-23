/-
An isotopy of the holed torus that drags the top point once along the longitude.
-/
import Canon.Lemmas.QuantumRep.TorusPush.Functional
import Canon.Lemmas.Surface.PointPush.Torus

/-!
# A push along the longitude

The map `turn t` of the torus turns the point `(a, b)` along the second factor by `t` times an
amount that depends on the height `Im a` alone: no turn up to the height `1 / 5`, a full turn
from the height `3 / 5` on.  It fixes the hole of `holedTorus`, so it gives diffeomorphisms
`turnHomeo t` of that surface, and `turnHomeo` is an isotopy from the identity that drags
`basePoint` around `longitude`.
-/

open Set Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace QuantumRep.TorusPush

/-- The number of turns at a height: `0` up to `1 / 5`, `1` from `3 / 5` on. -/
def profile (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 1 / 5) / (2 / 5))

/-- The turn of the torus along the second factor by `t` times the profile of the height. -/
def turn (t : ℝ) (p : Circle × Circle) : Circle × Circle :=
  (p.1, p.2 * Circle.exp (2 * Real.pi * (t * profile (p.1 : ℂ).im)))

/-- Up to the height `1 / 5` there is no turn. -/
theorem profile_of_le {s : ℝ} (h : s ≤ 1 / 5) : profile s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- From the height `3 / 5` on there is a full turn. -/
theorem profile_of_ge {s : ℝ} (h : 3 / 5 ≤ s) : profile s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- Turning adds up. -/
theorem turn_turn (s t : ℝ) (p : Circle × Circle) : turn s (turn t p) = turn (s + t) p := by
  unfold turn
  rw [mul_assoc p.2, ← Circle.exp_add]
  congr 3
  ring

/-- The turn by `0` is the identity. -/
theorem turn_zero (p : Circle × Circle) : turn 0 p = p := by
  simp [turn]

/-- Up to the height `1 / 5` every turn is the identity. -/
theorem turn_of_le {p : Circle × Circle} (h : (p.1 : ℂ).im ≤ 1 / 5) (t : ℝ) : turn t p = p := by
  simp [turn, profile_of_le h]

/-- The turns depend smoothly on the time and the point. -/
theorem contMDiff_turn : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
    fun q : ℝ × (Circle × Circle) => turn q.1 q.2 := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × (Circle × Circle) => (q.2.1 : ℂ).im :=
    Complex.imCLM.contDiff.contMDiff.comp
      (PlanarDomain.contMDiff_coe_circle.comp (contMDiff_fst.comp contMDiff_snd))
  have h' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × (Circle × Circle) => 2 * Real.pi * (q.1 * profile (q.2.1 : ℂ).im) :=
    ((contDiff_const.mul (contDiff_fst.mul (contDiff_profile.comp contDiff_snd))).contMDiff
      (f := fun v : ℝ × ℝ => 2 * Real.pi * (v.1 * profile v.2))).comp
      (contMDiff_fst.prodMk_space h)
  exact (contMDiff_fst.comp contMDiff_snd).prodMk
    ((contMDiff_snd.comp contMDiff_snd).mul (contMDiff_circleExp.comp h'))

/-- A turn is smooth. -/
theorem contMDiff_turn_apply (t : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (turn t) :=
  contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)

/-- A turn keeps the hole and the surface `holedTorus`. -/
theorem turn_mem (t : ℝ) {p : Circle × Circle} (hp : p ∈ holedTorus) : turn t p ∈ holedTorus := by
  intro hw
  have h : (p.1 : ℂ).im ≤ 0 := hw.2
  rw [turn_of_le (le_trans h (by norm_num)) t] at hw
  exact hp hw

/-- The turn as a diffeomorphism of the torus. -/
def turnDiffeomorph (t : ℝ) :
    (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) where
  toFun := turn t
  invFun := turn (-t)
  left_inv p := by rw [turn_turn, neg_add_cancel, turn_zero]
  right_inv p := by rw [turn_turn, add_neg_cancel, turn_zero]
  contMDiff_toFun := contMDiff_turn_apply t
  contMDiff_invFun := contMDiff_turn_apply (-t)

/-- A turn preserves the orientation of the torus: its derivative is bijective, the torus is
connected and the turn is the identity near the height `0`. -/
theorem preserves_turn (t : ℝ) :
    Surface.torusOrientation.Preserves Surface.torusOrientation (turn t) := by
  have hbase : ((1 : Circle × Circle).1 : ℂ).im < 1 / 5 := by norm_num
  have hid : Surface.torusOrientation.PreservesAt Surface.torusOrientation (turn t) 1 := by
    refine (Surface.torusOrientation.preservesAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (Complex.continuous_im.comp (continuous_subtype_val.comp
      continuous_fst)) continuous_const).mem_nhds hbase] with q hq
    exact (turn_of_le (le_of_lt hq) t).symm
  exact fun p => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
    isPreconnected_univ ((contMDiff_turn_apply t).of_le (by simp)).contMDiffOn
    (fun q _ => ((turnDiffeomorph t).mfderivToContinuousLinearEquiv (by simp) q).bijective)
    (mem_univ 1) hid (mem_univ p)

/-- The turn as a self-homeomorphism of the holed torus. -/
def turnHomeo (t : ℝ) : holedTorus ≃ₜ holedTorus where
  toFun x := ⟨turn t x, turn_mem t x.2⟩
  invFun x := ⟨turn (-t) x, turn_mem (-t) x.2⟩
  left_inv x := Subtype.ext (by simp [turn_turn, turn_zero])
  right_inv x := Subtype.ext (by simp [turn_turn, turn_zero])
  continuous_toFun :=
    ((contMDiff_turn_apply t).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((contMDiff_turn_apply (-t)).continuous.comp continuous_subtype_val).subtype_mk _

/-- The turns of the holed torus depend smoothly on the time and the point. -/
theorem contMDiff_turnHomeo :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun q : ℝ × holedTorus => turnHomeo q.1 q.2 :=
  (ContMDiff.subtypeVal_comp_iff holedTorus _).1
    (contMDiff_turn.comp (contMDiff_id.prodMap contMDiff_subtype_val))

/-- A turn of the holed torus is a diffeomorphism preserving orientation. -/
theorem turnHomeo_mem_diffeoGroup (t : ℝ) :
    turnHomeo t ∈ Surface.diffeoGroup (Surface.torusOrientation.restrictOpens holedTorus) ∅ := by
  have hs : ∀ t, ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (turnHomeo t) := fun t =>
    (ContMDiff.subtypeVal_comp_iff holedTorus _).1
      ((contMDiff_turn_apply t).comp contMDiff_subtype_val)
  refine ⟨⟨⟨hs t, ?_, ?_⟩, ?_⟩, image_empty _⟩
  · exact hs (-t)
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp (j := turn t) (fun _ => rfl)
      (fun v => (hs t v).mdifferentiableAt (by simp))
      (fun x _ => (contMDiff_turn_apply t).mdifferentiableAt (by simp))
      (fun x _ => preserves_turn t x)
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- The isotopy starts at the identity. -/
theorem turnHomeo_zero : turnHomeo 0 = 1 :=
  Homeomorph.ext fun x => Subtype.ext (turn_zero x)

/-- After a full turn `basePoint` is back. -/
theorem turnHomeo_one_basePoint : turnHomeo 1 basePoint = basePoint := by
  refine Subtype.ext ?_
  show turn 1 topPoint = topPoint
  have h : (topPoint.1 : ℂ).im = 1 := by simp [topPoint, Circle.coe_exp]
  simp [turn, h, profile_of_ge (show (3 / 5 : ℝ) ≤ 1 by norm_num)]

/-- The loop of `basePoint` under the isotopy, once along the longitude. -/
def longitude : Path basePoint basePoint where
  toFun t := turnHomeo t basePoint
  continuous_toFun := contMDiff_turnHomeo.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)
  source' := by simp [turnHomeo_zero]
  target' := by simp [turnHomeo_one_basePoint]

end QuantumRep.TorusPush
