import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.UnitInterval

/-!
# Points, turns and boundary paths of the disc

Coordinates for points of the disc, turns by an angle that varies with the radius, the
diffeomorphisms given by linear isometries, and paths round the boundary circle with their
velocities in the charts.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Module Real

namespace Canon

namespace SmoothDisc

/-- The point of the disc with the given coordinates; outside the disc, the nearest point. -/
def point (a b : ℝ) : SmoothDisc := clamp (planePoint a b)

lemma val_point {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) : (point a b).val = planePoint a b := by
  refine val_clamp (abs_le_one_iff_mul_self_le_one.2 ?_ |> (abs_norm _).symm.trans_le)
  rw [← sq, norm_sq_plane]
  simpa using h

@[simp] lemma val_point_one_zero : (point 1 0).val = planePoint 1 0 := val_point (by norm_num)

@[simp] lemma val_point_neg_one_zero : (point (-1) 0).val = planePoint (-1) 0 :=
  val_point (by norm_num)

@[simp] lemma val_point_zero_one : (point 0 1).val = planePoint 0 1 := val_point (by norm_num)

@[simp] lemma val_point_zero_neg_one : (point 0 (-1)).val = planePoint 0 (-1) :=
  val_point (by norm_num)

@[simp] lemma val_point_zero_zero : (point 0 0).val = planePoint 0 0 := val_point (by norm_num)

lemma norm_eq_one_iff (z : SmoothDisc) : ‖z.val‖ = 1 ↔ z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := by
  rw [← norm_sq_plane, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

lemma norm_lt_one_iff (z : SmoothDisc) : ‖z.val‖ < 1 ↔ z.val 0 ^ 2 + z.val 1 ^ 2 < 1 := by
  rw [← norm_sq_plane, sq_lt_one_iff₀ (norm_nonneg _)]

/-! ### Turns -/

/-- The rotation of the plane by an angle. -/
def rotate (a : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeTurn (cos a) (sin a)

lemma rotate_apply (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotate a v = planePoint (cos a * v 0 + -sin a * v 1) (sin a * v 0 + cos a * v 1) := rfl

lemma norm_rotate (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rotate a v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_plane, norm_sq_plane]
  simp [rotate_apply]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * sin_sq_add_cos_sq a

lemma rotate_rotate (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotate a (rotate b v) = rotate (a + b) v :=
  plane_ext (by simp [rotate_apply, cos_add, sin_add]; ring)
    (by simp [rotate_apply, cos_add, sin_add]; ring)

@[simp] lemma rotate_zero (v : EuclideanSpace ℝ (Fin 2)) : rotate 0 v = v :=
  plane_ext (by simp [rotate_apply]) (by simp [rotate_apply])

lemma continuous_rotate {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {f : X → EuclideanSpace ℝ (Fin 2)} (ha : Continuous a) (hf : Continuous f) :
    Continuous fun x => rotate (a x) (f x) := by
  simp only [rotate_apply]
  exact continuous_planePoint (by fun_prop) (by fun_prop)

/-- The point of the disc turned by an angle that depends on the radius. -/
def radialPoint (θ : ℝ → ℝ) (z : SmoothDisc) : SmoothDisc :=
  ⟨rotate (θ ‖z.val‖) z.val, (norm_rotate _ _).trans_le z.norm_val_le⟩

@[simp] lemma val_radialPoint (θ : ℝ → ℝ) (z : SmoothDisc) :
    (radialPoint θ z).val = rotate (θ ‖z.val‖) z.val := rfl

lemma continuous_radialPoint {X : Type*} [TopologicalSpace X] {θ : X → ℝ → ℝ} {f : X → SmoothDisc}
    (hθ : Continuous θ.uncurry) (hf : Continuous f) :
    Continuous fun x => radialPoint (θ x) (f x) :=
  isEmbedding_val.continuous_iff.2 <| continuous_rotate
    (hθ.comp (continuous_id.prodMk (continuous_val.comp hf).norm)) (continuous_val.comp hf)

lemma radialPoint_neg (θ : ℝ → ℝ) (z : SmoothDisc) :
    radialPoint (fun r => -θ r) (radialPoint θ z) = z := by
  apply val_injective
  rw [val_radialPoint, val_radialPoint, norm_rotate, rotate_rotate, neg_add_cancel, rotate_zero]

lemma radialPoint_neg' (θ : ℝ → ℝ) (z : SmoothDisc) :
    radialPoint θ (radialPoint (fun r => -θ r) z) = z := by
  simpa using radialPoint_neg (fun r => -θ r) z

/-- The turn of the disc by an angle that varies continuously with the radius. -/
def radialTurn (θ : ℝ → ℝ) (hθ : Continuous θ) : SmoothDisc ≃ₜ SmoothDisc where
  toFun := radialPoint θ
  invFun := radialPoint fun r => -θ r
  left_inv := radialPoint_neg θ
  right_inv := radialPoint_neg' θ
  continuous_toFun := continuous_radialPoint (θ := fun _ => θ)
    (hθ.comp continuous_snd) continuous_id
  continuous_invFun := continuous_radialPoint (θ := fun _ r => -θ r)
    (hθ.neg.comp continuous_snd) continuous_id

/-- The turns by `t` times the angle, as a homeomorphism of the cylinder. -/
def radialIsotopy (θ : ℝ → ℝ) (hθ : Continuous θ) : I × SmoothDisc ≃ₜ I × SmoothDisc where
  toFun p := (p.1, radialPoint (fun r => p.1 * θ r) p.2)
  invFun p := (p.1, radialPoint (fun r => -(p.1 * θ r)) p.2)
  left_inv p := Prod.ext rfl (radialPoint_neg (fun r => (p.1 : ℝ) * θ r) p.2)
  right_inv p := Prod.ext rfl (radialPoint_neg' (fun r => (p.1 : ℝ) * θ r) p.2)
  continuous_toFun := continuous_fst.prodMk <| continuous_radialPoint
    (θ := fun (p : I × SmoothDisc) r => p.1 * θ r)
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (hθ.comp continuous_snd)) continuous_snd
  continuous_invFun := continuous_fst.prodMk <| continuous_radialPoint
    (θ := fun (p : I × SmoothDisc) r => -(p.1 * θ r))
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (hθ.comp continuous_snd)).neg continuous_snd

/-- The diffeomorphism of the disc given by a linear isometry of the plane with the given
inverse. -/
def linearDiffeomorph (L L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ v, ‖L v‖ = ‖v‖) (hL' : ∀ v, ‖L' v‖ = ‖v‖) (h : ∀ v, L' (L v) = v)
    (h' : ∀ v, L (L' v) = v) : SmoothDisc ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ SmoothDisc where
  toFun z := ⟨L z.val, (hL _).trans_le z.norm_val_le⟩
  invFun z := ⟨L' z.val, (hL' _).trans_le z.norm_val_le⟩
  left_inv z := val_injective (h z.val)
  right_inv z := val_injective (h' z.val)
  contMDiff_toFun _ :=
    (contMDiffAt_of_map (φ := L) (Eventually.of_forall fun _ => rfl) L.contDiff.contDiffAt).1
  contMDiff_invFun _ :=
    (contMDiffAt_of_map (φ := L') (Eventually.of_forall fun _ => rfl) L'.contDiff.contDiffAt).1

@[simp] lemma val_linearDiffeomorph {L L' hL hL' h h'} (z : SmoothDisc) :
    (linearDiffeomorph L L' hL hL' h h' z).val = L z.val := rfl

lemma isOrientationPreserving_linearDiffeomorph {L L' hL hL' h h'} :
    IsOrientationPreserving orientation orientation (linearDiffeomorph L L' hL hL' h h') ↔
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have key : ∀ z, PreservesOrientation
      (differential (𝓡∂ 2) (𝓡∂ 2) (linearDiffeomorph L L' hL hL' h h') z).toLinearMap
      (euclideanOrientation 2) (euclideanOrientation 2) ↔ 0 < LinearMap.det
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := fun z => by
    rw [preservesOrientation_of_map (φ := L) (Eventually.of_forall fun _ => rfl)
      L.contDiff.contDiffAt, L.fderiv]
  exact ⟨fun hf => (key (point 0 0)).1 (hf _), fun hd z => (key z).2 hd⟩

/-! ### Paths in the boundary circle -/

/-- A smooth path in the disc is smooth in the plane. -/
lemma contDiffAt_val_comp {n : ℕ∞ω} {γ : ℝ → SmoothDisc} {u : ℝ}
    (h : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) n γ u) : ContDiffAt ℝ n (val ∘ γ) u := by
  obtain ⟨hc, ht⟩ := contMDiffAt_iff_target.1 h
  have hF : ContDiffAt ℝ n (chartFun (chartIndex (γ u)) ∘ val ∘ γ) u :=
    (contMDiffAt_iff_contDiffAt.1 ht).congr_of_eventuallyEq (eventually_extChartAt_comp hc).symm
  have := (contDiffAt_chartInv (chartFun_mem (mem_chartDomain_chartIndex (γ u)))).comp u hF
  simpa only [Function.comp_def, chartInv_chartFun] using this

lemma chartIndex_of_norm_eq_one {z : SmoothDisc} (hz : ‖z.val‖ = 1) :
    ∃ k, chartIndex z = some k := by
  unfold chartIndex
  rw [if_neg hz.not_lt]
  split_ifs <;> exact ⟨_, rfl⟩

lemma fderiv_boundaryFold_apply {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ^ 2 < 1)
    (w : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ boundaryFold v w =
      planePoint (-(v 1 * w 1) / √(1 - v 1 ^ 2) - w 0) (-w 1) := by
  have hL : HasFDerivAt boundaryFold (fderiv ℝ boundaryFold v) v :=
    ((contDiffAt_boundaryFold (n := 1) hv).differentiableAt one_ne_zero).hasFDerivAt
  have q₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := v)
  have q₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := v)
  have e₀ := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v hL).unique
    (((q₁.pow 2).const_sub 1).sqrt (by simp; linarith) |>.sub q₀)
  have e₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp v hL).unique q₁.neg
  have a₀ := DFunLike.congr_fun e₀ w
  have a₁ := DFunLike.congr_fun e₁ w
  simp at a₀ a₁
  refine plane_ext ?_ ?_
  · simp [a₀]
    field_simp
  · simp [a₁]

/-- At a point of the circle the chart carries the anticlockwise tangent vectors to the vectors
along the second axis that point down. -/
lemma chartJac_tangent_iff {z : SmoothDisc} (hz : ‖z.val‖ = 1) (w : EuclideanSpace ℝ (Fin 2)) :
    chartJac z w 0 = 0 ∧ 0 < cross (chartJac z w) (EuclideanSpace.single 0 1) ↔
      z.val 0 * w 0 + z.val 1 * w 1 = 0 ∧ 0 < cross z.val w := by
  obtain ⟨k, hk⟩ := chartIndex_of_norm_eq_one hz
  have hdom : z.val ∈ chartDomain (some k) := hk ▸ mem_chartDomain_chartIndex z
  set T := planeTurn (turnCos k) (turnSin k)
  have hp : 0 < T z.val 0 := hdom
  have hq : T z.val 1 ^ 2 < 1 := turned_sq_lt hdom
  have hn : T z.val 0 ^ 2 + T z.val 1 ^ 2 = 1 := by
    rw [← norm_sq_plane, norm_planeTurn, hz, one_pow]
  have hJ : chartJac z w = fderiv ℝ boundaryFold (T z.val) (T w) := by
    have h : chartFun (chartIndex z) = boundaryFold ∘ T := by rw [hk]; rfl
    rw [chartJac, h, fderiv_comp _ (hasUnitJacobian_boundaryFold hq).1 T.differentiableAt, T.fderiv]
    rfl
  have hsqrt : √(1 - T z.val 1 ^ 2) = T z.val 0 := by
    rw [show 1 - T z.val 1 ^ 2 = T z.val 0 ^ 2 by linarith, Real.sqrt_sq hp.le]
  have hdot : z.val 0 * w 0 + z.val 1 * w 1 = T z.val 0 * T w 0 + T z.val 1 * T w 1 := by
    fin_cases k <;> simp [T, planeTurn_apply, turnCos, turnSin, add_comm]
  have hcross : cross z.val w = T z.val 0 * T w 1 - T z.val 1 * T w 0 := by
    fin_cases k <;> simp [T, cross, planeTurn_apply, turnCos, turnSin] <;> ring
  rw [hJ, fderiv_boundaryFold_apply hq, hsqrt, hdot, hcross]
  set p := T z.val 0
  set q := T z.val 1
  set a := T w 0
  set b := T w 1
  simp only [cross, planePoint_zero, planePoint_one, PiLp.single_apply]
  have e : (-(q * b) / p - a = 0) ↔ p * a + q * b = 0 := by
    rw [sub_eq_zero, div_eq_iff hp.ne']
    constructor <;> intro <;> linarith
  rw [e]
  refine and_congr_right fun h0 => ?_
  have hb : b = (p * b - q * a) * p := by linear_combination (-b) * hn + q * h0
  simp
  exact ⟨fun h => sub_pos.1 (pos_of_mul_pos_left (hb ▸ h) hp.le),
    fun h => hb ▸ mul_pos (sub_pos.2 h) hp⟩

/-- The path round the circle with the given initial angle and speed. -/
def circlePath (a b u : ℝ) : SmoothDisc := point (cos (a + b * u)) (sin (a + b * u))

@[simp] lemma val_circlePath (a b u : ℝ) :
    (circlePath a b u).val = planePoint (cos (a + b * u)) (sin (a + b * u)) :=
  val_point (cos_sq_add_sin_sq _).le

lemma contMDiff_circlePath (a b : ℝ) : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (circlePath a b) := fun u => by
  refine contMDiffAt_of_plane ?_
  have : val ∘ circlePath a b = fun u => planePoint (cos (a + b * u)) (sin (a + b * u)) :=
    funext (val_circlePath a b)
  rw [this]
  exact contDiffAt_planePoint (by fun_prop) (by fun_prop)

lemma mfderiv_circlePath (a b u : ℝ) : mfderiv 𝓘(ℝ) (𝓡∂ 2) (circlePath a b) u (1 : ℝ) =
    chartJac (circlePath a b u)
      (planePoint (-(sin (a + b * u) * b)) (cos (a + b * u) * b)) := by
  have hf : val ∘ circlePath a b = fun u => planePoint (cos (a + b * u)) (sin (a + b * u)) :=
    funext (val_circlePath a b)
  have hd : DifferentiableAt ℝ (val ∘ circlePath a b) u := by
    rw [hf]
    exact (contDiffAt_planePoint (n := 1) (by fun_prop) (by fun_prop)).differentiableAt one_ne_zero
  have hg : HasDerivAt (fun t : ℝ => a + b * t) b u := by
    simpa using ((hasDerivAt_id' u).const_mul b).const_add a
  rw [mfderiv_of_plane hd]
  refine congrArg (chartJac _) (plane_ext ?_ ?_)
  · have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt u
      hd.hasDerivAt).congr_of_eventuallyEq
      (f₁ := fun t => cos (a + b * t)) (Eventually.of_forall fun t => by simp)
    simpa [fderiv_apply_one_eq_deriv] using h.unique hg.cos
  · have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u
      hd.hasDerivAt).congr_of_eventuallyEq
      (f₁ := fun t => sin (a + b * t)) (Eventually.of_forall fun t => by simp)
    simpa [fderiv_apply_one_eq_deriv] using h.unique hg.sin

/-- The circle is traced out by one circle path. -/
lemma exists_circlePath_eq {z : SmoothDisc} (hz : ‖z.val‖ = 1) : ∃ u, circlePath 0 1 u = z := by
  have h := (norm_eq_one_iff z).1 hz
  set c : ℂ := ⟨z.val 0, z.val 1⟩
  have hn : ‖c‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    linarith
  have hc : c ≠ 0 := fun h0 => by simp [h0] at hn
  exact ⟨c.arg, val_injective (plane_ext (by simp [Complex.cos_arg hc, hn, c])
    (by simp [Complex.sin_arg, hn, c]))⟩

lemma norm_circlePath (a b u : ℝ) : ‖(circlePath a b u).val‖ = 1 :=
  (norm_eq_one_iff _).2 (by simp)

/-- The velocity of a path in the disc vanishes only where its velocity in the plane does. -/
lemma mfderiv_apply_ne_zero {f : ℝ → SmoothDisc} {t : ℝ} (h : DifferentiableAt ℝ (val ∘ f) t)
    (h₀ : fderiv ℝ (val ∘ f) t 1 ≠ 0) : mfderiv 𝓘(ℝ) (𝓡∂ 2) f t (1 : ℝ) ≠ 0 := by
  rw [mfderiv_of_plane h]
  intro hv
  obtain ⟨w, hw⟩ : ∃ w, cross (fderiv ℝ (val ∘ f) t 1) w ≠ 0 := by
    by_contra hw
    simp only [not_exists, not_not] at hw
    refine h₀ (plane_ext ?_ ?_)
    · simpa [cross] using hw (planePoint 0 1)
    · simpa [cross] using hw (planePoint 1 0)
  refine hw ((cross_chartJac (f t) _ w).symm.trans ?_)
  have hv' : chartJac (f t) (fderiv ℝ (val ∘ f) t 1) = 0 := hv
  rw [hv']
  simp [cross]

/-- A smooth plane path inside the disc is smooth in the disc. -/
lemma contMDiffAt_clamp_comp {n : ℕ∞ω} {g : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ}
    (hg : ∀ᶠ w in 𝓝 u, ‖g w‖ ≤ 1) (hd : ContDiffAt ℝ n g u) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) n (fun w => clamp (g w)) u :=
  contMDiffAt_of_plane (hd.congr_of_eventuallyEq (hg.mono fun _ hw => val_clamp hw))

/-- A plane path inside the disc with a nonzero velocity has a nonzero velocity in the disc. -/
lemma mfderiv_clamp_comp_ne_zero {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {g' : EuclideanSpace ℝ (Fin 2)} {u : ℝ} (hg : ∀ᶠ w in 𝓝 u, ‖g w‖ ≤ 1)
    (hd : HasDerivAt g g' u) (h₀ : g' ≠ 0) :
    mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun w => clamp (g w)) u (1 : ℝ) ≠ 0 := by
  have hev : val ∘ (fun w => clamp (g w)) =ᶠ[𝓝 u] g := hg.mono fun _ hw => val_clamp hw
  refine mfderiv_apply_ne_zero (hd.differentiableAt.congr_of_eventuallyEq hev) ?_
  rwa [hev.fderiv_eq, fderiv_apply_one_eq_deriv, hd.deriv]

/-- The disc as the closed unit disc of the complex plane. -/
def toClosedBall : SmoothDisc ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.val, by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]; exact z.norm_val_le⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr z,
    (LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 z.2)⟩
  left_inv z := val_injective (Complex.orthonormalBasisOneI.repr.apply_symm_apply z.val)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_val).subtype_mk fun z => by
      rw [Function.comp_apply, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact z.norm_val_le
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk _

end SmoothDisc

end Canon
