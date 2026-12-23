/-
The quotient of `S² × S¹` by `(y, v) ↦ (-y, v⁻¹)` is a sum of two projective spaces.
-/
import Canon.Lemmas.HeegaardFloer.SphereCircleModel
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Manifold.PeriodicQuotient
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold3.SumOrientable
import Canon.Lemmas.Topology.CompactQuotient

/-!
# Two projective spaces in the quotient of `S² × S¹` by `(y, v) ↦ (-y, v⁻¹)`

Write a point of `S³` as `(u, t)` with `u` in `ℝ³`.  Away from the two poles `u = 0` the map
`(u, t) ↦ (u / |u|, e^{2iθ})`, `tan θ = t / |u|`, is a diffeomorphism onto the points `(y, v)` with
`v ≠ -1`, and it carries the antipodal map to `(y, v) ↦ (-y, v⁻¹)`.  So the part `v ≠ -1` of the
quotient is the projective space minus a point, the part `v ≠ 1` is another, and they overlap in
a punctured ball about either point, matched by the inversion.

## Main results

* `Manifold3.exists_isConnectedSum_of_sphereCircle_quotient`: an orientable manifold which is this
  quotient is homeomorphic to a connected sum of two real projective spaces.
-/

open Set Function Topology Metric Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

namespace SphereCircleQuotient

open HeegaardFloer (SphereCircleModel.Space)
open FinRealProjectiveSpace

/-- The dimension of `ℝ⁴`, for the charts of its unit sphere. -/
theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four HeegaardFloer.SphereCircleModel.fact_finrank
  HeegaardFloer.SphereCircleModel.chartedSpace HeegaardFloer.SphereCircleModel.isManifold

/-- The first three coordinates of a point of `ℝ⁴`. -/
def spatial (X : EuclideanSpace ℝ (Fin (3 + 1))) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => X i.castSucc

/-- The point of `S³` over `y` at the angle `θ` from the equator. -/
def rise (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    EuclideanSpace ℝ (Fin (3 + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => Real.cos q.2 * (q.1 : EuclideanSpace ℝ (Fin 3)) i) (Real.sin q.2))

theorem norm_sq_eq_spatial (X : EuclideanSpace ℝ (Fin (3 + 1))) :
    ‖X‖ ^ 2 = ‖spatial X‖ ^ 2 + X (Fin.last 3) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, spatial]

theorem spatial_rise (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    spatial (rise q) = Real.cos q.2 • (q.1 : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  simp [spatial, rise]

theorem rise_last (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    rise q (Fin.last 3) = Real.sin q.2 := by
  show Fin.snoc (α := fun _ => ℝ) (fun i => Real.cos q.2 * (q.1 : EuclideanSpace ℝ (Fin 3)) i)
    (Real.sin q.2) (Fin.last 3) = _
  exact Fin.snoc_last _ _

theorem rise_mem (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    rise q ∈ sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_spatial,
    spatial_rise, rise_last, norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
    Real.norm_eq_abs, sq_abs, one_pow, Real.cos_sq_add_sin_sq]

theorem spatial_neg (X : EuclideanSpace ℝ (Fin (3 + 1))) : spatial (-X) = -spatial X := by
  ext i
  simp [spatial]

theorem continuous_spatial : Continuous spatial :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => PiLp.continuous_apply 2 _ _)

/-- The map `(u, t) ↦ (u / |u|, c e^{2iθ})` with `tan θ = t / |u|`. -/
def halfMap (c : Circle) (X : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    SphereCircleModel.Space :=
  (Schoenflies.sphereRetraction 2 (spatial X.1),
    c * Circle.exp (2 * Real.arctan (X.1 (Fin.last 3) / ‖spatial X.1‖)))

/-- The inverse `(y, c e^{2iθ}) ↦ (cos θ y, sin θ)`. -/
def halfInv (c : Circle) (p : SphereCircleModel.Space) :
    sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 :=
  ⟨rise (p.1, Complex.arg (c⁻¹ * p.2 : Circle) / 2), rise_mem _⟩

theorem exp_ne_neg_one {x : ℝ} (h₁ : -π < x) (h₂ : x < π) :
    ((Circle.exp x : Circle) : ℂ) ≠ -1 := fun h => by
  have h' := Circle.arg_exp h₁ h₂.le
  rw [h, Complex.arg_neg_one] at h'
  linarith

theorem arg_lt_pi {v : Circle} (hv : (v : ℂ) ≠ -1) : Complex.arg v < π := by
  refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hv ?_
  rw [← Circle.exp_arg v, h, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem snd_halfMap_ne (c : Circle) (X : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    ((c⁻¹ * (halfMap c X).2 : Circle) : ℂ) ≠ -1 := by
  rw [halfMap, inv_mul_cancel_left]
  set a := Real.arctan (X.1 (Fin.last 3) / ‖spatial X.1‖)
  have h₁ : -(π / 2) < a := Real.neg_pi_div_two_lt_arctan _
  have h₂ : a < π / 2 := Real.arctan_lt_pi_div_two _
  exact exp_ne_neg_one (by linarith) (by linarith)

theorem cos_half_arg_pos {v : Circle} (hv : (v : ℂ) ≠ -1) :
    0 < Real.cos (Complex.arg v / 2) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Complex.neg_pi_lt_arg (v : ℂ)], by linarith [arg_lt_pi hv]⟩

theorem spatial_halfInv_ne {c : Circle} {p : SphereCircleModel.Space}
    (hp : ((c⁻¹ * p.2 : Circle) : ℂ) ≠ -1) : spatial (halfInv c p).1 ≠ 0 := by
  rw [halfInv, spatial_rise]
  exact smul_ne_zero (cos_half_arg_pos hp).ne' (ne_zero_of_mem_unit_sphere _)

theorem halfInv_halfMap (c : Circle) {X : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1}
    (hX : spatial X.1 ≠ 0) : halfInv c (halfMap c X) = X := by
  have ha : 0 < ‖spatial X.1‖ := norm_pos_iff.2 hX
  have h1 : ‖spatial X.1‖ ^ 2 + X.1 (Fin.last 3) ^ 2 = 1 := by
    rw [← norm_sq_eq_spatial, mem_sphere_zero_iff_norm.1 X.2, one_pow]
  set θ := Real.arctan (X.1 (Fin.last 3) / ‖spatial X.1‖) with hθ
  have hs : √(1 + (X.1 (Fin.last 3) / ‖spatial X.1‖) ^ 2) = 1 / ‖spatial X.1‖ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    linarith
  have harg : Complex.arg (c⁻¹ * (halfMap c X).2 : Circle) / 2 = θ := by
    rw [halfMap, inv_mul_cancel_left, Circle.arg_exp]
    · ring
    · linarith [Real.neg_pi_div_two_lt_arctan (X.1 (Fin.last 3) / ‖spatial X.1‖)]
    · linarith [Real.arctan_lt_pi_div_two (X.1 (Fin.last 3) / ‖spatial X.1‖)]
  have e' : (halfInv c (halfMap c X)).1 = rise ((halfMap c X).1, θ) :=
    congrArg (fun t => rise ((halfMap c X).1, t)) harg
  refine Subtype.ext (PiLp.ext fun a => ?_)
  rw [e']
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [rise_last, hθ, Real.sin_arctan, hs]
    field_simp
  · have e : rise ((halfMap c X).1, θ) i.castSucc =
        Real.cos θ * (((halfMap c X).1 : EuclideanSpace ℝ (Fin 3)) i) := by simp [rise]
    rw [e, halfMap, Schoenflies.coe_sphereRetraction hX, hθ, Real.cos_arctan, hs]
    simp only [one_div_one_div, PiLp.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ ha.ne']
    rfl

theorem halfMap_halfInv {c : Circle} {p : SphereCircleModel.Space}
    (hp : ((c⁻¹ * p.2 : Circle) : ℂ) ≠ -1) : halfMap c (halfInv c p) = p := by
  have hc := cos_half_arg_pos hp
  have hn : ‖spatial (halfInv c p).1‖ = Real.cos (Complex.arg (c⁻¹ * p.2 : Circle) / 2) := by
    rw [halfInv, spatial_rise, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_eq_abs, abs_of_pos hc]
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [halfMap, Schoenflies.coe_sphereRetraction (spatial_halfInv_ne hp), hn, halfInv,
      spatial_rise, inv_smul_smul₀ hc.ne']
  · show c * Circle.exp _ = p.2
    rw [hn, halfInv, rise_last, ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan (by linarith [Complex.neg_pi_lt_arg ((c⁻¹ * p.2 : Circle) : ℂ)])
        (by linarith [arg_lt_pi hp]), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg,
      mul_inv_cancel_left]

theorem contMDiffOn_halfMap (c : Circle) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (halfMap c) {X | spatial X.1 ≠ 0} := by
  intro X hX
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 + 1))) ∞
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 → EuclideanSpace ℝ (Fin (3 + 1))) X :=
    contMDiff_coe_sphere.contMDiffAt
  have hs : ContDiff ℝ ∞ spatial := (contDiff_piLp 2).2 fun _ => contDiff_piLp_apply 2
  have h₁ : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun X => Schoenflies.sphereRetraction 2 (spatial X.1)) X :=
    (Manifold.contMDiffAt_sphereRetraction hX).comp X (hs.contMDiff.contMDiffAt.comp X hc)
  have h₂ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun X : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 =>
        2 * Real.arctan (X.1 (Fin.last 3) / ‖spatial X.1‖)) X := by
    have h : ContDiffAt ℝ ∞ (fun Y : EuclideanSpace ℝ (Fin (3 + 1)) =>
        2 * Real.arctan (Y (Fin.last 3) / ‖spatial Y‖)) X.1 :=
      contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp _
        (((contDiff_piLp_apply 2).contDiffAt).div (hs.contDiffAt.norm ℝ hX)
          (norm_ne_zero_iff.2 hX)))
    exact h.comp_contMDiffAt hc
  exact HeegaardFloer.SphereCircleModel.contMDiff_ofProd.contMDiffAt.comp X
    (h₁.prodMk (contMDiffAt_const.mul (contMDiff_circleExp.contMDiffAt.comp X h₂)))

/-- The lift to `S³` is smooth. -/
theorem contMDiff_rise :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Set.codRestrict rise _ rise_mem) := by
  refine ContMDiff.codRestrict_sphere ?_ rise_mem
  have hy : ∀ i : Fin 3, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => (q.1 : EuclideanSpace ℝ (Fin 3)) i :=
    fun i => (contDiff_piLp_apply (𝕜 := ℝ) (E := fun _ : Fin 3 => ℝ) 2 (i := i)).comp_contMDiff
      (f := fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        (q.1 : EuclideanSpace ℝ (Fin 3)))
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst)
  have h : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (3 + 1) → ℝ) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => Fin.snoc (α := fun _ => ℝ)
        (fun i => Real.cos q.2 * (q.1 : EuclideanSpace ℝ (Fin 3)) i) (Real.sin q.2) := by
    refine contMDiff_pi_space.2 fun a => Fin.lastCases ?_ (fun i => ?_) a
    · simp only [Fin.snoc_last]
      exact Real.contDiff_sin.comp_contMDiff contMDiff_snd
    · simp only [Fin.snoc_castSucc]
      exact (Real.contDiff_cos.comp_contMDiff contMDiff_snd).mul (hy i)
  exact (PiLp.contDiff_toLp (p := 2)).comp_contMDiff h

theorem contMDiffOn_halfInv (c : Circle) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (halfInv c) {p | ((c⁻¹ * p.2 : Circle) : ℂ) ≠ -1} := by
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hrot : ContMDiff (𝓡 3) (𝓡 1) ∞ fun q : SphereCircleModel.Space => c⁻¹ * q.2 :=
    contMDiff_const.mul (contMDiff_snd.comp HeegaardFloer.SphereCircleModel.contMDiff_toProd)
  have hne : ((c⁻¹ * p.2 : Circle) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨(arg_lt_pi hp).ne, Circle.coe_ne_zero _⟩
  have harg : ContDiffAt ℝ ∞ (fun z : ℂ => z.arg / 2) ((c⁻¹ * p.2 : Circle) : ℂ) := by
    have h := Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log (n := ∞) hne).restrict_scalars ℝ)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun z => (Complex.log_im z).symm)).div_const _
  exact contMDiff_rise.contMDiffAt.comp p
    (((contMDiff_fst.comp HeegaardFloer.SphereCircleModel.contMDiff_toProd).contMDiffAt).prodMk
      (harg.comp_contMDiffAt (f := fun q : SphereCircleModel.Space => ((c⁻¹ * q.2 : Circle) : ℂ))
        ((contMDiff_coe_sphere (n := 1)).contMDiffAt.comp p hrot.contMDiffAt)))

/-- The chart of the part `c⁻¹ v ≠ -1` of `S² × S¹` by the sphere without its poles. -/
def halfChart (c : Circle) : PartialDiffeomorph (𝓡 3) (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) SphereCircleModel.Space ∞ where
  toFun := halfMap c
  invFun := halfInv c
  source := {X | spatial X.1 ≠ 0}
  target := {p | ((c⁻¹ * p.2 : Circle) : ℂ) ≠ -1}
  map_source' X _ := snd_halfMap_ne c X
  map_target' _ hp := spatial_halfInv_ne hp
  left_inv' _ hX := halfInv_halfMap c hX
  right_inv' _ hp := halfMap_halfInv hp
  open_source := isOpen_ne_fun (continuous_spatial.comp continuous_subtype_val) continuous_const
  open_target := isOpen_ne_fun
    (continuous_subtype_val.comp (continuous_const.mul continuous_snd)) continuous_const
  contMDiffOn_toFun := contMDiffOn_halfMap c
  contMDiffOn_invFun := contMDiffOn_halfInv c

/-- The antipodal map goes to `(y, v) ↦ (-y, v⁻¹)` when `c` is its own inverse. -/
theorem halfMap_neg {c : Circle} (hc : c⁻¹ = c)
    {X : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1} (hX : spatial X.1 ≠ 0) :
    halfMap c (-X) = (-(halfMap c X).1, (halfMap c X).2⁻¹) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (Schoenflies.sphereRetraction 2 (spatial (-X.1)) : EuclideanSpace ℝ (Fin 3)) =
      -(Schoenflies.sphereRetraction 2 (spatial X.1) : EuclideanSpace ℝ (Fin 3))
    rw [spatial_neg, Schoenflies.coe_sphereRetraction (neg_ne_zero.2 hX),
      Schoenflies.coe_sphereRetraction hX, norm_neg, smul_neg]
  · show c * _ = (c * _)⁻¹
    rw [mul_inv, hc, ← Circle.exp_neg, coe_neg_sphere, spatial_neg, norm_neg, PiLp.neg_apply,
      neg_div, Real.arctan_neg, mul_neg]

/-- The point of `S³` over the point `[x : 1]` of projective space. -/
def ballPoint (x : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 :=
  sphereSection (Fin.last 3) (ε := 1) abs_one x

theorem proj_ballPoint (x : EuclideanSpace ℝ (Fin 3)) :
    proj 3 (ballPoint x) = affineInv (Fin.last 3) x :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, rfl⟩

theorem spatial_ballPoint (x : EuclideanSpace ℝ (Fin 3)) :
    spatial (ballPoint x).1 = ‖affineLift (Fin.last 3) x‖⁻¹ • x := by
  ext i
  have h : affineLift (Fin.last 3) x i.castSucc = x i := by
    rw [← Fin.succAbove_last_apply i, affineLift_apply_succAbove]
  simp [spatial, ballPoint, sphereSection, unitLift, h, -Fin.reduceLast]

theorem ballPoint_last (x : EuclideanSpace ℝ (Fin 3)) :
    (ballPoint x).1 (Fin.last 3) = ‖affineLift (Fin.last 3) x‖⁻¹ := by
  simp [ballPoint, sphereSection, unitLift_apply_same, -Fin.reduceLast]

theorem halfMap_ballPoint (c : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    halfMap c (ballPoint x) =
      (Schoenflies.sphereRetraction 2 x, c * Circle.exp (2 * Real.arctan ‖x‖⁻¹)) := by
  have hN : 0 < ‖affineLift (Fin.last 3) x‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (affineLift_ne_zero _ x))
  rw [halfMap, spatial_ballPoint, ballPoint_last, Schoenflies.sphereRetraction_smul hN,
    norm_smul, Real.norm_eq_abs, abs_of_pos hN, div_mul_cancel_left₀ hN.ne']

theorem spatial_eq_zero_iff (X : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    spatial X.1 = 0 ↔ proj 3 X = affineInv (Fin.last 3) 0 := by
  constructor
  · intro h
    have ht : X.1 (Fin.last 3) ≠ 0 := fun ht => by
      have := norm_sq_eq_spatial X.1
      rw [h, ht, mem_sphere_zero_iff_norm.1 X.2, norm_zero] at this
      norm_num at this
    have h0 : affineCoord (Fin.last 3) (proj 3 X) = 0 := by
      ext i
      have hi : X.1 i.castSucc = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h
      simp [proj, affineCoord_mk, hi, Fin.succAbove_last, -Fin.reduceLast]
    rw [← h0, affineInv_affineCoord _ ((proj_mem_affineDomain X).2 ht)]
  · rw [← proj_ballPoint, proj_eq_proj_iff]
    rintro (rfl | rfl)
    · simp [spatial_ballPoint]
    · simp [coe_neg_sphere, spatial_neg, spatial_ballPoint]

/-- The affine chart `x ↦ [x : 1]` is a ball in projective space. -/
theorem isLocalDiffeomorph_affineInv :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
      (affineInv (n := 3) (Fin.last 3)) := fun x =>
  ⟨{ toPartialEquiv := (affineChart (n := 3) (Fin.last 3)).symm.toPartialEquiv
     open_source := (affineChart (n := 3) (Fin.last 3)).open_target
     open_target := (affineChart (n := 3) (Fin.last 3)).open_source
     contMDiffOn_toFun :=
       contMDiffOn_symm_of_mem_maximalAtlas (affineChart_mem_maximalAtlas (Fin.last 3))
     contMDiffOn_invFun :=
       contMDiffOn_of_mem_maximalAtlas (affineChart_mem_maximalAtlas (Fin.last 3)) },
    mem_univ x, fun _ _ => rfl⟩

/-- The map `(y, v) ↦ (-y, v⁻¹)` of `S² × S¹` is smooth. -/
theorem contMDiff_flip : ContMDiff (𝓡 3) (𝓡 3) ∞
    fun p : SphereCircleModel.Space => ((-p.1, p.2⁻¹) : SphereCircleModel.Space) :=
  HeegaardFloer.SphereCircleModel.contMDiff_ofProd.comp
    (((contMDiff_neg_sphere.comp contMDiff_fst).prodMk contMDiff_snd.inv).comp
      HeegaardFloer.SphereCircleModel.contMDiff_toProd)

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  {π₀ : SphereCircleModel.Space → P}

/-- The projective space minus a point as a half of the quotient. -/
theorem exists_half (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π₀)
    (hker : ∀ a b, π₀ a = π₀ b ↔ b = a ∨ b = (-a.1, a.2⁻¹)) {c : Circle} (hc : c⁻¹ = c) :
    ∃ j : FinRealProjectiveSpace 3 → P,
      (∀ X, spatial X.1 ≠ 0 → j (proj 3 X) = π₀ (halfMap c X)) ∧
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j {affineInv (Fin.last 3) 0}ᶜ ∧
      InjOn j {affineInv (Fin.last 3) 0}ᶜ ∧
      j '' {affineInv (Fin.last 3) 0}ᶜ = π₀ '' {p | ((c⁻¹ * p.2 : Circle) : ℂ) ≠ -1} := by
  let j : FinRealProjectiveSpace 3 → P := fun a =>
    π₀ (halfMap c (surjInv (surjective_proj 3) a))
  have hsp : ∀ {X : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1},
      proj 3 X ∈ ({affineInv (Fin.last 3) 0}ᶜ : Set _) ↔ spatial X.1 ≠ 0 := fun {X} =>
    (spatial_eq_zero_iff X).not.symm
  have hj : ∀ X, spatial X.1 ≠ 0 → j (proj 3 X) = π₀ (halfMap c X) := fun X hX => by
    rcases proj_eq_proj_iff.1 (surjInv_eq (surjective_proj 3) (proj 3 X)) with h | h
    · simp only [j, h]
    · simp only [j, h]
      exact ((hker _ _).2 (Or.inr (halfMap_neg hc hX))).symm
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨X, rfl⟩ := surjective_proj 3 a
    have hX := hsp.1 ha
    have hm : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (halfMap c) X :=
      ⟨halfChart c, hX, fun _ _ => rfl⟩
    show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j (proj 3 X)
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (FinRealProjectiveSpace.isLocalDiffeomorph_proj X)
      (IsLocalDiffeomorphAt.comp (𝓡 3) P hm (hπ _)) ?_
    filter_upwards [(halfChart c).open_source.mem_nhds hX] with Y hY using hj Y hY
  · intro a ha b hb hab
    obtain ⟨X, rfl⟩ := surjective_proj 3 a
    obtain ⟨Y, rfl⟩ := surjective_proj 3 b
    have hX := hsp.1 ha
    have hY := hsp.1 hb
    rw [hj X hX, hj Y hY, hker] at hab
    refine proj_eq_proj_iff.2 ?_
    have hX' : spatial (-X).1 ≠ 0 := by rwa [coe_neg_sphere, spatial_neg, neg_ne_zero]
    rcases hab with h | h
    · exact Or.inl ((halfChart c).injOn hY hX h).symm
    · rw [← halfMap_neg hc hX] at h
      exact Or.inr (by rw [(halfChart c).injOn hY hX' h, neg_neg])
  · apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨X, rfl⟩ := surjective_proj 3 a
      exact ⟨_, snd_halfMap_ne c X, (hj X (hsp.1 ha)).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨proj 3 (halfInv c p), hsp.2 (spatial_halfInv_ne hp),
        by rw [hj _ (spatial_halfInv_ne hp), halfMap_halfInv hp]⟩

end SphereCircleQuotient

open SphereCircleQuotient FinRealProjectiveSpace

/-- An orientable manifold which is the quotient of `S² × S¹` by `(y, v) ↦ (-y, v⁻¹)` is
homeomorphic to a connected sum of two real projective spaces. -/
theorem exists_isConnectedSum_of_sphereCircle_quotient {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    (hor : Manifold.IsOrientableB (𝓡 3) M)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → M} (hq : Continuous q)
    (hsurj : Surjective q) (hker : ∀ a b, q a = q b ↔ b = a ∨ b = (-a.1, a.2⁻¹)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) P)
      (_ : IsManifold (𝓡 3) ∞ P) (oA oA' : Manifold.Orientation (𝓡 3) (FinRealProjectiveSpace 3))
      (oP : Manifold.Orientation (𝓡 3) P),
      T2Space P ∧ IsConnectedSum oA oA' oP ∧ Nonempty (M ≃ₜ P) := by
  let _ := HeegaardFloer.SphereCircleModel.chartedSpace
  have := HeegaardFloer.SphereCircleModel.isManifold
  obtain ⟨P, _, _, _, _, π₀, hT2, hcov, hloc, hact⟩ := Manifold.exists_periodicQuotient 2
    contMDiff_flip
    (fun p => by
      rw [iterate_succ_apply, iterate_one]
      exact Prod.ext (neg_neg _) (inv_inv _))
    (fun p i h0 h2 h => by
      obtain rfl : i = 1 := by omega
      exact ne_neg_of_mem_unit_sphere ℝ p.1 (congrArg Prod.fst h).symm)
  have hker₀ : ∀ a b, π₀ a = π₀ b ↔ b = a ∨ b = (-a.1, a.2⁻¹) := fun a b => by
    rw [eq_comm, hcov.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      rw [hact]
      obtain ⟨k, hk⟩ : ∃ k, (Multiplicative.toAdd g).val = k := ⟨_, rfl⟩
      have : k < 2 := hk ▸ ZMod.val_lt _
      rw [hk]
      interval_cases k
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨1, one_smul _ _⟩, ⟨Multiplicative.ofAdd 1, (hact _ _).trans rfl⟩]
  obtain ⟨e⟩ : Nonempty (M ≃ₜ P) := ⟨(hq.isClosedMap.isQuotientMap hq hsurj).homeomorphOfKerEq
    hcov.toIsQuotientMap fun a b => (hker a b).trans (hker₀ a b).symm⟩
  obtain ⟨oP⟩ : Manifold.IsOrientableB (𝓡 3) P := by
    have hor' : @Manifold.IsOrientableB _ _ _ _ _ (𝓡 3) P _
        (e.symm.chartedSpacePullback) (e.symm.isManifold_pullback (𝓡 3) 1) inferInstance := by
      let _ := e.symm.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
      have := e.symm.isManifold_pullback (𝓡 3) 1
      exact hor.of_diffeomorph le_rfl (e.symm.diffeomorphPullback (𝓡 3) 1).symm
    exact @Manifold.isOrientable_of_isOrientable P _ _ (EuclideanSpace ℝ (Fin 3)) _ _ _
      (EuclideanSpace ℝ (Fin 3)) _ (𝓡 3) e.symm.chartedSpacePullback
      (e.symm.isManifold_pullback (𝓡 3) 1) (EuclideanSpace ℝ (Fin 3)) _ _ _
      (EuclideanSpace ℝ (Fin 3)) _ (𝓡 3) _ (IsManifold.of_le (n := ∞) (by simp))
      (by simp) rfl hor'
  obtain ⟨j₁, hj₁, hd₁, hi₁, him₁⟩ := exists_half hloc hker₀ (c := 1) inv_one
  have hneg : (Circle.exp π)⁻¹ = Circle.exp π := by
    rw [inv_eq_iff_mul_eq_one, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  obtain ⟨j₂, hj₂, hd₂, hi₂, him₂⟩ := exists_half hloc hker₀ (c := Circle.exp π) hneg
  set A₁ := {p : HeegaardFloer.SphereCircleModel.Space | ((1⁻¹ * p.2 : Circle) : ℂ) ≠ -1} with hA₁
  set A₂ := {p : HeegaardFloer.SphereCircleModel.Space |
    (((Circle.exp π)⁻¹ * p.2 : Circle) : ℂ) ≠ -1} with hA₂
  have hA₁' : ∀ p, p ∈ A₁ ↔ (p.2 : ℂ) ≠ -1 := fun p => by simp [hA₁]
  have hA₂' : ∀ p, p ∈ A₂ ↔ (p.2 : ℂ) ≠ 1 := fun p => by
    simp [hA₂, hneg, Circle.coe_exp, Complex.exp_pi_mul_I]
  let i₁ := affineInv (n := 3) (Fin.last 3)
  let i₂ : EuclideanSpace ℝ (Fin 3) → FinRealProjectiveSpace 3 := fun x => i₁ (-x)
  have hi₁' : Injective i₁ := fun x y h => by
    have := congrArg (affineCoord (Fin.last 3)) h
    rwa [affineCoord_affineInv, affineCoord_affineInv] at this
  have hld₂ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ i₂ := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) _
      ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))).toDiffeomorph.isLocalDiffeomorph
        x) (isLocalDiffeomorph_affineInv _)
  have hzero : i₂ 0 = i₁ 0 := by simp [i₂]
  have hball : ∀ x, x ≠ 0 →
      spatial (ballPoint x).1 ≠ 0 := fun x hx => by
    rw [spatial_ballPoint]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (affineLift_ne_zero _ x))) hx
  have hj₁i : ∀ x, x ≠ 0 → j₁ (i₁ x) =
      π₀ (Schoenflies.sphereRetraction 2 x, Circle.exp (2 * Real.arctan ‖x‖⁻¹)) := fun x hx => by
    show j₁ (affineInv (Fin.last 3) x) = _
    rw [← proj_ballPoint, hj₁ _ (hball x hx), halfMap_ballPoint, one_mul]
  have hglue : ∀ x, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)) := by
    intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    set y := -EuclideanGeometry.inversion 0 1 x with hy
    have hyx : y = -((1 / ‖x‖) ^ 2 • x) := by simp [hy, EuclideanGeometry.inversion]
    have hy0 : y ≠ 0 := by
      rw [hyx, neg_ne_zero]
      exact smul_ne_zero (by positivity) hx
    show j₁ (i₁ x) = j₂ (affineInv (Fin.last 3) y)
    rw [hj₁i x hx, ← proj_ballPoint, hj₂ _ (hball y hy0), halfMap_ballPoint, hker₀]
    refine Or.inr (Prod.ext (Subtype.ext ?_) ?_)
    · show (Schoenflies.sphereRetraction 2 y : EuclideanSpace ℝ (Fin 3)) =
        (-Schoenflies.sphereRetraction 2 x).1
      rw [coe_neg_sphere, Schoenflies.coe_sphereRetraction hy0,
        Schoenflies.coe_sphereRetraction hx, hyx, norm_neg, norm_smul, smul_neg, smul_smul,
        Real.norm_eq_abs, abs_of_pos (by positivity), neg_inj]
      congr 1
      field_simp
    · show Circle.exp π * Circle.exp (2 * Real.arctan ‖y‖⁻¹) =
        (Circle.exp (2 * Real.arctan ‖x‖⁻¹))⁻¹
      have hny : ‖y‖⁻¹ = ‖x‖ := by
        rw [hyx, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
      rw [hny, Real.arctan_inv_of_pos hr, ← Circle.exp_neg, ← Circle.exp_add, Circle.exp_eq_exp]
      exact ⟨1, by push_cast; ring⟩
  have hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ := by
    rw [hzero, him₁, him₂, ← image_union]
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨p, rfl⟩ := hcov.surjective z
    refine ⟨p, ?_, rfl⟩
    by_cases h : (p.2 : ℂ) = -1
    · exact Or.inr ((hA₂' p).2 (by rw [h]; norm_num))
    · exact Or.inl ((hA₁' p).2 h)
  have hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) := by
    apply Subset.antisymm
    · rw [hzero, him₁, him₂]
      rintro _ ⟨⟨p, hp, rfl⟩, ⟨q', hq', hqp⟩⟩
      have hp1 : (p.2 : ℂ) ≠ 1 := fun h => by
        rcases (hker₀ _ _).1 hqp.symm with rfl | rfl
        · exact (hA₂' _).1 hq' h
        · exact (hA₂' _).1 hq' (by simp [h])
      have hu : spatial (halfInv 1 p).1 ≠ 0 := spatial_halfInv_ne hp
      have ht : (halfInv 1 p).1 (Fin.last 3) ≠ 0 := fun h => hp1 <| by
        have := congrArg Prod.snd (halfMap_halfInv (c := 1) hp)
        simp only [halfMap, h, zero_div, Real.arctan_zero, mul_zero, Circle.exp_zero,
          mul_one] at this
        simp [← this]
      refine ⟨proj 3 (halfInv 1 p), ⟨_, fun h => hu ((spatial_eq_zero_iff _).2 ?_),
        affineInv_affineCoord _ ((proj_mem_affineDomain _).2 ht)⟩, ?_⟩
      · rw [← h, affineInv_affineCoord _ ((proj_mem_affineDomain _).2 ht)]
      · rw [hj₁ _ hu, halfMap_halfInv hp]
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨mem_image_of_mem _ (hi₁'.ne hx), ?_⟩
      rw [hglue x hx]
      refine mem_image_of_mem _ fun h => hx ?_
      have h' := neg_eq_zero.1 (hi₁' ((h : i₂ _ = i₂ 0).trans hzero))
      rwa [EuclideanGeometry.inversion_eq_center one_ne_zero] at h'
  obtain ⟨oA, oA', hsum⟩ := IsConnectedSum.exists_of_unoriented
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
    isLocalDiffeomorph_affineInv hi₁' hld₂ (hi₁'.comp neg_injective) hd₁ hi₁
    (by rwa [hzero]) (by rwa [hzero]) hcover hinter hglue oP
  exact ⟨P, _, _, inferInstance, oA, oA', oP, hT2, hsum, ⟨e⟩⟩

end Manifold3
