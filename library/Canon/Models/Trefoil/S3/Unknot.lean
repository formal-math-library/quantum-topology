import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Canon.Models.Trefoil.S3.Statement

noncomputable section

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilComplement.Unknot

open TrefoilComplement

/-- Two paths whose underlying maps agree with those of two homotopic paths are homotopic. -/
theorem homotopic_of_coe_eq {X : Type*} [TopologicalSpace X] {x y x' y' : X}
    {p q : Path x y} {p' q' : Path x' y'}
    (hp : p.toContinuousMap = p'.toContinuousMap) (hq : q.toContinuousMap = q'.toContinuousMap)
    (h : p.Homotopic q) : p'.Homotopic q' := by
  unfold Path.Homotopic Path.Homotopy at *
  rw [← hp, ← hq]
  exact h

/-- The covering `(s, z) ↦ (e^{is}, z)` of `Circle × ℂ` by `ℝ × ℂ`. -/
def proj : C(ℝ × ℂ, Circle × ℂ) :=
  ⟨fun q => (Circle.exp q.1, q.2), by fun_prop⟩

/-- A lift of the circle coordinate of a path of `Circle × ℂ` from a given real start. -/
theorem exists_lift {u : Circle × ℂ} (γ : Path u u) (s₀ : ℝ) (hs₀ : Circle.exp s₀ = u.1) :
    ∃ Γ : C(unitInterval, ℝ), (∀ t, Circle.exp (Γ t) = (γ t).1) ∧ Γ 0 = s₀ := by
  obtain ⟨Γ, hΓ, h0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (γ t).1, by fun_prop⟩ s₀ (by simp [hs₀])
  exact ⟨Γ, fun t => congrFun hΓ t, h0⟩

/-- The lifted path `t ↦ (Γ t + c, (γ t).2)` of `ℝ × ℂ`, as a path between its end points. -/
def liftPath {u : Circle × ℂ} (γ : Path u u) (Γ : C(unitInterval, ℝ)) (c : ℝ) :
    Path (Γ 0 + c, u.2) (Γ 1 + c, u.2) where
  toFun t := (Γ t + c, (γ t).2)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A shifted lift projects onto the path when the shift is a period. -/
theorem proj_liftPath {u : Circle × ℂ} (γ : Path u u) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = (γ t).1) (c : ℝ) (hc : Circle.exp c = 1) (t : unitInterval) :
    proj (liftPath γ Γ c t) = γ t := by
  simp only [proj, liftPath, ContinuousMap.coe_mk, Path.coe_mk_mk, Circle.exp_add, hΓ, hc,
    mul_one]

/-- The projection of a concatenation of two shifted lifts is the concatenation of the paths. -/
theorem coe_map_trans {u : Circle × ℂ} (γ₁ γ₂ : Path u u) (Γ₁ Γ₂ : C(unitInterval, ℝ))
    (h₁ : ∀ t, Circle.exp (Γ₁ t) = (γ₁ t).1) (h₂ : ∀ t, Circle.exp (Γ₂ t) = (γ₂ t).1)
    (c₁ c₂ : ℝ) (hc₁ : Circle.exp c₁ = 1) (hc₂ : Circle.exp c₂ = 1)
    (h : Γ₁ 1 + c₁ = Γ₂ 0 + c₂) :
    (((liftPath γ₁ Γ₁ c₁).trans ((liftPath γ₂ Γ₂ c₂).cast (by rw [h]) rfl)).map
      proj.continuous).toContinuousMap = (γ₁.trans γ₂).toContinuousMap := by
  ext t : 1
  simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs
  · exact proj_liftPath γ₁ Γ₁ h₁ c₁ hc₁ _
  · exact proj_liftPath γ₂ Γ₂ h₂ c₂ hc₂ _

theorem loopsCommute_circle_prod : owed_loopsCommute_circle_prod := by
  intro u γ₁ γ₂
  obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective u.1
  obtain ⟨Γ₁, h₁, h₁0⟩ := exists_lift γ₁ s₀ hs₀
  obtain ⟨Γ₂, h₂, h₂0⟩ := exists_lift γ₂ s₀ hs₀
  have hn : ∀ (Γ : C(unitInterval, ℝ)) (γ : Path u u), (∀ t, Circle.exp (Γ t) = (γ t).1) →
      Circle.exp (Γ 1 - s₀) = 1 := by
    intro Γ γ hΓ
    rw [Circle.exp_sub, hΓ, hs₀, γ.target, div_self']
  have e₁ : Γ₁ 1 + 0 = Γ₂ 0 + (Γ₁ 1 - s₀) := by rw [h₂0]; ring
  have e₂ : Γ₂ 1 + 0 = Γ₁ 0 + (Γ₂ 1 - s₀) := by rw [h₁0]; ring
  set P := (liftPath γ₁ Γ₁ 0).trans ((liftPath γ₂ Γ₂ (Γ₁ 1 - s₀)).cast (by rw [e₁]) rfl)
  set Q := (liftPath γ₂ Γ₂ 0).trans ((liftPath γ₁ Γ₁ (Γ₂ 1 - s₀)).cast (by rw [e₂]) rfl)
  have hP := coe_map_trans γ₁ γ₂ Γ₁ Γ₂ h₁ h₂ 0 (Γ₁ 1 - s₀) Circle.exp_zero (hn Γ₁ γ₁ h₁) e₁
  have hQ := coe_map_trans γ₂ γ₁ Γ₂ Γ₁ h₂ h₁ 0 (Γ₂ 1 - s₀) Circle.exp_zero (hn Γ₂ γ₂ h₂) e₂
  have hs : ((Γ₁ 0 + 0, u.2) : ℝ × ℂ) = (Γ₂ 0 + 0, u.2) := by rw [h₁0, h₂0]
  have he : ((Γ₂ 1 + (Γ₁ 1 - s₀), u.2) : ℝ × ℂ) = (Γ₁ 1 + (Γ₂ 1 - s₀), u.2) := by
    congr 1; ring
  have hH := (SimplyConnectedSpace.paths_homotopic P (Q.cast hs he)).map proj
  exact homotopic_of_coe_eq hP (by rw [← hQ]; rfl) hH

local notation "Cᵤ" => Set.Elem (Set.range TrefoilKnotTube.greatCircle)ᶜ

/-- A point of `S³` is the point given by its two complex coordinates. -/
theorem pt_coord (x : 𝕊³) : TrefoilKnotTube.pt (coordA x) (coordB x) = x.1 := by
  ext i
  fin_cases i <;> simp [TrefoilKnotTube.pt, coordA, coordB]

/-- The great circle is the set of points of `S³` whose second coordinate vanishes. -/
theorem range_greatCircle : Set.range TrefoilKnotTube.greatCircle = {x : 𝕊³ | coordB x = 0} := by
  ext x
  constructor
  · rintro ⟨ζ, rfl⟩
    apply Complex.ext <;> simp [coordB, TrefoilKnotTube.greatCircle]
  · intro hx
    have hb : coordB x = 0 := hx
    have hn : ‖coordA x‖ = 1 := by
      have h := norm_coordA_sq_add x
      rw [hb, norm_zero] at h
      have h' : ‖coordA x‖ ^ 2 = 1 := by simpa using h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
    refine ⟨⟨coordA x, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
    apply Subtype.ext
    rw [← pt_coord x, hb]
    ext i
    fin_cases i <;> simp [TrefoilKnotTube.greatCircle, TrefoilKnotTube.pt]

/-- Off the great circle the second coordinate does not vanish. -/
theorem coordB_ne_zero (x : Cᵤ) : coordB x.1 ≠ 0 := by
  have key : ∀ y : 𝕊³, y ∉ Set.range TrefoilKnotTube.greatCircle → coordB y ≠ 0 := by
    intro y hy
    rw [range_greatCircle] at hy
    exact hy
  exact key x.1 x.2

/-- The point `z / |z|` of the circle, for `z ≠ 0`. -/
def normalize (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

/-- The map `(a, b) ↦ (b / |b|, a / |b|)` from the complement of the great circle. -/
def toCircleProd (x : Cᵤ) : Circle × ℂ :=
  (normalize (coordB x.1) (coordB_ne_zero x), coordA x.1 / (‖coordB x.1‖ : ℂ))

/-- The factor `(1 + |ζ|²)^{-1/2}` that puts `(ζ, 1)` on the sphere. -/
def scale (ζ : ℂ) : ℝ := (√(1 + ‖ζ‖ ^ 2))⁻¹

/-- The factor is positive. -/
theorem scale_pos (ζ : ℂ) : 0 < scale ζ := by
  unfold scale; positivity

/-- The factor squared times `1 + |ζ|²` is one. -/
theorem scale_sq (ζ : ℂ) : scale ζ ^ 2 * (1 + ‖ζ‖ ^ 2) = 1 := by
  unfold scale
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

/-- The factor is continuous. -/
theorem continuous_scale : Continuous scale := by
  unfold scale
  exact (Real.continuous_sqrt.comp (by fun_prop)).inv₀
    (fun ζ => (Real.sqrt_pos.2 (by positivity)).ne')

/-- The norm of the factor times a point of the circle is the factor. -/
theorem norm_scale_mul (ζ : ℂ) (u : Circle) : ‖((scale ζ : ℝ) : ℂ) * (u : ℂ)‖ = scale ζ := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (scale_pos _).le]

/-- The point `(1 + |ζ|²)^{-1/2} (ζ, u)` of `S³`. -/
def ofProd (p : Circle × ℂ) : 𝕊³ :=
  ⟨TrefoilKnotTube.pt ((scale p.2 : ℂ) * p.2) ((scale p.2 : ℂ) * p.1),
    TrefoilKnotTube.pt_mem_sphere (by
      rw [norm_scale_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (scale_pos _).le]
      linear_combination scale_sq p.2)⟩

/-- The map `(u, ζ) ↦ (1 + |ζ|²)^{-1/2} (ζ, u)` into the complement of the great circle. -/
def ofCircleProd (p : Circle × ℂ) : Cᵤ :=
  ⟨ofProd p, by
    rw [range_greatCircle]
    show coordB (ofProd p) ≠ 0
    rw [ofProd, coordB_mk]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (scale_pos _).ne') (Circle.coe_ne_zero _)⟩

/-- The map to `Circle × ℂ` is continuous. -/
theorem continuous_toCircleProd : Continuous toCircleProd := by
  have hB : Continuous fun x : Cᵤ => coordB x.1 := continuous_coordB.comp continuous_subtype_val
  have hA : Continuous fun x : Cᵤ => coordA x.1 := continuous_coordA.comp continuous_subtype_val
  have hR : Continuous fun x : Cᵤ => (‖coordB x.1‖ : ℂ) :=
    Complex.continuous_ofReal.comp hB.norm
  have hn : ∀ x : Cᵤ, (‖coordB x.1‖ : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (coordB_ne_zero x))
  exact Continuous.prodMk (Continuous.subtype_mk (hB.div hR hn) _) (hA.div hR hn)

/-- The map from `Circle × ℂ` is continuous. -/
theorem continuous_ofCircleProd : Continuous ofCircleProd := by
  have hS : Continuous fun p : Circle × ℂ => ((scale p.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_scale.comp continuous_snd)
  have hU : Continuous fun p : Circle × ℂ => ((p.1 : Circle) : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous fun p : Circle × ℂ =>
      (((scale p.2 : ℝ) : ℂ) * p.2, ((scale p.2 : ℝ) : ℂ) * (p.1 : ℂ)) :=
    (hS.mul continuous_snd).prodMk (hS.mul hU)
  exact continuous_induced_rng.2 (continuous_induced_rng.2 (TrefoilKnotTube.continuous_pt.comp hf))

/-- On a point of `S³` off the great circle, the factor of `a / |b|` is `|b|`. -/
theorem scale_div (x : 𝕊³) (hb : coordB x ≠ 0) :
    scale (coordA x / (‖coordB x‖ : ℂ)) = ‖coordB x‖ := by
  have hr : 0 < ‖coordB x‖ := norm_pos_iff.2 hb
  have h := norm_coordA_sq_add x
  have h1 : 1 + ‖coordA x / (‖coordB x‖ : ℂ)‖ ^ 2 = (‖coordB x‖⁻¹) ^ 2 := by
    rw [norm_div, Complex.norm_real, norm_norm]
    field_simp
    linarith
  unfold scale
  rw [h1, Real.sqrt_sq (by positivity), inv_inv]

/-- The map from `Circle × ℂ` undoes the map to it. -/
theorem ofCircleProd_toCircleProd (x : Cᵤ) : ofCircleProd (toCircleProd x) = x := by
  have hb := coordB_ne_zero x
  have hr : (‖coordB x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
  apply Subtype.ext
  apply Subtype.ext
  show TrefoilKnotTube.pt _ _ = x.1.1
  simp only [toCircleProd, normalize, scale_div x.1 hb]
  rw [mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr, pt_coord]

/-- The map to `Circle × ℂ` undoes the map from it. -/
theorem toCircleProd_ofCircleProd (p : Circle × ℂ) : toCircleProd (ofCircleProd p) = p := by
  have hs : ((scale p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scale_pos _).ne'
  have hB : coordB (ofCircleProd p).1 = (scale p.2 : ℂ) * p.1 := by
    simp only [ofCircleProd, ofProd, coordB_mk]
  have hA : coordA (ofCircleProd p).1 = (scale p.2 : ℂ) * p.2 := by
    simp only [ofCircleProd, ofProd, coordA_mk]
  refine Prod.ext (Subtype.ext ?_) ?_
  · show coordB (ofCircleProd p).1 / (‖coordB (ofCircleProd p).1‖ : ℂ) = p.1
    rw [hB, norm_scale_mul, mul_div_cancel_left₀ _ hs]
  · show coordA (ofCircleProd p).1 / (‖coordB (ofCircleProd p).1‖ : ℂ) = p.2
    rw [hA, hB, norm_scale_mul, mul_div_cancel_left₀ _ hs]

/-- The complement of the great circle is homeomorphic to `Circle × ℂ`. -/
def homeomorph : Cᵤ ≃ₜ Circle × ℂ where
  toFun := toCircleProd
  invFun := ofCircleProd
  left_inv := ofCircleProd_toCircleProd
  right_inv := toCircleProd_ofCircleProd
  continuous_toFun := continuous_toCircleProd
  continuous_invFun := continuous_ofCircleProd

theorem unknot_homeomorph : owed_unknot_homeomorph :=
  ⟨homeomorph⟩

end TrefoilComplement.Unknot
