/-
Links in Euclidean space moved into the thickened torus, and their Gauss diagrams.  Support for
the tests on Gauss diagrams of projections.
-/
import Canon.Lemmas.Virtual.Pairs
import Canon.Diagram.Projection
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Classical links in the thickened torus  A link in `ℝ³` is moved into the thickened torus
`(Circle × Circle) × [0, 1]` by the map

`(x, y, z) ↦ ((e^{i 2 arctan x}, e^{i 2 arctan y}), 1/2 + arctan z / π)`,

which wraps the plane of the first two coordinates around the torus, missing one meridian and one
longitude, and squeezes the third coordinate into the open unit interval.  The map is a smooth
injective immersion, it preserves the order of the heights, and its first part preserves
orientation, from the standard orientation of the plane to the standard orientation of the torus.
So the projection of the moved link to the torus is a copy of the vertical projection of the link
to the plane, with the same crossings, the same upper and lower branches and the same signs.

* `planeToTorus`: the map of the plane into the torus; `planeToTorus_injective`,
  `mfderiv_planeToTorus_apply`, and `preservesAt_planeToTorus`: it preserves orientation at
  every point.
* `liftLevel`: the map of the line into the open unit interval; `liftLevel_lt_iff`.
* `torusLiftLink L`: the link `L` of `ℝ³` moved into the thickened torus, and `torusLift L`: the
  same as a `Virtual.SurfaceLink`, for a link with at least one component.
* `torusLift_gaussDiagram_iff`: if the plane diagram `D` is the vertical projection of `L`, then
  the projection of `torusLift L` is regular and the Gauss diagrams that record its crossings are
  the Gauss diagrams that record the crossings of `D`.  Both conditions are written out, so that
  the lemma can be used where the notions themselves are not imported.
-/

open scoped Manifold
open Module

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] finrank_real_complex_fact'

/-! ### Wrapping the line around the circle -/

/-- The angle `2 arctan x` of a real number `x`: an increasing smooth map of the line onto the
open interval from `-π` to `π`. -/
def wrapAngle (x : ℝ) : ℝ := 2 * Real.arctan x

/-- The derivative of the angle `2 arctan x` is `2 / (1 + x²)`. -/
theorem hasDerivAt_wrapAngle (x : ℝ) : HasDerivAt wrapAngle (2 / (1 + x ^ 2)) x := by
  have h := (Real.hasDerivAt_arctan x).const_mul 2
  have h2 : (2 : ℝ) * (1 / (1 + x ^ 2)) = 2 / (1 + x ^ 2) := by ring
  rw [h2] at h
  exact h

/-- The angle `2 arctan x` is a smooth function of `x`. -/
theorem contDiff_wrapAngle : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) wrapAngle :=
  contDiff_const.mul Real.contDiff_arctan

/-- The angle `2 arctan x` lies strictly between `-π` and `π`. -/
theorem abs_wrapAngle_lt (x : ℝ) : |wrapAngle x| < Real.pi := by
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  unfold wrapAngle
  rw [abs_lt]
  constructor <;> linarith

/-- The points `e^{i 2 arctan x}` of the circle are different for different `x`: the line is
wrapped once around the circle, missing the point `-1`. -/
theorem circleExp_wrapAngle_injective :
    Function.Injective fun x : ℝ => Circle.exp (wrapAngle x) := by
  intro x y h
  obtain ⟨k, hk⟩ := circleExp_inj h
  have hx := abs_lt.1 (abs_wrapAngle_lt x)
  have hy := abs_lt.1 (abs_wrapAngle_lt y)
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hk0] at hk
  have h3 : Real.arctan x = Real.arctan y := by
    unfold wrapAngle at hk
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  exact Real.arctan_injective h3

/-- A curve `s ↦ e^{i θ(s)}` on the circle has nonzero differential where `θ` has nonzero
derivative. -/
theorem mfderiv_circleExp_comp_ne_zero {θ : ℝ → ℝ} {t v : ℝ} (hθ : HasDerivAt θ v t)
    (hv : v ≠ 0) : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => Circle.exp (θ s)) t ≠ 0 := by
  intro h0
  have h1 := mfderiv_comp_apply_one (I := 𝓡 1) (f := Circle.exp) (θ := θ)
    (Manifold.mdifferentiableAt_circleExp (θ t)) hθ
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ θ) t = 0 := h0
  rw [h2] at h1
  have h3 : v • Manifold.circleExpVelocity (θ t) = 0 := h1.symm
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact hv h4
  · exact Manifold.circleExpVelocity_ne_zero _ h4

/-! ### The plane in the torus -/

/-- The map of the plane into the torus `(x, y) ↦ (e^{i 2 arctan x}, e^{i 2 arctan y})`: a
diffeomorphism of the plane onto the torus without the meridian and the longitude through the
point `(-1, -1)`. -/
def planeToTorus (p : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (wrapAngle (p 0)), Circle.exp (wrapAngle (p 1)))

/-- The map of the plane into the torus is injective. -/
theorem planeToTorus_injective : Function.Injective planeToTorus := by
  intro p q h
  have h0 : p 0 = q 0 := circleExp_wrapAngle_injective (congrArg Prod.fst h)
  have h1 : p 1 = q 1 := circleExp_wrapAngle_injective (congrArg Prod.snd h)
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- The angle of a coordinate of a point of the plane is a smooth function of the point. -/
theorem contDiff_wrapAngle_coord (k : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : EuclideanSpace ℝ (Fin 2) => wrapAngle (p k) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : EuclideanSpace ℝ (Fin 2) => p k :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact contDiff_wrapAngle.comp h

/-- The derivative of the angle of a coordinate of a point of the plane. -/
theorem hasFDerivAt_wrapAngle_coord (k : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => wrapAngle (q k))
      ((2 / (1 + p k ^ 2)) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p := by
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  exact HasDerivAt.comp_hasFDerivAt (h₂ := wrapAngle)
    (f := fun q : EuclideanSpace ℝ (Fin 2) => q k) p (hasDerivAt_wrapAngle (p k)) h1

/-- The differential of one coordinate of the map of the plane into the torus: the vector `v` at
the point `p` goes to `2 / (1 + pₖ²) · vₖ` times the velocity of `t ↦ e^{it}`. -/
theorem mfderiv_circleExp_wrapAngle_coord (k : Fin 2) (p v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡 1) (fun q : EuclideanSpace ℝ (Fin 2) => Circle.exp (wrapAngle (q k))) p v :
      EuclideanSpace ℝ (Fin 1)) =
      (2 / (1 + p k ^ 2) * v k) • Manifold.circleExpVelocity (wrapAngle (p k)) := by
  have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun q : EuclideanSpace ℝ (Fin 2) => wrapAngle (q k)) p :=
    (hasFDerivAt_wrapAngle_coord k p).differentiableAt.mdifferentiableAt
  have h1 : mfderiv (𝓡 2) (𝓡 1)
      (Circle.exp ∘ fun q : EuclideanSpace ℝ (Fin 2) => wrapAngle (q k)) p =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (wrapAngle (p k))).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => wrapAngle (q k)) p) :=
    mfderiv_comp p (Manifold.mdifferentiableAt_circleExp _) hg
  have h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => wrapAngle (q k)) p =
      (2 / (1 + p k ^ 2)) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_wrapAngle_coord k p).fderiv
  change (mfderiv (𝓡 2) (𝓡 1)
    (Circle.exp ∘ fun q : EuclideanSpace ℝ (Fin 2) => wrapAngle (q k)) p v :
      EuclideanSpace ℝ (Fin 1)) = _
  rw [h1, h2]
  exact Manifold.mfderiv_circleExp_apply _ _

/-- The differential of the map of the plane into the torus: the vector `(v₀, v₁)` at the point
`(x, y)` goes to `2 / (1 + x²) · v₀` times the direction of the first circle together with
`2 / (1 + y²) · v₁` times the direction of the second circle. -/
theorem mfderiv_planeToTorus_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) planeToTorus p v :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      ((2 / (1 + p 0 ^ 2) * v 0) • Manifold.circleExpVelocity (wrapAngle (p 0)),
        (2 / (1 + p 1 ^ 2) * v 1) • Manifold.circleExpVelocity (wrapAngle (p 1))) := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : MDifferentiableAt (𝓡 2) (𝓡 1)
      (fun q : EuclideanSpace ℝ (Fin 2) => Circle.exp (wrapAngle (q 0))) p :=
    ((contMDiff_circleExp.comp (contDiff_wrapAngle_coord 0).contMDiff).mdifferentiable hn) p
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 1)
      (fun q : EuclideanSpace ℝ (Fin 2) => Circle.exp (wrapAngle (q 1))) p :=
    ((contMDiff_circleExp.comp (contDiff_wrapAngle_coord 1).contMDiff).mdifferentiable hn) p
  have h : mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) planeToTorus p =
      (mfderiv (𝓡 2) (𝓡 1)
        (fun q : EuclideanSpace ℝ (Fin 2) => Circle.exp (wrapAngle (q 0))) p).prod
      (mfderiv (𝓡 2) (𝓡 1)
        (fun q : EuclideanSpace ℝ (Fin 2) => Circle.exp (wrapAngle (q 1))) p) :=
    mfderiv_prodMk h0 h1
  rw [h]
  exact Prod.ext (mfderiv_circleExp_wrapAngle_coord 0 p v)
    (mfderiv_circleExp_wrapAngle_coord 1 p v)

/-- The map of the plane into the torus preserves orientation at every point, from the standard
orientation of the plane to the standard orientation of the torus: it carries the first basis
vector to a positive multiple of the direction of the first circle and the second basis vector to
a positive multiple of the direction of the second circle. -/
theorem preservesAt_planeToTorus (p : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt Surface.torusOrientation planeToTorus p := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hn1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 :=
    finrank_torusModel
  set a : Circle := Circle.exp (wrapAngle (p 0)) with ha
  set b : Circle := Circle.exp (wrapAngle (p 1)) with hb
  let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    ((Surface.circleFrame a).prod (Surface.circleFrame b)).reindex finSumFinEquiv
  have h0 : b' 0 = (Surface.circleFrame a 0, 0) :=
    Orientation.prod_reindex_finSumFinEquiv_zero _ _
  have h1 : b' 1 = (0, Surface.circleFrame b 0) :=
    Orientation.prod_reindex_finSumFinEquiv_one _ _
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (f := planeToTorus) (x := p) hn hn'
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b' ?_ ?_ ?_
  · exact (Basis.orientation_reindex _ _).symm
  · exact Orientation.prod_orientation_of_finrank_eq_one hn1 hn1 hn' (Surface.circleFrame a)
      (Surface.circleFrame b) b' h0 h1
  · have hc0 : 0 < 2 / (1 + p 0 ^ 2) := by positivity
    have hc1 : 0 < 2 / (1 + p 1 ^ 2) := by positivity
    have hf : (fun i : Fin 2 => (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) planeToTorus p
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) =
        fun i : Fin 2 => (![2 / (1 + p 0 ^ 2), 2 / (1 + p 1 ^ 2)] i) • b' i := by
      funext i
      rw [mfderiv_planeToTorus_apply]
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [h0, Surface.circleFrame_apply, ha, circleTangent_exp_eq]
        simp [EuclideanSpace.basisFun_apply]
        exact (Prod.smul_mk_zero (α := EuclideanSpace ℝ (Fin 1)) (β := EuclideanSpace ℝ (Fin 1))
          _ _).symm
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        rw [h1, Surface.circleFrame_apply, hb, circleTangent_exp_eq]
        simp [EuclideanSpace.basisFun_apply]
        exact (Prod.smul_zero_mk (α := EuclideanSpace ℝ (Fin 1)) (β := EuclideanSpace ℝ (Fin 1))
          _ _).symm
    have hdet : b'.det (fun i : Fin 2 => (![2 / (1 + p 0 ^ 2), 2 / (1 + p 1 ^ 2)] i) • b' i) =
        (2 / (1 + p 0 ^ 2)) * (2 / (1 + p 1 ^ 2)) := by
      rw [AlternatingMap.map_smul_univ, Basis.det_self]
      simp [Fin.prod_univ_two]
    have hgoal : b'.det (fun i : Fin 2 => (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) planeToTorus p
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) =
        (2 / (1 + p 0 ^ 2)) * (2 / (1 + p 1 ^ 2)) := by
      rw [hf, hdet]
    exact lt_of_lt_of_eq (mul_pos hc0 hc1) hgoal.symm

/-! ### The line in the unit interval -/

/-- The level `1/2 + arctan z / π` of a real number `z`: an increasing map of the line into the
open unit interval. -/
def liftLevel (z : ℝ) : unitInterval :=
  ⟨1 / 2 + Real.arctan z / Real.pi, by
    have hpi := Real.pi_pos
    have h1 := Real.arctan_lt_pi_div_two z
    have h2 := Real.neg_pi_div_two_lt_arctan z
    have h3 : Real.arctan z / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith
    have h4 : -(1 / 2) < Real.arctan z / Real.pi := by
      rw [lt_div_iff₀ hpi]
      linarith
    constructor <;> linarith⟩

/-- The level of `z`, as a real number. -/
theorem liftLevel_coe (z : ℝ) : (liftLevel z : ℝ) = 1 / 2 + Real.arctan z / Real.pi := rfl

/-- The level of a real number lies strictly between `0` and `1`. -/
theorem liftLevel_mem_Ioo (z : ℝ) : 0 < (liftLevel z : ℝ) ∧ (liftLevel z : ℝ) < 1 := by
  have hpi := Real.pi_pos
  have h1 := Real.arctan_lt_pi_div_two z
  have h2 := Real.neg_pi_div_two_lt_arctan z
  have h3 : Real.arctan z / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]
    linarith
  have h4 : -(1 / 2) < Real.arctan z / Real.pi := by
    rw [lt_div_iff₀ hpi]
    linarith
  rw [liftLevel_coe]
  constructor <;> linarith

/-- The level is strictly increasing: the higher of two real numbers has the higher level. -/
theorem liftLevel_lt_iff {z w : ℝ} : (liftLevel z : ℝ) < (liftLevel w : ℝ) ↔ z < w := by
  have hpi := Real.pi_pos
  rw [liftLevel_coe, liftLevel_coe, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hpi]
  exact Real.arctan_strictMono.lt_iff_lt

/-- Different real numbers have different levels. -/
theorem liftLevel_injective : Function.Injective liftLevel := by
  intro z w h
  have h1 : ¬ z < w := fun hlt => absurd (liftLevel_lt_iff.2 hlt) (by rw [h]; exact lt_irrefl _)
  have h2 : ¬ w < z := fun hlt => absurd (liftLevel_lt_iff.2 hlt) (by rw [h]; exact lt_irrefl _)
  exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

/-- The level of a smooth function is a smooth map to the unit interval. -/
theorem contMDiff_liftLevel_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => liftLevel (f t) :=
  contMDiff_unitInterval_mk (f := fun t => 1 / 2 + Real.arctan (f t) / Real.pi)
    (contDiff_const.add ((Real.contDiff_arctan.comp hf).div_const Real.pi)) _

/-- The level of a smooth function has nonzero differential where the function has nonzero
derivative. -/
theorem mfderiv_liftLevel_comp_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {t v : ℝ} (hd : HasDerivAt f v t) (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t => liftLevel (f t)) t ≠ 0 := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  refine mfderiv_ne_zero_of_comp (g := fun z : unitInterval => (z : ℝ)) (I' := 𝓘(ℝ, ℝ))
    ((contMDiff_subtypeVal_Icc.mdifferentiable hn) _)
    (((contMDiff_liftLevel_comp hf).mdifferentiable hn) t) ?_
  have h1 : HasDerivAt (fun s : ℝ => 1 / 2 + Real.arctan (f s) / Real.pi)
      (1 / (1 + f t ^ 2) * v / Real.pi) t :=
    ((hd.arctan).div_const Real.pi).const_add _
  refine mfderiv_ne_zero_of_hasDerivAt h1 ?_
  have h2 : (0 : ℝ) < 1 + f t ^ 2 := by positivity
  exact div_ne_zero (mul_ne_zero (one_div_ne_zero h2.ne') hv) Real.pi_pos.ne'

/-! ### A link of Euclidean space in the thickened torus -/

variable {n : ℕ}

/-- A coordinate of a component of a link in `ℝ³` is a smooth function of the parameter. -/
theorem contDiff_link_coord
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (k : Fin 3) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => L i t k := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : EuclideanSpace ℝ (Fin 3) => p k :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact h.comp (L.contDiff i)

/-- The derivative of a coordinate of a component of a link in `ℝ³` is the coordinate of the
velocity. -/
theorem hasDerivAt_link_coord
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (k : Fin 3) (t : ℝ) : HasDerivAt (fun s => L i s k) (deriv (L i) t k) t := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hd : HasDerivAt (L i) (deriv (L i) t) t :=
    (((L.contDiff i).differentiable hn) t).hasDerivAt
  exact ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := L i t)).comp_hasDerivAt t hd

/-- The velocity of a component of a link in `ℝ³` has a nonzero coordinate. -/
theorem exists_deriv_link_coord_ne_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : ∃ k : Fin 3, deriv (L i) t k ≠ 0 := by
  by_contra h
  apply L.deriv_ne_zero i t
  ext k
  by_contra hk
  exact h ⟨k, hk⟩

/-- The shadow in the torus of a component of a link in `ℝ³`: the image under the map of the plane
into the torus of the vertical projection of the component. -/
def liftShadow (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : Circle × Circle :=
  (Circle.exp (wrapAngle (L i t 0)), Circle.exp (wrapAngle (L i t 1)))

/-- The shadow of a component is a smooth curve on the torus. -/
theorem contMDiff_liftShadow
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ((⊤ : ℕ∞) : WithTop ℕ∞) (liftShadow L i) :=
  (contMDiff_circleExp.comp
      (contDiff_wrapAngle.comp (contDiff_link_coord L i 0)).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_wrapAngle.comp (contDiff_link_coord L i 1)).contMDiff)

/-- At every parameter the shadow or the level of a component of a link in `ℝ³` has nonzero
differential: the velocity of the component has a nonzero coordinate. -/
theorem mfderiv_liftShadow_or_level_ne_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (liftShadow L i) t ≠ 0 ∨
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun s => liftLevel (L i s 2)) t ≠ 0 := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨k, hk⟩ := exists_deriv_link_coord_ne_zero L i t
  have hpos : ∀ x : ℝ, (2 : ℝ) / (1 + x ^ 2) ≠ 0 := fun x => by positivity
  have hθ : ∀ k : Fin 3, HasDerivAt (fun s => wrapAngle (L i s k))
      (2 / (1 + L i t k ^ 2) * deriv (L i) t k) t := fun k =>
    HasDerivAt.comp (h₂ := wrapAngle) (h := fun s => L i s k) t (hasDerivAt_wrapAngle (L i t k))
      (hasDerivAt_link_coord L i k t)
  fin_cases k
  · left
    exact mfderiv_ne_zero_of_comp (g := Prod.fst) (I' := 𝓡 1)
      ((contMDiff_fst.mdifferentiable hn) _) (((contMDiff_liftShadow L i).mdifferentiable hn) t)
      (mfderiv_circleExp_comp_ne_zero (hθ 0) (mul_ne_zero (hpos _) hk))
  · left
    exact mfderiv_ne_zero_of_comp (g := Prod.snd) (I' := 𝓡 1)
      ((contMDiff_snd.mdifferentiable hn) _) (((contMDiff_liftShadow L i).mdifferentiable hn) t)
      (mfderiv_circleExp_comp_ne_zero (hθ 1) (mul_ne_zero (hpos _) hk))
  · right
    exact mfderiv_liftLevel_comp_ne_zero (contDiff_link_coord L i 2)
      (hasDerivAt_link_coord L i 2 t) hk

/-- Two points of a link in `ℝ³` with the same shadow and the same level are equal. -/
theorem link_eq_of_liftShadow_eq
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    {s t : ℝ} (h : liftShadow L i s = liftShadow L j t)
    (hh : liftLevel (L i s 2) = liftLevel (L j t 2)) : L i s = L j t := by
  have h0 : L i s 0 = L j t 0 := circleExp_wrapAngle_injective (congrArg Prod.fst h)
  have h1 : L i s 1 = L j t 1 := circleExp_wrapAngle_injective (congrArg Prod.snd h)
  have h2 : L i s 2 = L j t 2 := liftLevel_injective hh
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- A link of `ℝ³` moved into the thickened torus: the point `(x, y, z)` of the link goes to the
point `(e^{i 2 arctan x}, e^{i 2 arctan y})` of the torus at the level `1/2 + arctan z / π`. -/
def torusLiftLink (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) n :=
  shadowLink (liftShadow L) (fun i t => liftLevel (L i t 2))
    (contMDiff_liftShadow L)
    (fun i => contMDiff_liftLevel_comp (contDiff_link_coord L i 2))
    (fun i t => by
      unfold liftShadow
      rw [L.periodic i t])
    (fun i t => by
      show liftLevel (L i (t + 2 * Real.pi) 2) = liftLevel (L i t 2)
      rw [L.periodic i t])
    (mfderiv_liftShadow_or_level_ne_zero L)
    (fun _ _ _ _ h hh => L.injective (link_eq_of_liftShadow_eq L h hh))

/-- A link of `ℝ³` with at least one component, moved into the thickened torus with its standard
orientation. -/
def torusLift (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    SurfaceLink :=
  torusPair (torusLiftLink L) fun i t => liftLevel_mem_Ioo (L i t 2)

/-! ### The Gauss diagrams of the moved link -/

/-- A link of `ℝ³` moved into the thickened torus has the Gauss diagrams of its plane diagram,
written out.  Let the plane diagram `D` be the vertical projection of the link `L`, the
overcrossing branch at every double point being the higher one.  Then the projection of
`torusLift L` to the torus is regular and a Gauss diagram records its crossings, each arrow
running from the higher to the lower point with sign `1` exactly for a positive pair of projected
tangent vectors, if and only if it records the crossings of `D`, each arrow running from the
overcrossing to the undercrossing with sign `1` exactly at the crossings of local writhe `1`. -/
theorem torusLift_gaussDiagram_iff
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (D : Diagram.PlaneDiagram (n + 1)) (hD : D.IsProjectionOf L) (G : GaussDiagramB (n + 1)) :
    ((torusLift L).IsRegular ∧
      ∃ (ends : Fin (n + 1) → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
        (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            ((torusLift L).proj i (θ (a, false)) = (torusLift L).proj j (θ (a, true)) ∧
                (torusLift L).height j (θ (a, true)) < (torusLift L).height i (θ (a, false))) ∧
              (G.sign a = 1 ↔
                ∃ (ω : TangentSpace (torusLift L).model ((torusLift L).proj i (θ (a, false)))
                    [⋀^Fin (finrank ℝ (torusLift L).E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
                  (torusLift L).orientation.toFun ((torusLift L).proj i (θ (a, false))) =
                      rayOfNeZero ℝ ω hω ∧
                    0 < ω fun k => if (k : ℕ) = 0 then (torusLift L).tangent i (θ (a, false))
                      else (torusLift L).tangent j (θ (a, true)))) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            ((torusLift L).proj i s = (torusLift L).proj j t ∧
              (torusLift L).height j t < (torusLift L).height i s) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) ↔
      ∃ (ends : Fin (n + 1) → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
        (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
                ¬ D.IsOver j (θ (a, true))) ∧
              (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t :=
  SurfaceLink.gaussDiagram_iff_of_planeDiagram D (torusLift L) rfl planeToTorus
    (fun _ _ _ _ h => planeToTorus_injective h)
    (fun i t => preservesAt_planeToTorus (D i t))
    (fun i t => by
      rw [hD.1 i t]
      rfl)
    (fun i j s t hc hns => (hD.2 i j s t hc hns).trans liftLevel_lt_iff.symm) G

end Virtual.Witnesses
