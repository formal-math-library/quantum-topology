import Canon.Topology.Knot.Sphere.Equivalence
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Skein.AmbientIsotopy


noncomputable section

open Set

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

namespace SphereQuarterTurn

theorem norm_sq_eq_four (x : 𝔼⁴) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

theorem norm_eq_of_sum_sq {x y : 𝔼⁴}
    (h : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) :
    ‖y‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [norm_sq_eq_four, norm_sq_eq_four, h])

theorem mem_sphere_of_sum_sq {x : 𝔼⁴} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) :
    x ∈ 𝕊³ :=
  mem_sphere_zero_iff_norm.2
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [norm_sq_eq_four, h, one_pow]))

theorem circle_re_sq_add_im_sq (ζ : Circle) : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe ζ
  rw [Complex.normSq_apply] at h
  linear_combination h

theorem neg_one_ne_one_circle : (-1 : Circle) ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num at this

theorem greatCircle_injective : Function.Injective SphereKnot.greatCircle := by
  intro ζ ξ h
  have h0 := congrArg (fun x : 𝕊³ => (x : 𝔼⁴) 0) h
  have h1 := congrArg (fun x : 𝕊³ => (x : 𝔼⁴) 1) h
  simp [SphereKnot.greatCircle] at h0 h1
  exact Circle.coe_injective (Complex.ext h0 h1)

def sphereHomeomorph (T S : 𝔼⁴ → 𝔼⁴) (hT : Continuous T) (hS : Continuous S)
    (hTn : ∀ x, ‖T x‖ = ‖x‖) (hSn : ∀ x, ‖S x‖ = ‖x‖) (hST : ∀ x, S (T x) = x)
    (hTS : ∀ x, T (S x) = x) : 𝕊³ ≃ₜ 𝕊³ where
  toFun x := ⟨T x, by rw [mem_sphere_zero_iff_norm, hTn]; exact mem_sphere_zero_iff_norm.1 x.2⟩
  invFun x := ⟨S x, by rw [mem_sphere_zero_iff_norm, hSn]; exact mem_sphere_zero_iff_norm.1 x.2⟩
  left_inv x := Subtype.ext (hST x)
  right_inv x := Subtype.ext (hTS x)
  continuous_toFun := (hT.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hS.comp continuous_subtype_val).subtype_mk _

def rotCoords (θ : ℝ) (x : 𝔼⁴) : 𝔼⁴ :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 2, Real.cos θ * x 1 - Real.sin θ * x 3,
    Real.sin θ * x 0 + Real.cos θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 3]

theorem continuous_rotCoords (θ : ℝ) : Continuous (rotCoords θ) := by unfold rotCoords; fun_prop

theorem norm_rotCoords (θ : ℝ) (x : 𝔼⁴) : ‖rotCoords θ x‖ = ‖x‖ :=
  norm_eq_of_sum_sq (by
    simp [rotCoords]
    linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Real.sin_sq_add_cos_sq θ)

theorem rotCoords_neg_rotCoords (θ : ℝ) (x : 𝔼⁴) : rotCoords (-θ) (rotCoords θ x) = x := by
  ext i; fin_cases i
  · simp [rotCoords]; linear_combination x 0 * Real.sin_sq_add_cos_sq θ
  · simp [rotCoords]; linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  · simp [rotCoords]; linear_combination x 2 * Real.sin_sq_add_cos_sq θ
  · simp [rotCoords]; linear_combination x 3 * Real.sin_sq_add_cos_sq θ

theorem rotCoords_rotCoords_neg (θ : ℝ) (x : 𝔼⁴) : rotCoords θ (rotCoords (-θ) x) = x := by
  have h := rotCoords_neg_rotCoords (-θ) x
  rwa [neg_neg] at h

theorem rotCoords_zero (x : 𝔼⁴) : rotCoords 0 x = x := by
  ext i; fin_cases i <;> simp [rotCoords]

def rotH (θ : ℝ) : 𝕊³ ≃ₜ 𝕊³ :=
  sphereHomeomorph (rotCoords θ) (rotCoords (-θ)) (continuous_rotCoords θ)
    (continuous_rotCoords (-θ)) (norm_rotCoords θ) (norm_rotCoords (-θ))
    (rotCoords_neg_rotCoords θ) (rotCoords_rotCoords_neg θ)

def rotIsotopy : ContinuousMap.HomotopyWith (ContinuousMap.id 𝕊³)
    (rotH (Real.pi / 2) : C(𝕊³, 𝕊³)) (Canon.Skein.IsAmbientIsotopyStage 𝕊³ ∅) where
  toFun p := rotH (Real.pi / 2 * p.1) p.2
  continuous_toFun := by
    apply continuous_induced_rng.2
    have h : Continuous fun p : unitInterval × 𝕊³ =>
        rotCoords (Real.pi / 2 * p.1) (p.2 : 𝔼⁴) := by
      unfold rotCoords; fun_prop
    exact h
  map_zero_left x := by
    apply Subtype.ext
    show rotCoords (Real.pi / 2 * ((0 : unitInterval) : ℝ)) x = x
    rw [Set.Icc.coe_zero, mul_zero, rotCoords_zero]
  map_one_left x := by
    show rotH (Real.pi / 2 * ((1 : unitInterval) : ℝ)) x = rotH (Real.pi / 2) x
    rw [Set.Icc.coe_one, mul_one]
  prop' t := ⟨⟨rotH (Real.pi / 2 * t), rfl⟩, fun x hx => absurd hx (Set.notMem_empty x)⟩

def otherCircle (ζ : Circle) : 𝕊³ :=
  ⟨!₂[0, 0, (ζ : ℂ).re, (ζ : ℂ).im],
    mem_sphere_of_sum_sq (by simp; linear_combination circle_re_sq_add_im_sq ζ)⟩

theorem rotH_ne_refl : rotH (Real.pi / 2) ≠ Homeomorph.refl 𝕊³ := by
  intro h
  have h2 := congrArg (fun x : 𝕊³ => (x : 𝔼⁴) 2)
    (congrArg (fun e : 𝕊³ ≃ₜ 𝕊³ => e (SphereKnot.greatCircle 1)) h)
  simp [rotH, sphereHomeomorph, rotCoords, SphereKnot.greatCircle] at h2

end SphereQuarterTurn
