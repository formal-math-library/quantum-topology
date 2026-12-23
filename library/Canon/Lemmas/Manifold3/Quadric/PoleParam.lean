/-
Parametrisations of the two-sphere near its poles, read in Mathlib's charts.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# Parametrisations of the two-sphere near its poles

For a point `c` of the plane and a sign `s = ±1`, the map

`u ↦ ((u - c) / 16, s) / |((u - c) / 16, s)|`

sends the plane into the unit sphere of `ℝ³`, the point `c` to the pole `(0, 0, s)` and no other
point to that pole.  In Mathlib's chart of the sphere at the pole, the stereographic projection
from the opposite pole, it is `u ↦ φ (u) • L (u - c)` for a linear isomorphism `L` of the plane
and a continuous function `φ` with `φ (c) = 1`; so it is differentiable at `c` there, with the
invertible derivative `L`.

## Main definitions and results

* `Manifold3.Quadric.northPole`, `Manifold3.Quadric.southPole`: the poles `(0, 0, ±1)`.
* `Manifold3.Quadric.poleVec c s u`: the vector `((u - c) / 16, s)` of `ℝ³`.
* `Manifold3.Quadric.poleParam c s hs`: the map `u ↦ poleVec c s u / |poleVec c s u|` into the
  sphere, for `s ^ 2 = 1`.
* `Manifold3.Quadric.eq_of_poleParam_eq`: it takes the value `(0, 0, s)` at `c` only.
* `Manifold3.Quadric.exists_hasFDerivAt_extChartAt_poleParam`: its derivative at `c`, read in the
  chart at the pole, is invertible.
* `Manifold3.Quadric.northParam`, `Manifold3.Quadric.southParam`: the two maps used for the
  rulings of the quadric, around `(4/5, 3/5)` with the north pole and around `(2/5, 1/5)` with the
  south pole, with their values (`coe_northParam`, `coe_southParam`), the points sent to the
  poles (`northParam_centre`, `eq_of_northParam_eq_northPole`, `southParam_centre`,
  `eq_of_southParam_eq_southPole`) and their derivatives in the charts at the poles
  (`exists_hasFDerivAt_extChartAt_northParam`, `exists_hasFDerivAt_extChartAt_southParam`).
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold3

namespace Quadric

/-! ### The poles -/

/-- The north pole of the sphere. -/
def northPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The south pole of the sphere. -/
def southPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨-EuclideanSpace.single 2 1, by simp⟩

/-! ### The vector over a point of the plane -/

/-- The inclusion of the plane as the equator plane of `ℝ³`: `(w₀, w₁) ↦ (w₀, w₁, 0)`. -/
def equatorIncl : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The inclusion of the equator plane in coordinates. -/
theorem equatorIncl_apply (w : EuclideanSpace ℝ (Fin 2)) :
    equatorIncl w = !₂[w 0, w 1, 0] := by
  ext i
  fin_cases i <;> simp [equatorIncl]

/-- The vector `((u - c) / 16, s)` of `ℝ³`. -/
def poleVec (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 16 : ℝ) • equatorIncl (u - c) + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The vector `((u - c) / 16, s)` in coordinates. -/
theorem poleVec_apply (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    poleVec c s u = !₂[(u 0 - c 0) / 16, (u 1 - c 1) / 16, s] := by
  ext i
  fin_cases i <;> simp [poleVec, equatorIncl_apply] <;> ring

/-- The vector `((u - c) / 16, s)` depends continuously on `u`. -/
theorem continuous_poleVec (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Continuous (poleVec c s) := by
  unfold poleVec
  fun_prop

/-- The square of the length of `((u - c) / 16, s)`. -/
theorem norm_sq_poleVec (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖poleVec c s u‖ ^ 2 = ((u 0 - c 0) / 16) ^ 2 + ((u 1 - c 1) / 16) ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, poleVec_apply]
  simp [Fin.sum_univ_three]

/-- The length of `((u - c) / 16, s)` as a square root. -/
theorem norm_poleVec (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖poleVec c s u‖ = Real.sqrt (s ^ 2 + ((u 0 - c 0) / 16) ^ 2 + ((u 1 - c 1) / 16) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (poleVec c s u)), norm_sq_poleVec]
  congr 1
  ring

/-- For a sign `s`, the vector `((u - c) / 16, s)` has length at least one. -/
theorem one_le_norm_poleVec (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1)
    (u : EuclideanSpace ℝ (Fin 2)) : 1 ≤ ‖poleVec c s u‖ := by
  have h := norm_sq_poleVec c s u
  rw [hs] at h
  nlinarith [sq_nonneg ((u 0 - c 0) / 16), sq_nonneg ((u 1 - c 1) / 16),
    norm_nonneg (poleVec c s u)]

/-- For a sign `s`, the vector `((u - c) / 16, s)` is not zero. -/
theorem norm_poleVec_pos (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1)
    (u : EuclideanSpace ℝ (Fin 2)) : 0 < ‖poleVec c s u‖ :=
  lt_of_lt_of_le one_pos (one_le_norm_poleVec c hs u)

/-- Over `c` itself the vector is `(0, 0, s)`. -/
theorem poleVec_self (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    poleVec c s c = s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  simp [poleVec]

/-- For a sign `s`, the vector over `c` itself has length one. -/
theorem norm_poleVec_self (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1) :
    ‖poleVec c s c‖ = 1 := by
  have h := norm_sq_poleVec c s c
  rw [hs] at h
  have h1 : ‖poleVec c s c‖ ^ 2 = 1 := by rw [h]; ring
  nlinarith [norm_nonneg (poleVec c s c), one_le_norm_poleVec c hs c]

/-- The inner product of `(0, 0, s)` with `((u - c) / 16, s)` is `s ^ 2`. -/
theorem inner_single_poleVec (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), poleVec c s u⟫ = s ^ 2 := by
  rw [poleVec_apply, inner_smul_left, EuclideanSpace.inner_single_left]
  simp [pow_two]

/-! ### The parametrisation near a pole -/

/-- The map `u ↦ ((u - c) / 16, s) / |((u - c) / 16, s)|` of the plane into the unit sphere of
`ℝ³`, for a sign `s = ±1`: a parametrisation of the sphere near the pole `(0, 0, s)`, which is
the image of `c`. -/
def poleParam (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (hs : s ^ 2 = 1) :
    C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun u := ⟨‖poleVec c s u‖⁻¹ • poleVec c s u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_poleVec_pos c hs u).ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_poleVec c s).norm.inv₀ fun u => (norm_poleVec_pos c hs u).ne').smul
      (continuous_poleVec c s)

/-- The point of the parametrisation over `u`, as a vector of `ℝ³`. -/
theorem poleParam_val (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (poleParam c s hs u : EuclideanSpace ℝ (Fin 3)) = ‖poleVec c s u‖⁻¹ • poleVec c s u :=
  rfl

/-- The parametrisation sends `c` to the pole `(0, 0, s)`. -/
theorem poleParam_self (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1) :
    (poleParam c s hs c : EuclideanSpace ℝ (Fin 3)) =
      s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [poleParam_val, norm_poleVec_self c hs, inv_one, one_smul, poleVec_self]

/-- The parametrisation takes the value `(0, 0, s)` at `c` only. -/
theorem eq_of_poleParam_eq (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1)
    {u : EuclideanSpace ℝ (Fin 2)}
    (h : (poleParam c s hs u : EuclideanSpace ℝ (Fin 3)) =
      s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : u = c := by
  have hpos := norm_poleVec_pos c hs u
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖poleVec c s u‖ := ⟨_, rfl⟩
  rw [poleParam_val, ← hr, poleVec_apply] at h
  rw [← hr] at hpos
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp at h0 h1
  ext i
  fin_cases i
  · rcases h0 with h0 | h0
    · exact absurd h0 hpos.ne'
    · simpa using sub_eq_zero.1 h0
  · rcases h1 with h1 | h1
    · exact absurd h1 hpos.ne'
    · simpa using sub_eq_zero.1 h1

/-- The inner product of the pole `(0, 0, s)` with a point of the parametrisation is the inverse
of the length of `((u - c) / 16, s)`, a positive number. -/
theorem inner_single_poleParam (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
      (poleParam c s hs u : EuclideanSpace ℝ (Fin 3))⟫ = ‖poleVec c s u‖⁻¹ := by
  rw [poleParam_val, inner_smul_right, inner_single_poleVec, hs, mul_one]

/-- **The parametrisation near a pole, read in Mathlib's chart of the sphere at the pole, is
differentiable at `c` with an invertible derivative.**  In the chart, the stereographic
projection from the opposite pole, the parametrisation is `u ↦ φ (u) • L (u - c)` for a linear
isomorphism `L` of the plane and a continuous function `φ` with `φ (c) = 1`. -/
theorem exists_hasFDerivAt_extChartAt_poleParam (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : s ^ 2 = 1) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 3)) = s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun u => extChartAt (𝓡 2) x (poleParam c s hs u))
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) c := by
  obtain ⟨A, B, hBA, hAB, -, -, hchart, -⟩ := Manifold.exists_linearMap_extChartAt_sphere 2 x
  have hxx : ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hAx : A x = 0 := by
    have h := hBA x
    rw [hxx, one_smul, sub_self] at h
    have h2 := hAB (A x)
    rw [h, map_zero] at h2
    exact h2.symm
  have hxι : ∀ w : EuclideanSpace ℝ (Fin 2),
      ⟪(x : EuclideanSpace ℝ (Fin 3)), equatorIncl w⟫ = 0 := by
    intro w
    rw [hx, equatorIncl_apply, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  -- the linear part: the chart's linear map on the equator plane, scaled by `1 / 16`
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 16 : ℝ) • (A ∘ₗ (equatorIncl : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
  have hMapp : ∀ w, M w = (1 / 16 : ℝ) • A (equatorIncl w) := fun w => rfl
  have hMinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [hMapp, smul_eq_zero] at hw
    have hw' : A (equatorIncl w) = 0 := hw.resolve_left (by norm_num)
    have h := hBA (equatorIncl w)
    rw [hw', map_zero, hxι, zero_smul, sub_zero] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    rw [equatorIncl_apply] at h0 h1
    ext i
    fin_cases i
    · simpa using h0.symm
    · simpa using h1.symm
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveEndo M hMinj).toContinuousLinearEquiv
  have hL : ∀ w, L w = M w := fun w => rfl
  -- the scalar part
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u =>
    2 / (1 + ‖poleVec c s u‖⁻¹) * ‖poleVec c s u‖⁻¹
  have hφc : φ c = 1 := by
    simp only [φ]
    rw [norm_poleVec_self c hs]
    norm_num
  have hφ : Continuous φ := by
    have hr : Continuous fun u => ‖poleVec c s u‖⁻¹ :=
      (continuous_poleVec c s).norm.inv₀ fun u => (norm_poleVec_pos c hs u).ne'
    refine (continuous_const.div (continuous_const.add hr) fun u => ?_).mul hr
    have := inv_pos.2 (norm_poleVec_pos c hs u)
    exact (by linarith : (0 : ℝ) < 1 + ‖poleVec c s u‖⁻¹).ne'
  -- the chart formula
  have hform : ∀ u, extChartAt (𝓡 2) x (poleParam c s hs u) = φ u • L (u - c) := by
    intro u
    have hpos := norm_poleVec_pos c hs u
    have hinner : ⟪(x : EuclideanSpace ℝ (Fin 3)),
        (poleParam c s hs u : EuclideanSpace ℝ (Fin 3))⟫ = ‖poleVec c s u‖⁻¹ := by
      rw [hx, inner_single_poleParam]
    have hne : poleParam c s hs u ≠ -x := by
      intro h
      have h' : (poleParam c s hs u : EuclideanSpace ℝ (Fin 3)) =
          -(x : EuclideanSpace ℝ (Fin 3)) := by rw [h]; rfl
      rw [h', inner_neg_right, hxx] at hinner
      have := inv_pos.2 hpos
      linarith
    rw [hchart _ hne, hinner, poleParam_val, map_smul, hL, hMapp]
    have hAP : A (poleVec c s u) = (1 / 16 : ℝ) • A (equatorIncl (u - c)) := by
      rw [poleVec, map_add, map_smul, map_smul, ← map_smul A s, ← hx, hAx, add_zero]
    rw [hAP, smul_smul, smul_smul]
  refine ⟨L, HasFDerivAt.of_isLittleO ?_⟩
  have heq : (fun u => extChartAt (𝓡 2) x (poleParam c s hs u) -
        extChartAt (𝓡 2) x (poleParam c s hs c) -
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u - c)) =
      fun u => (φ u - 1) •
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u - c) := by
    funext u
    rw [hform u, hform c, sub_self, map_zero, smul_zero, sub_zero, sub_smul, one_smul]
    rfl
  rw [heq]
  have h1 : (fun u => φ u - 1) =o[𝓝 c] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    have := (hφ.tendsto c).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [hφc, sub_self] at this
  have h2 : (fun u => (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u - c))
      =O[𝓝 c] fun u => u - c :=
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).isBigO_comp _ _
  simpa using h1.smul_isBigO h2

/-! ### The two parametrisations of the rulings -/

/-- The parametrisation `u ↦ ((u - (4/5, 3/5)) / 16, 1) / |((u - (4/5, 3/5)) / 16, 1)|` of the
sphere near the north pole. -/
def northParam : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  poleParam !₂[4 / 5, 3 / 5] 1 (one_pow 2)

/-- The parametrisation `v ↦ ((v - (2/5, 1/5)) / 16, -1) / |((v - (2/5, 1/5)) / 16, -1)|` of the
sphere near the south pole. -/
def southParam : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  poleParam !₂[2 / 5, 1 / 5] (-1) (by norm_num)

/-- The point of the parametrisation near the north pole over `u`, in coordinates. -/
theorem coe_northParam (u : EuclideanSpace ℝ (Fin 2)) :
    ((northParam u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt (1 + ((u 0 - 4 / 5) / 16) ^ 2 + ((u 1 - 3 / 5) / 16) ^ 2))⁻¹ •
        !₂[(u 0 - 4 / 5) / 16, (u 1 - 3 / 5) / 16, 1] := by
  rw [northParam, poleParam_val, norm_poleVec, poleVec_apply]
  simp

/-- The point of the parametrisation near the south pole over `v`, in coordinates. -/
theorem coe_southParam (v : EuclideanSpace ℝ (Fin 2)) :
    ((southParam v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt (1 + ((v 0 - 2 / 5) / 16) ^ 2 + ((v 1 - 1 / 5) / 16) ^ 2))⁻¹ •
        !₂[(v 0 - 2 / 5) / 16, (v 1 - 1 / 5) / 16, -1] := by
  rw [southParam, poleParam_val, norm_poleVec, poleVec_apply]
  simp

/-- The parametrisation near the north pole sends `(4/5, 3/5)` to the north pole. -/
theorem northParam_centre : northParam !₂[4 / 5, 3 / 5] = northPole := by
  apply Subtype.ext
  rw [northParam, poleParam_self, one_smul]
  rfl

/-- The parametrisation near the south pole sends `(2/5, 1/5)` to the south pole. -/
theorem southParam_centre : southParam !₂[2 / 5, 1 / 5] = southPole := by
  apply Subtype.ext
  rw [southParam, poleParam_self, neg_one_smul]
  rfl

/-- Only `(4/5, 3/5)` is sent to the north pole. -/
theorem eq_of_northParam_eq_northPole {u : EuclideanSpace ℝ (Fin 2)}
    (h : northParam u = northPole) : u = !₂[4 / 5, 3 / 5] := by
  refine eq_of_poleParam_eq !₂[4 / 5, 3 / 5] (one_pow 2) ?_
  rw [one_smul]
  exact congrArg Subtype.val h

/-- Only `(2/5, 1/5)` is sent to the south pole. -/
theorem eq_of_southParam_eq_southPole {v : EuclideanSpace ℝ (Fin 2)}
    (h : southParam v = southPole) : v = !₂[2 / 5, 1 / 5] := by
  refine eq_of_poleParam_eq !₂[2 / 5, 1 / 5] (s := -1) (by norm_num) ?_
  rw [neg_one_smul]
  exact congrArg Subtype.val h

/-- In the chart of the sphere at the north pole, the parametrisation near the north pole is
differentiable at `(4/5, 3/5)` with an invertible derivative. -/
theorem exists_hasFDerivAt_extChartAt_northParam :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun u => extChartAt (𝓡 2) northPole (northParam u))
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[4 / 5, 3 / 5] :=
  exists_hasFDerivAt_extChartAt_poleParam !₂[4 / 5, 3 / 5] (one_pow 2) northPole
    (one_smul ℝ _).symm

/-- In the chart of the sphere at the south pole, the parametrisation near the south pole is
differentiable at `(2/5, 1/5)` with an invertible derivative. -/
theorem exists_hasFDerivAt_extChartAt_southParam :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun v => extChartAt (𝓡 2) southPole (southParam v))
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[2 / 5, 1 / 5] :=
  exists_hasFDerivAt_extChartAt_poleParam !₂[2 / 5, 1 / 5] (s := -1) (by norm_num) southPole
    (neg_one_smul ℝ _).symm

end Quadric

end Manifold3
