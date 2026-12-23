/-
Tube charts along the core of a band modulo a lattice.
-/
import Canon.Lemmas.Skein.TripleProduct
import Canon.Lemmas.Skein.TwistCount
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.SmallCube

/-!
# Tube charts along the core of a band modulo a lattice

Let `π : ℝ³ → M` be an orientation-preserving cover with fibres the cosets of a subgroup `Γ`
(`Skein.IsLatticeCover`) and `b` a family of germs of bands modulo `Γ` in `ℝ³`.  The *tube map*
`Skein.tubeMap b i` along the core of the `i`-th band sends `(x, y, z)` to the point with the
coordinates `(y, z)`, in the frame of the normal of the core and its quarter turn, of the plane
normal to the core at the parameter `x`.  Near the origin it is an orientation-preserving chart
which is injective modulo `Γ`; scaled and precomposed with the compression of `ℝ³` into a cube
it gives the *tube chart* `Skein.tubeChart b i l w`, whose image downstairs is an oriented
coordinate ball (`Skein.IsOrientedBall`) in which the frame bands of half-width `w` along the
core are the strips of half-width `1/4` along the first axis turning about it.

## Main definitions and results

* `Skein.tubeMap`, `Skein.frameBand_eq_tubeMap`: the tube map; a frame band is the tube map of a
  turning segment.
* `Skein.IsLatticeCover.exists_pos_tubeMap`: on a small cube the tube map has positive Jacobian
  determinant and is injective modulo the subgroup.
* `Skein.tubeChart`, `Skein.IsLatticeCover.isOrientedBall_tubeChart`: the tube chart
  parametrises an oriented coordinate ball downstairs.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {n : ℕ}

/-- A nonzero vector, a nonzero vector normal to it and the quarter turn of the second about the
first form a positive frame. -/
theorem basisFun_det_normalQuarter_pos {T ν : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0) (hν : ν ≠ 0)
    (h : ⟪ν, T⟫_ℝ = 0) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![T, ν, Knot.normalQuarter T ν] := by
  have hn : 0 < ‖T‖ := norm_pos_iff.2 hT
  have h' : ⟪T, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  rw [basisFun_det_eq_inner_cross, Knot.normalQuarter, inner_smul_right, Knot.inner_cross_cross,
    h']
  have h1 : 0 < ⟪T, T⟫_ℝ := real_inner_self_pos.2 hT
  have h2 : 0 < ⟪ν, ν⟫_ℝ := real_inner_self_pos.2 hν
  have h3 : 0 < ‖T‖⁻¹ := inv_pos.2 hn
  have : 0 < ⟪T, T⟫_ℝ * ⟪ν, ν⟫_ℝ - 0 ^ 2 := by
    have := mul_pos h1 h2
    linarith [this]
  exact mul_pos h3 this

/-! ### The tube map -/

/-- The quarter turn about the core of the normal of the core of the band `b i`. -/
def coreBinormal (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Knot.normalQuarter (coreVel b i τ) (coreNormal b i τ)

/-- The tube map along the core of the band `b i`: the point `(x, y, z)` is sent to the point of
the plane normal to the core at the parameter `x` with the coordinates `(y, z)` in the frame of
the normal of the core and its quarter turn. -/
def tubeMap (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  b i (q 0, 0) + q 1 • coreNormal b i (q 0) + q 2 • coreBinormal b i (q 0)

variable {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}

/-- The quarter turn of the normal of the core is smooth. -/
theorem contDiff_coreBinormal (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    ContDiff ℝ ∞ (coreBinormal b i) :=
  Knot.contDiff_normalQuarter (contDiff_coreVel hsm) (contDiff_coreNormal hsm hinj)
    fun τ => coreVel_ne_zero (hinj τ)

/-- The tube map is smooth. -/
theorem contDiff_tubeMap (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) : ContDiff ℝ ∞ (tubeMap b i) := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((hsm.comp (h0.prodMk contDiff_const)).add
    (h1.smul ((contDiff_coreNormal hsm hinj).comp h0))).add
    (h2.smul ((contDiff_coreBinormal hsm hinj).comp h0))

/-- The frame band is the tube map of a turning segment. -/
theorem frameBand_eq_tubeMap (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (w : ℝ)
    (θ : Fin n → ℝ → ℝ) (i : Fin n) (τ s : ℝ) : frameBand b w θ i (τ, s) =
      tubeMap b i !₂[τ, w * s * Real.cos (θ i τ), w * s * Real.sin (θ i τ)] := by
  simp only [frameBand, frameField, Knot.normalRot, tubeMap, coreBinormal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_add,
    smul_smul, add_assoc]

/-- The derivative of the tube map at the origin, in the frame of the core. -/
theorem fderiv_tubeMap_zero (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (tubeMap b i) 0 v =
      v 0 • coreVel b i 0 + v 1 • coreNormal b i 0 + v 2 • coreBinormal b i 0 := by
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (0 : EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (0 : EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (0 : EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun r : ℝ => b i (r, 0))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (coreVel b i 0))
      ((fun q : EuclideanSpace ℝ (Fin 3) => q 0) (0 : EuclideanSpace ℝ (Fin 3))) :=
    (hasDerivAt_core hsm 0).hasFDerivAt
  have hc : HasFDerivAt ((fun r : ℝ => b i (r, 0)) ∘ fun q : EuclideanSpace ℝ (Fin 3) => q 0)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (coreVel b i 0)).comp
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      (0 : EuclideanSpace ℝ (Fin 3)) :=
    hd.comp (0 : EuclideanSpace ℝ (Fin 3)) hp0
  have hN : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => coreNormal b i (q 0))
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => coreNormal b i (q 0)) 0)
      (0 : EuclideanSpace ℝ (Fin 3)) :=
    (((contDiff_coreNormal hsm hinj).comp
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).differentiable
        (by simp)).differentiableAt.hasFDerivAt
  have hB : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => coreBinormal b i (q 0))
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => coreBinormal b i (q 0)) 0)
      (0 : EuclideanSpace ℝ (Fin 3)) :=
    (((contDiff_coreBinormal hsm hinj).comp
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).differentiable
        (by simp)).differentiableAt.hasFDerivAt
  have hall := (hc.add (hp1.smul hN)).add (hp2.smul hB)
  have e : fderiv ℝ (tubeMap b i) 0 = _ := hall.fderiv
  rw [e]
  simp

/-- The derivative of the tube map at the origin is injective. -/
theorem injective_fderiv_tubeMap_zero (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    Function.Injective (fderiv ℝ (tubeMap b i) 0) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_tubeMap_zero hsm hinj] at hv
  have hT := coreVel_ne_zero (hinj 0)
  have hν := coreNormal_ne_zero (hinj 0)
  have hνT := inner_coreNormal_coreVel (hinj 0)
  have hTν : ⟪coreVel b i 0, coreNormal b i 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact hνT
  have hBT : ⟪coreBinormal b i 0, coreVel b i 0⟫_ℝ = 0 := Knot.inner_normalQuarter_left _ _
  have hBν : ⟪coreBinormal b i 0, coreNormal b i 0⟫_ℝ = 0 := Knot.inner_normalQuarter_right _ _
  have hBB : ⟪coreBinormal b i 0, coreBinormal b i 0⟫_ℝ = ⟪coreNormal b i 0, coreNormal b i 0⟫_ℝ :=
    Knot.inner_normalQuarter_self hT hνT
  have hTT : 0 < ⟪coreVel b i 0, coreVel b i 0⟫_ℝ := real_inner_self_pos.2 hT
  have hνν : 0 < ⟪coreNormal b i 0, coreNormal b i 0⟫_ℝ := real_inner_self_pos.2 hν
  have h0 := congrArg (fun x => ⟪x, coreVel b i 0⟫_ℝ) hv
  have h1 := congrArg (fun x => ⟪x, coreNormal b i 0⟫_ℝ) hv
  have h2 := congrArg (fun x => ⟪x, coreBinormal b i 0⟫_ℝ) hv
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left, hνT, hTν,
    hBT, hBν, hBB, real_inner_comm (coreBinormal b i 0) (coreVel b i 0),
    real_inner_comm (coreBinormal b i 0) (coreNormal b i 0), mul_zero, add_zero, zero_add]
    at h0 h1 h2
  ext j
  fin_cases j
  · simpa using (mul_eq_zero.1 h0).resolve_right hTT.ne'
  · simpa using (mul_eq_zero.1 h1).resolve_right hνν.ne'
  · simpa using (mul_eq_zero.1 h2).resolve_right hνν.ne'

/-- The Jacobian determinant of the tube map is positive near the origin. -/
theorem eventually_det_fderiv_tubeMap_pos (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (tubeMap b i) q (EuclideanSpace.single j (1 : ℝ)) := by
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (tubeMap b i) q (EuclideanSpace.single j (1 : ℝ)) :=
    (Manifold.continuous_basis_det _).comp (continuous_pi fun j =>
      ((contDiff_tubeMap hsm hinj).continuous_fderiv (by simp)).clm_apply continuous_const)
  have h0 : (fun j => fderiv ℝ (tubeMap b i) 0 (EuclideanSpace.single j (1 : ℝ))) =
      ![coreVel b i 0, coreNormal b i 0, coreBinormal b i 0] := by
    funext j
    rw [fderiv_tubeMap_zero hsm hinj]
    fin_cases j <;> simp
  refine (isOpen_lt continuous_const hcont).mem_nhds ?_
  change 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    fun j => fderiv ℝ (tubeMap b i) 0 (EuclideanSpace.single j (1 : ℝ))
  rw [h0]
  exact basisFun_det_normalQuarter_pos (coreVel_ne_zero (hinj 0)) (coreNormal_ne_zero (hinj 0))
    (inner_coreNormal_coreVel (hinj 0))

variable [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}
  {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))}

/-- **The tube map is a chart near the origin.**  Near the origin the tube map along the core of
a germ of a band modulo the subgroup of a cover has positive Jacobian determinant, and two
points of a small cube about the origin have images congruent modulo the subgroup only if they
are equal. -/
theorem IsLatticeCover.exists_pos_tubeMap (hπ : IsLatticeCover I π Γ) (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), (∀ j, |q j| ≤ ρ) →
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          fun j => fderiv ℝ (tubeMap b i) q (EuclideanSpace.single j (1 : ℝ))) ∧
      ∀ q q' : EuclideanSpace ℝ (Fin 3), (∀ j, |q j| ≤ ρ) → (∀ j, |q' j| ≤ ρ) →
        tubeMap b i q - tubeMap b i q' ∈ Γ → q = q' := by
  have hΨ := contDiff_tubeMap hsm hinj
  obtain ⟨r, hr, hΓ⟩ := hπ.exists_pos_forall_le_norm
  obtain ⟨U, hU, hUinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt
    (hΨ.contDiffAt.hasStrictFDerivAt (by simp)) (injective_fderiv_tubeMap_zero hsm hinj)
  have hV : {q : EuclideanSpace ℝ (Fin 3) | ‖tubeMap b i q - tubeMap b i 0‖ < r / 2} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => ‖tubeMap b i q - tubeMap b i 0‖ :=
      (hΨ.continuous.sub continuous_const).norm
    exact hc.continuousAt.eventually_lt_const (by simpa using half_pos hr)
  obtain ⟨ρ, hρ, hsub⟩ := exists_pos_cube_subset
    (Filter.inter_mem (Filter.inter_mem (eventually_det_fderiv_tubeMap_pos hsm hinj) hU) hV)
  refine ⟨ρ, hρ, fun q hq => (hsub q hq).1.1, fun q q' hq hq' hmem => ?_⟩
  have h1 : ‖tubeMap b i q - tubeMap b i 0‖ < r / 2 := (hsub q hq).2
  have h2 : ‖tubeMap b i q' - tubeMap b i 0‖ < r / 2 := (hsub q' hq').2
  have hlt : ‖tubeMap b i q - tubeMap b i q'‖ < r := by
    have e : tubeMap b i q - tubeMap b i q' =
        (tubeMap b i q - tubeMap b i 0) - (tubeMap b i q' - tubeMap b i 0) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have heq : tubeMap b i q = tubeMap b i q' := by
    by_contra hne
    exact absurd (hΓ _ hmem (sub_ne_zero.2 hne)) (not_le.2 hlt)
  exact hUinj (hsub q hq).1.2 (hsub q' hq').1.2 heq

/-! ### The tube chart -/

/-- The scaling of the tube chart: the first coordinate by `l`, the other two by `4 w`. -/
def tubeScale (l w : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[l * p 0, 4 * w * p 1, 4 * w * p 2]
      map_add' := fun x y => by
        ext j
        fin_cases j <;> simp [mul_add]
      map_smul' := fun c x => by
        ext j
        fin_cases j <;> simp <;> ring }

/-- The scaling of the tube chart in coordinates. -/
theorem tubeScale_apply (l w : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tubeScale l w p = !₂[l * p 0, 4 * w * p 1, 4 * w * p 2] :=
  rfl

/-- The scaling of the tube chart sends the open cube of half-side `4` into a cube of half-side
`ρ` when `4 l ≤ ρ` and `16 w ≤ ρ`. -/
theorem abs_tubeScale_le {ρ l w : ℝ} (hl : 0 < l) (hw : 0 < w) (hlρ : 4 * l ≤ ρ)
    (hwρ : 16 * w ≤ ρ) {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ j, |p j| ≤ 4) (j : Fin 3) :
    |tubeScale l w p j| ≤ ρ := by
  rw [tubeScale_apply]
  fin_cases j
  · have h := hp 0
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [abs_mul, abs_of_pos hl]
    nlinarith [abs_nonneg (p 0)]
  · have h := hp 1
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
    nlinarith [abs_nonneg (p 1)]
  · have h := hp 2
    simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
    nlinarith [abs_nonneg (p 2)]

/-- The tube chart of the core of the band `b i`: the compression of `ℝ³` into a cube, the
scaling, and the tube map. -/
def tubeChart (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (l w : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  tubeMap b i (tubeScale l w (ballCompress 1 p))

/-- The tube chart on the standard ball. -/
theorem tubeChart_of_mem_standardBall (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin n) (l w : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    tubeChart b i l w p = tubeMap b i (tubeScale l w p) := by
  rw [tubeChart, ballCompress_of_mem_standardBall one_pos hp]

/-- The tube chart is smooth. -/
theorem contDiff_tubeChart (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) (l w : ℝ) :
    ContDiff ℝ ∞ (tubeChart b i l w) :=
  (contDiff_tubeMap hsm hinj).comp ((tubeScale l w).contDiff.comp (contDiff_ballCompress 1))

/-- The values of the scaled compression lie in the cube of half-side `ρ`. -/
theorem abs_tubeScale_ballCompress_le {ρ l w : ℝ} (hl : 0 < l) (hw : 0 < w) (hlρ : 4 * l ≤ ρ)
    (hwρ : 16 * w ≤ ρ) (p : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    |tubeScale l w (ballCompress 1 p) j| ≤ ρ :=
  abs_tubeScale_le hl hw hlρ hwρ
    (fun k => by have := abs_ballCompress_lt one_pos p k; linarith) j

/-- The values of the scaling on the standard ball lie in the cube of half-side `ρ`. -/
theorem abs_tubeScale_le_of_mem_standardBall {ρ l w : ℝ} (hl : 0 < l) (hw : 0 < w)
    (hlρ : 4 * l ≤ ρ) (hwρ : 16 * w ≤ ρ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) (j : Fin 3) :
    |tubeScale l w p j| ≤ ρ :=
  abs_tubeScale_le hl hw hlρ hwρ (fun k => (hp k).trans (by norm_num)) j

/-- The composition of a smooth map of `ℝ³` with the scaling of the first coordinate by `l` and
of the other two by `4 w` preserves the orientation of `ℝ³` at the points which the scaling
sends to points where the Jacobian determinant of the map is positive. -/
theorem preservesAt_comp_tubeScale {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiff ℝ ∞ F) {l w : ℝ} (hl : 0 < l) (hw : 0 < w) {y : EuclideanSpace ℝ (Fin 3)}
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ F (tubeScale l w y) (EuclideanSpace.single j (1 : ℝ))) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun p => F (tubeScale l w p)) y := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hΨ : DifferentiableAt ℝ F (tubeScale l w y) := (hF.differentiable (by simp)).differentiableAt
  have hcomp : fderiv ℝ (fun p => F (tubeScale l w p)) y =
      (fderiv ℝ F (tubeScale l w y)).comp (tubeScale l w) := by
    have := fderiv_comp y hΨ (tubeScale l w).differentiableAt
    rw [(tubeScale l w).fderiv] at this
    exact this
  have hcols : (fun j => fderiv ℝ (fun p => F (tubeScale l w p)) y
      (EuclideanSpace.single j (1 : ℝ))) = fun j => (![l, 4 * w, 4 * w] : Fin 3 → ℝ) j •
        fderiv ℝ F (tubeScale l w y) (EuclideanSpace.single j (1 : ℝ)) := by
    funext j
    rw [hcomp, ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    rw [tubeScale_apply]
    ext k
    fin_cases j <;> fin_cases k <;> simp
  rw [hcols, AlternatingMap.map_smul_univ]
  have hprod : ∏ j : Fin 3, (![l, 4 * w, 4 * w] : Fin 3 → ℝ) j = l * (4 * w) * (4 * w) := by
    simp [Fin.prod_univ_three]
  rw [hprod]
  exact smul_pos (by positivity) hdet

/-- **The tube chart is an oriented coordinate ball.**  If on the cube of half-side `ρ` the tube
map has positive Jacobian determinant and is injective modulo the subgroup of an
orientation-preserving cover, then for `4 l ≤ ρ` and `16 w ≤ ρ` the tube chart followed by the
cover parametrises an oriented coordinate ball downstairs. -/
theorem IsLatticeCover.isOrientedBall_tubeChart (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hsm : ContDiff ℝ ∞ (b i)) (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0)))
    {ρ l w : ℝ} (hl : 0 < l) (hw : 0 < w) (hlρ : 4 * l ≤ ρ) (hwρ : 16 * w ≤ ρ)
    (hdet : ∀ q : EuclideanSpace ℝ (Fin 3), (∀ j, |q j| ≤ ρ) →
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (tubeMap b i) q (EuclideanSpace.single j (1 : ℝ)))
    (hinjΓ : ∀ q q' : EuclideanSpace ℝ (Fin 3), (∀ j, |q j| ≤ ρ) → (∀ j, |q' j| ≤ ρ) →
      tubeMap b i q - tubeMap b i q' ∈ Γ → q = q') :
    IsOrientedBall o fun p => π (tubeChart b i l w p) := by
  have hchart := contDiff_tubeChart hsm hinj l w
  have hS : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => tubeMap b i (tubeScale l w p) :=
    (contDiff_tubeMap hsm hinj).comp (tubeScale l w).contDiff
  refine ⟨hπ.1.comp hchart.contMDiff, fun x => ?_, fun p hp p' hp' hpp' => ?_⟩
  · have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun p => tubeMap b i (tubeScale l w p)) (ballCompress 1 x) :=
      preservesAt_comp_tubeScale (contDiff_tubeMap hsm hinj) hl hw
        (hdet _ (abs_tubeScale_ballCompress_le hl hw hlρ hwρ x))
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (tubeChart b i l w) x :=
      Manifold.Orientation.PreservesAt.comp (f := ballCompress 1)
        (g := fun p => tubeMap b i (tubeScale l w p)) (x := x) h1 (preserves_ballCompress one_pos x)
        (hS.contMDiff.mdifferentiableAt (by simp))
        ((contDiff_ballCompress 1).contMDiff.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (f := tubeChart b i l w) (g := π) (x := x)
      (ho (tubeChart b i l w x)) h2 (hπ.1.mdifferentiableAt (by simp))
      (hchart.contMDiff.mdifferentiableAt (by simp))
  · have hmem : tubeChart b i l w p - tubeChart b i l w p' ∈ Γ := (hπ.2.2.2 _ _).1 hpp'
    rw [tubeChart_of_mem_standardBall b i l w hp, tubeChart_of_mem_standardBall b i l w hp']
      at hmem
    have heq := hinjΓ _ _ (abs_tubeScale_le_of_mem_standardBall hl hw hlρ hwρ hp)
      (abs_tubeScale_le_of_mem_standardBall hl hw hlρ hwρ hp') hmem
    rw [tubeScale_apply, tubeScale_apply] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    ext j
    fin_cases j
    · exact mul_left_cancel₀ hl.ne' h0
    · exact mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0) h1
    · exact mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0) h2

end Skein
