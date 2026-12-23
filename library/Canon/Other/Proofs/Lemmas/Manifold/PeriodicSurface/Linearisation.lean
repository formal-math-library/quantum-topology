import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linearisation of periodic maps of surfaces at fixed points

A linear map of the plane of finite order with positive determinant is conjugate to the
multiplication of `ℂ` by a root of unity. Averaging a chart over the iterates of a periodic map
carries this over to a neighbourhood of a fixed point: the map is a rotation in a suitable
positively oriented disc, which can be taken arbitrarily small.

## Main results

* `Canon.exists_complexCoordinate_of_pow_eq_one`: the linear statement;
* `Canon.exists_isPositiveDiscChart_rotation`: the statement at a fixed point.
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- A real `2 × 2` matrix of determinant one and finite order with real eigenvalues is scalar. -/
theorem matrix_eq_scalar_of_pow_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ} {p : ℕ} (hp : 0 < p)
    (hA : A ^ p = 1) (hdet : A.det = 1) (hdisc : 4 ≤ (A 0 0 + A 1 1) ^ 2) :
    ∃ c : ℝ, A = c • 1 := by
  set t := A 0 0 + A 1 1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 2 - t * c + 1 = 0 :=
    ⟨(t + √(t ^ 2 - 4)) / 2, by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ t ^ 2 - 4 by linarith)]⟩
  rw [Matrix.det_fin_two] at hdet
  have hdet' : (A - c • 1).det = 0 := by
    simp [Matrix.det_fin_two]; simp [t] at hc; linarith
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet'
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
  have hpow : ∀ j : ℕ, (A ^ j).mulVec v = c ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv0, smul_smul, pow_succ]
  have hcp : c ^ p = 1 := by
    have := hpow p
    rw [hA, Matrix.one_mulVec] at this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have := congrFun this i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_right₀ hi).1 this.symm
  have hc1 : c ^ 2 = 1 := by
    have h : |c| = 1 := by
      refine (pow_eq_one_iff_of_nonneg (abs_nonneg c) hp.ne').1 ?_
      rw [← abs_pow, hcp, abs_one]
    rw [← sq_abs, h, one_pow]
  set N := A - c • (1 : Matrix (Fin 2) (Fin 2) ℝ) with hN
  have ht : t = 2 * c := by
    have : c * (t - 2 * c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [h] at hc1; norm_num at hc1
    · linarith
  simp only [t] at ht
  have h11 : A 1 1 = 2 * c - A 0 0 := by linarith
  have hN2 : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | linear_combination (A 0 0) * h11 - hdet + hc1
        | linear_combination (A 1 1) * h11 - hdet + hc1
        | linear_combination (A 0 1) * h11
        | linear_combination (A 1 0) * h11
  have hexp : ∀ j : ℕ, A ^ (j + 1) = c ^ (j + 1) • 1 + ((j + 1 : ℕ) * c ^ j) • N := by
    intro j
    induction j with
    | zero => simp [hN]
    | succ j ih =>
      have hAN : A = c • 1 + N := by simp [hN]
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hAN]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hN2,
        smul_zero, add_zero, smul_smul, Nat.cast_add, Nat.cast_one]
      rw [add_assoc, ← add_smul]
      congr 2 <;> ring
  refine ⟨c, sub_eq_zero.1 (?_ : N = 0)⟩
  have h := hexp (p - 1)
  rw [Nat.sub_add_cancel hp, hA, hcp, one_smul, left_eq_add, smul_eq_zero] at h
  refine h.resolve_left (mul_ne_zero (by simpa using hp.ne') (pow_ne_zero _ ?_))
  rintro rfl
  norm_num at hc1

/-- A linear map of the plane of finite order and positive determinant is, in suitable complex
coordinates, the multiplication by a root of unity. -/
theorem exists_complexCoordinate_of_pow_eq_one
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) {p : ℕ} (hp : 0 < p)
    (hA : A ^ p = 1) (hdet : 0 < LinearMap.det A) :
    ∃ (ζ : ℂ) (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ), ζ ^ p = 1 ∧ ∀ v, L (A v) = ζ * L v := by
  suffices h : ∃ (ζ : ℂ) (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ), ∀ v, L (A v) = ζ * L v by
    obtain ⟨ζ, L, hL⟩ := h
    have hpow : ∀ (j : ℕ) (v), L ((A ^ j) v) = ζ ^ j * L v := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => intro v; rw [pow_succ', Module.End.mul_apply, hL, ih, pow_succ', mul_assoc]
    refine ⟨ζ, L, ?_, hL⟩
    have := hpow p (L.symm 1)
    simpa [hA] using this.symm
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  set M := LinearMap.toMatrix b b A with hM
  have hMp : M ^ p = 1 := by rw [hM, LinearMap.toMatrix_pow, hA, LinearMap.toMatrix_one]
  have hMdet : M.det = 1 := by
    have h : M.det ^ p = 1 := by rw [← Matrix.det_pow, hMp, Matrix.det_one]
    exact (pow_eq_one_iff_of_nonneg (by rw [hM, LinearMap.det_toMatrix]; exact hdet.le) hp.ne').1 h
  have hAv : ∀ v i, b.repr (A v) i = M i 0 * b.repr v 0 + M i 1 * b.repr v 1 := by
    intro v i
    rw [← LinearMap.toMatrix_mulVec_repr b b A v]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM]
  rcases le_or_gt 4 ((M 0 0 + M 1 1) ^ 2) with hdisc | hdisc
  · obtain ⟨c, hc⟩ := matrix_eq_scalar_of_pow_eq_one hp hMp hMdet hdisc
    refine ⟨c, Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv, fun v => ?_⟩
    have h : A v = c • v := b.ext_elem fun i => by
      rw [hAv, hc]; fin_cases i <;> simp
    simp [h, Complex.real_smul]; ring
  · set t := M 0 0 + M 1 1
    rw [Matrix.det_fin_two] at hMdet
    have hs : 0 < √(4 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
    set ζ : ℂ := ⟨t / 2, √(4 - t ^ 2) / 2⟩
    have hζ : ζ ^ 2 - t * ζ + 1 = 0 := by
      apply Complex.ext <;> simp [ζ, sq]
      · rw [← sq t]
        linear_combination (-(1/4) : ℝ) * Real.mul_self_sqrt (show (0:ℝ) ≤ 4 - t ^ 2 by linarith)
      · ring
    have hc : M 1 0 ≠ 0 := fun h => by
      simp only [h, mul_zero, sub_zero] at hMdet
      nlinarith [sq_nonneg (M 0 0 - M 1 1)]
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ :=
      (b.coord 0).smulRight (M 1 0 : ℂ) + (b.coord 1).smulRight (ζ - M 0 0)
    have hLv : ∀ v, L v = b.repr v 0 * (M 1 0 : ℂ) + b.repr v 1 * (ζ - M 0 0) := fun v => by
      simp [L, Complex.real_smul]
    have hinj : Injective L := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hLv] at hv
      have h1 := congrArg Complex.im hv
      simp [ζ] at h1
      have h1' : b.repr v 1 = 0 := by
        rcases h1 with h | h
        · exact h
        · linarith
      have h0 := congrArg Complex.re hv
      simp [h1', hc] at h0
      exact b.ext_elem fun i => by fin_cases i <;> simpa
    have hsur : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).1 hinj
    refine ⟨ζ, (LinearEquiv.ofBijective L ⟨hinj, hsur⟩).toContinuousLinearEquiv, fun v => ?_⟩
    show L (A v) = ζ * L v
    rw [hLv, hLv, hAv, hAv]
    have hd : (M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast hMdet
    simp only [t, Complex.ofReal_add] at hζ
    push_cast
    linear_combination (-(b.repr v 1 : ℂ)) * hζ - (b.repr v 1 : ℂ) * hd

variable {S : ClosedOrientedManifold 2}

/-- An open embedded disc is positive, or becomes so after conjugation. -/
theorem isPositiveDiscChart_or_comp_conj {c : ℂ → S.carrier} (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ c) :
    IsPositiveDiscChart S c ∨ IsPositiveDiscChart S (c ∘ conj) := by
  set e := Complex.orthonormalBasisOneI.repr
  have he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e.symm :=
    e.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (c ∘ e.symm) := fun v =>
    (he v).comp (K := 𝓡 2) (P := S.carrier) (hd _)
  have hgs : ∀ v, ContMDiffAt (𝓡 2) (𝓡 2) 1 (c ∘ e.symm) v := fun v =>
    (hg v).contMDiffAt.of_le (by simp)
  have hgb : ∀ v, Bijective (differential (𝓡 2) (𝓡 2) (c ∘ e.symm) v) := fun v =>
    bijective_differential (hg v) (by simp)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := S.orientation)
      (hgb 0) with h | h
  · exact Or.inl ⟨hc, hd, fun v =>
      h.of_isPreconnected isPreconnected_univ (fun y _ => hgs y) (fun y _ => hgb y) (mem_univ _)
        (mem_univ v)⟩
  · right
    set L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (e.symm.trans (Complex.conjLIE.trans e)).toContinuousLinearEquiv
    have hLe : ∀ v, e.symm (L v) = conj (e.symm v) := fun v => e.symm_apply_apply _
    refine ⟨hc.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding, fun z =>
      (Complex.conjLIE.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp
        (K := 𝓡 2) (P := S.carrier) (hd _),
      fun v => ?_⟩
    have hneg : PreservesOrientationAt (-standardOrientation 2) S.orientation
        (c ∘ e.symm) (L v) :=
      preservesOrientationAt_neg_left_iff.2 (h.of_isPreconnected isPreconnected_univ
        (fun y _ => hgs y) (fun y _ => hgb y) (mem_univ _) (mem_univ _))
    have hL : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2) L v := by
      have hd' : differential (𝓡 2) (𝓡 2) L v = L.toContinuousLinearMap :=
        L.toContinuousLinearMap.hasMFDerivAt.mfderiv
      show PreservesOrientation (differential (𝓡 2) (𝓡 2) L v).toLinearMap _ _
      rw [hd']
      refine (preservesOrientation_or_neg L.bijective _ _).resolve_left fun hp => ?_
      have := (preservesOrientation_self_iff_det_pos _ _).1 hp
      have hdet : LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = -1 := by
        rw [← Complex.det_conjLIE]
        exact LinearMap.det_conj (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) e.toLinearEquiv
      linarith [show (0 : ℝ) < -1 from hdet ▸ this]
    have hcomp := hneg.comp hL ((hgs _).mdifferentiableAt one_ne_zero)
      L.toContinuousLinearMap.hasMFDerivAt.mdifferentiableAt
    exact hcomp.congr (Eventually.of_forall fun w => congrArg c (hLe w).symm)

/-- A rotation commutes with the standard shrinking of the plane to a disc about `0`. -/
theorem univBall_zero_mul {a : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) a (ζ * z) =
      ζ * OpenPartialHomeomorph.univBall (0 : ℂ) a z := by
  unfold OpenPartialHomeomorph.univBall
  split_ifs with h
  · show OpenPartialHomeomorph.unitBallBall (0 : ℂ) a h (OpenPartialHomeomorph.univUnitBall _) =
      ζ * OpenPartialHomeomorph.unitBallBall (0 : ℂ) a h (OpenPartialHomeomorph.univUnitBall _)
    simp [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall_apply, hζ]
    ring
  · simp

/-- Near a fixed point, a periodic map preserving the orientation is the rotation by a root of
unity in a positive disc, as small as desired. -/
theorem exists_isPositiveDiscChart_rotation {h : S.carrier → S.carrier}
    (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h) {p : ℕ} (hp : 0 < p) (hper : h^[p] = id) {x : S.carrier}
    (hx : h x = x) (hpos : PreservesOrientationAt S.orientation S.orientation h x)
    {O : Set S.carrier} (hO : O ∈ 𝓝 x) :
    ∃ (φ : ℂ → S.carrier) (ζ : ℂ), IsPositiveDiscChart S φ ∧ φ 0 = x ∧ range φ ⊆ O ∧
      ζ ^ p = 1 ∧ ∀ z, h (φ z) = φ (ζ * z) := by
  obtain ⟨O', hO'O, hO'o, hxO'⟩ := mem_nhds_iff.1 hO
  set D := differential (𝓡 2) (𝓡 2) h x with hD
  have hDj : ∀ j : ℕ, HasMFDerivAt (𝓡 2) (𝓡 2) (h^[j]) x (D ^ j) := by
    intro j
    induction j with
    | zero => exact hasMFDerivAt_id x
    | succ j ih =>
      rw [iterate_succ', pow_succ']
      have : HasMFDerivAt (𝓡 2) (𝓡 2) h (h^[j] x) D := by
        rw [iterate_fixed hx]
        exact ((hs x).mdifferentiableAt (by simp)).hasMFDerivAt
      exact this.comp x ih
  have hDp : D ^ p = 1 := by
    have h' := hDj p
    rw [hper] at h'
    exact hasMFDerivAt_unique h' (hasMFDerivAt_id x)
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    rw [← preservesOrientation_self_iff_det_pos _ (S.orientation.orient x)]
    have h' : PreservesOrientation (differential (𝓡 2) (𝓡 2) h x).toLinearMap
      (S.orientation.orient x) (S.orientation.orient (h x)) := hpos
    rwa [hx] at h'
  have hDl : D.toLinearMap ^ p = 1 := by
    rw [← ContinuousLinearMap.toLinearMap_pow, hDp]; rfl
  obtain ⟨ζ, L, hζp, hL⟩ := exists_complexCoordinate_of_pow_eq_one _ hp hDl hdet
  have hLj : ∀ (j : ℕ) v, L ((D ^ j) v) = ζ ^ j * L v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro v; rw [pow_succ', pow_succ', mul_assoc, ← ih v]; exact hL _
  have hζ : ζ ≠ 0 := by
    rintro rfl
    simp [hp.ne'] at hζp
  have hζn : ‖ζ‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hp.ne').1 ?_
    rw [← norm_pow, hζp, norm_one]
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let T : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := fun j =>
    ((p : ℂ)⁻¹ * ζ⁻¹ ^ j) • (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  let g : S.carrier → ℂ := fun y => ∑ j ∈ Finset.range p, T j (c (h^[j] y) - c x)
  have hg0 : g x = 0 := by simp [g, iterate_fixed hx]
  have hgh : ∀ y, g (h y) = ζ * g y := by
    intro y
    have hsum := Finset.sum_range_succ' (fun j => ζ⁻¹ ^ j * L (c (h^[j] y) - c x)) p
    rw [Finset.sum_range_succ, inv_pow, hζp, inv_one, hper] at hsum
    simp only [pow_zero, iterate_zero, id_eq, add_left_inj] at hsum
    simp only [g, T, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ContinuousLinearEquiv.coe_coe, ← iterate_succ_apply h]
    calc ∑ j ∈ Finset.range p, (p : ℂ)⁻¹ * ζ⁻¹ ^ j * L (c (h^[j + 1] y) - c x)
        = (p : ℂ)⁻¹ * ζ *
            ∑ j ∈ Finset.range p, ζ⁻¹ ^ (j + 1) * L (c (h^[j + 1] y) - c x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [inv_pow, inv_pow, pow_succ]; field_simp
      _ = _ := by
          rw [← hsum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  set U := ⋂ j ∈ Finset.range p, (h^[j]) ⁻¹' c.source
  have hU : IsOpen U := isOpen_biInter_finset fun j _ =>
    c.open_source.preimage (hs.continuous.iterate j)
  have hxU : x ∈ U := by simp [U, c, iterate_fixed hx]
  have hcj : ∀ j < p, ∀ y ∈ U, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun y => c (h^[j] y)) y := by
    intro j hj y hy
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_iInter₂.1 hy j (Finset.mem_range.2 hj))).comp y (hs.iterate j y)
  have hgs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ g U := fun y hy => by
    refine contMDiffWithinAt_finsetSum fun j hj => ?_
    exact ((T j).contMDiff.contMDiffAt.comp y
      ((hcj j (Finset.mem_range.1 hj) y hy).sub contMDiffAt_const)).contMDiffWithinAt
  have hgd : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) g x (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
    have hc : HasMFDerivAt (𝓡 2) (𝓡 2) c x
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      have hm := ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (mem_chart_source _ x)).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt (I := 𝓡 2)
          (I' := 𝓡 2) (f := c)
      refine hm.congr_mfderiv ?_
      rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ x)]
      exact ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x)
    have hterm : ∀ j ∈ Finset.range p, HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ)
        (fun y => T j (c (h^[j] y) - c x)) x
        ((p : ℂ)⁻¹ • (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) := by
      intro j _
      have h1 : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y => c (h^[j] y)) x (D ^ j) := by
        have hc' : HasMFDerivAt (𝓡 2) (𝓡 2) c (h^[j] x)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
          rwa [iterate_fixed hx]
        exact (hc'.comp x (hDj j)).congr_mfderiv (ContinuousLinearMap.id_comp _)
      have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y => c (h^[j] y) - c x) x (D ^ j) := by
        exact (h1.sub (hasMFDerivAt_const (c x) x)).congr_mfderiv (sub_zero _)
      refine ((T j).hasMFDerivAt.comp x h2).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 2)) => ?_
      show ((p : ℂ)⁻¹ * ζ⁻¹ ^ j) • L ((D ^ j) v) = (p : ℂ)⁻¹ • L v
      rw [hLj, smul_eq_mul, smul_eq_mul, inv_pow]
      field_simp
    have hL1 : ∑ _j ∈ Finset.range p, (p : ℂ)⁻¹ • (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) =
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
      rw [Finset.sum_const, Finset.card_range, ← smul_assoc]
      simp [hp.ne']
    refine ((HasMFDerivAt.sum hterm).congr_mfderiv hL1).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp [g]
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU hgs hxU
    (by rw [hgd.mfderiv]; exact L.bijective)
  set W := Φ.source ∩ h ⁻¹' Φ.source ∩ O'
  have hW : IsOpen W :=
    (Φ.open_source.inter (Φ.open_source.preimage hs.continuous)).inter hO'o
  have hxW : x ∈ W := ⟨⟨hxΦ, by simpa [hx] using hxΦ⟩, hxO'⟩
  have hT : IsOpen (Φ.target ∩ Φ.invFun ⁻¹' W) :=
    Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hW
  have h0T : (0 : ℂ) ∈ Φ.target ∩ Φ.invFun ⁻¹' W := by
    rw [← hg0, hΦ hxΦ]
    exact ⟨Φ.map_source' hxΦ,
      show Φ.invFun (Φ.toPartialEquiv x) ∈ W from (Φ.left_inv' hxΦ).symm ▸ hxW⟩
  obtain ⟨a, ha, haT⟩ := Metric.isOpen_iff.1 hT 0 h0T
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) a
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source 0 a
  have hb : ∀ z, b z ∈ ball (0 : ℂ) a := fun z =>
    OpenPartialHomeomorph.univBall_target (0 : ℂ) ha ▸ b.map_source (hbs ▸ mem_univ z)
  set φ₀ : ℂ → S.carrier := fun z => Φ.invFun (b z)
  have hemb : IsOpenEmbedding φ₀ := by
    refine (b.trans Φ.toOpenPartialHomeomorph.symm).isOpenEmbedding ?_
    rw [OpenPartialHomeomorph.trans_source, hbs, univ_inter]
    exact eq_univ_of_forall fun z => (haT (hb z)).1
  have hbd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b := fun z =>
    ⟨{ toPartialEquiv := b.toPartialEquiv
       open_source := b.open_source
       open_target := b.open_target
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := by
        rw [OpenPartialHomeomorph.univBall_target (0 : ℂ) ha]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
      show z ∈ b.source from hbs ▸ mem_univ z, fun _ _ => rfl⟩
  have hld : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ₀ := fun z =>
    (hbd z).comp (K := 𝓡 2) (P := S.carrier) ⟨Φ.symm, (haT (hb z)).1, fun _ _ => rfl⟩
  have hrange : range φ₀ ⊆ W := range_subset_iff.2 fun z => (haT (hb z)).2
  have hrot : ∀ z, h (φ₀ z) = φ₀ (ζ * z) := by
    intro z
    have hzW : φ₀ z ∈ W := (haT (hb z)).2
    have hh : g (h (φ₀ z)) = b (ζ * z) := by
      rw [hgh, hΦ hzW.1.1, univBall_zero_mul hζn]
      exact congrArg (ζ * ·) (Φ.right_inv' (haT (hb z)).1)
    rw [hΦ hzW.1.2] at hh
    show h (φ₀ z) = Φ.invFun (b (ζ * z))
    rw [← hh]
    exact (Φ.left_inv' hzW.1.2).symm
  have h0 : φ₀ 0 = x := by
    simp only [φ₀, b, OpenPartialHomeomorph.univBall_apply_zero]
    rw [← hg0, hΦ hxΦ]
    exact Φ.left_inv' hxΦ
  rcases isPositiveDiscChart_or_comp_conj hemb hld with hpd | hpd
  · exact ⟨φ₀, ζ, hpd, h0, fun y hy => hO'O (hrange hy).2, hζp, hrot⟩
  · refine ⟨φ₀ ∘ conj, conj ζ, hpd, by simp [h0], ?_, by rw [← map_pow, hζp, map_one],
      fun z => ?_⟩
    · exact (range_comp_subset_range _ φ₀).trans fun y hy => hO'O (hrange hy).2
    · simp [hrot]

end Canon
