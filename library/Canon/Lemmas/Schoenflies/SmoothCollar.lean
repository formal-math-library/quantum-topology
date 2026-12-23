/-
Smoothly embedded spheres in Euclidean space are bicollared, and bound balls.
-/
import Canon.Lemmas.Schoenflies.Bounded
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smoothly embedded spheres are bicollared

Let `ι : Sⁿ → ℝⁿ⁺¹` be an injective immersion of class `C^2` of the unit sphere.  Then `ι`
extends to an open embedding `c : Sⁿ × ℝ → ℝⁿ⁺¹` with `c (s, 0) = ι s`: a bicollar of the
embedded sphere.  No tubular neighbourhood theorem is used.  The proof extends `ι` radially to
`g y = ι (y / ‖y‖)` on the punctured space, takes as transverse field the cofactor vector
`ν y = (adj Dg(y))ᵀ y`, which is a normal to the embedded sphere, and applies the inverse
function theorem to `Φ y = g y + ((‖y‖² - 1) / 2) • ν y` along the compact unit sphere.

With the generalized Schoenflies theorem for bicollared spheres it follows that a smoothly
embedded sphere `Sⁿ` in `ℝⁿ⁺¹`, `n ≥ 1`, bounds a topological ball: the Jordan-Schoenflies
theorem for smooth curves in the plane, and Alexander's theorem for smooth spheres in `ℝ³`.

## Main results

* `Schoenflies.exists_collar_of_transverse`: a map of class `C^1` near the unit sphere of a
  finite-dimensional inner product space which is injective on the sphere and comes with a
  transverse field of class `C^1` has a collar.
* `Schoenflies.det_add_vecMulVec`: the matrix determinant lemma in adjugate form, for every
  real square matrix.
* `Schoenflies.eq_zero_of_mulVec_add_smul_cofactor`: the cofactor vector of a matrix with
  one-dimensional kernel is transverse to its range.
* `Schoenflies.exists_collar_of_contDiffOn`: the collar of a map of class `C^2`, with the
  cofactor field as transverse field.
* `Schoenflies.exists_collar_of_contMDiff_embedding`: a smoothly embedded sphere in Euclidean
  space is bicollared.
* `Schoenflies.exists_ball_of_contMDiff_embedding`: a smoothly embedded sphere in Euclidean
  space bounds a ball.
-/

open Set Metric Topology Filter Matrix Module
open scoped Manifold ContDiff

namespace Schoenflies

section Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A collar from a transverse field.**  Let `g` and `ν` be maps of class `C^1` on an open
neighbourhood of the unit sphere of a finite-dimensional inner product space `E`, with values in
`E`.  Suppose that `g` is injective on the sphere, and that `ν` is transverse to `g` along the
sphere: at each point `x` of the sphere the linear map `w ↦ Dg(x) w + ⟨x, w⟩ ν(x)` is injective.
Then `g` restricted to the sphere extends to an open embedding `c` of `sphere × ℝ`, a bicollar of
the image of the sphere: `c (s, 0) = g s`.  The collar is `Φ (exp (ε u(t)) • s)` with
`Φ y = g y + ((‖y‖² - 1) / 2) • ν y` and `u` a homeomorphism of the line onto `(-1, 1)`. -/
theorem exists_collar_of_transverse {g ν : E → E} {U : Set E} (hU : IsOpen U)
    (hSU : sphere (0 : E) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U) (hν : ContDiffOn ℝ 1 ν U)
    (hinj : InjOn g (sphere (0 : E) 1))
    (htrans : ∀ x ∈ sphere (0 : E) 1, ∀ w : E, fderiv ℝ g x w + inner ℝ x w • ν x = 0 → w = 0) :
    ∃ c : sphere (0 : E) 1 × ℝ → E, IsOpenEmbedding c ∧
      ∀ s : sphere (0 : E) 1, c (s, 0) = g s := by
  classical
  set Φ : E → E := fun y => g y + ((‖y‖ ^ 2 - 1) / 2) • ν y with hΦ
  have hΦS : ∀ x ∈ sphere (0 : E) 1, Φ x = g x := by
    intro x hx
    have hxn : ‖x‖ = 1 := by simpa using hx
    simp [hΦ, hxn]
  have hΦc : ∀ x ∈ U, ContDiffAt ℝ 1 Φ x := by
    intro x hx
    have h1 : ContDiffAt ℝ 1 g x := hg.contDiffAt (hU.mem_nhds hx)
    have h2 : ContDiffAt ℝ 1 ν x := hν.contDiffAt (hU.mem_nhds hx)
    have h3 : ContDiffAt ℝ 1 (fun y : E => (‖y‖ ^ 2 - 1) / 2) x :=
      ((contDiff_norm_sq ℝ).contDiffAt.sub contDiffAt_const).div_const 2
    exact h1.add (h3.smul h2)
  have hΦd : ∀ x ∈ sphere (0 : E) 1,
      HasFDerivAt Φ (fderiv ℝ g x + (innerSL ℝ x).smulRight (ν x)) x := by
    intro x hx
    have hxU := hSU hx
    have hxn : ‖x‖ = 1 := by simpa using hx
    have h1 : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt ν (fderiv ℝ ν x) x :=
      ((hν.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasFDerivAt
    have h3 : HasFDerivAt (fun y : E => (‖y‖ ^ 2 - 1) / 2) (innerSL ℝ x) x := by
      have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).const_mul (1 / 2 : ℝ)
      have hfun : (fun y : E => (‖y‖ ^ 2 - 1) / 2) = fun y => 1 / 2 * (‖y‖ ^ 2 - 1) := by
        funext y
        ring
      rw [hfun]
      refine h.congr_fderiv ?_
      ext w
      simp
    have h4 := h1.add (h3.smul h2)
    refine h4.congr_fderiv ?_
    rw [hxn]
    simp
  -- the derivative is invertible, so the map is a local homeomorphism near the sphere
  have hlocal : ∀ x ∈ sphere (0 : E) 1, ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ (e : E → E) = Φ := by
    intro x hx
    set L : E →L[ℝ] E := fderiv ℝ g x + (innerSL ℝ x).smulRight (ν x) with hL
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      refine htrans x hx w ?_
      simpa [hL] using hw
    let e' : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hLinj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hLinj))
    have hd : HasFDerivAt Φ (e' : E →L[ℝ] E) x := hΦd x hx
    exact ⟨(hΦc x (hSU hx)).toOpenPartialHomeomorph Φ hd one_ne_zero,
      (hΦc x (hSU hx)).mem_toOpenPartialHomeomorph_source hd one_ne_zero, rfl⟩
  -- the set of points near which the map is a local homeomorphism
  set G : Set E := {y | ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧ (e : E → E) = Φ} with hG
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨e, hy, he⟩
    exact mem_of_superset (e.open_source.mem_nhds hy) fun z hz => ⟨e, hz, he⟩
  have hSG : sphere (0 : E) 1 ⊆ G := fun x hx => hlocal x hx
  -- injectivity near the sphere
  have hinjS : InjOn Φ (sphere (0 : E) 1) := by
    intro x hx y hy hxy
    rw [hΦS x hx, hΦS y hy] at hxy
    exact hinj hx hy hxy
  obtain ⟨t, hto, hSt, htinj⟩ := hinjS.exists_isOpen_superset (isCompact_sphere 0 1)
    (fun x hx => (hΦc x (hSU hx)).continuousAt) (fun x hx => by
      obtain ⟨e, hxe, he⟩ := hlocal x hx
      refine ⟨e.source, e.open_source.mem_nhds hxe, ?_⟩
      rw [← he]
      exact e.injOn)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_sphere (0 : E) 1).exists_thickening_subset_open
    ((hto.inter hGo).inter hU) (fun x hx => ⟨⟨hSt hx, hSG hx⟩, hSU hx⟩)
  -- the parametrisation of a thin shell
  set ε : ℝ := Real.log (1 + δ) with hε
  have hεpos : 0 < ε := Real.log_pos (by linarith)
  set u : ℝ → ℝ := fun t => (Homeomorph.unitBall t : ℝ) with hu
  have huo : IsOpenEmbedding u :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have hu1 : ∀ t, |u t| < 1 := by
    intro t
    have := (Homeomorph.unitBall t).2
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
  have hu0 : u 0 = 0 := by simp [hu]
  have hψ : IsOpenEmbedding fun t : ℝ => Real.expOrderIso (ε * u t) :=
    Real.expOrderIso.toHomeomorph.isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ ε hεpos.ne').isOpenEmbedding.comp huo)
  set P : sphere (0 : E) 1 × ℝ → E := fun q =>
    ((homeomorphUnitSphereProd E).symm (q.1, Real.expOrderIso (ε * u q.2)) : E) with hP
  have hPo : IsOpenEmbedding P :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd E).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hψ))
  have hPval : ∀ q : sphere (0 : E) 1 × ℝ, P q = Real.exp (ε * u q.2) • (q.1 : E) := by
    intro q
    simp [hP]
  have hPmem : ∀ q : sphere (0 : E) 1 × ℝ, P q ∈ (t ∩ G) ∩ U := by
    intro q
    refine hδO (mem_thickening_iff.mpr ⟨q.1, q.1.2, ?_⟩)
    have hq1 : ‖(q.1 : E)‖ = 1 := by simp
    have hεu : |ε * u q.2| < Real.log (1 + δ) := by
      rw [abs_mul, abs_of_pos hεpos]
      calc ε * |u q.2| < ε * 1 := mul_lt_mul_of_pos_left (hu1 q.2) hεpos
        _ = Real.log (1 + δ) := mul_one ε
    have hlt : Real.exp (ε * u q.2) < 1 + δ := by
      have := Real.exp_lt_exp.mpr (lt_of_abs_lt hεu)
      rwa [Real.exp_log (by linarith)] at this
    have hgt : 1 - δ < Real.exp (ε * u q.2) := by
      have h1 : -Real.log (1 + δ) < ε * u q.2 := neg_lt_of_abs_lt hεu
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_neg, Real.exp_log (by linarith)] at h2
      have h3 : 1 - δ < (1 + δ)⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ (by linarith)]
        nlinarith
      linarith
    rw [hPval, dist_eq_norm]
    have : Real.exp (ε * u q.2) • (q.1 : E) - q.1 =
        (Real.exp (ε * u q.2) - 1) • (q.1 : E) := by
      rw [sub_smul, one_smul]
    rw [this, norm_smul, hq1, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨Φ ∘ P, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · have hcont : ContinuousOn Φ U := fun y hy => (hΦc y hy).continuousAt.continuousWithinAt
      exact hcont.comp_continuous hPo.continuous fun q => (hPmem q).2
    · intro q₁ q₂ h12
      exact hPo.injective (htinj (hPmem q₁).1.1 (hPmem q₂).1.1 h12)
    · intro V hV
      rw [image_comp, isOpen_iff_mem_nhds]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨q, hqV, rfl⟩ := hy
      obtain ⟨e, hqe, he⟩ := (hPmem q).1.2
      have hmap : map Φ (𝓝 (P q)) = 𝓝 (Φ (P q)) := by
        rw [← he]
        exact e.map_nhds_eq hqe
      rw [← hmap]
      exact image_mem_map ((hPo.isOpenMap V hV).mem_nhds (mem_image_of_mem P hqV))
  · intro s
    have : P (s, 0) = s := by
      rw [hPval, hu0]
      simp
    change Φ (P (s, 0)) = g s
    rw [this, hΦS s s.2]


end Collar

section Cofactor

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix determinant lemma for an arbitrary real square matrix, in adjugate form. -/
theorem det_add_vecMulVec (M : Matrix m m ℝ) (u v : m → ℝ) :
    (M + vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  have key : ∀ A : Matrix m m ℝ, A.det ≠ 0 →
      (A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
    intro A hA
    have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
    have h1 : (1 + replicateRow Unit v * A⁻¹ * replicateCol Unit u).det =
        1 + v ⬝ᵥ (A⁻¹ *ᵥ u) := by
      rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc,
        ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply]
    rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hAu, h1, Matrix.inv_def,
      Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp
  -- the identity holds for `M + t • 1` for all but finitely many `t`, hence at `t = 0`
  let F : ℝ → ℝ := fun t => ((M + t • (1 : Matrix m m ℝ)) + vecMulVec u v).det -
    ((M + t • (1 : Matrix m m ℝ)).det + v ⬝ᵥ ((M + t • (1 : Matrix m m ℝ)).adjugate *ᵥ u))
  have hF : Continuous F := by
    have hM : Continuous fun t : ℝ => M + t • (1 : Matrix m m ℝ) := by fun_prop
    have h1 : Continuous fun t : ℝ => ((M + t • (1 : Matrix m m ℝ)) + vecMulVec u v).det :=
      (hM.add continuous_const).matrix_det
    have h2 : Continuous fun t : ℝ => (M + t • (1 : Matrix m m ℝ)).det := hM.matrix_det
    have h3 : Continuous fun t : ℝ => v ⬝ᵥ ((M + t • (1 : Matrix m m ℝ)).adjugate *ᵥ u) :=
      continuous_const.dotProduct (hM.matrix_adjugate.matrix_mulVec continuous_const)
    exact h1.sub (h2.add h3)
  have hdense : Dense {t : ℝ | (M + t • (1 : Matrix m m ℝ)).det ≠ 0} := by
    have hfin : {t : ℝ | (M + t • (1 : Matrix m m ℝ)).det = 0}.Finite := by
      have hroot : {t : ℝ | (M + t • (1 : Matrix m m ℝ)).det = 0} ⊆
          {t : ℝ | (-M).charpoly.IsRoot t} := by
        intro t ht
        have ht' : (M + t • (1 : Matrix m m ℝ)).det = 0 := ht
        change Polynomial.eval t (-M).charpoly = 0
        rw [Matrix.eval_charpoly, ← ht']
        congr 1
        ext i j
        simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, add_comm]
      exact (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-M)).ne_zero).subset hroot
    exact hfin.countable.dense_compl ℝ
  have hFz : F = fun _ => 0 := by
    refine Continuous.ext_on hdense hF continuous_const ?_
    intro t ht
    change F t = 0
    simp only [F]
    rw [key _ ht, sub_self]
  have h0 := congrFun hFz 0
  simp only [F, zero_smul, add_zero] at h0
  linarith

/-- The cofactor vector `(adj M)ᵀ x` is orthogonal to the range of a singular matrix `M`. -/
theorem adjugate_transpose_mulVec_dotProduct_mulVec {M : Matrix m m ℝ} (hM : M.det = 0)
    (x w : m → ℝ) : (M.adjugateᵀ *ᵥ x) ⬝ᵥ (M *ᵥ w) = 0 := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, adjugate_mul, hM, zero_smul,
    zero_mulVec, dotProduct_zero]

/-- If the kernel of the real square matrix `M` is the line spanned by `x ≠ 0`, then the
cofactor vector `(adj M)ᵀ x` is not zero. -/
theorem adjugate_transpose_mulVec_ne_zero {M : Matrix m m ℝ} {x : m → ℝ} (hx : x ≠ 0)
    (hMx : M *ᵥ x = 0) (hker : ∀ w, M *ᵥ w = 0 → x ⬝ᵥ w = 0 → w = 0) :
    M.adjugateᵀ *ᵥ x ≠ 0 := by
  intro hzero
  have hdet : M.det = 0 := exists_mulVec_eq_zero_iff.mp ⟨x, hx, hMx⟩
  -- a vector outside the range of `M`
  have hninj : ¬ Function.Injective (Matrix.mulVecLin M) := by
    intro hinj
    exact hx (hinj (by simpa using hMx))
  have hnsurj : ¬ Function.Surjective (Matrix.mulVecLin M) := fun hsurj =>
    hninj (LinearMap.injective_iff_surjective.mpr hsurj)
  obtain ⟨u, hu⟩ : ∃ u : m → ℝ, ∀ w, M *ᵥ w ≠ u := by
    by_contra hcon
    refine hnsurj fun u => ?_
    by_contra hu
    exact hcon ⟨u, fun w hw => hu ⟨w, by simpa using hw⟩⟩
  -- the rank one update by `u` and `x` is injective
  have hBinj : Function.Injective (M + vecMulVec u x).mulVec := by
    intro w₁ w₂ h12
    have hw : (M + vecMulVec u x) *ᵥ (w₁ - w₂) = 0 := by
      rw [mulVec_sub, h12, sub_self]
    have hw' : M *ᵥ (w₁ - w₂) + (x ⬝ᵥ (w₁ - w₂)) • u = 0 := by
      rw [add_mulVec, vecMulVec_mulVec, op_smul_eq_smul] at hw
      exact hw
    have hdot : x ⬝ᵥ (w₁ - w₂) = 0 := by
      by_contra hne
      refine hu (-(x ⬝ᵥ (w₁ - w₂))⁻¹ • (w₁ - w₂)) ?_
      rw [mulVec_smul, eq_neg_of_add_eq_zero_left hw', smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    rw [hdot, zero_smul, add_zero] at hw'
    exact sub_eq_zero.mp (hker _ hw' hdot)
  have hBdet : (M + vecMulVec u x).det ≠ 0 := by
    have := (mulVec_injective_iff_isUnit.mp hBinj)
    exact ((isUnit_iff_isUnit_det _).mp this).ne_zero
  refine hBdet ?_
  rw [det_add_vecMulVec, hdet, zero_add, dotProduct_mulVec, ← mulVec_transpose, hzero,
    zero_dotProduct]

/-- Transversality of the cofactor vector.  If the kernel of the real square matrix `M` is the
line spanned by `x ≠ 0`, then `w ↦ M w + ⟨x, w⟩ (adj M)ᵀ x` is injective. -/
theorem eq_zero_of_mulVec_add_smul_cofactor {M : Matrix m m ℝ} {x : m → ℝ} (hx : x ≠ 0)
    (hMx : M *ᵥ x = 0) (hker : ∀ w, M *ᵥ w = 0 → x ⬝ᵥ w = 0 → w = 0) {w : m → ℝ}
    (hw : M *ᵥ w + (x ⬝ᵥ w) • (M.adjugateᵀ *ᵥ x) = 0) : w = 0 := by
  have hdet : M.det = 0 := exists_mulVec_eq_zero_iff.mp ⟨x, hx, hMx⟩
  have hν := adjugate_transpose_mulVec_ne_zero hx hMx hker
  have h1 : (M.adjugateᵀ *ᵥ x) ⬝ᵥ (M *ᵥ w + (x ⬝ᵥ w) • (M.adjugateᵀ *ᵥ x)) = 0 := by
    rw [hw, dotProduct_zero]
  rw [dotProduct_add, adjugate_transpose_mulVec_dotProduct_mulVec hdet, zero_add,
    dotProduct_smul, smul_eq_mul] at h1
  have hdot : x ⬝ᵥ w = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h) hν
  rw [hdot, zero_smul, add_zero] at hw
  exact hker w hw hdot

end Cofactor


section Euclidean

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A continuous linear endomorphism of a Euclidean space acts on coordinates as its matrix in
the standard basis. -/
theorem ofLp_apply_eq_mulVec (A : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ m) :
    WithLp.ofLp (A w) =
      (Matrix.of fun i j => A (EuclideanSpace.single j (1 : ℝ)) i) *ᵥ WithLp.ofLp w := by
  have hw : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  funext i
  conv_lhs => rw [hw]
  simp [Matrix.mulVec, dotProduct, map_sum, mul_comm]

omit [DecidableEq m] in
/-- The inner product of a Euclidean space is the dot product of the coordinates. -/
theorem inner_eq_dotProduct (x w : EuclideanSpace ℝ m) :
    inner ℝ x w = WithLp.ofLp x ⬝ᵥ WithLp.ofLp w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

end Euclidean

section Retraction

variable {n : ℕ}

/-- The radial retraction of the punctured Euclidean space onto its unit sphere, extended by a
fixed point of the sphere at the origin. -/
noncomputable def sphereRetraction (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- The value of the radial retraction away from the origin. -/
theorem coe_sphereRetraction {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    (sphereRetraction n y : EuclideanSpace ℝ (Fin (n + 1))) = ‖y‖⁻¹ • y := by
  unfold sphereRetraction
  rw [dif_neg hy]

/-- The radial retraction fixes the points of the sphere. -/
theorem sphereRetraction_coe (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereRetraction n s = s := by
  have hs : ‖(s : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have hne : (s : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs
    exact zero_ne_one hs
  apply Subtype.ext
  rw [coe_sphereRetraction hne, hs, inv_one, one_smul]

/-- The radial retraction is of class `C^2` away from the origin, as a map into the sphere. -/
theorem contMDiffAt_sphereRetraction {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) 2 (sphereRetraction n) y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let f : U → EuclideanSpace ℝ (Fin (n + 1)) := fun z =>
    ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (n + 1)))
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 f := by
    intro z
    have hz : (z : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := z.2
    have h1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ‖w‖⁻¹ • w) z :=
      ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
    exact contMDiffAt_subtype_iff.mpr h1.contMDiffAt
  have hf' : ∀ z, f z ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    intro z
    have hz : (z : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := z.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hR := ContMDiff.codRestrict_sphere (n := n) hf hf'
  have heq : (fun z : U => sphereRetraction n z) = Set.codRestrict f _ hf' := by
    funext z
    apply Subtype.ext
    rw [coe_sphereRetraction z.2]
    rfl
  have := hR.contMDiffAt (x := (⟨y, hy⟩ : U))
  rw [← heq] at this
  exact contMDiffAt_subtype_iff.mp this


/-- The derivative at a unit vector `x` of the radial projection `y ↦ ‖y‖⁻¹ • y`. -/
theorem hasFDerivAt_inv_norm_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : F} (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y : F => ‖y‖⁻¹ • y)
      (ContinuousLinearMap.id ℝ F - (innerSL ℝ x).smulRight x) x := by
  have hn : HasFDerivAt (fun y : F => ‖y‖) (innerSL ℝ x) x := by
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt (by rw [hx]; norm_num)
    have hfun : (fun y : F => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
      funext fun y => Real.sqrt_sq (norm_nonneg y)
    rw [hfun] at h
    refine h.congr_fderiv ?_
    ext w
    simp [hx]
  have hinv : HasFDerivAt (fun y : F => ‖y‖⁻¹) (-(innerSL ℝ x)) x := by
    have h := (hasFDerivAt_inv (𝕜 := ℝ) (x := ‖x‖) (by rw [hx]; norm_num)).comp x hn
    refine h.congr_fderiv ?_
    ext w
    simp [hx]
  have h := hinv.smul (hasFDerivAt_id x)
  refine h.congr_fderiv ?_
  ext w
  simp [hx, sub_eq_add_neg]

end Retraction

section Smooth

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The determinant of a matrix whose entries are functions of class `C^k` is of class `C^k`. -/
theorem contDiffOn_matrix_det {k : WithTop ℕ∞} {s : Set F} {M : F → Matrix m m ℝ}
    (hM : ∀ i j, ContDiffOn ℝ k (fun y => M y i j) s) :
    ContDiffOn ℝ k (fun y => (M y).det) s := by
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  refine ContDiffOn.const_smul _ ?_
  exact contDiffOn_prod fun i _ => hM _ _

/-- The entries of the adjugate of a matrix whose entries are functions of class `C^k` are of
class `C^k`. -/
theorem contDiffOn_matrix_adjugate {k : WithTop ℕ∞} {s : Set F} {M : F → Matrix m m ℝ}
    (hM : ∀ i j, ContDiffOn ℝ k (fun y => M y i j) s) (i j : m) :
    ContDiffOn ℝ k (fun y => (M y).adjugate i j) s := by
  simp only [Matrix.adjugate_apply]
  refine contDiffOn_matrix_det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hM a b

/-- The cofactor field of a map `g` of a Euclidean space to itself: the transposed adjugate of
the Jacobian matrix of `g` at `y`, applied to `y`. -/
noncomputable def cofactorField (g : EuclideanSpace ℝ m → EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2
    ((Matrix.of fun i j => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) i).adjugateᵀ *ᵥ
      WithLp.ofLp y)

/-- The cofactor field of a map of class `C^2` is of class `C^1`. -/
theorem contDiffOn_cofactorField {g : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {U : Set (EuclideanSpace ℝ m)} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) :
    ContDiffOn ℝ 1 (cofactorField g) U := by
  have hJ : ∀ i j, ContDiffOn ℝ 1
      (fun y => (Matrix.of fun i j => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) i) i j)
      U := by
    intro i j
    have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ g y) U :=
      hg.fderiv_of_isOpen hU (by norm_num)
    have h2 : ContDiffOn ℝ 1 (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) U :=
      h1.clm_apply contDiffOn_const
    exact contDiffOn_euclidean.mp h2 i
  rw [contDiffOn_euclidean]
  intro i
  have : (fun y => cofactorField g y i) = fun y => ∑ j,
      (Matrix.of fun i j => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) i).adjugate j i *
        y j := by
    funext y
    simp [cofactorField, Matrix.mulVec, dotProduct]
  rw [this]
  refine ContDiffOn.sum fun j _ => ?_
  refine (contDiffOn_matrix_adjugate hJ j i).mul ?_
  exact contDiffOn_euclidean.mp contDiffOn_id j

/-- Transversality of the cofactor field.  Let `x ≠ 0` be a point at which the derivative of `g`
kills `x` and is injective on the orthogonal complement of `x`.  Then the linear map
`w ↦ Dg(x) w + ⟨x, w⟩ ν(x)`, where `ν` is the cofactor field of `g`, is injective. -/
theorem eq_zero_of_fderiv_add_inner_smul_cofactorField
    {g : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {x : EuclideanSpace ℝ m} (hx : x ≠ 0)
    (hgx : fderiv ℝ g x x = 0)
    (hker : ∀ w, fderiv ℝ g x w = 0 → inner ℝ x w = 0 → w = 0) {w : EuclideanSpace ℝ m}
    (hw : fderiv ℝ g x w + inner ℝ x w • cofactorField g x = 0) : w = 0 := by
  set M : Matrix m m ℝ := Matrix.of fun i j => fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) i
    with hM
  have hx' : WithLp.ofLp x ≠ 0 := fun h => hx ((WithLp.ofLp_eq_zero 2).mp h)
  have hMx : M *ᵥ WithLp.ofLp x = 0 := by
    rw [hM, ← ofLp_apply_eq_mulVec, hgx]
    rfl
  have hker' : ∀ v : m → ℝ, M *ᵥ v = 0 → WithLp.ofLp x ⬝ᵥ v = 0 → v = 0 := by
    intro v hv hxv
    have h1 : fderiv ℝ g x (WithLp.toLp 2 v) = 0 := by
      apply (WithLp.ofLp_eq_zero 2).mp
      rw [ofLp_apply_eq_mulVec]
      exact hv
    have h2 : inner ℝ x (WithLp.toLp 2 v) = 0 := by
      rw [inner_eq_dotProduct]
      exact hxv
    have := hker _ h1 h2
    exact (WithLp.toLp_eq_zero 2).mp this
  have hw' : M *ᵥ WithLp.ofLp w + (WithLp.ofLp x ⬝ᵥ WithLp.ofLp w) •
      (M.adjugateᵀ *ᵥ WithLp.ofLp x) = 0 := by
    have := congrArg WithLp.ofLp hw
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, ofLp_apply_eq_mulVec, inner_eq_dotProduct] at this
    exact this
  exact (WithLp.ofLp_eq_zero 2).mp (eq_zero_of_mulVec_add_smul_cofactor hx' hMx hker' hw')

/-- A collar of the image of the unit sphere under a map `g` of class `C^2` near the sphere
which is injective on the sphere, constant along the rays to first order, and whose derivative
is injective on the tangent spaces of the sphere. -/
theorem exists_collar_of_contDiffOn {g : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {U : Set (EuclideanSpace ℝ m)} (hU : IsOpen U)
    (hSU : sphere (0 : EuclideanSpace ℝ m) 1 ⊆ U) (hg : ContDiffOn ℝ 2 g U)
    (hinj : InjOn g (sphere (0 : EuclideanSpace ℝ m) 1))
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ m) 1, fderiv ℝ g x x = 0)
    (hker : ∀ x ∈ sphere (0 : EuclideanSpace ℝ m) 1, ∀ w,
      fderiv ℝ g x w = 0 → inner ℝ x w = 0 → w = 0) :
    ∃ c : sphere (0 : EuclideanSpace ℝ m) 1 × ℝ → EuclideanSpace ℝ m, IsOpenEmbedding c ∧
      ∀ s : sphere (0 : EuclideanSpace ℝ m) 1, c (s, 0) = g s := by
  refine exists_collar_of_transverse hU hSU (hg.of_le (by norm_num))
    (contDiffOn_cofactorField hU hg) hinj fun x hx w hw => ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  exact eq_zero_of_fderiv_add_inner_smul_cofactorField hx0 (hrad x hx) (hker x hx) hw

end Smooth

section Embedding

variable {n : ℕ}

/-- The radial retraction is constant along the open rays from the origin. -/
theorem sphereRetraction_smul {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereRetraction n (t • y) = sphereRetraction n y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
    apply Subtype.ext
    rw [coe_sphereRetraction hty, coe_sphereRetraction hy, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, mul_inv, smul_smul, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- **A smoothly embedded sphere is bicollared.**  Let `ι` be an injective immersion of class
`C^2` of the unit sphere of `ℝⁿ⁺¹` into `ℝⁿ⁺¹`.  Then there is an open embedding
`c : Sⁿ × ℝ → ℝⁿ⁺¹` with `c (s, 0) = ι s` for all `s`. -/
theorem exists_collar_of_contMDiff_embedding
    {ι : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))}
    (hι : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 ι)
    (hinj : Function.Injective ι)
    (himm : ∀ s, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι s)) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ → EuclideanSpace ℝ (Fin (n + 1)),
      IsOpenEmbedding c ∧ ∀ s, c (s, 0) = ι s := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => ι (sphereRetraction n y) with hg
  have hgs : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g s = ι s := fun s => by
    rw [hg]
    simp only [sphereRetraction_coe]
  have hne : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  have hgd : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 → ContDiffAt ℝ 2 g y := by
    intro y hy
    have h := (hι.contMDiffAt (x := sphereRetraction n y)).comp y
      (contMDiffAt_sphereRetraction hy)
    exact contMDiffAt_iff_contDiffAt.mp h
  have hgU : ContDiffOn ℝ 2 g {0}ᶜ := fun y hy => (hgd y hy).contDiffWithinAt
  have hginj : InjOn g (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    intro x hx y hy hxy
    have h := hinj ((hgs ⟨x, hx⟩).symm.trans (hxy.trans (hgs ⟨y, hy⟩)))
    exact congrArg Subtype.val h
  have hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, fderiv ℝ g x x = 0 := by
    intro x hx
    have hd : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hgd x (hne x hx)).differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g x x) 1 := by
      have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      have hd' : HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) := by rwa [one_smul]
      exact hd'.comp_hasDerivAt 1 hline
    have h2 : HasDerivAt (fun t : ℝ => g (t • x)) 0 1 := by
      have hev : (fun t : ℝ => g (t • x)) =ᶠ[𝓝 1] fun _ => g x := by
        filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
        simp only [hg]
        rw [sphereRetraction_smul ht]
      exact (hasDerivAt_const (1 : ℝ) (g x)).congr_of_eventuallyEq hev
    exact h1.unique h2
  have hker : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ w,
      fderiv ℝ g x w = 0 → inner ℝ x w = 0 → w = 0 := by
    intro x hx w hw hxw
    have hx0 : x ≠ 0 := hne x hx
    have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n)
        (sphereRetraction n) x :=
      (contMDiffAt_sphereRetraction hx0).mdifferentiableAt (by norm_num)
    have hιd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι
        (sphereRetraction n x) := (hι _).mdifferentiableAt (by norm_num)
    have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) g x =
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι (sphereRetraction n x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) (sphereRetraction n) x) :=
      mfderiv_comp x hιd hr
    have h0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) (sphereRetraction n) x w
        = 0 := by
      apply himm (sphereRetraction n x)
      rw [map_zero]
      have h := congrArg (fun L => L w) hcomp
      rw [mfderiv_eq_fderiv] at h
      exact h.symm.trans hw
    have hval : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _)
        (sphereRetraction n x) :=
      (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt (by norm_num)
    have hcomp2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (Subtype.val ∘ sphereRetraction n) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Subtype.val
          (sphereRetraction n x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) (sphereRetraction n) x) :=
      mfderiv_comp x hval hr
    have hev : (Subtype.val ∘ sphereRetraction n) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
      exact coe_sphereRetraction hy
    have hfd : fderiv ℝ (Subtype.val ∘ sphereRetraction n) x =
        ContinuousLinearMap.id ℝ _ - (innerSL ℝ x).smulRight x := by
      rw [hev.fderiv_eq]
      exact (hasFDerivAt_inv_norm_smul hxn).fderiv
    have h := congrArg (fun L => L w) hcomp2
    rw [mfderiv_eq_fderiv, hfd] at h
    have h' : w - inner ℝ x w • x = 0 := by
      have : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
          (innerSL ℝ x).smulRight x) w = w - inner ℝ x w • x := by simp
      rw [← this]
      refine h.trans ?_
      change (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Subtype.val
          (sphereRetraction n x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) (sphereRetraction n) x w) = 0
      rw [h0, map_zero]
    rw [hxw, zero_smul, sub_zero] at h'
    exact h'
  obtain ⟨c, hc, hc0⟩ := exists_collar_of_contDiffOn isOpen_compl_singleton
    (fun x hx => hne x hx) hgU hginj hrad hker
  exact ⟨c, hc, fun s => (hc0 s).trans (hgs s)⟩

/-- **A smoothly embedded sphere bounds a ball.**  Let `n ≥ 1` and let `ι` be an injective
immersion of class `C^2` of the unit sphere of `ℝⁿ⁺¹` into `ℝⁿ⁺¹`.  Then there is an embedding of
the closed unit ball of `ℝⁿ⁺¹` into `ℝⁿ⁺¹` which carries the open unit ball onto an open set and
the unit sphere onto the image of `ι`.  The ball is a topological one.  For `n = 1` this is the
Jordan-Schoenflies theorem for smooth simple closed curves in the plane, for `n = 2` it is
Alexander's theorem: every smoothly embedded 2-sphere in `ℝ³` bounds a 3-ball. -/
theorem exists_ball_of_contMDiff_embedding (hn : 1 ≤ n)
    {ι : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))}
    (hι : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 ι)
    (hinj : Function.Injective ι)
    (himm : ∀ s, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι s)) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)),
      IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1} = range ι := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  obtain ⟨c, hc, hc0⟩ := exists_collar_of_contMDiff_embedding hι hinj himm
  obtain ⟨f, hf, ho, hfS⟩ := exists_ball_of_bicollar hrank hc
  exact ⟨f, hf, ho, hfS.trans (congrArg range (funext hc0))⟩

end Embedding

end Schoenflies
