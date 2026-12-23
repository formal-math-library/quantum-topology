/-
The quadratic map of Seiberg-Witten theory as a bilinear map into self-dual two-forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.SpincFour.QuadraticMap.Pointwise
import Canon.SeibergWitten.Four.Moduli

/-!
# The quadratic map into self-dual two-forms

The symmetric real-bilinear map `σ` of pairs of positive spinors into self-dual two-forms with
`i ρ(σ(φ, φ)) = q(φ)`.  It does not depend on the frame, carries smooth spinors to smooth forms,
and turns the curvature equation into an equation between two-forms.

## Main definitions

* `Manifold.SpincStructureFour.spinorTwoForm S i x`: the map at a point, in a frame.
* `Manifold.SpincStructureFour.spinorTwoFormField S φ ψ`: the two-form of two spinor fields.

## Main results

* `I_smul_cliffordTwoForm_spinorTwoForm`: it inverts the quadratic map.
* `re_dotProduct_cliffordTwoForm`: it is adjoint to the action of two-forms.
* `sum_sq_spinorTwoForm`: its norm.
* `isSmoothForm_spinorTwoFormField`: smoothness.
* `Configuration.isMonopole_iff_curvature_eq`: the equations with values in forms.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- The symmetric real-bilinear map of two positive spinors into two-forms: the form of the
matrix `-i φ ψ*`. -/
def spinorTwoForm (S : SpincStructureFour g o) (i : S.Index) (x : M) :
    (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) →ₗ[ℝ] TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun φ ψ => S.twoFormOfMatrix i x (-Complex.I • vecMulVec φ (star ψ)))
    (fun φ φ' ψ => by rw [add_vecMulVec, smul_add, map_add])
    (fun c φ ψ => by rw [smul_vecMulVec, smul_comm, map_smul])
    (fun φ ψ ψ' => by rw [star_add, vecMulVec_add, smul_add, map_add])
    (fun c φ ψ => by rw [star_smul, star_trivial, vecMulVec_smul, smul_comm, map_smul])

/-- The two-form of two fields of positive spinors, each given in the frame chosen at the
point. -/
def spinorTwoFormField (S : SpincStructureFour g o) (φ ψ : M → Fin 2 → ℂ) :
    (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x => S.spinorTwoForm (S.indexAt x) x (φ x) (ψ x)

variable {S : SpincStructureFour g o} {i j : S.Index} {x : M}
  {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}

/-- The map at a point. -/
theorem spinorTwoForm_apply (φ ψ : Fin 2 → ℂ) :
    S.spinorTwoForm i x φ ψ = S.twoFormOfMatrix i x (-Complex.I • vecMulVec φ (star ψ)) :=
  rfl

/-- The map is symmetric. -/
theorem spinorTwoForm_comm (φ ψ : Fin 2 → ℂ) :
    S.spinorTwoForm i x φ ψ = S.spinorTwoForm i x ψ φ := by
  have h := S.twoFormOfMatrix_conjTranspose (i := i) (x := x)
    (-Complex.I • vecMulVec ψ (star φ))
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_neg, Complex.star_def,
    Complex.conj_I, ← neg_smul_neg, neg_neg] at h
  rw [spinorTwoForm_apply, spinorTwoForm_apply]
  simpa [neg_smul, smul_neg, neg_eq_iff_eq_neg] using h

/-- The scalar matrices have no form. -/
theorem twoFormOfMatrix_smul_one (hx : x ∈ S.baseSet i) (c : ℂ) :
    S.twoFormOfMatrix i x (c • 1) = 0 := by
  obtain ⟨B, hB, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  refine ContinuousAlternatingMap.ext_pair_of_basis B fun k l hkl => ?_
  rw [twoFormOfMatrix_apply_basis hx hB _ hkl.ne, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    (isUnitaryClifford_clifford hx hB).trace_eq_zero hkl.ne, smul_zero, Complex.zero_re, zero_div]
  rfl

/-- The map of a spinor and itself is the form of its quadratic map. -/
theorem spinorTwoForm_self (hx : x ∈ S.baseSet i) (φ : Fin 2 → ℂ) :
    S.spinorTwoForm i x φ φ = S.twoFormOfMatrix i x (-Complex.I • spinorQuadratic φ) := by
  rw [spinorTwoForm_apply, spinorQuadratic, smul_sub, map_sub, smul_smul,
    twoFormOfMatrix_smul_one hx, sub_zero]

/-- **The map inverts the quadratic map**: `i ρ(σ(φ, φ)) = q(φ)`. -/
theorem I_smul_cliffordTwoForm_spinorTwoForm (hx : x ∈ S.baseSet i) (φ : Fin 2 → ℂ) :
    Complex.I • S.cliffordTwoForm i x (S.spinorTwoForm i x φ φ) = spinorQuadratic φ := by
  have hs : star (star φ ⬝ᵥ φ / 2) = star φ ⬝ᵥ φ / 2 := by
    simp [dotProduct, mul_comm]
  have hq : (spinorQuadratic φ)ᴴ = spinorQuadratic φ := by
    rw [spinorQuadratic, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hs,
      conjTranspose_vecMulVec, star_star]
  have h0 : (spinorQuadratic φ).trace = 0 := by
    simp [spinorQuadratic, dotProduct_comm φ, trace_vecMulVec]
  rw [spinorTwoForm_self hx, cliffordTwoForm_twoFormOfMatrix hx
    (by rw [conjTranspose_smul, hq, star_neg, Complex.star_def, Complex.conj_I, ← neg_smul,
      neg_neg])
    (by rw [trace_smul, h0, smul_zero]), smul_smul]
  simp

/-- The map in another frame. -/
theorem spinorTwoForm_coord (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j) (φ ψ : Fin 2 → ℂ) :
    S.spinorTwoForm i x (S.coordPlus i j x *ᵥ φ) (S.coordPlus i j x *ᵥ ψ) =
      S.spinorTwoForm j x φ ψ := by
  rw [spinorTwoForm_apply, spinorTwoForm_apply, ← twoFormOfMatrix_coord hi hj]
  congr 1
  rw [star_mulVec, ← mul_vecMulVec, ← vecMulVec_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- The field read in a frame. -/
theorem spinorTwoFormField_eq (hx : x ∈ S.baseSet i) (φ ψ : M → Fin 2 → ℂ) :
    S.spinorTwoFormField φ ψ x = S.spinorTwoForm i x (S.plusCoord i φ x) (S.plusCoord i ψ x) :=
  (spinorTwoForm_coord hx (S.mem_baseSet_at x) (φ x) (ψ x)).symm

/-- The field is symmetric. -/
theorem spinorTwoFormField_comm (φ ψ : M → Fin 2 → ℂ) :
    S.spinorTwoFormField φ ψ = S.spinorTwoFormField ψ φ :=
  funext fun _ => spinorTwoForm_comm _ _

/-- The field is self-dual. -/
theorem isSelfDual_spinorTwoFormField (φ ψ : M → Fin 2 → ℂ) :
    IsSelfDual g o (S.spinorTwoFormField φ ψ) :=
  funext fun x => hodgeStar_twoFormOfMatrix (S.mem_baseSet_at x)
    (spinorTwoForm_apply (φ x) (ψ x))

/-- **The map is adjoint to the action**:
`Re ⟨i ρ(β) φ, ψ⟩ = 2 ∑ β(b k, b l) σ(φ, ψ)(b k, b l)`. -/
theorem re_dotProduct_cliffordTwoForm
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (φ ψ : Fin 2 → ℂ) :
    (star ψ ⬝ᵥ ((Complex.I • S.cliffordTwoForm i x β) *ᵥ φ)).re =
      2 * ∑ k, ∑ l, β ![b k, b l] * S.spinorTwoForm i x φ ψ ![b k, b l] := by
  have h : S.cliffordTwoForm i x β * (-Complex.I • vecMulVec φ (star ψ)) =
      -vecMulVec ((Complex.I • S.cliffordTwoForm i x β) *ᵥ φ) (star ψ) := by
    rw [neg_smul, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.smul_mul, mul_vecMulVec]
  have h2 := re_trace_cliffordTwoForm_mul (S := S) (i := i) hb β
    (-Complex.I • vecMulVec φ (star ψ))
  rw [h, trace_neg, trace_vecMulVec, dotProduct_comm, Complex.neg_re] at h2
  simp only [spinorTwoForm_apply]
  linarith

/-- The quadratic map in quadratic form. -/
theorem dotProduct_spinorQuadratic (φ : Fin 2 → ℂ) :
    star φ ⬝ᵥ (spinorQuadratic φ *ᵥ φ) = (star φ ⬝ᵥ φ) ^ 2 / 2 := by
  simp [spinorQuadratic, sub_mulVec, vecMulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul]
  ring

/-- **The norm of the map**: `∑ σ(φ, φ)(b k, b l)² = |φ|⁴ / 4`. -/
theorem sum_sq_spinorTwoForm (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (φ : Fin 2 → ℂ) :
    ∑ k, ∑ l, S.spinorTwoForm i x φ φ ![b k, b l] ^ 2 = (star φ ⬝ᵥ φ).re ^ 2 / 4 := by
  have h := re_dotProduct_cliffordTwoForm (S := S) (i := i) hb (S.spinorTwoForm i x φ φ) φ φ
  rw [I_smul_cliffordTwoForm_spinorTwoForm hx, dotProduct_spinorQuadratic] at h
  have him : (star φ ⬝ᵥ φ).im = 0 := by simp [dotProduct, Complex.mul_im]; ring
  have hre : ((star φ ⬝ᵥ φ) ^ 2).re = (star φ ⬝ᵥ φ).re ^ 2 := by
    rw [sq, Complex.mul_re, him]
    ring
  rw [Complex.div_ofNat_re, hre] at h
  simp only [← sq] at h
  linarith

/-- The forms of a smooth field of matrices are smooth. -/
theorem contDiffOn_formInChartB_twoFormOfMatrix {U : Set M}
    (hUi : U ⊆ S.baseSet i) {T : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ a c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => T y a c) U) (x₀ : M) :
    ContDiffOn ℝ ∞ (formInChartB (𝓡 4) x₀ fun y => S.twoFormOfMatrix i y (T y))
      ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' U) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let val : ((EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Fin 4 → Fin 4 → ℝ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun l =>
      ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) ℝ ![e k, e l]
  have hinj : Function.Injective val := fun a a' h =>
    ContinuousAlternatingMap.ext_pair_of_basis e.toBasis fun k l _ => by
      simpa [val] using congrFun (congrFun h k) l
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  set s := (extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' U
  set src := (chartAt (EuclideanSpace ℝ (Fin 4)) x₀).source
  have hsymm : ∀ z ∈ s, (extChartAt (𝓡 4) x₀).symm z ∈ src ∩ U := fun z hz =>
    ⟨(extChartAt_source (𝓡 4) x₀).subset ((extChartAt (𝓡 4) x₀).map_target hz.1), hz.2⟩
  have hcl : ∀ (u : EuclideanSpace ℝ (Fin 4)) a c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => S.clifford i y (chartExtend x₀ u y) a c) (src ∩ U) :=
    fun u a c y hy => (S.contMDiffAt_clifford_apply (hUi hy.2)
      ((contMDiffOn_chartExtend x₀ u).contMDiffAt
        ((chartAt (EuclideanSpace ℝ (Fin 4)) x₀).open_source.mem_nhds hy.1))
        a c).contMDiffWithinAt
  have pull : ∀ {f : M → ℂ}, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f (src ∩ U) →
      ContDiffOn ℝ ∞ (fun z => f ((extChartAt (𝓡 4) x₀).symm z)) s := fun hf =>
    contMDiffOn_iff_contDiffOn.1
      (hf.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) hsymm)
  have hTs : ∀ a c, ContDiffOn ℝ ∞ (fun z => T ((extChartAt (𝓡 4) x₀).symm z) a c) s :=
    fun a c => pull ((hT a c).mono inter_subset_right)
  have hcs : ∀ (u : EuclideanSpace ℝ (Fin 4)) a c, ContDiffOn ℝ ∞
      (fun z => S.clifford i ((extChartAt (𝓡 4) x₀).symm z)
        (chartExtend x₀ u ((extChartAt (𝓡 4) x₀).symm z)) a c) s := fun u a c => pull (hcl u a c)
  have hpair : ∀ u v : EuclideanSpace ℝ (Fin 4), ContDiffOn ℝ ∞
      (fun z => (T ((extChartAt (𝓡 4) x₀).symm z) *
      ((S.clifford i ((extChartAt (𝓡 4) x₀).symm z)
          (chartExtend x₀ u ((extChartAt (𝓡 4) x₀).symm z)))ᴴ *
        S.clifford i ((extChartAt (𝓡 4) x₀).symm z)
          (chartExtend x₀ v ((extChartAt (𝓡 4) x₀).symm z)))).trace) s := fun u v => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ => (hTs a c).mul
      (ContDiffOn.sum fun r _ => (Complex.conjCLE.contDiff.comp_contDiffOn (hcs u r c)).mul
        (hcs v r a))
  refine ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun l => ?_ :
      ContDiffOn ℝ ∞ (fun z => val (formInChartB (𝓡 4) x₀
        (fun y => S.twoFormOfMatrix i y (T y)) z)) s)).congr
    fun z _ => (DFunLike.congr_fun hL _).symm
  refine (((Complex.reCLM.contDiff.comp_contDiffOn (hpair (e k) (e l))).sub
    (Complex.reCLM.contDiff.comp_contDiffOn (hpair (e l) (e k)))).div_const 8).congr fun z _ => ?_
  show formInChartB (𝓡 4) x₀ (fun y => S.twoFormOfMatrix i y (T y)) z ![e k, e l] = _
  rw [formInChart_apply]
  exact modelTwoForm_apply _ _ _

/-- The forms of two smooth families of spinor coordinates in a frame are smooth. -/
theorem contDiffOn_formInChartB_spinorTwoForm {φ ψ : M → Fin 2 → ℂ}
    (hφ : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ φ (S.baseSet i))
    (hψ : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ (S.baseSet i)) (x₀ : M) :
    ContDiffOn ℝ ∞ (formInChartB (𝓡 4) x₀ fun y => S.spinorTwoForm i y (φ y) (ψ y))
      (S.chartDomain i x₀) :=
  contDiffOn_formInChartB_twoFormOfMatrix (T := fun y => -Complex.I • vecMulVec (φ y) (star (ψ y)))
    subset_rfl (fun a c => by
      have h : ContDiff ℝ ∞ fun p : ℂ × ℂ => -Complex.I * (p.1 * Complex.conjCLE p.2) := by fun_prop
      exact (h.contMDiff.comp_contMDiffOn ((contMDiffOn_pi_space.1 hφ a).prodMk_space
        (contMDiffOn_pi_space.1 hψ c))).congr fun y _ => by simp [vecMulVec_apply]) x₀

/-- **Smooth spinors have a smooth form.** -/
theorem isSmoothForm_spinorTwoFormField (φ ψ : S.plusSections) :
    IsSmoothForm (𝓡 4) (S.spinorTwoFormField φ.1 ψ.1) := fun x₀ z hz => by
  set k := S.indexAt ((extChartAt (𝓡 4) x₀).symm z)
  have ho : IsOpen (S.chartDomain k x₀) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      (S.isOpen_baseSet k)
  refine (((contDiffOn_formInChartB_spinorTwoForm (φ.2 k) (ψ.2 k) x₀).contDiffAt
    (ho.mem_nhds ⟨hz, S.mem_baseSet_at _⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ho.mem_nhds ⟨hz, S.mem_baseSet_at _⟩] with w hw
  simp only [formInChartB, spinorTwoFormField_eq hw.2]

/-- **The equations with values in forms**: for self-dual `η` the configuration is a monopole
if and only if its spinor is harmonic and `F⁺ = η + σ(ψ, ψ)`. -/
theorem Configuration.isMonopole_iff_curvature_eq (c : Configuration S)
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSelfDual g o η) :
    c.IsMonopole η ↔ (∃ D, c.connection.IsDiracOperator D ∧ D c.spinor = 0) ∧
      selfDualPart g o c.connection.curvature = η + S.spinorTwoFormField c.spinor.1 c.spinor.1 := by
  set F := c.connection.curvature
  have hd : ∀ x, hodgeStar g o 2 (selfDualPart g o F - η) x = (selfDualPart g o F - η) x :=
    fun x => congrFun (show hodgeStar g o 2 (selfDualPart g o F - η) = selfDualPart g o F - η by
      have hF : hodgeStar g o 2 (selfDualPart g o F) = selfDualPart g o F := by
        simp only [selfDualPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
          map_smul, map_add, hodgeStar_hodgeStar_two_form_four g o finrank_euclideanSpace_fin]
        rw [add_comm]
      rw [map_sub, hF, hη]) x
  refine and_congr_right fun _ => ⟨fun h => funext fun x => ?_, fun h x => ?_⟩
  · have hx := S.mem_baseSet_at x
    have h1 := twoFormOfMatrix_cliffordTwoForm hx (hd x)
    rw [show S.cliffordTwoForm (S.indexAt x) x ((selfDualPart g o F - η) x) =
      -Complex.I • spinorQuadratic (c.spinor.1 x) by rw [← h x, smul_smul]; simp [F],
      ← spinorTwoForm_self hx] at h1
    exact (sub_eq_iff_eq_add'.1 h1.symm)
  · rw [h, add_sub_cancel_left]
    exact I_smul_cliffordTwoForm_spinorTwoForm (S.mem_baseSet_at x) _

end Manifold.SpincStructureFour
