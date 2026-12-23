/-
The operator ψ ↦ ∑ γ(e k) (∂ k ψ + i α(e k) ψ / 2) of the flat four-torus.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusConnection
import Canon.Lemmas.Manifold.SpincFour.FlatTorusGauge

/-!
# The Dirac operator of the product structure of the flat torus

For a constant one-form `α` the operator `ψ ↦ ∑ γ(e k) (∂ k ψ + i α(e k) ψ / 2)` on the product
structure of `ℝ⁴ / ℤ⁴`, with its values.  `Canon.Lemmas.Manifold.SpincFour.FlatTorusDirac` shows
that it is the Dirac operator of `d + i α`.

## Main definitions

* `Manifold.SpincStructureFour.flatConstConnection α`: the connection `d + i α`.
* `Manifold.SpincStructureFour.flatDirac α`: the operator.
-/

open Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix Real

noncomputable section

namespace Manifold.SpincStructureFour

/-- The connection `d + i α` for a constant one-form `α`. -/
def flatConstConnection (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    DeterminantConnection flatTorus :=
  flatTorusConnection _ (isSmoothForm_const α)

/-- A smooth positive spinor of the product structure is a smooth map. -/
theorem contMDiff_of_mem_plusSections_flatTorus {ψ : FlatTorus 4 → Fin 2 → ℂ}
    (hψ : ψ ∈ flatTorus.plusSections) : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ :=
  contMDiffOn_univ.1 ((hψ ()).congr fun x _ => (one_mulVec (ψ x)).symm)

/-- On a representative the derivative of a function on the torus is that of its pullback. -/
theorem mfderiv_apply_eq_fderiv_comp_proj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : FlatTorus 4 → F} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ f) (z v : EuclideanSpace ℝ (Fin 4)) :
    (mfderiv (𝓡 4) 𝓘(ℝ, F) f (FlatTorus.proj z) v : F) = fderiv ℝ (f ∘ FlatTorus.proj) z v := by
  have hc := mfderiv_comp z ((hf (FlatTorus.proj z)).mdifferentiableAt (by norm_num))
    ((FlatTorus.contMDiff_proj (d := 4) 1 z).mdifferentiableAt one_ne_zero)
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at hc
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] F => L v) hc).symm

/-- The derivative of a smooth spinor along a constant vector. -/
def spinorDeriv (ψ : FlatTorus 4 → Fin 2 → ℂ) (v : EuclideanSpace ℝ (Fin 4))
    (x : FlatTorus 4) : Fin 2 → ℂ :=
  mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ψ x v

/-- The pullback of a smooth function on the torus is smooth. -/
theorem contDiff_comp_proj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : FlatTorus 4 → F} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ f) :
    ContDiff ℝ ∞ (f ∘ FlatTorus.proj) :=
  (hf.comp (FlatTorus.contMDiff_proj (d := 4) ∞)).contDiff

/-- The derivative along a constant vector of a smooth spinor is smooth. -/
theorem contMDiff_spinorDeriv {ψ : FlatTorus 4 → Fin 2 → ℂ}
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ) (v : EuclideanSpace ℝ (Fin 4)) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (spinorDeriv ψ v) := by
  refine FlatTorus.contMDiff_of_comp_proj ?_
  rw [show spinorDeriv ψ v ∘ FlatTorus.proj = fun z => fderiv ℝ (ψ ∘ FlatTorus.proj) z v from
    funext fun z => mfderiv_apply_eq_fderiv_comp_proj hψ z v]
  exact ((contDiff_comp_proj hψ).fderiv_right (by norm_num)).clm_apply contDiff_const

/-- The derivative of a sum. -/
theorem spinorDeriv_add {ψ φ : FlatTorus 4 → Fin 2 → ℂ}
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ φ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    spinorDeriv (ψ + φ) v = spinorDeriv ψ v + spinorDeriv φ v := by
  funext x
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  simp only [spinorDeriv, Pi.add_apply]
  erw [mfderiv_apply_eq_fderiv_comp_proj (hψ.add hφ), mfderiv_apply_eq_fderiv_comp_proj hψ,
    mfderiv_apply_eq_fderiv_comp_proj hφ]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 2 → ℂ => L v)
    (fderiv_add (((contDiff_comp_proj hψ).differentiable (by norm_num)) z)
      (((contDiff_comp_proj hφ).differentiable (by norm_num)) z))

/-- The derivative of a complex multiple. -/
theorem spinorDeriv_smul {ψ : FlatTorus 4 → Fin 2 → ℂ}
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ) (c : ℂ) (v : EuclideanSpace ℝ (Fin 4)) :
    spinorDeriv (c • ψ) v = c • spinorDeriv ψ v := by
  funext x
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  let C : (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ := c • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (c • ψ) := C.contMDiff.comp hψ
  simp only [spinorDeriv, Pi.smul_apply]
  erw [mfderiv_apply_eq_fderiv_comp_proj hc, mfderiv_apply_eq_fderiv_comp_proj hψ]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 2 → ℂ => L v)
    ((C.hasFDerivAt.comp z
      (((contDiff_comp_proj hψ).differentiable (by norm_num)) z).hasFDerivAt).fderiv)

/-- The values of the Dirac operator of `d + i α`. -/
def flatDiracFun (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) (ψ : FlatTorus 4 → Fin 2 → ℂ)
    (x : FlatTorus 4) : Fin 2 → ℂ :=
  ∑ k, flatMatrix (EuclideanSpace.single k 1) *ᵥ
    (spinorDeriv ψ (EuclideanSpace.single k 1) x +
      flatSpinForm α (EuclideanSpace.single k 1) *ᵥ ψ x)

/-- They form a smooth negative spinor. -/
theorem flatDiracFun_mem_minusSections (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    {ψ : FlatTorus 4 → Fin 2 → ℂ} (hψ : ψ ∈ flatTorus.plusSections) :
    flatDiracFun α ψ ∈ flatTorus.minusSections := by
  have h := contMDiff_of_mem_plusSections_flatTorus hψ
  have hm : ∀ m : Matrix (Fin 2) (Fin 2) ℂ, ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      fun w => m *ᵥ w := fun m =>
    (LinearMap.toContinuousLinearMap ((Matrix.mulVecLin m).restrictScalars ℝ)).contMDiff
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (flatDiracFun α ψ) :=
    contMDiff_finsetSum fun k _ => (hm _).comp
      ((contMDiff_spinorDeriv h _).add ((hm _).comp h))
  intro _
  exact hs.contMDiffOn.congr fun x _ => one_mulVec _

/-- **The Dirac operator of the product structure** for the connection `d + i α`. -/
def flatDirac (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    flatTorus.plusSections →ₗ[ℂ] flatTorus.minusSections where
  toFun ψ := ⟨flatDiracFun α ψ, flatDiracFun_mem_minusSections α ψ.2⟩
  map_add' ψ φ := by
    ext x : 2
    simp only [Submodule.coe_add, Pi.add_apply, flatDiracFun,
      spinorDeriv_add (contMDiff_of_mem_plusSections_flatTorus ψ.2)
        (contMDiff_of_mem_plusSections_flatTorus φ.2),
      mulVec_add, Finset.sum_add_distrib]
    abel
  map_smul' c ψ := by
    ext x : 2
    simp only [SetLike.val_smul, Pi.smul_apply, flatDiracFun, RingHom.id_apply,
      spinorDeriv_smul (contMDiff_of_mem_plusSections_flatTorus ψ.2), mulVec_add, mulVec_smul,
      Finset.smul_sum, smul_add]

/-- The value of the flat Dirac operator. -/
theorem flatDirac_apply (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ : flatTorus.plusSections) (x : FlatTorus 4) :
    (flatDirac α ψ).1 x = ∑ k, flatMatrix (EuclideanSpace.single k 1) *ᵥ
      (spinorDeriv ψ.1 (EuclideanSpace.single k 1) x +
        flatSpinForm α (EuclideanSpace.single k 1) *ᵥ ψ.1 x) :=
  rfl

/-- On a constant spinor the Dirac operator is Clifford multiplication by `i α / 2`. -/
theorem flatDirac_const (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) (c : Fin 2 → ℂ)
    (x : FlatTorus 4) :
    (flatDirac α ⟨fun _ => c, const_mem_plusSections c⟩).1 x =
      ∑ k : Fin 4, (I / 2 * (α ![EuclideanSpace.single k (1 : ℝ)] : ℂ)) •
        (flatMatrix (EuclideanSpace.single k 1) *ᵥ c) := by
  refine (flatDirac_apply α _ x).trans (Finset.sum_congr rfl fun k _ => ?_)
  have h0 : spinorDeriv (fun _ => c) (EuclideanSpace.single k 1) x = 0 := by
    rw [spinorDeriv, mfderiv_const]
    rfl
  simp only [h0, zero_add, flatSpinForm_apply, smul_mulVec, one_mulVec, mulVec_smul]

/-- The spinor `(χ, 0)`, with `χ` winding once round the coordinate `k`, is smooth. -/
theorem winding_mem_plusSections (k : Fin 4) :
    (fun x => ![FlatTorus.winding k x, 0]) ∈ flatTorus.plusSections := by
  refine mem_plusSections_flatTorus ?_
  rw [show (fun x => ![FlatTorus.winding k x, 0]) =
      (LinearMap.toContinuousLinearMap ((LinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0).restrictScalars
        ℝ)) ∘ FlatTorus.winding k from funext fun x => by
      ext a; fin_cases a <;> simp]
  exact (ContinuousLinearMap.contMDiff _).comp (FlatTorus.contMDiff_winding k)

/-- The derivative of that spinor. -/
theorem spinorDeriv_winding (k : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) (x : FlatTorus 4) :
    spinorDeriv (fun y => ![FlatTorus.winding k y, 0]) v x =
      ![2 * (π : ℂ) * I * (v k : ℂ) * FlatTorus.winding k x, 0] := by
  let L : ℂ →L[ℝ] Fin 2 → ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0).restrictScalars ℝ)
  have hf : (fun y => ![FlatTorus.winding k y, 0]) = L ∘ FlatTorus.winding k := funext fun y => by
    ext a; fin_cases a <;> simp [L]
  rw [spinorDeriv, hf, mfderiv_comp x L.differentiableAt.mdifferentiableAt
    ((FlatTorus.contMDiff_winding k x).mdifferentiableAt (by norm_num)),
    L.hasFDerivAt.hasMFDerivAt.mfderiv]
  refine (congrArg L (FlatTorus.mfderiv_winding k x v)).trans ?_
  ext a; fin_cases a <;> simp [L]

/-- For the trivial connection the Dirac operator multiplies the spinor winding round the first
coordinate by `2 π i`, as `γ(e 0) = 1`. -/
theorem flatDirac_winding (x : FlatTorus 4) :
    (flatDirac 0 ⟨_, winding_mem_plusSections 0⟩).1 x =
      ![2 * (π : ℂ) * I * FlatTorus.winding 0 x, 0] := by
  refine (flatDirac_apply 0 _ x).trans ?_
  simp only [spinorDeriv_winding, flatSpinForm_apply]
  rw [Fin.sum_univ_four]
  ext a
  fin_cases a <;> simp [flatMatrix_apply]

end Manifold.SpincStructureFour
