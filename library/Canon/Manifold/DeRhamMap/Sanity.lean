/-
Tests for the map induced on de Rham cohomology.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.DeRhamCircle
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.FlatTorusMatrix
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Manifold.DeRhamMap

/-!
# Tests for `Manifold.deRhamCohomologyMap`

The class of a form goes to the class of its pull-back, identities and composites are respected,
the class of the constant function `1` on the line is not zero and is kept, constant maps kill
cohomology of positive degree, where the circle has a class that is not zero, the map of the torus
of dimension `d` with the integer matrix `A` multiplies a class of degree `d` that is not zero by
`det A`, and the two slices of the cylinder over a manifold induce the same map.
-/

noncomputable section

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Manifold.DeRhamMapSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

set_option backward.inferInstanceAs.wrap false in
/-- The identity induces the identity. -/
theorem map_id (q : ℕ) (c : deRhamCohomology I M q) :
    deRhamCohomologyMap (⟨id, contMDiff_id⟩ : C^∞⟮I, M; I, M⟯) q c = c := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (pullback_id η.1.1)))

set_option backward.inferInstanceAs.wrap false in
/-- A composite induces the composite in the opposite order. -/
theorem map_comp (g : C^∞⟮J, N; I, M⟯) (f : C^∞⟮K, P; J, N⟯) (q : ℕ)
    (c : deRhamCohomology I M q) :
    deRhamCohomologyMap (g.comp f) q c =
      deRhamCohomologyMap f q (deRhamCohomologyMap g q c) := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (pullback_comp
    (g.contMDiff.mdifferentiable (by simp)) (f.contMDiff.mdifferentiable (by simp)) η.1.1)))

set_option backward.inferInstanceAs.wrap false in
/-- The class of the constant function `1` on the line is not zero and every map keeps it. -/
theorem map_one_line (g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) :
    ∃ c : deRhamCohomology 𝓘(ℝ) ℝ 0, c ≠ 0 ∧ deRhamCohomologyMap g 0 c = c := by
  refine ⟨Submodule.Quotient.mk ⟨⟨_, isSmoothForm_constOfIsEmpty_const (1 : ℝ)⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const (1 : ℝ))⟩, fun h => ?_,
    congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ?_))⟩
  · have h0 := (Submodule.Quotient.mk_eq_zero _).1 h
    exact one_ne_zero (α := ℝ) (congrArg
      (fun ξ : (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin 0]→L[ℝ] ℝ => ξ 0 ![])
      ((Submodule.mem_bot ℝ).1 h0))
  · funext x
    ext
    rfl

set_option backward.inferInstanceAs.wrap false in
/-- A constant map kills the cohomology of positive degree. -/
theorem map_const (p : M) (q : ℕ) (c : deRhamCohomology I M (q + 1)) :
    deRhamCohomologyMap (⟨fun _ => p, contMDiff_const⟩ : C^∞⟮J, N; I, M⟯) (q + 1) c = 0 := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ?_))
  funext x
  ext v
  change η.1.1 p (mfderiv J I (fun _ : N => p) x ∘ v) = 0
  rw [mfderiv_const]
  exact (η.1.1 p).map_coord_zero 0 rfl

/-- In positive degree the circle has a class that is not zero; the identity keeps it and a
constant map sends it to zero. -/
theorem map_circle (p : FlatTorus 1) :
    ∃ c : deRhamCohomology (𝓡 1) (FlatTorus 1) 1, c ≠ 0 ∧
      deRhamCohomologyMap (⟨id, contMDiff_id⟩ : C^∞⟮𝓡 1, FlatTorus 1; 𝓡 1, FlatTorus 1⟯) 1 c = c ∧
      deRhamCohomologyMap
        (⟨fun _ => p, contMDiff_const⟩ : C^∞⟮𝓡 1, FlatTorus 1; 𝓡 1, FlatTorus 1⟯) 1 c = 0 := by
  obtain ⟨η, hη⟩ := FlatTorus.exists_mk_ne_zero_circle
  exact ⟨_, hη, map_id 1 _, map_const p 0 _⟩

section TorusMatrix

open FlatTorus MeasureTheory Module

/-- The map of the torus `ℝᵈ / ℤᵈ` with the integer matrix `A`. -/
def torusMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    C^∞⟮𝓡 d, FlatTorus d; 𝓡 d, FlatTorus d⟯ :=
  ⟨matrixMap A, contMDiff_of_comp_proj <| by
    have h : matrixMap A ∘ proj = proj ∘ latticeMap A := funext (matrixMap_proj _)
    exact h ▸ (contMDiff_proj ∞).comp (latticeMap A).contMDiff⟩

/-- The derivative of this map is the linear map with the matrix `A`. -/
theorem mfderiv_torusMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (q : FlatTorus d)
    (v : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) (𝓡 d) (torusMatrix A) q v = latticeMap A v := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h : torusMatrix A ∘ proj = proj ∘ latticeMap A := funext (matrixMap_proj _)
  have h1 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 d) x
    ((torusMatrix A).contMDiff.mdifferentiable (by simp) (proj x))
    ((contMDiff_proj ∞).mdifferentiable (by simp) x)
  have h2 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 d) x
    ((contMDiff_proj ∞).mdifferentiable (by simp) (latticeMap A x))
    ((latticeMap A).contMDiff (n := ∞) |>.mdifferentiable (by simp) x)
  rw [h, h2, mfderiv_proj, mfderiv_proj, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => L v) h1.symm

/-- The form `dx₁ ∧ … ∧ dx_d` of the torus. -/
def volumeForm (d : ℕ) (q : FlatTorus d) : TangentSpace (𝓡 d) q [⋀^Fin d]→L[ℝ] ℝ :=
  AngularForm.detForm (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

theorem isSmoothForm_volumeForm (d : ℕ) : IsSmoothForm (𝓡 d) (volumeForm d) :=
  (isSmoothForm_iff (volumeForm d)).2 contDiff_const

theorem extDeriv_volumeForm (d : ℕ) : extDeriv (𝓡 d) (volumeForm d) = 0 := by
  funext q
  obtain ⟨x, rfl⟩ := proj_surjective q
  refine (congrFun (FlatTorus.pullback_extDeriv (volumeForm d)) x).trans ?_
  change _root_.extDeriv (fun _ : EuclideanSpace ℝ (Fin d) =>
    AngularForm.detForm (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) x = 0
  rw [_root_.extDeriv, fderiv_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)

/-- By Stokes' formula the form `dx₁ ∧ … ∧ dx_d` is not exact. -/
theorem volumeForm_notMem_exactForms (d : ℕ) :
    volumeForm d ∉ exactForms (𝓡 d) (FlatTorus d) d := by
  have h1 (q : FlatTorus d) : volumeForm d q (EuclideanSpace.basisFun (Fin d) ℝ).toBasis = 1 :=
    Basis.det_self _
  intro h
  cases d with
  | zero =>
    have h0 := h1 (proj 0)
    rw [(Submodule.mem_bot ℝ).1 h] at h0
    exact zero_ne_one h0
  | succ k =>
    obtain ⟨ζ, hζ⟩ := h
    have h2 := setIntegral_unitCube_extDeriv
      (((FlatTorus.isSmoothForm_iff ζ.1).1 ζ.2).of_le (by simp))
      (fun z j => FlatTorus.pullback_eq_of_proj_eq ζ.1 (FlatTorus.proj_add_single_one z j))
      (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
    have h3 (z : EuclideanSpace ℝ (Fin (k + 1))) :
        _root_.extDeriv (FlatTorus.pullback ζ.1) z
          (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis = 1 := by
      rw [← FlatTorus.pullback_extDeriv]
      exact (congrArg (fun ξ : (q : FlatTorus (k + 1)) →
        TangentSpace (𝓡 (k + 1)) q [⋀^Fin (k + 1)]→L[ℝ] ℝ =>
          ξ (proj z) (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis) hζ).trans (h1 (proj z))
    simp only [h3] at h2
    rw [setIntegral_const, measureReal_def, volume_unitCube, ENNReal.toReal_one, one_smul] at h2
    exact one_ne_zero h2

set_option backward.inferInstanceAs.wrap false in
/-- In every degree `d` the torus `ℝᵈ / ℤᵈ` has a class that is not zero, that of the form
`dx₁ ∧ … ∧ dx_d`, and the map of the torus with the integer matrix `A` multiplies it by `det A`. -/
theorem map_torusMatrix (d : ℕ) :
    ∃ c : deRhamCohomology (𝓡 d) (FlatTorus d) d, c ≠ 0 ∧
      ∀ A : Matrix (Fin d) (Fin d) ℤ,
        deRhamCohomologyMap (torusMatrix A) d c = (A.det : ℝ) • c := by
  refine ⟨Submodule.Quotient.mk ⟨⟨volumeForm d, isSmoothForm_volumeForm d⟩,
      LinearMap.mem_ker.2 (extDeriv_volumeForm d)⟩, fun h => volumeForm_notMem_exactForms d
      (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h)), fun A => ?_⟩
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun q => ?_)))
  ext v
  have hv : mfderiv (𝓡 d) (𝓡 d) (torusMatrix A) q ∘ v = latticeMap A ∘ v :=
    funext fun i => mfderiv_torusMatrix A q (v i)
  change volumeForm d (torusMatrix A q) (mfderiv (𝓡 d) (𝓡 d) (torusMatrix A) q ∘ v) =
    (A.det : ℝ) * volumeForm d q v
  rw [hv, ← det_latticeMap]
  exact Basis.det_comp _ (latticeMap A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) v

end TorusMatrix

set_option backward.inferInstanceAs.wrap false in
/-- Homotopy invariance: the slices of a cylinder induce the same map. -/
theorem map_slices [FiniteDimensional ℝ E] [I.Boundaryless] (a b : ℝ) (q : ℕ)
    (c : deRhamCohomology (I.prod 𝓘(ℝ)) (M × ℝ) q) :
    deRhamCohomologyMap
        (⟨fun x => (x, b), contMDiff_slice b⟩ : C^∞⟮I, M; I.prod 𝓘(ℝ), M × ℝ⟯) q c =
      deRhamCohomologyMap
        (⟨fun x => (x, a), contMDiff_slice a⟩ : C^∞⟮I, M; I.prod 𝓘(ℝ), M × ℝ⟯) q c := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (Submodule.Quotient.eq _).2
    (pullback_slice_sub_mem_exactForms η.1.2 (LinearMap.mem_ker.1 η.2) a b)

end Manifold.DeRhamMapSanity

end
