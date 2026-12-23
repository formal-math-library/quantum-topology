import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.QuaternionBracket
import Canon.Lemmas.Manifold.TorusDeRham
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The twisted de Rham complex of a flat connection

* `extDeriv_add_alternatize_sq_eq_zero`: for a bracket satisfying the Jacobi identity and a
  one-form `a` with `da + [a, a] = 0`, the operator `σ ↦ dσ + [a ∧ σ]` on vector valued forms
  squares to zero.
* `LieGroup.twistedDiff_twistedDiff_of_curvatureForm_eq_zero`,
  `LieGroup.twistedCoboundaries_le_twistedCocycles_of_curvatureForm_eq_zero`: `d_A ∘ d_A = 0` in
  every degree for a flat connection on a model space.
* `LieGroup.nontrivial_twistedCohomology_one_quaternionTorusConnection`: for the flat connection
  `A = i dx₀` on the two-torus, with values in the quaternions, `H¹(M, d_A)` is not zero, and
  `LieGroup.twistedDiff_quaternionTorusConnection_imK`: `d_A (j dx₁) = 2k dx₀ ∧ dx₁`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ContinuousAlternatingMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}

theorem alternatizeUncurryFin_compContinuousAlternatingMap (L : F →L[𝕜] G)
    (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    L.compContinuousAlternatingMap (alternatizeUncurryFin f) =
      alternatizeUncurryFin
        (ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E F G (Fin n) L ∘L f) := by
  ext v
  simp [alternatizeUncurryFin_apply, map_zsmul]

end ContinuousAlternatingMap

open ContinuousAlternatingMap in
/-- For a bracket with the Jacobi identity and a one-form `a` with `da + [a, a] = 0`, the operator
`σ ↦ dσ + [a ∧ σ]` squares to zero. -/
theorem extDeriv_add_alternatize_sq_eq_zero {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} (B : V →L[ℝ] V →L[ℝ] V)
    (hB : ∀ p q r, B (B p q) r = B p (B q r) - B q (B p r))
    {a : E → E →L[ℝ] V} {σ : E → E [⋀^Fin k]→L[ℝ] V} (x : E)
    (ha : DifferentiableAt ℝ a x) (hσ : ContDiffAt ℝ ∞ σ x)
    (hflat : ∀ v w, fderiv ℝ a x v w - fderiv ℝ a x w v + B (a x v) (a x w) = 0) :
    let W {m : ℕ} (τ : E → E [⋀^Fin m]→L[ℝ] V) : E → E [⋀^Fin (m + 1)]→L[ℝ] V := fun y ↦
      alternatizeUncurryFin
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V (Fin m)).flip (τ y) ∘L
          B ∘L a y)
    extDeriv (extDeriv σ + W σ) x + W (extDeriv σ + W σ) x = 0 := by
  intro W
  set C := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V (Fin k) with hC
  let T : E → E →L[ℝ] E [⋀^Fin k]→L[ℝ] V := fun y ↦ C.flip (σ y) ∘L B ∘L a y
  have hr : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]; norm_cast
  have hσd : DifferentiableAt ℝ σ x := hσ.differentiableAt (by simp)
  have hdσ : DifferentiableAt ℝ (fun y ↦ alternatizeUncurryFinCLM ℝ E V (fderiv ℝ σ y)) x :=
    (alternatizeUncurryFinCLM ℝ E V).differentiableAt.comp x
      ((hσ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  replace hdσ : DifferentiableAt ℝ (extDeriv σ) x := hdσ
  have hT : DifferentiableAt ℝ T x :=
    (C.flip.differentiableAt.comp x hσd).clm_comp
      ((differentiableAt_const B).clm_comp ha)
  have hW : DifferentiableAt ℝ (W σ) x :=
    (alternatizeUncurryFinCLM ℝ E V).differentiableAt.comp x hT
  have hW'' : fderiv ℝ (fun y ↦ alternatizeUncurryFinCLM ℝ E V (T y)) x =
      alternatizeUncurryFinCLM ℝ E V ∘L fderiv ℝ T x :=
    (fderiv_fun_comp x (alternatizeUncurryFinCLM (n := k) ℝ E V).differentiableAt hT).trans
      (by rw [ContinuousLinearMap.fderiv])
  have hW' : fderiv ℝ (W σ) x = alternatizeUncurryFinCLM ℝ E V ∘L fderiv ℝ T x := hW''
  have hTd : ∀ u v, fderiv ℝ T x u v =
      C (B (fderiv ℝ a x u v)) (σ x) + C (B (a x v)) (fderiv ℝ σ x u) := by
    intro u v
    have h1 : fderiv ℝ (fun y ↦ T y v) x u = fderiv ℝ T x u v := by
      rw [fderiv_clm_apply hT (differentiableAt_const v)]; simp
    have hav : DifferentiableAt ℝ (fun y ↦ a y v) x := ha.clm_apply (differentiableAt_const v)
    have hBav : DifferentiableAt ℝ (fun y ↦ B (a y v)) x := B.differentiableAt.comp x hav
    have h2 : fderiv ℝ (fun y ↦ B (a y v)) x u = B (fderiv ℝ a x u v) := by
      rw [show fderiv ℝ (fun y ↦ B (a y v)) x = B ∘L fderiv ℝ (fun y ↦ a y v) x from
        (B.hasFDerivAt.comp x hav.hasFDerivAt).fderiv,
        fderiv_clm_apply ha (differentiableAt_const v)]
      simp
    rw [← h1, show (fun y ↦ T y v) = fun y ↦ C (B (a y v)) (σ y) from rfl,
      C.fderiv_of_bilinear hBav hσd]
    simp [h2, add_comm]
  let P : E →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] V :=
    (ContinuousLinearMap.compL ℝ E (E [⋀^Fin k]→L[ℝ] V) (E [⋀^Fin k]→L[ℝ] V)).flip
      (fderiv ℝ σ x + T x) ∘L C ∘L B ∘L a x
  let F : E →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] V := fderiv ℝ T x + P
  have hF : ∀ u v, F u v = C (B (fderiv ℝ a x u v)) (σ x) + C (B (a x v)) (fderiv ℝ σ x u) +
      (C (B (a x u)) (fderiv ℝ σ x v) + C (B (a x u)) (C (B (a x v)) (σ x))) := by
    intro u v
    simp [F, P, hTd, T]
  have hsymm : ∀ u v, F u v = F v u := by
    intro u v
    ext z
    have h := congrArg (fun p ↦ B p (σ x z)) (hflat u v)
    simp only [map_add, map_sub, _root_.map_zero, _root_.add_apply, _root_.sub_apply,
      _root_.zero_apply, hB] at h
    rw [hF, hF]
    simp [C]
    rw [← sub_eq_zero] at h ⊢
    convert h using 1
    abel
  have hWτ : W (extDeriv σ + W σ) x = alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E V ∘L
      P) := by
    refine congrArg alternatizeUncurryFin (ContinuousLinearMap.ext fun v ↦ ?_)
    show (B (a x v)).compContinuousAlternatingMap (alternatizeUncurryFin (fderiv ℝ σ x) +
      alternatizeUncurryFin (T x)) = _
    rw [← alternatizeUncurryFin_add, alternatizeUncurryFin_compContinuousAlternatingMap]
    rfl
  rw [extDeriv_add hdσ hW, extDeriv_extDeriv_apply hσ hr, zero_add, extDeriv, hW', hWτ,
    ← alternatizeUncurryFin_add, ← ContinuousLinearMap.comp_add]
  exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric hsymm

namespace LieGroup

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- On a model space `d_A ∘ d_A = 0` in every degree, for a connection of zero curvature. -/
theorem twistedDiff_twistedDiff_of_curvatureForm_eq_zero {k : ℕ}
    (a : E' → E' →L[ℝ] E) (ha : Differentiable ℝ a)
    (hflat : ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, E') a x v w = 0)
    (σ : E' → E' [⋀^Fin k]→L[ℝ] E) (hσ : ContDiff ℝ ∞ σ) :
    twistedDiff (G := G) I 𝓘(ℝ, E') a (twistedDiff (G := G) I 𝓘(ℝ, E') a σ) = 0 := by
  have hd : ∀ {m : ℕ} (τ : E' → E' [⋀^Fin m]→L[ℝ] E) (x : E'),
      extDerivForm 𝓘(ℝ, E') τ x = extDeriv τ x := fun τ x ↦ by
    have : formInChartFin 𝓘(ℝ, E') τ x = τ := by
      funext y; ext v; simp [formInChartFin, chartAt_self_eq]
    simp [extDerivForm, this, extDerivWithin_univ, chartAt_self_eq]
  have h1 : twistedDiff (G := G) I 𝓘(ℝ, E') a σ = extDeriv σ +
      fun y ↦ lieWedge (G := G) I 𝓘(ℝ, E') a σ y := by
    funext y; exact congrArg (· + _) (hd σ y)
  funext x
  rw [h1, show twistedDiff (G := G) I 𝓘(ℝ, E') a _ x = extDerivForm 𝓘(ℝ, E') _ x +
    lieWedge (G := G) I 𝓘(ℝ, E') a _ x from rfl, hd]
  refine extDeriv_add_alternatize_sq_eq_zero (lieBracketL I G)
    (fun p q r ↦ lie_lie (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) p q r) x (ha x)
    hσ.contDiffAt fun v w ↦ ?_
  have hc := hflat x v w
  have hfc : formInChart (G := G) I 𝓘(ℝ, E') a x =
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (a y) := by
    funext y; ext u; simp [formInChart, chartAt_self_eq]; rfl
  have he : extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (a y))
      x ![v, w] = fderiv ℝ a x v w - fderiv ℝ a x w v := by
    rw [extDeriv, show (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (a y)) =
      ⇑(ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E) (0 : Fin 1)) ∘ a
      from rfl, (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
        (0 : Fin 1)).comp_fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp [sub_eq_add_neg, Fin.removeNth]
  simp only [curvatureForm, hfc, extChartAt_model_space_eq_id, ModelWithCorners.range_eq_univ,
    extDerivWithin_univ] at hc
  rw [← he]
  exact hc

/-- For a smooth connection of zero curvature on a model space the `d_A`-exact forms are
`d_A`-closed, in every degree. -/
theorem twistedCoboundaries_le_twistedCocycles_of_curvatureForm_eq_zero (k : ℕ)
    (a : E' → E' →L[ℝ] E) (ha : ContDiff ℝ ∞ a)
    (hflat : ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, E') a x v w = 0) :
    twistedCoboundaries (G := G) I 𝓘(ℝ, E') a (k + 1) ≤
      twistedCocycles (G := G) I 𝓘(ℝ, E') a (k + 1) := by
  have hc : ∀ {m : ℕ} (τ : E' → E' [⋀^Fin m]→L[ℝ] E),
      IsSmoothForm 𝓘(ℝ, E') τ ↔ ContDiff ℝ ∞ τ := fun τ ↦ by
    have h : ∀ x, formInChartFin 𝓘(ℝ, E') τ x = τ := fun x ↦ by
      funext y; ext v; simp [formInChartFin, chartAt_self_eq]
    simp [IsSmoothForm, h, chartAt_self_eq, contDiffOn_univ]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨σ, hσ, rfl⟩
  rw [Set.mem_ofPred_eq, hc] at hσ
  refine Submodule.subset_span ⟨(hc _).2 ?_,
    twistedDiff_twistedDiff_of_curvatureForm_eq_zero I a (ha.differentiable (by simp)) hflat σ hσ⟩
  have h1 : twistedDiff (G := G) I 𝓘(ℝ, E') a σ = fun y ↦
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E' E (fderiv ℝ σ y +
        (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E' E E (Fin k)).flip (σ y) ∘L
          lieBracketL I G ∘L a y) := by
    funext y
    have : formInChartFin 𝓘(ℝ, E') σ y = σ := by
      funext z; ext v; simp [formInChartFin, chartAt_self_eq]
    rw [map_add]
    simp [twistedDiff, extDerivForm, this, extDerivWithin_univ, chartAt_self_eq, extDeriv,
      lieWedge]
  rw [h1]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E' E).contDiff.comp
    ((hσ.fderiv_right (m := ∞) (by simp)).add
      (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E' E E (Fin k)).flip.contDiff.comp
        hσ).clm_comp (contDiff_const.clm_comp ha)))

end ModelSpace

section Torus

open Manifold
open scoped Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] {d : ℕ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A form with constant values on the flat torus is constant in every preferred chart. -/
theorem formInChartFin_flatTorus_const {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] E) (x : FlatTorus d)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ (extChartAt (𝓡 d) x).target) :
    formInChartFin (𝓡 d) (fun _ : FlatTorus d ↦ φ) x y = φ := by
  have hs : (extChartAt (𝓡 d) x).symm y ∈ (extChartAt (𝓡 d) x).source :=
    (extChartAt (𝓡 d) x).map_target hy
  have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 d) (x₀ := x)
    (x := (extChartAt (𝓡 d) x).symm y) (by simpa only [extChartAt_source] using hs)
  rw [(extChartAt (𝓡 d) x).right_inv hy,
    FlatTorus.tangentCoordChange_eq_id hs (mem_extChartAt_source _)] at h
  ext v
  simp only [formInChartFin]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ φ (L ∘ v)) h

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A form with constant values on the flat torus is smooth. -/
theorem isSmoothForm_flatTorus_const {k : ℕ} (φ : EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] E) :
    IsSmoothForm (𝓡 d) (fun _ : FlatTorus d ↦ φ) := fun x ↦
  contDiffOn_const.congr fun _ hy ↦ formInChartFin_flatTorus_const φ x hy

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A form with constant values on the flat torus is closed. -/
theorem extDerivForm_flatTorus_const {k : ℕ} (φ : EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] E)
    (x : FlatTorus d) : extDerivForm (𝓡 d) (fun _ : FlatTorus d ↦ φ) x = 0 := by
  have hev := Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x)
    fun y hy ↦ formInChartFin_flatTorus_const φ x hy
  rw [extDerivForm, Filter.EventuallyEq.extDerivWithin_eq hev
    (formInChartFin_flatTorus_const φ x (mem_extChartAt_target x)), extDerivWithin,
    fderivWithin_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The derivative of a zero-form on the flat torus is that of its lift to `ℝᵈ`. -/
theorem extDerivForm_flatTorus_zero_apply
    (ζ : FlatTorus d → EuclideanSpace ℝ (Fin d) [⋀^Fin 0]→L[ℝ] E)
    (z : EuclideanSpace ℝ (Fin d)) (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    extDerivForm (𝓡 d) ζ (FlatTorus.proj z) v =
      fderiv ℝ (fun y ↦ ζ (FlatTorus.proj y) 0) z (v 0) := by
  set f : EuclideanSpace ℝ (Fin d) → E := fun y ↦ ζ (FlatTorus.proj y) 0 with hf
  set q := FlatTorus.proj z with hq
  set w := extChartAt (𝓡 d) q q with hw
  have h1 : formInChartFin (𝓡 d) ζ q =
      fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f y) := by
    funext y
    ext u
    rw [ContinuousAlternatingMap.constOfIsEmpty_apply, formInChartFin,
      FlatTorus.extChartAt_symm_apply, hf]
    exact congrArg (ζ _) (Subsingleton.elim _ _)
  have h2 : FlatTorus.proj w = q := FlatTorus.proj_extChartAt q (mem_extChartAt_source q)
  have h3 : fderiv ℝ f z = fderiv ℝ f w := by
    have h : f = fun y ↦ f (y + (w - z)) := funext fun y ↦ by
      simp only [hf]
      rw [FlatTorus.exists_translation (x := z) (y := w) (h2.symm ▸ rfl) y]
    conv_lhs => rw [h, fderiv_comp_add_right]
    rw [add_sub_cancel]
  rw [h3, extDerivForm, h1, ModelWithCorners.range_eq_univ, extDerivWithin_univ,
    extDeriv_constOfIsEmpty, ← hw]
  simp

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A smooth zero-form on the flat torus lifts to a differentiable function on `ℝᵈ`. -/
theorem differentiable_comp_proj_of_isSmoothForm
    {ζ : FlatTorus d → EuclideanSpace ℝ (Fin d) [⋀^Fin 0]→L[ℝ] E} (hζ : IsSmoothForm (𝓡 d) ζ) :
    Differentiable ℝ fun y ↦ ζ (FlatTorus.proj y) 0 := by
  intro z
  set q := FlatTorus.proj z
  set w := extChartAt (𝓡 d) q q
  have h2 : FlatTorus.proj w = q := FlatTorus.proj_extChartAt q (mem_extChartAt_source q)
  have h4 : DifferentiableAt ℝ (fun y ↦ formInChartFin (𝓡 d) ζ q y 0) w :=
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin d)) E
      (Fin 0)).symm.differentiable.differentiableAt.comp w
      (((hζ q).differentiableOn (by simp)).differentiableAt
        (extChartAt_target_mem_nhds q)) :)
  have h5 : (fun y ↦ formInChartFin (𝓡 d) ζ q y 0) = fun y ↦ ζ (FlatTorus.proj y) 0 := by
    funext y
    simp only [formInChartFin, FlatTorus.extChartAt_symm_apply]
    exact congrArg (ζ _) (Subsingleton.elim _ _)
  rw [h5] at h4
  have h : (fun y ↦ ζ (FlatTorus.proj y) 0) = fun y ↦ ζ (FlatTorus.proj (y + (w - z))) 0 :=
    funext fun y ↦ by
      rw [FlatTorus.exists_translation (x := z) (y := w) (h2.symm ▸ rfl) y]
  rw [h]
  have h6 : z + (w - z) = w := add_sub_cancel z w
  exact DifferentiableAt.comp z (g := fun y ↦ ζ (FlatTorus.proj y) 0)
    (f := fun y ↦ y + (w - z)) (by simpa only [h6] using h4)
    ((differentiableAt_id).add_const (w - z))

end Torus

section Quaternion

open Manifold
open scoped Quaternion

/-- The constant connection `i dx₀` on the two-torus, with values in the quaternions. -/
def quaternionTorusConnection :
    ∀ x : FlatTorus 2, TangentSpace (𝓡 2) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ :=
  fun _ ↦ ((EuclideanSpace.proj (0 : Fin 2)).smulRight (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℍ[ℝ])

/-- The connection `i dx₀` on the two-torus is smooth, flat and not zero. -/
theorem isFlat_quaternionTorusConnection :
    IsSmoothForm (𝓡 2) (fun x : FlatTorus 2 ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ] (0 : Fin 1) (quaternionTorusConnection x)) ∧
      (∀ x v w, curvatureForm 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection x v w = 0) ∧
        quaternionTorusConnection ≠ 0 := by
  refine ⟨isSmoothForm_flatTorus_const (ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ] (0 : Fin 1) ((EuclideanSpace.proj (0 : Fin 2)).smulRight
      (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]))), fun x v w ↦ ?_, fun h ↦ ?_⟩
  · have hc : extDerivWithin (formInChart 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection x)
        (range (𝓡 2)) (extChartAt (𝓡 2) x x) = 0 := by
      have h := extDerivForm_flatTorus_const (E := ℍ[ℝ]) (d := 2)
        (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ] (0 : Fin 1)
          ((EuclideanSpace.proj (0 : Fin 2)).smulRight (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]))) x
      refine Eq.trans ?_ h
      congr 1
    rw [curvatureForm, hc]
    show (0 : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ) + _ = 0
    rw [zero_add]
    refine (Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) _ _).trans ?_
    have h : ∀ a b : ℝ, (a • Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) * (b • Quaternion.ofFour 0 1 0 0) -
        (b • Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) * (a • Quaternion.ofFour 0 1 0 0) = 0 := fun a b ↦ by
      simp [smul_comm a b]
    exact h (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (show EuclideanSpace ℝ (Fin 2) from v))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (show EuclideanSpace ℝ (Fin 2) from w))
  · have h2 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℍ[ℝ] ↦
      (T (EuclideanSpace.single 0 1)).imI) (congrFun h 0)
    change ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 •
      Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]).imI = (0 : ℍ[ℝ]).imI at h2
    simp at h2

/-- The values of `[A ∧ ·]` on forms with constant values, for `A = i dx₀` on the two-torus. -/
theorem lieWedge_quaternionTorusConnection_apply {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) [⋀^Fin k]→L[ℝ] ℍ[ℝ]) (x : FlatTorus 2)
    (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    (lieWedge 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection (fun _ ↦ φ) x u : ℍ[ℝ]) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • ((u i 0 • Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) *
        φ (i.removeNth u) - φ (i.removeNth u) * (u i 0 • Quaternion.ofFour 0 1 0 0)) := by
  rw [lieWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  exact Units.lie_eq_mul_sub_mul (R := ℍ[ℝ])
    (u i 0 • Quaternion.ofFour 0 1 0 0) (φ (i.removeNth u))

/-- On the two-torus, with the connection `i dx₀`, the form `j dx₁` is not closed: the value of
`d_A (j dx₁)` on the two standard vectors is `⁅i, j⁆ = 2k`. -/
theorem twistedDiff_quaternionTorusConnection_imK (x : FlatTorus 2) :
    ((twistedDiff 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection
      (fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ] (0 : Fin 1)
          ((EuclideanSpace.proj (1 : Fin 2)).smulRight (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]))) x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : ℍ[ℝ])).imK = 2 := by
  simp only [twistedDiff, extDerivForm_flatTorus_const, zero_add,
    lieWedge_quaternionTorusConnection_apply]
  simp [Fin.sum_univ_two, Fin.removeNth]
  norm_num

/-- A non-zero first cohomology for a non-zero flat connection in dimension two: for `A = i dx₀`
on the two-torus, with values in the quaternions, `H¹(M, d_A)` is not zero. -/
theorem nontrivial_twistedCohomology_one_quaternionTorusConnection :
    Nontrivial (twistedCohomology 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection 1) := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he
  set φ := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ] (0 : Fin 1)
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℍ[ℝ])) with hφ
  have hcl : (fun _ : FlatTorus 2 ↦ φ) ∈
      twistedCocycles 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection 1 := by
    refine Submodule.subset_span ⟨isSmoothForm_flatTorus_const φ,
      funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦ ?_⟩
    simp only [twistedDiff, extDerivForm_flatTorus_const, zero_add,
      lieWedge_quaternionTorusConnection_apply]
    simp [Fin.sum_univ_two, hφ, Fin.removeNth, smul_comm (u 1 0) (u 0 0)]
  refine nontrivial_of_ne (Submodule.Quotient.mk ⟨_, hcl⟩) 0 fun h ↦ ?_
  have h' : (fun _ : FlatTorus 2 ↦ φ) ∈
      twistedCoboundaries 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection (0 + 1) :=
    Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  let P : (FlatTorus 2 → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) → Prop := fun τ ↦
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, Differentiable ℝ g ∧
      (∀ z, g (z + e) = g z) ∧ ∀ z, (τ (FlatTorus.proj z) ![e]).re = fderiv ℝ g z e
  have hP : P (fun _ ↦ φ) := by
    refine Submodule.span_induction (p := fun τ _ ↦ P τ) ?_ ?_ ?_ ?_ h'
    · rintro τ ⟨ζ, hζ, rfl⟩
      let R : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
      have hd := differentiable_comp_proj_of_isSmoothForm hζ
      refine ⟨fun y ↦ R (ζ (FlatTorus.proj y) 0), R.differentiable.comp hd,
        fun z ↦ by simp only [he, FlatTorus.proj_add_single_one], fun z ↦ ?_⟩
      rw [show fderiv ℝ (fun y ↦ R (ζ (FlatTorus.proj y) 0)) z =
        R ∘L fderiv ℝ (fun y ↦ ζ (FlatTorus.proj y) 0) z from
          (R.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv]
      have hw : (lieWedge 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection ζ (FlatTorus.proj z) ![e] :
          ℍ[ℝ]).re = 0 := by
        rw [show lieWedge 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection ζ (FlatTorus.proj z) =
          lieWedge 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection
            (fun _ ↦ ζ (FlatTorus.proj z)) (FlatTorus.proj z) from rfl,
          lieWedge_quaternionTorusConnection_apply]
        simp [mul_comm]
      rw [twistedDiff, ContinuousAlternatingMap.add_apply, extDerivForm_flatTorus_zero_apply,
        Quaternion.re_add, hw, add_zero]
      simp [R]
      rfl
    · exact ⟨0, differentiable_const 0, fun _ ↦ rfl, fun z ↦ by simp⟩
    · rintro τ τ' _ _ ⟨g, hg, hp, hv⟩ ⟨g', hg', hp', hv'⟩
      refine ⟨g + g', hg.add hg', fun z ↦ by simp [hp, hp'], fun z ↦ ?_⟩
      rw [fderiv_add (hg z) (hg' z)]
      simp [hv, hv']
    · rintro c τ _ ⟨g, hg, hp, hv⟩
      refine ⟨c • g, hg.const_smul c, fun z ↦ by simp [hp], fun z ↦ ?_⟩
      rw [fderiv_const_smul (hg z)]
      simp [hv]
  obtain ⟨g, hg, hp, hv⟩ := hP
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ g (t • e) - t) 0 t := by
    intro t
    have h1 := (hg (t • e)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const e)
    have h2 : fderiv ℝ g (t • e) e = 1 := by
      rw [← hv]
      simp [hφ, he]
    have h3 := h1.sub (hasDerivAt_id t)
    rw [one_smul, h2, sub_self] at h3
    exact h3
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hder t).differentiableAt)
    (fun t ↦ (hder t).deriv) 1 0
  have h0 := hp 0
  simp only [zero_add] at h0
  simp [h0] at hc

end Quaternion

end LieGroup
