/-
One-forms given by their components in a frame.
-/
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Manifold.FrameCalculus
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# One-forms given by their components in a frame

For a smooth frame `e` and functions `a k` there is the one-form `Manifold.ofFrame he a` with
`a k` as its value on `e k`.  It is smooth when the components are
(`Manifold.isSmoothForm_ofFrame`) and its exterior derivative on `e i`, `e j` is
`e i (a j) - e j (a i) - ∑ k, c i j k • a k` (`Manifold.extDeriv_ofFrame_apply`).  A two-form on a
manifold with a frame of three fields vanishes when it vanishes on `e (i + 1), e (i + 2)`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The value at `x` of the one-form with the components `a` in the frame `e`, as a linear map. -/
def ofFrameMap (he : IsLocalFrameOn I E ∞ e univ) (a : ι → M → V) (x : M) : E →ₗ[ℝ] V where
  toFun v := ∑ k, he.coeff k x v • a k x
  map_add' v w := by
    simp only [← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg (· • a k x) (map_add (he.coeff k x) v w)
  map_smul' c v := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg (· • a k x) (map_smul (he.coeff k x) c v)

/-- The one-form with the components `a` in the frame `e`. -/
def ofFrame (he : IsLocalFrameOn I E ∞ e univ) (a : ι → M → V) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V := fun x =>
  show E [⋀^Fin 1]→L[ℝ] V from
    ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)
      (ofFrameMap he a x).toContinuousLinearMap

/-- The value of the form of the components `a` on a tangent vector. -/
theorem ofFrame_apply (he : IsLocalFrameOn I E ∞ e univ) (a : ι → M → V) (x : M)
    (v : TangentSpace I x) : ofFrame he a x ![v] = ∑ k, he.coeff k x v • a k x :=
  rfl

/-- The form of the components `a` has the value `a i` on `e i`. -/
@[simp] theorem ofFrame_apply_frame (he : IsLocalFrameOn I E ∞ e univ) (a : ι → M → V) (i : ι)
    (x : M) : ofFrame he a x ![e i x] = a i x := by
  rw [ofFrame_apply]
  have hc : ∀ k, he.coeff k x (e i x) = (he.toBasisAt (mem_univ x)).repr (e i x) k := fun k =>
    he.coeff_apply_of_mem (mem_univ x) (e i) k
  have hi : e i x = he.toBasisAt (mem_univ x) i := (he.toBasisAt_coe (mem_univ x) i).symm
  rw [Finset.sum_eq_single i]
  · rw [hc, hi, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
  · intro k _ hk
    rw [hc, hi, Module.Basis.repr_self, Finsupp.single_eq_of_ne hk, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The form of smooth components in a smooth frame is smooth. -/
theorem isSmoothForm_ofFrame [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ)
    {a : ι → M → V} (ha : ∀ k, ContMDiff I 𝓘(ℝ, V) ∞ (a k)) : IsSmoothForm I (ofFrame he a) := by
  intro x₀ z hz
  have hT : (extChartAt I x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hz
  have hW : ∀ k, ContDiffAt ℝ ∞ (chartVectorField (E := E) (e k) x₀) z := fun k =>
    (contDiffOn_chartVectorField (contMDiffOn_univ.1 (he.contMDiffOn k)) x₀).contDiffAt hT
  -- the frame read in the chart, as a linear map of the coefficients
  let T : E → (ι → ℝ) →L[ℝ] E := fun w =>
    ∑ k, (ContinuousLinearMap.proj k : (ι → ℝ) →L[ℝ] ℝ).smulRight (chartVectorField (e k) x₀ w)
  have hTs : ContDiffAt ℝ ∞ T z := ContDiffAt.sum fun k _ =>
    (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E
      (ContinuousLinearMap.proj k : (ι → ℝ) →L[ℝ] ℝ)).contDiff.contDiffAt.comp z (hW k)
  let C : E → E →L[ℝ] (ι → ℝ) := fun w =>
    LinearMap.toContinuousLinearMap (LinearMap.pi fun k =>
      (show E →ₗ[ℝ] ℝ from he.coeff k ((extChartAt I x₀).symm w)).comp
        (tangentCoordChange I x₀ ((extChartAt I x₀).symm w) ((extChartAt I x₀).symm w) :
          E →L[ℝ] E).toLinearMap)
  have hinv : ∀ w ∈ (extChartAt I x₀).target, (T w).IsInvertible ∧ (T w).inverse = C w := by
    intro w hw
    set p := (extChartAt I x₀).symm w with hp
    have hx : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hw
    have hself : ∀ u : E, tangentCoordChange I p x₀ p (tangentCoordChange I x₀ p p u) = u :=
      fun u => by
        rw [tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source p⟩, hx⟩,
          tangentCoordChange_self hx]
    have hself' : ∀ u : E, tangentCoordChange I x₀ p p (tangentCoordChange I p x₀ p u) = u :=
      fun u => by
        rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hx⟩, mem_extChartAt_source p⟩,
          tangentCoordChange_self (mem_extChartAt_source p)]
    have hTa : ∀ c : ι → ℝ, T w c =
        tangentCoordChange I p x₀ p (show E from ∑ k, c k • e k p) := by
      intro c
      simp only [T, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      have hlin := map_sum (tangentCoordChange I p x₀ p : E →L[ℝ] E)
        (fun k => (show E from c k • e k p)) Finset.univ
      refine Eq.trans ?_ hlin.symm
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hp, ← tangentCoordChange_apply_eq_chartVectorField (e k) x₀ hw]
      exact (map_smul (tangentCoordChange I ((extChartAt I x₀).symm w) x₀
        ((extChartAt I x₀).symm w) : E →L[ℝ] E) (c k)
        (show E from e k ((extChartAt I x₀).symm w))).symm
    have h1 : ∀ u : E, T w (C w u) = u := by
      intro u
      rw [hTa]
      refine Eq.trans (congrArg _ ?_) (hself u)
      exact (Module.Basis.sum_repr (he.toBasisAt (mem_univ p))
        (tangentCoordChange I x₀ p p u)).symm.trans
          (Finset.sum_congr rfl fun k _ => by
            rw [he.toBasisAt_coe]
            exact congrArg (· • e k p)
              (he.coeff_apply_of_mem (mem_univ p) (fun _ => _) k).symm) |>.symm
    have h2 : ∀ c : ι → ℝ, C w (T w c) = c := by
      intro c
      funext j
      rw [hTa]
      change he.coeff j p (tangentCoordChange I x₀ p p (tangentCoordChange I p x₀ p _)) = c j
      rw [hself']
      change he.coeff j p (∑ k, c k • e k p) = c j
      rw [he.coeff_apply_of_mem (mem_univ p) (fun q => ∑ k, c k • e k q) j]
      simp only [← he.toBasisAt_coe (mem_univ p)]
      rw [Module.Basis.repr_sum_self]
    let f : (ι → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (T w) (C w) h2 h1
    have hf : T w = (f : (ι → ℝ) →L[ℝ] E) := rfl
    exact ⟨⟨f, hf.symm⟩, by rw [hf, ContinuousLinearMap.inverse_equiv]; rfl⟩
  have hCs : ContDiffAt ℝ ∞ C z := by
    obtain ⟨f, hf⟩ := (hinv z hz).1
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (T z) := by
      rw [← hf]
      exact contDiffAt_map_inverse _
    refine (h1.comp z hTs).congr_of_eventuallyEq ?_
    filter_upwards [hT] with w hw
    exact ((hinv w hw).2).symm
  have ha' : ∀ k, ContDiffAt ℝ ∞ (fun w => a k ((extChartAt I x₀).symm w)) z := fun k =>
    contMDiffAt_iff_contDiffAt.1 ((ha k _).comp z
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).contMDiffAt hT))
  have hL : ContDiffAt ℝ ∞ (fun w => (∑ k, (ContinuousLinearMap.proj k :
      (ι → ℝ) →L[ℝ] ℝ).smulRight (a k ((extChartAt I x₀).symm w))).comp (C w)) z :=
    (ContDiffAt.sum fun k _ => (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) V
      (ContinuousLinearMap.proj k : (ι → ℝ) →L[ℝ] ℝ)).contDiff.contDiffAt.comp z (ha' k)).clm_comp
      hCs
  refine ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z hL).congr_of_eventuallyEq
    ?_ |>.contDiffWithinAt
  filter_upwards with w
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change ∑ k, he.coeff k _ (tangentCoordChange I x₀ _ _ (v 0)) • _ =
    (∑ k, (ContinuousLinearMap.proj k : (ι → ℝ) →L[ℝ] ℝ).smulRight _) (C w (v 0))
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  rfl

/-- **The exterior derivative of a one-form in a frame.** -/
theorem extDeriv_ofFrame_apply [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ)
    {a : ι → M → V} (ha : ∀ k, ContMDiff I 𝓘(ℝ, V) ∞ (a k)) (i j : ι) (x : M) :
    extDeriv I (ofFrame he a) x ![e i x, e j x] =
      frameDeriv e i (a j) x - frameDeriv e j (a i) x -
        ∑ k, structureFunction he i j k x • a k x := by
  rw [extDeriv_apply_vectorFields (isSmoothForm_ofFrame he ha)
    (fun k => contMDiffOn_univ.1 (he.contMDiffOn k)) i j x, ofFrame_apply]
  simp only [ofFrame_apply_frame]
  rfl

end Manifold

end
