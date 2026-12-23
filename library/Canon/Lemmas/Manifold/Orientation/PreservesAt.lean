import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Orientation preservation at a point

`Manifold.Orientation.Preserves o o' f` asks that the differential of `f` be an isomorphism
carrying `o` to `o'` at every point.  The condition at a single point is
`Manifold.Orientation.PreservesAt`, for maps that are only known to be well behaved on part of
their domain (pieces of a glued manifold).  This file gives its calculus:

* `Manifold.Orientation.preserves_iff_forall_preservesAt`: the global predicate is the pointwise
  one at every point;
* `Manifold.Orientation.preservesAt_id`, `Manifold.Orientation.PreservesAt.comp`: identity and
  chain rule;
* `Manifold.Orientation.PreservesAt.of_comp_right`: cancellation of an orientation-preserving
  map on the right;
* `Manifold.Orientation.PreservesAt.congr_of_eventuallyEq`: dependence on the germ only;
* `Manifold.Orientation.PreservesAt.eventually`, `Manifold.Orientation.preservesAt_or_neg`,
  `Manifold.Orientation.PreservesAt.not_neg`: for a `C¹` map the condition is open, and where the
  differential is bijective it fails only if the map reverses orientation;
* `Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt`: a local
  diffeomorphism preserves orientation at every limit of points where it does.

The manifolds may be modelled on different spaces.
-/

open Set Filter Topology Module
open scoped Manifold

noncomputable section

namespace Manifold

section LinearAlgebra

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
  [AddCommGroup V₃] [Module ℝ V₃]

/-- Transport of orientations along a composite of linear equivalences, with reindexing of the
index types `Fin n₁`, `Fin n₂`, `Fin n₃` along equalities. -/
theorem Orientation.PreservesAt.reindex_map_trans {n₁ n₂ n₃ : ℕ} (A : V₁ ≃ₗ[ℝ] V₂)
    (B : V₂ ≃ₗ[ℝ] V₃) (h₁₂ : n₁ = n₂) (h₂₃ : n₂ = n₃) (h₁₃ : n₁ = n₃)
    (o : _root_.Orientation ℝ V₁ (Fin n₁)) :
    _root_.Orientation.reindex ℝ V₃ (finCongr h₁₃)
        (_root_.Orientation.map (Fin n₁) (A.trans B) o) =
      _root_.Orientation.reindex ℝ V₃ (finCongr h₂₃)
        (_root_.Orientation.map (Fin n₂) B
          (_root_.Orientation.reindex ℝ V₂ (finCongr h₁₂)
            (_root_.Orientation.map (Fin n₁) A o))) := by
  subst h₁₂
  subst h₂₃
  simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply]
  induction o using Module.Ray.ind with | h v hv =>
  simp only [_root_.Orientation.map_apply]
  rfl

end LinearAlgebra

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']

/-- A map preserves orientation if and only if it does so at every point. -/
theorem Orientation.preserves_iff_forall_preservesAt {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} :
    o.Preserves o' f ↔ ∀ x, o.PreservesAt o' f x :=
  Iff.rfl

/-- The identity preserves every orientation at every point. -/
theorem Orientation.preservesAt_id (o : Orientation I M) (x : M) : o.PreservesAt o id x := by
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · rw [mfderiv_id]
    rfl
  · simp only [finCongr_refl, _root_.Orientation.reindex_refl, _root_.Orientation.map_refl]
    rfl

/-- Chain rule: if `f` preserves orientation at `x` and `g` preserves orientation at `f x`, both
being differentiable there, then `g ∘ f` preserves orientation at `x`. -/
theorem Orientation.PreservesAt.comp {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} {f : M → M'} {g : M' → M''} {x : M}
    (hg : o'.PreservesAt o'' g (f x)) (hf : o.PreservesAt o' f x)
    (hgd : MDifferentiableAt I' I'' g (f x)) (hfd : MDifferentiableAt I I' f x) :
    o.PreservesAt o'' (g ∘ f) x := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨B, hB, hBo⟩ := hg
  refine ⟨A.trans B, fun v => ?_, ?_⟩
  · rw [mfderiv_comp x hgd hfd]
    change B (A v) = _
    rw [hA, hB]
    rfl
  · refine (Orientation.PreservesAt.reindex_map_trans A B A.finrank_eq B.finrank_eq
      (A.trans B).finrank_eq (o.toFun x)).trans ?_
    exact (congrArg (fun t => _root_.Orientation.reindex ℝ _ (finCongr B.finrank_eq)
      (_root_.Orientation.map _ B t)) hAo).trans hBo

/-- Cancellation on the right: if `j` preserves orientation at `w` and `ψ ∘ j` preserves
orientation at `w`, both `j` and `ψ` being differentiable at the relevant points, then `ψ`
preserves orientation at `j w`. -/
theorem Orientation.PreservesAt.of_comp_right {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} {j : M → M'} {ψ : M' → M''} {w : M}
    (hj : o.PreservesAt o' j w) (hψj : o.PreservesAt o'' (ψ ∘ j) w)
    (hψd : MDifferentiableAt I' I'' ψ (j w)) (hjd : MDifferentiableAt I I' j w) :
    o'.PreservesAt o'' ψ (j w) := by
  obtain ⟨A, hA, hAo⟩ := hj
  obtain ⟨C, hC, hCo⟩ := hψj
  refine ⟨A.symm.trans C, fun v => ?_, ?_⟩
  · change C (A.symm v) = _
    rw [hC, mfderiv_comp w hψd hjd]
    change mfderiv I' I'' ψ (j w) (mfderiv I I' j w (A.symm v)) = _
    rw [← hA, LinearEquiv.apply_symm_apply]
  · have h := Orientation.PreservesAt.reindex_map_trans A (A.symm.trans C) A.finrank_eq
      (A.symm.trans C).finrank_eq C.finrank_eq (o.toFun w)
    have hAC : A.trans (A.symm.trans C) = C := by
      ext v
      simp
    rw [hAC] at h
    refine Eq.trans ?_ (h.symm.trans hCo)
    exact congrArg (fun t => _root_.Orientation.reindex ℝ _ (finCongr (A.symm.trans C).finrank_eq)
      (_root_.Orientation.map _ (A.symm.trans C) t)) hAo.symm

/-- Preserving orientation at `x` only depends on the germ of the map at `x`. -/
theorem Orientation.PreservesAt.congr_of_eventuallyEq {o : Orientation I M}
    {o' : Orientation I' M'} {f g : M → M'} {x : M} (hf : o.PreservesAt o' f x)
    (h : f =ᶠ[𝓝 x] g) : o.PreservesAt o' g x := by
  have hx : f x = g x := h.self_of_nhds
  have hd : mfderiv I I' f x = mfderiv I I' g x := h.mfderiv_eq
  have key : ∀ (y : M') (_ : f x = y) (D : E →L[ℝ] E') (_ : mfderiv I I' f x = D),
      ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' y,
        (∀ v, A v = D v) ∧
          _root_.Orientation.reindex ℝ (TangentSpace I' y) (finCongr A.finrank_eq)
            (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o'.toFun y := by
    rintro y rfl D rfl
    exact hf
  exact key (g x) hx (mfderiv I I' g x) hd

/-- Preserving orientation at a point is the condition `Manifold.CarriesOrientation` on the
differential at that point. -/
theorem Orientation.preservesAt_iff_carriesOrientation {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} {x : M} :
    o.PreservesAt o' f x ↔ CarriesOrientation (E := E) (E' := E') (o.toFun x) (o'.toFun (f x))
      (mfderiv I I' f x) :=
  Iff.rfl

/-- A map that is `C¹` at `x₀` and preserves orientation at `x₀` preserves orientation at all
points near `x₀`. -/
theorem Orientation.PreservesAt.eventually [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} {x₀ : M} (h : o.PreservesAt o' f x₀)
    (hf : ContMDiffAt I I' 1 f x₀) : ∀ᶠ x in 𝓝 x₀, o.PreservesAt o' f x :=
  Orientation.eventually_carriesOrientation_mfderiv hf h

/-- A map does not both preserve and reverse orientation at a point. -/
theorem Orientation.PreservesAt.not_neg {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} (h : o.PreservesAt o' f x) : ¬ o.PreservesAt (-o') f x :=
  CarriesOrientation.not_neg (E := E) (E' := E') h

/-- At a point where its differential is bijective, a map preserves or reverses orientation. -/
theorem Orientation.preservesAt_or_neg [FiniteDimensional ℝ E] (o : Orientation I M)
    (o' : Orientation I' M') {f : M → M'} {x : M}
    (hbij : Function.Bijective (mfderiv I I' f x)) :
    o.PreservesAt o' f x ∨ o.PreservesAt (-o') f x :=
  carriesOrientation_or_neg (E := E) (E' := E') (o.toFun x) (o'.toFun (f x)) hbij

/-- If `f` is `C¹` at `x₀` with bijective differential there, and `x₀` is a limit of points at
which `f` preserves orientation, then `f` preserves orientation at `x₀`. -/
theorem Orientation.preservesAt_of_mem_closure [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' 1 f x₀)
    (hbij : Function.Bijective (mfderiv I I' f x₀))
    (hx₀ : x₀ ∈ closure {x | o.PreservesAt o' f x}) : o.PreservesAt o' f x₀ := by
  rcases Orientation.preservesAt_or_neg o o' hbij with h | h
  · exact h
  · exfalso
    have h1 : ∀ᶠ x in 𝓝 x₀, o.PreservesAt (-o') f x := h.eventually hf
    obtain ⟨x, hx, hx'⟩ := (mem_closure_iff_frequently.mp hx₀).and_eventually h1 |>.exists
    exact hx.not_neg hx'

/-- If `f` is a local diffeomorphism at `x₀`, of class at least `C¹`, and `x₀` is a limit of
points at which `f` preserves orientation, then `f` preserves orientation at `x₀`. -/
theorem Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {x₀ : M} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hf : IsLocalDiffeomorphAt I I' n f x₀)
    (hx₀ : x₀ ∈ closure {x | o.PreservesAt o' f x}) : o.PreservesAt o' f x₀ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  refine Orientation.preservesAt_of_mem_closure (hf.contMDiffAt.of_le hn) ?_ hx₀
  exact (hf.mfderivToContinuousLinearEquiv hn0).bijective

end Manifold
