/-
Orientation-preserving maps between manifolds over one model: identity, composition, inverse.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Orientation-preserving maps: identity, composition, inverse

`Manifold.Orientation.Preserves` is stated for maps between manifolds over two models, with a
reindexing of orientations between the two dimensions.  For manifolds over one model the
reindexing does nothing (`Manifold.Orientation.preserves_iff`); from this form we prove that
the identity preserves orientation, that a composite of differentiable orientation-preserving
maps does, and that the inverse of a differentiable bijection does when the inverse is
differentiable.
-/

open scoped Manifold Topology ContDiff
open Module

namespace Manifold

/-- Transporting an orientation of a vector space along a composite of linear equivalences is
transporting it along each in turn. -/
theorem Orientation.map_trans_apply {ι V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃]
    (A : V₁ ≃ₗ[ℝ] V₂) (B : V₂ ≃ₗ[ℝ] V₃) (x : _root_.Orientation ℝ V₁ ι) :
    _root_.Orientation.map ι (A.trans B) x =
      _root_.Orientation.map ι B (_root_.Orientation.map ι A x) := by
  induction x using Module.Ray.ind with
  | h v hv => rfl

/-- Reindexing an orientation along the identification of `Fin n` with itself does nothing. -/
theorem Orientation.reindex_finCongr_self {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (h : n = n) (x : _root_.Orientation ℝ V (Fin n)) :
    _root_.Orientation.reindex ℝ V (finCongr h) x = x := by
  rw [finCongr_refl, _root_.Orientation.reindex_refl]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I 1 M'']

/-- For manifolds over one model, a map preserves orientation exactly when at every point its
differential is a linear isomorphism of tangent spaces carrying the orientation at the point to
the orientation at its image: the reindexing in `Orientation.Preserves` does nothing. -/
theorem Orientation.preserves_iff (o : Orientation I M) (o' : Orientation I M') (f : M → M') :
    o.Preserves o' f ↔ ∀ x : M, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x),
      (∀ v, A v = mfderiv I I f x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x) = o'.toFun (f x) := by
  refine forall_congr' fun x => exists_congr fun A => and_congr Iff.rfl ?_
  constructor
  · intro h
    exact (Orientation.reindex_finCongr_self _ _).symm.trans h
  · intro h
    exact (Orientation.reindex_finCongr_self _ _).trans h

/-- The identity map preserves any orientation. -/
theorem Orientation.Preserves.id (o : Orientation I M) : o.Preserves o id := by
  rw [Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · rw [mfderiv_id]
    rfl
  · rw [_root_.Orientation.map_refl]
    rfl

/-- A composite of differentiable orientation-preserving maps preserves orientation. -/
theorem Orientation.Preserves.comp {o : Orientation I M} {o' : Orientation I M'}
    {o'' : Orientation I M''} {f : M' → M''} {g : M → M'}
    (hf : o'.Preserves o'' f) (hg : o.Preserves o' g)
    (hfd : MDifferentiable I I f) (hgd : MDifferentiable I I g) :
    o.Preserves o'' (f ∘ g) := by
  rw [Orientation.preserves_iff] at hf hg ⊢
  intro x
  obtain ⟨A, hA, hAo⟩ := hg x
  obtain ⟨B, hB, hBo⟩ := hf (g x)
  refine ⟨A.trans B, fun v => ?_, ?_⟩
  · rw [mfderiv_comp x (hfd (g x)) (hgd x)]
    simp [hA, hB]
  · rw [Orientation.map_trans_apply, hAo, hBo]
    rfl

/-- The inverse of a differentiable orientation-preserving bijection preserves orientation,
provided the inverse is differentiable. -/
theorem Orientation.Preserves.of_inverse {o : Orientation I M} {o' : Orientation I M'}
    {f : M → M'} {g : M' → M} (hf : o.Preserves o' f)
    (hfg : ∀ y, f (g y) = y)
    (hfd : MDifferentiable I I f) (hgd : MDifferentiable I I g) :
    o'.Preserves o g := by
  rw [Orientation.preserves_iff] at hf ⊢
  intro y
  obtain ⟨A, hA, hAo⟩ := hf (g y)
  have hcomp : ∀ v : TangentSpace I y, A (mfderiv I I g y v) = v := by
    intro v
    have h1 : mfderiv I I (f ∘ g) y = (mfderiv I I f (g y)).comp (mfderiv I I g y) :=
      mfderiv_comp y (hfd (g y)) (hgd y)
    have h2 : f ∘ g = _root_.id := funext hfg
    rw [h2, mfderiv_id] at h1
    have h3 := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I (f (g y)) => L v) h1
    rw [hA]
    exact h3.symm
  have h4 : (o'.toFun (f (g y)) : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o'.toFun y := by
    have φ : ∀ z z' : M', z = z' →
        (o'.toFun z : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o'.toFun z' := by
      rintro z _ rfl
      rfl
    exact φ _ _ (hfg y)
  refine ⟨A.symm, fun v => ?_, ?_⟩
  · exact (LinearEquiv.symm_apply_eq A).mpr (hcomp v).symm
  · have h5 : _root_.Orientation.map (Fin (finrank ℝ E)) A.symm (o'.toFun (f (g y))) =
        o.toFun (g y) := by
      rw [← hAo, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
    exact (congrArg (_root_.Orientation.map (Fin (finrank ℝ E)) A.symm) h4).symm.trans h5

end Manifold
