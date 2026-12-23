/-
Orientation-preserving diffeomorphisms: inverses, composites, reversed orientations, and
invertible linear maps of a model vector space.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Orientation-preserving diffeomorphisms

Facts about `Manifold.Orientation.Preserves` for diffeomorphisms, stated for manifolds over
arbitrary models.

* `Manifold.Orientation.Preserves.diffeomorph_symm`: the inverse of an orientation-preserving
  diffeomorphism preserves orientation.
* `Manifold.Orientation.Preserves.diffeomorph_trans`: so does a composite.
* `Manifold.Orientation.preserves_neg_neg_iff`: reversing both orientations changes nothing.
* `Manifold.Orientation.preserves_ofModel_continuousLinearEquiv`: an invertible linear map of a
  finite-dimensional space carries a constant orientation to its image.
* `Manifold.Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero`: in dimension zero a map
  preserves orientation at a point only if the signs at the point and at its image agree.
* `Manifold.Orientation.preservesAt_of_finrank_eq_zero`: conversely, in dimension zero every map
  preserves orientation at a point where the signs agree.
* `Manifold.Orientation.exists_linearEquiv_map_eq`: in positive dimension any two orientations of
  a vector space are exchanged by an invertible linear map.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The identity diffeomorphism preserves every orientation. -/
theorem Orientation.preserves_diffeomorph_refl (o : Orientation I M) :
    o.Preserves o (Diffeomorph.refl I M ∞) :=
  fun x => o.preservesAt_id x

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem Orientation.Preserves.diffeomorph_symm {o : Orientation I M} {o' : Orientation I' M'}
    {f : M ≃ₘ^∞⟮I, I'⟯ M'} (hf : o.Preserves o' f) : o'.Preserves o f.symm := by
  intro y
  have hid : o.PreservesAt o (f.symm ∘ f) (f.symm y) := by
    have h : (f.symm ∘ f : M → M) = _root_.id := funext fun x => f.symm_apply_apply x
    rw [h]
    exact o.preservesAt_id _
  have key := Orientation.PreservesAt.of_comp_right (hf (f.symm y)) hid
    (f.symm.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)
  rwa [f.apply_symm_apply] at key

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

/-- A composite of orientation-preserving diffeomorphisms preserves orientation. -/
theorem Orientation.Preserves.diffeomorph_trans {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} {f : M ≃ₘ^∞⟮I, I'⟯ M'} {g : M' ≃ₘ^∞⟮I', I''⟯ M''}
    (hf : o.Preserves o' f) (hg : o'.Preserves o'' g) : o.Preserves o'' (f.trans g) := by
  intro x
  rw [Diffeomorph.coe_trans]
  exact Orientation.PreservesAt.comp (hg (f x)) (hf x) (g.mdifferentiable (by simp) _)
    (f.mdifferentiable (by simp) _)

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Transport of a reversed orientation of a vector space along a linear isomorphism, followed
by a change of index type, is the reverse of the transport. -/
theorem Orientation.reindex_map_neg {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {n m : ℕ} (h : n = m) (A : V₁ ≃ₗ[ℝ] V₂)
    (w : _root_.Orientation ℝ V₁ (Fin n)) :
    _root_.Orientation.reindex ℝ V₂ (finCongr h) (_root_.Orientation.map (Fin n) A (-w)) =
      -_root_.Orientation.reindex ℝ V₂ (finCongr h) (_root_.Orientation.map (Fin n) A w) := by
  rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg]

/-- A map preserves a pair of orientations at a point exactly when it preserves the pair of
reversed orientations there. -/
theorem Orientation.preservesAt_neg_neg_iff {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} : (-o).PreservesAt (-o') f x ↔ o.PreservesAt o' f x := by
  refine exists_congr fun A => and_congr Iff.rfl ?_
  have key := Orientation.reindex_map_neg A.finrank_eq A (o.toFun x)
  constructor
  · intro h
    exact neg_injective (key.symm.trans h)
  · intro h
    exact key.trans (congrArg Neg.neg h)

/-- A map preserves a pair of orientations exactly when it preserves the pair of reversed
orientations. -/
theorem Orientation.preserves_neg_neg_iff {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} : (-o).Preserves (-o') f ↔ o.Preserves o' f :=
  forall_congr' fun _ => Orientation.preservesAt_neg_neg_iff

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- On manifolds of dimension zero an orientation is a sign at each point, and a map can preserve
orientation at a point only if the sign there equals the sign at the image: the zero space has no
linear map that exchanges its two orientations. -/
theorem Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero (h0 : finrank ℝ E = 0)
    {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {x : M}
    (hf : o.PreservesAt o' f x) :
    (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x) = o'.toFun (f x) := by
  obtain ⟨A, -, hA⟩ := hf
  have hE : IsEmpty (Fin (finrank ℝ E)) := by
    rw [h0]
    infer_instance
  have h1 : _root_.Orientation.map (Fin (finrank ℝ E)) (show E ≃ₗ[ℝ] E from A)
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x) = o'.toFun (f x) :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hA
  exact (_root_.Orientation.map_of_isEmpty _ _ (show E ≃ₗ[ℝ] E from A)).symm.trans h1

/-- On manifolds of dimension zero every map preserves orientation at each point where the sign
equals the sign at the image: the differential is the identity of the zero space. -/
theorem Orientation.preservesAt_of_finrank_eq_zero [FiniteDimensional ℝ E] (h0 : finrank ℝ E = 0)
    {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {x : M}
    (h : (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x) = o'.toFun (f x)) :
    o.PreservesAt o' f x := by
  have hE : ∀ v : E, v = 0 := _root_.finrank_zero_iff_forall_zero.1 h0
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · exact (hE _).trans (hE _).symm
  · refine Eq.trans ?_ h
    refine (Orientation.reindex_finCongr_self _ _).trans ?_
    exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible continuous linear map `A` of a normed space carries the constant orientation `w`
of that space to the constant orientation `A w`. -/
theorem Orientation.preserves_ofModel_continuousLinearEquiv (A : E ≃L[ℝ] E)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) w).Preserves
      (Orientation.ofModel 𝓘(ℝ, E) (_root_.Orientation.map (Fin (finrank ℝ E)) A.toLinearEquiv w))
      A := by
  intro x
  refine ⟨A.toLinearEquiv, fun v => ?_, Orientation.reindex_finCongr_self _ _⟩
  rw [mfderiv_eq_fderiv, A.fderiv]
  rfl

/-- On a normed space of dimension zero, a map that carries a constant orientation to a constant
orientation at some point forces the two to be equal: the zero space has no linear map that
exchanges its two orientations. -/
theorem Orientation.eq_of_preservesAt_ofModel_of_finrank_eq_zero
    (h0 : finrank ℝ E = 0) {w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {f : E → E} {x : E}
    (hf : (Orientation.ofModel 𝓘(ℝ, E) w).PreservesAt (Orientation.ofModel 𝓘(ℝ, E) w') f x) :
    w = w' :=
  Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero h0 hf

/-- Any two orientations of a real vector space of positive finite dimension are exchanged by an
invertible linear map. -/
theorem Orientation.exists_linearEquiv_map_eq [FiniteDimensional ℝ E] (h0 : 0 < finrank ℝ E)
    (w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ A : E ≃ₗ[ℝ] E, _root_.Orientation.map (Fin (finrank ℝ E)) A w = w' := by
  have hne : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 h0
  have hc : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  refine ⟨(w.someBasis hc).equiv (w'.someBasis hc) (Equiv.refl _), ?_⟩
  have h1 := (Module.Basis.orientation_map (w.someBasis hc)
    ((w.someBasis hc).equiv (w'.someBasis hc) (Equiv.refl _))).symm
  rw [w.someBasis_orientation hc] at h1
  rw [h1, Module.Basis.map_equiv]
  simp [w'.someBasis_orientation hc]

end Manifold
