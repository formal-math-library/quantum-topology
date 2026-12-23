/-
Frames of the tangent bundle and diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Frames and diffeomorphisms

A diffeomorphism carries a frame of the tangent bundle of its source to a frame of the tangent
bundle of its target, and positive frames to positive frames when it preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {ι : Type*}

/-- The image of a family `e` of vector fields under the diffeomorphism `Φ`: the value of the
`i`-th field at `Φ x` is the image of `e i x` under the differential of `Φ` at `x`. -/
def pushFrame (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (e : ι → (x : M) → TangentSpace I x) :
    ι → (y : M') → TangentSpace I' y :=
  fun i y => (mfderiv I I' Φ (Φ.symm y) (e i (Φ.symm y)) : E')

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- The image of a family of vector fields at the image of a point. -/
theorem pushFrame_apply (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (e : ι → (x : M) → TangentSpace I x) (i : ι)
    (x : M) : pushFrame Φ e i (Φ x) = (mfderiv I I' Φ x (e i x) : E') :=
  congrArg (fun z => (mfderiv I I' Φ z (e i z) : E')) (Φ.symm_apply_apply x)

/-- The image of a smooth vector field under a diffeomorphism is smooth. -/
theorem contMDiff_pushFrame (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (e : ι → (x : M) → TangentSpace I x) (i : ι)
    (he : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, e i x⟩ : TangentBundle I M))) :
    ContMDiff I' (I'.prod 𝓘(ℝ, E')) ∞
      (fun y => (⟨y, pushFrame Φ e i y⟩ : TangentBundle I' M')) := by
  have h1 : ContMDiff I.tangent I'.tangent ∞ (tangentMap I I' Φ) :=
    Φ.contMDiff.contMDiff_tangentMap le_rfl
  have h2 := h1.comp (he.comp Φ.symm.contMDiff)
  refine h2.congr fun y => ?_
  exact congrArg (fun z => (⟨z, pushFrame Φ e i y⟩ : TangentBundle I' M'))
    (Φ.apply_symm_apply y).symm

/-- The image of a smooth frame of the tangent bundle under a diffeomorphism is a smooth frame:
the differential of a diffeomorphism is a linear isomorphism at every point. -/
theorem isLocalFrameOn_pushFrame (Φ : M ≃ₘ^∞⟮I, I'⟯ M') {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) : IsLocalFrameOn I' E' ∞ (pushFrame Φ e) univ where
  linearIndependent {y} _ := by
    obtain ⟨x, rfl⟩ := Φ.surjective y
    let A : TangentSpace I x ≃L[ℝ] TangentSpace I' (Φ x) :=
      Φ.mfderivToContinuousLinearEquiv (by simp) x
    have h := (he.linearIndependent (mem_univ x)).map'
      (A : TangentSpace I x →ₗ[ℝ] TangentSpace I' (Φ x)) (LinearMap.ker_eq_bot.2 A.injective)
    have h2 : (fun i => pushFrame Φ e i (Φ x)) =
        (A : TangentSpace I x →ₗ[ℝ] TangentSpace I' (Φ x)) ∘ (e · x) := by
      funext i
      exact pushFrame_apply Φ e i x
    show LinearIndependent ℝ (fun i => pushFrame Φ e i (Φ x))
    rw [h2]
    exact h
  generating {y} _ := by
    obtain ⟨x, rfl⟩ := Φ.surjective y
    let A : TangentSpace I x ≃L[ℝ] TangentSpace I' (Φ x) :=
      Φ.mfderivToContinuousLinearEquiv (by simp) x
    have h2 : range (fun i => pushFrame Φ e i (Φ x)) =
        (A : TangentSpace I x →ₗ[ℝ] TangentSpace I' (Φ x)) '' range (e · x) := by
      rw [← range_comp]
      congr 1
      funext i
      exact pushFrame_apply Φ e i x
    show ⊤ ≤ Submodule.span ℝ (range fun i => pushFrame Φ e i (Φ x))
    rw [h2, Submodule.span_image, top_le_iff.1 (he.generating (mem_univ x)), Submodule.map_top,
      LinearMap.range_eq_top.2 A.surjective]
  contMDiffOn i :=
    (contMDiff_pushFrame Φ e i (contMDiffOn_univ.1 (he.contMDiffOn i))).contMDiffOn

/-- A diffeomorphism which preserves orientation carries a positive frame to a positive frame:
if the basis of the frame `e` at every point has the orientation of `M`, the basis of the image
frame at every point has the orientation of `M'`. -/
theorem orientation_pushFrame {n : ℕ} (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n)
    {o : Orientation I M} {o' : Orientation I' M'} (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hΦ : o.Preserves o' Φ) {e : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I' E' ∞ (pushFrame Φ e) univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex (finCongr hn.symm)).orientation =
      o.toFun x) (y : M') :
    ((he'.toBasisAt (mem_univ y)).reindex (finCongr hn'.symm)).orientation = o'.toFun y := by
  obtain ⟨x, rfl⟩ := Φ.surjective y
  obtain ⟨A, hA, hAo⟩ := hΦ x
  show ((he'.toBasisAt (mem_univ (Φ x))).reindex (finCongr hn'.symm)).orientation =
    o'.toFun (Φ x)
  rw [← hAo, ← ho x]
  refine ((reindex_map_orientation_eq_iff hn hn' _ (he.toBasisAt (mem_univ x))
    (he'.toBasisAt (mem_univ (Φ x))) A).2 ?_).symm
  have h2 : (fun i => A (he.toBasisAt (mem_univ x) i)) = he'.toBasisAt (mem_univ (Φ x)) := by
    funext i
    rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, hA]
    exact (pushFrame_apply Φ e i x).symm
  rw [h2, Basis.det_self]
  exact zero_lt_one

end Manifold
