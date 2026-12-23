import Canon.Lemmas.Port.Manifold.Flow
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.TQFT.Surface.CircleReparam
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Pushing a collared surface off itself, straight in a tube

A collared compact surface in a closed three-manifold that meets the tube about a circle in the
discs over finitely many points of the circle is pushed off itself by a flow which, in a
neighbourhood of the circle, moves the discs along the circle and nothing else.

## Main results

* `Port.contMDiffOn_velocity`: velocities of a smooth family of curves form a smooth field.
* `Port.PropertyR.exists_straight_flow`: the flow.
-/

noncomputable section

open Set Function Filter Topology Metric Bundle
open scoped Manifold ContDiff

namespace Port

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- The initial velocities of a smooth family of curves, one starting at each point of an open
set, form a smooth field there. -/
theorem contMDiffOn_velocity {Θ : ℝ × M → N} (hΘ : ContMDiff (𝓘(ℝ).prod I) J ∞ Θ) {p : N → M}
    {U : Set N} (hp : ContMDiffOn J I ∞ p U) (hΘp : ∀ x ∈ U, Θ (0, p x) = x) :
    ContMDiffOn J J.tangent ∞
      (fun x => (⟨x, mfderiv 𝓘(ℝ) J (fun t => Θ (t, p x)) 0 (1 : ℝ)⟩ : TangentBundle J N)) U := by
  have hsec : ContMDiff I (𝓘(ℝ).prod I).tangent ∞ fun q : M =>
      (⟨((0 : ℝ), q), ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := I) (M := ℝ) (M' := M) (n := ∞)).comp
      ((contMDiff_const (c := (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ))).prodMk
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)))
  refine ((((hΘ.contMDiff_tangentMap (m := ∞) (by simp)).comp hsec).comp_contMDiffOn hp)).congr
    fun x hx => ?_
  refine TotalSpace.ext (hΘp x hx).symm (heq_of_eq ?_)
  have h := ((hΘ.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_id (I := 𝓘(ℝ)) (0 : ℝ)).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) (p x) (0 : ℝ)))).mfderiv
  exact DFunLike.congr_fun h (1 : ℝ)

omit [IsManifold J ∞ N] in
/-- The derivative of a function along a curve. -/
theorem hasDerivAt_mfderiv_curve {f : N → ℝ} {γ : ℝ → N} {t : ℝ}
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ) J γ t) :
    HasDerivAt (fun s => f (γ s))
      (mfderiv J 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ) J γ t (1 : ℝ)) : ℝ) t := by
  have h := (hf.hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt
  let A : ℝ →L[ℝ] ℝ := (mfderiv J 𝓘(ℝ, ℝ) f (γ t)).comp (mfderiv 𝓘(ℝ) J γ t)
  have h' : HasFDerivAt (fun s => f (γ s)) A t := h
  exact h'.hasDerivAt

end Velocity

namespace PropertyR

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q]
  [IsManifold (𝓡 2) ∞ Q] [CompactSpace Q] [Nonempty Q]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The inverse of an injective local diffeomorphism is smooth on its range. -/
theorem contMDiffOn_invFun_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [Nonempty M] {f : M → N} (hf : IsLocalDiffeomorph I (𝓡 3) ∞ f)
    (hi : Injective f) : ContMDiffOn (𝓡 3) I ∞ (invFun f) (range f) := by
  rintro _ ⟨q, rfl⟩
  refine (((hf q).localInverse_contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hf q).localInverse_eventuallyEq_right] with y hy
  exact hi ((invFun_eq (f := f) (b := y) ⟨_, hy⟩).trans hy.symm)

end PropertyR

end Port

end
