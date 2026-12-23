/-
Embeddings of open parts of a half-space, recognised by coordinates.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Embeddings with smooth coordinates

A smooth map of an open part of a half-space into a manifold is an embedding if its image is open
and carries smooth functions that are the coordinates of the half-space.

## Main results

* `Manifold.isLocalDiffeomorph_of_coordinates`: the criterion.
-/

open Set Function
open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ} [NeZero n] {N : TopologicalSpace.Opens (EuclideanHalfSpace n)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

/-- A smooth map of an open subset of the half-space with open image on which the coordinates of the
half-space are smooth is an embedding. -/
theorem isLocalDiffeomorph_of_coordinates {f : N → P} (hf : ContMDiff (𝓡∂ n) I ∞ f)
    (ho : IsOpen (range f)) {g : P → EuclideanSpace ℝ (Fin n)}
    (hg : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g (range f)) (hgf : ∀ w, g (f w) = w.1.1) :
    IsLocalDiffeomorph (𝓡∂ n) I ∞ f ∧ Injective f := by
  have hinj : Injective f := fun v w h =>
    Subtype.ext (Subtype.ext ((hgf v).symm.trans ((congrArg g h).trans (hgf w))))
  let U : TopologicalSpace.Opens P := ⟨range f, ho⟩
  let r : U → N := fun y => y.2.choose
  have hr : ∀ y : U, f (r y) = y := fun y => y.2.choose_spec
  have hr' : ∀ y : U, (r y).1 = (𝓡∂ n).symm (g y) := fun y => by
    have h : g y = (r y).1.1 := (congrArg g (hr y)).symm.trans (hgf _)
    rw [h]
    exact ((𝓡∂ n).left_inv _).symm
  have hrs : ContMDiff I (𝓡∂ n) ∞ r := by
    refine (ContMDiff.subtypeVal_comp_iff N _).1 ?_
    have h1 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ fun y : U => g y := fun y =>
      ((hg y.1 y.2).contMDiffAt (ho.mem_nhds y.2)).comp y (contMDiff_subtype_val y)
    refine (HalfSpace.contMDiff_symm_comp h1 fun y => ?_).congr hr'
    rw [← hr y, hgf]
    exact (r y).1.2
  let d : N ≃ₘ^∞⟮𝓡∂ n, I⟯ U :=
    { toFun := fun w => ⟨f w, mem_range_self w⟩
      invFun := r
      left_inv := fun w => hinj (hr _)
      right_inv := fun y => Subtype.ext (hr y)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).1 hf
      contMDiff_invFun := hrs }
  exact ⟨fun w => (d.isLocalDiffeomorph w).comp _ _ (isLocalDiffeomorph_subtype_val U (d w)), hinj⟩

end Manifold
