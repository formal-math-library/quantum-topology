/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.SkeinTrivial
import Canon.Lemmas.Skein.Wall.ParamDiffeo
import Canon.Skein.VerticalArc

/-!
# The image of a vertical band under a diffeomorphism of the surface

Let `φ` be a diffeomorphism of a surface `S` without boundary.  The thickened map
`(x, t) ↦ (φ x, t)` carries the vertical band over a closed curve `γ`, with heights `h` and
half-width `r`, to the vertical band over `φ ∘ γ` with the same heights and half-width.  So the
band over `φ ∘ γ` parametrises a boundary tangle when the band over `γ` does, and when `φ`
preserves the orientation and is isotopic to the identity through homeomorphisms, the two
vertical knots have the same class in the skein algebra of stated tangles.

## Main statements

* `Skein.IsTangleParam.verticalBand_comp_diffeomorph`: the band over `φ ∘ γ` parametrises a
  boundary tangle.
* `Skein.CoarseStatedSkein.mk_ofParam_verticalBand_comp_eq`: the class of the vertical knot over
  `φ ∘ γ` is the class of the vertical knot over `γ`.
* `Skein.CoarseStatedSkein.exists_isVerticalKnot_comp_eq`: the band over `φ ∘ γ` parametrises a
  vertical knot over `φ ∘ γ` with the class of the vertical knot over `γ`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Let `φ` be a diffeomorphism of a manifold `S` without boundary.  If the vertical band over
the closed curve `γ`, with heights `h` and half-width `r`, alone parametrises a boundary tangle
of the thickening of `S`, then so does the vertical band over `φ ∘ γ` with the same heights and
half-width. -/
theorem IsTangleParam.verticalBand_comp_diffeomorph [BoundarylessManifold I S] {X : Set S}
    {γ : ℝ → S} {h : ℝ → ℝ} {r : ℝ}
    (hp : IsTangleParam I X (fun _ : Fin 1 => verticalBand γ h r) (fun j : Fin 0 => j.elim0))
    (φ : S ≃ₘ^∞⟮I, I⟯ S) :
    IsTangleParam I X (fun _ : Fin 1 => verticalBand (φ ∘ γ) h r)
      (fun j : Fin 0 => j.elim0) := by
  have h1 := hp.comp_diffeomorph (φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)) fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty _)
  have h2 : (fun (j : Fin 0) (q : ℝ × ℝ) =>
      (φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)) ((j.elim0 : ℝ × ℝ → S × ℝ) q)) =
      fun j : Fin 0 => j.elim0 := funext fun j => j.elim0
  rw [h2] at h1
  exact h1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **The vertical knot over the image of a curve under a diffeomorphism isotopic to the
identity has the class of the vertical knot over the curve.**  Let `φ` be an
orientation-preserving diffeomorphism of an oriented surface `S` without boundary which is
isotopic to the identity through homeomorphisms, and let `K` be a stated tangle swept out by
the vertical band over the closed curve `γ`, with heights `h` and half-width `r`.  Then every
stated tangle of a parametrisation by the vertical band over `φ ∘ γ`, with the same heights
and half-width, has the class of `K` in the skein algebra of stated tangles. -/
theorem CoarseStatedSkein.mk_ofParam_verticalBand_comp_eq [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o.Preserves o φ)
    (hφ : (Homeomorph.refl S).IsotopicB φ.toHomeomorph) {γ : ℝ → S} {h : ℝ → ℝ} {r : ℝ}
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ h r))
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun _ : Fin 1 => verticalBand (φ ∘ γ) h r) (fun j : Fin 0 => j.elim0))
    (σ : Fin 0 → Bool → ℤˣ) :
    CoarseStatedSkein.mk o R A (StatedTangle.ofParam hp' σ) = CoarseStatedSkein.mk o R A K := by
  refine CoarseStatedSkein.mk_eq_mk_of_image_of_isotopicB o R A φ ho hφ ?_
  have h1 : arcBandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → S × ℝ)) = ∅ := by
    simp [arcBandSet]
  have h2 : bandSet (fun _ : Fin 1 => verticalBand (φ ∘ γ) h r) =
      Prod.map φ id '' bandSet (fun _ : Fin 1 => verticalBand γ h r) :=
    TangleStack.bandSet_comp (Prod.map φ id) fun _ : Fin 1 => verticalBand γ h r
  rw [hK, ← h2]
  show bandSystemSet _ _ = _
  rw [bandSystemSet, h1, union_empty]

/-- **The image of a vertical knot under a diffeomorphism isotopic to the identity.**  Let `φ`
be an orientation-preserving diffeomorphism of an oriented surface `S` without boundary which
is isotopic to the identity through homeomorphisms, and let `K` be a vertical knot over the
closed curve `γ`, swept out by the vertical band over `γ` with heights `h` and half-width `r`.
Then the vertical band over `φ ∘ γ` with the same heights and half-width parametrises a
vertical knot over `φ ∘ γ` which has the class of `K` in the skein algebra of stated
tangles. -/
theorem CoarseStatedSkein.exists_isVerticalKnot_comp_eq [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o.Preserves o φ)
    (hφ : (Homeomorph.refl S).IsotopicB φ.toHomeomorph) {γ : ℝ → S} {h : ℝ → ℝ} {r : ℝ}
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun _ : Fin 1 => verticalBand γ h r) (fun j : Fin 0 => j.elim0))
    (hK : K.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ h r)) :
    ∃ hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
        (fun _ : Fin 1 => verticalBand (φ ∘ γ) h r) (fun j : Fin 0 => j.elim0),
      (StatedTangle.ofParam hp' fun j : Fin 0 => j.elim0 :
        StatedSurfaceTangle (𝓡∂ 2) S).IsVerticalKnot (φ ∘ γ) ∧
      CoarseStatedSkein.mk o R A (StatedTangle.ofParam hp' fun j : Fin 0 => j.elim0) =
        CoarseStatedSkein.mk o R A K := by
  have hp' := hp.verticalBand_comp_diffeomorph φ
  refine ⟨hp', ⟨h, r, hp', ?_, fun l => ?_⟩,
    CoarseStatedSkein.mk_ofParam_verticalBand_comp_eq o R A φ ho hφ hK hp' _⟩
  · show bandSystemSet _ _ = _
    simp [bandSystemSet, arcBandSet]
  · show bandEnds _ _ l = ∅
    simp [bandEnds]

end Skein
