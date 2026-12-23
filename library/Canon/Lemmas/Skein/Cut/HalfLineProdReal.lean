/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.Skein.Cut.WallCut

/-!
# A cut map in the product model is a cut of the half-plane copies

The cut of an oriented surface along a wall curve (`Skein.IsWallCut`) is defined for surfaces
charted over the half-plane `EuclideanHalfSpace 2`.  A product such as the strip `[0, 1] × ℝ` is
charted over `[0, ∞) × ℝ`, the product of the models of its factors.  This file carries a map
with the properties of a cut map, read for the product model, over to the same surfaces charted
over the half-plane (`Manifold.HalfLineProdRealOverHalfSpace`).

## Main statements

* `Skein.IsWallCurve.image_diffeomorph`: a diffeomorphism maps a wall curve onto a wall curve.
* `Skein.isCutMap_diffeomorph_comp`: a map of surfaces over any model with the properties of a
  cut map, followed and preceded by diffeomorphisms onto surfaces charted over the half-plane, is
  a cut map with the image wall.
* `Skein.isWallCut_halfLineProdRealOverHalfSpace`: a map of oriented surfaces charted over
  `[0, ∞) × ℝ` with the properties of a cut map along a wall curve which preserves the
  orientations cuts the half-plane copy of the surface along the image of the wall curve into
  the half-plane copy of the cut surface.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace Skein

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A diffeomorphism maps a wall curve onto a wall curve: the image is closed and misses the
boundary, and the local defining functions are those of the curve, composed with the inverse
diffeomorphism. -/
theorem IsWallCurve.image_diffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*}
    [TopologicalSpace S'] [ChartedSpace H' S'] (Φ : S ≃ₘ^∞⟮I, I'⟯ S') {W : Set S}
    (hW : IsWallCurve I W) : IsWallCurve I' (Φ '' W) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hcl, hdisj, hloc⟩ := hW
  refine ⟨Φ.toHomeomorph.isClosed_image.2 hcl, ?_, ?_⟩
  · rw [← Φ.image_boundary hn]
    exact (disjoint_image_iff Φ.injective).2 hdisj
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, hU, φ, hφ, hWU, hd⟩ := hloc x hx
    have hmem : ∀ z : S', z ∈ Φ '' W ↔ Φ.symm z ∈ W := by
      intro z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [Φ.symm_apply_apply]
      · intro hz
        exact ⟨Φ.symm z, hz, Φ.apply_symm_apply z⟩
    refine ⟨Φ.symm ⁻¹' U, ?_, φ ∘ Φ.symm, ?_, ?_, ?_⟩
    · refine Φ.symm.continuous.continuousAt.preimage_mem_nhds ?_
      rwa [Φ.symm_apply_apply]
    · exact hφ.comp Φ.symm.contMDiff.contMDiffOn fun z hz => hz
    · ext z
      constructor
      · rintro ⟨hzW, hzU⟩
        have hz : Φ.symm z ∈ {z ∈ U | φ z = 0} := hWU ▸ ⟨(hmem z).1 hzW, hzU⟩
        exact ⟨hzU, hz.2⟩
      · rintro ⟨hzU, hz0⟩
        have hz : Φ.symm z ∈ W ∩ U := by
          rw [hWU]
          exact ⟨hzU, hz0⟩
        exact ⟨(hmem z).2 hz.1, hzU⟩
    · rintro z ⟨hzW, hzU⟩
      have hne := hd (Φ.symm z) ⟨(hmem z).1 hzW, hzU⟩
      have hφd : MDifferentiableAt I 𝓘(ℝ) φ (Φ.symm z) := by
        by_contra h
        exact hne (mfderiv_zero_of_not_mdifferentiableAt h)
      have hcomp : mfderiv I' 𝓘(ℝ) (φ ∘ Φ.symm) z =
          (mfderiv I 𝓘(ℝ) φ (Φ.symm z)).comp (mfderiv I' I Φ.symm z) :=
        mfderiv_comp z hφd (Φ.symm.mdifferentiable hn z)
      intro h0
      refine hne (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨u, rfl⟩ := (Φ.symm.mfderivToContinuousLinearEquiv hn z).surjective v
      have h1 : mfderiv I' 𝓘(ℝ) (φ ∘ Φ.symm) z u = 0 := by
        rw [h0]
        rfl
      rw [hcomp] at h1
      exact h1

variable {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] {S₁' S' : Type*}
  [TopologicalSpace S₁'] [ChartedSpace (EuclideanHalfSpace 2) S₁'] [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S']

/-- A map `j : S₁ → S` of surfaces charted over any model which has the properties of a cut map
with the closed wall `W`, read for that model, gives a cut map of surfaces charted over the
half-plane when it is preceded by the inverse of a diffeomorphism `Φ₁` of `S₁` and followed by
a diffeomorphism `Φ` of `S`; the wall is the image of `W`. -/
theorem isCutMap_diffeomorph_comp (Φ₁ : S₁ ≃ₘ^∞⟮I, 𝓡∂ 2⟯ S₁') (Φ : S ≃ₘ^∞⟮I, 𝓡∂ 2⟯ S')
    {j : S₁ → S} {W : Set S} (hsm : ContMDiff I I ∞ j)
    (hinj : ∀ x, Function.Injective (mfderiv I I j x)) (hsurj : Function.Surjective j)
    (hcl : IsClosedMap j) (hW : IsClosed W)
    (hwall : ∀ x, j x ∈ W ↔ x ∈ I.boundary S₁ ∧ j x ∉ I.boundary S)
    (hbd : ∀ x, j x ∈ I.boundary S → x ∈ I.boundary S₁)
    (heq : ∀ x y, j x = j y → x = y ∨ j x ∈ W)
    (hfib : ∀ x y z, j x = j y → j y = j z → x = y ∨ y = z ∨ x = z)
    (hcomp : ∀ x y, j x = j y → y ∈ connectedComponentIn (I.boundary S₁) x → x = y) :
    IsCutMap (fun x => Φ (j (Φ₁.symm x))) (Φ '' W) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hb₁ : ∀ x : S₁', x ∈ (𝓡∂ 2).boundary S₁' ↔ Φ₁.symm x ∈ I.boundary S₁ := by
    intro x
    rw [← Φ₁.symm.preimage_boundary hn]
    rfl
  have hb : ∀ y : S, Φ y ∈ (𝓡∂ 2).boundary S' ↔ y ∈ I.boundary S := by
    intro y
    rw [← Φ.preimage_boundary hn]
    rfl
  have hmemW : ∀ y : S, Φ y ∈ Φ '' W ↔ y ∈ W := fun y => Φ.injective.mem_set_image
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Φ.contMDiff.comp (hsm.comp Φ₁.symm.contMDiff)
  · intro x
    have h1 : MDifferentiableAt (𝓡∂ 2) I Φ₁.symm x := Φ₁.symm.mdifferentiable hn x
    have h2 : MDifferentiableAt I I j (Φ₁.symm x) := hsm.mdifferentiable hn _
    have h3 : MDifferentiableAt I (𝓡∂ 2) Φ (j (Φ₁.symm x)) := Φ.mdifferentiable hn _
    have e1 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => Φ (j (Φ₁.symm x))) x =
        (mfderiv I (𝓡∂ 2) Φ (j (Φ₁.symm x))).comp
          ((mfderiv I I j (Φ₁.symm x)).comp (mfderiv (𝓡∂ 2) I Φ₁.symm x)) := by
      rw [← mfderiv_comp x h2 h1]
      exact mfderiv_comp x h3 (h2.comp x h1)
    rw [e1]
    exact (Φ.mfderivToContinuousLinearEquiv hn _).injective.comp
      ((hinj _).comp (Φ₁.symm.mfderivToContinuousLinearEquiv hn x).injective)
  · intro y
    obtain ⟨x, hx⟩ := hsurj (Φ.symm y)
    refine ⟨Φ₁ x, ?_⟩
    simp only [Φ₁.symm_apply_apply, hx, Φ.apply_symm_apply]
  · exact Φ.toHomeomorph.isClosedMap.comp (hcl.comp Φ₁.symm.toHomeomorph.isClosedMap)
  · exact Φ.toHomeomorph.isClosed_image.2 hW
  · intro x
    rw [hmemW, hwall, hb₁, hb]
  · intro x hx
    rw [hb] at hx
    rw [hb₁]
    exact hbd _ hx
  · intro x y hxy
    rcases heq _ _ (Φ.injective hxy) with h | h
    · exact Or.inl (Φ₁.symm.injective h)
    · exact Or.inr ((hmemW _).2 h)
  · intro x y z hxy hyz
    rcases hfib _ _ _ (Φ.injective hxy) (Φ.injective hyz) with h | h | h
    · exact Or.inl (Φ₁.symm.injective h)
    · exact Or.inr (Or.inl (Φ₁.symm.injective h))
    · exact Or.inr (Or.inr (Φ₁.symm.injective h))
  · intro x y hxy hy
    have hx : x ∈ (𝓡∂ 2).boundary S₁' := by
      by_contra hx
      rw [connectedComponentIn_eq_empty hx] at hy
      exact hy
    have himg := Φ₁.symm.toHomeomorph.image_connectedComponentIn hx
    have hbimg : Φ₁.symm.toHomeomorph '' (𝓡∂ 2).boundary S₁' = I.boundary S₁ :=
      Φ₁.symm.image_boundary hn
    rw [hbimg] at himg
    have hmem : Φ₁.symm.toHomeomorph y ∈
        connectedComponentIn (I.boundary S₁) (Φ₁.symm.toHomeomorph x) := by
      rw [← himg]
      exact ⟨y, hy, rfl⟩
    exact Φ₁.symm.injective (hcomp _ _ (Φ.injective hxy) hmem)

end Diffeomorph

section Transport

variable {S₁ S : Type*} [TopologicalSpace S₁]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) ℝ) S₁]
  [IsManifold ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ S₁] [TopologicalSpace S]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) ℝ) S] [IsManifold ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ S]

/-- A map of oriented surfaces charted over `[0, ∞) × ℝ` which has the properties of a cut map
for the product model, along a wall curve, and preserves the orientations, cuts the surface
charted over the half-plane along the image of the wall curve into the cut surface charted over
the half-plane.

The two changes of model are diffeomorphisms (`Manifold.ModelChange.diffeomorph`), so the fields
of `Skein.IsCutMap` follow from `Skein.isCutMap_diffeomorph_comp` and the wall curve from
`Skein.IsWallCurve.image_diffeomorph`; the orientations are compared with
`Manifold.ModelChange.preserves_comp_equiv_symm_iff` and
`Manifold.ModelChange.preserves_equiv_comp_iff`. -/
theorem isWallCut_halfLineProdRealOverHalfSpace
    {o₁ : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) S₁}
    {o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) S} {j : S₁ → S} {W : Set S}
    (hsm : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ j)
    (hinj : ∀ x, Function.Injective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) j x))
    (hsurj : Function.Surjective j) (hcl : IsClosedMap j)
    (hwall : ∀ x, j x ∈ W ↔ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary S₁ ∧
      j x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary S)
    (hbd : ∀ x, j x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary S →
      x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary S₁)
    (heq : ∀ x y, j x = j y → x = y ∨ j x ∈ W)
    (hfib : ∀ x y z, j x = j y → j y = j z → x = y ∨ y = z ∨ x = z)
    (hcomp : ∀ x y, j x = j y →
      y ∈ connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary S₁) x → x = y)
    (hW : IsWallCurve ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) W) (ho : o₁.Preserves o j) :
    IsWallCut (HalfLineProdRealOverHalfSpace.orientation o₁)
      (HalfLineProdRealOverHalfSpace.orientation o)
      (fun x => HalfLineProdRealOverHalfSpace.equiv S
        (j ((HalfLineProdRealOverHalfSpace.equiv S₁).symm x)))
      (HalfLineProdRealOverHalfSpace.equiv S '' W) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Φ₁ : S₁ ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ HalfLineProdRealOverHalfSpace S₁ :=
    ModelChange.diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _) S₁ _
  let Φ : S ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ HalfLineProdRealOverHalfSpace S :=
    ModelChange.diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _) S _
  refine ⟨isCutMap_diffeomorph_comp Φ₁ Φ hsm hinj hsurj hcl hW.isClosed hwall hbd heq hfib hcomp,
    hW.image_diffeomorph Φ, ?_⟩
  have hj : MDifferentiable ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) j :=
    hsm.mdifferentiable hn
  have hΦj : MDifferentiable ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) fun y => Φ (j y) :=
    (Φ.contMDiff.comp hsm).mdifferentiable hn
  exact (ModelChange.preserves_comp_equiv_symm_iff (contMDiffOn_halfLineProdReal 1 _)
    (contMDiffOn_halfLineProdReal_symm 1 _) hΦj).2
    ((ModelChange.preserves_equiv_comp_iff (contMDiffOn_halfLineProdReal 1 _)
      (contMDiffOn_halfLineProdReal_symm 1 _) hj).2 ho)

end Transport

end Skein
