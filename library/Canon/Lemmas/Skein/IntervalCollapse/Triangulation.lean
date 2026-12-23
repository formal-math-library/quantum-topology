/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Surface.TriangleDiffeomorph
import Canon.Lemmas.Skein.IntervalCollapse.Basic

/-!
# A triangulation pushed along a collapse

The last map of a collapse of `P` to `P₀` restricts to an orientation-preserving diffeomorphism
from the complement `U` of `P` onto the complement `U₀` of `P₀`.  An ideal triangulation of `U`
followed by it is an ideal triangulation of `U₀` with the same labels, smooth and positively
oriented when the first is.

## Main definitions and results

* `Skein.IsIntervalCollapse.exists_diffeomorph`: the diffeomorphism.
* `Surface.IdealTriangulation.pushforward`, `Surface.IdealTriangulation.IsSmooth.pushforward`.
* `Skein.IsIntervalCollapse.exists_triangulation`: the pushed triangulation.
-/

open scoped Manifold ContDiff Topology
open Set Function Module TopologicalSpace

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {S₀ : Type*} [TopologicalSpace S₀] {F E : Type*}

/-- An ideal triangulation followed by a homeomorphism. -/
def pushforward (T : IdealTriangulation S F E) (φ : S ≃ₜ S₀) : IdealTriangulation S₀ F E where
  side := T.side
  finite_faces := T.finite_faces
  side_surjective := T.side_surjective
  side_le_two := T.side_le_two
  toHomeomorph := T.toHomeomorph.trans φ

theorem pushforward_faceMap (T : IdealTriangulation S F E) (φ : S ≃ₜ S₀) (f : F)
    (x : idealTriangle) : (T.pushforward φ).faceMap f x = φ (T.faceMap f x) := rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [ChartedSpace H S] [IsManifold I ∞ S] [ChartedSpace H S₀]
  [IsManifold I ∞ S₀] {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}

/-- A smooth positively oriented triangulation followed by an orientation-preserving smooth
homeomorphism is smooth and positively oriented. -/
theorem IsSmooth.pushforward {T : IdealTriangulation S F E} (hT : T.IsSmooth I o) (φ : S ≃ₜ S₀)
    (hφ : ContMDiff I I ∞ φ) (hpos : o.Preserves o₀ φ) :
    (T.pushforward φ).IsSmooth I o₀ := by
  obtain ⟨hd, hfaces⟩ := hT
  refine ⟨hd, fun f => ?_⟩
  obtain ⟨g, hg, hgs, hgb⟩ := hfaces f
  refine ⟨φ ∘ g, fun p hp => congrArg φ (hg p hp), hφ.comp_contMDiffOn hgs, fun p hp => ?_⟩
  obtain ⟨b, hb, hbo⟩ := hgb p hp
  obtain ⟨A, hA, hAo⟩ := hpos (g p)
  refine ⟨b.map A, fun i => ?_, ?_⟩
  · rw [Basis.map_apply, hA, mfderiv_comp_mfderivWithin p (hφ.mdifferentiableAt (by simp))
      ((hgs p hp).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_planeTriangle p hp).uniqueMDiffWithinAt, hb i]
    rfl
  · rw [← hbo] at hAo
    refine Eq.trans ?_ hAo
    have e : (b.map A).reindex (finCongr hd.symm) = (b.reindex (finCongr hd.symm)).map A := by
      ext i
      simp
    rw [e, Basis.orientation_map]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm

end Surface.IdealTriangulation

namespace Skein.IsIntervalCollapse

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P P₀ : Set S} {Φ : ℝ → S → S}
  {U U₀ : Opens S}

/-- Off the marked set the maps of a collapse are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt (h : IsIntervalCollapse o P P₀ Φ) (u : ℝ) {x : S} (hx : x ∉ P) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Φ u) x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary (h.contMDiff_left u) ?_
    (Filter.Eventually.of_forall fun y hy => (h.mem_boundary_iff u y).2 hy)
  obtain ⟨A, hA, -⟩ := h.preservesAt u x hx
  exact (funext hA : ⇑A = _) ▸ A.bijective

/-- **The complements are diffeomorphic.**  For an orientation of the complement of the marked
set which the inclusion preserves, the last map of the collapse is an orientation-preserving
diffeomorphism onto the complement of the points. -/
theorem exists_diffeomorph (h : IsIntervalCollapse o P P₀ Φ) (hU : (U : Set S)ᶜ = P)
    (hU₀ : (U₀ : Set S)ᶜ = P₀) {o' : Manifold.Orientation (𝓡∂ 2) U}
    (ho' : o'.Preserves o Subtype.val) :
    ∃ φ : U ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U₀,
      (∀ x : U, (φ x : S) = Φ 1 x) ∧ o'.Preserves (o.restrictOpens U₀) φ := by
  have hUP : (U : Set S) = Pᶜ := by rw [← hU, compl_compl]
  have hU₀P : (U₀ : Set S) = P₀ᶜ := by rw [← hU₀, compl_compl]
  have hmem : ∀ x ∈ U, x ∉ P := fun x hx => hUP.subset hx
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_opens (j := Φ 1) (V := U) (U := U₀)
    (fun x hx => h.isLocalDiffeomorphAt 1 (hmem x hx)) (hUP ▸ h.injOn 1)
    (hUP ▸ hU₀P ▸ h.bijOn.image_eq)
  refine ⟨φ, hφ, fun v => ?_⟩
  have hval : (Subtype.val : U₀ → S) ∘ φ = Φ 1 ∘ (Subtype.val : U → S) := funext hφ
  have hv : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → S) v :=
    (contMDiff_subtype_val (n := ∞) v).mdifferentiableAt (by simp)
  have h1 : o'.PreservesAt o ((Subtype.val : U₀ → S) ∘ φ) v := by
    rw [hval]
    exact Manifold.Orientation.PreservesAt.comp (h.preservesAt 1 v.1 (hmem v.1 v.2)) (ho' v)
      ((h.contMDiff_left 1).mdifferentiableAt (by simp)) hv
  exact Manifold.Orientation.PreservesAt.of_comp_left (o.restrictOpens_preserves U₀ (φ v)) h1
    ((contMDiff_subtype_val (n := ∞) (φ v)).mdifferentiableAt (by simp))
    ((φ.contMDiff v).mdifferentiableAt (by simp))

/-- **The pushed triangulation.**  A smooth positively oriented triangulation of the complement
of the marked set gives one of the complement of the points, with the same labels, whose
characteristic maps are those of the first followed by the last map of the collapse. -/
theorem exists_triangulation (h : IsIntervalCollapse o P P₀ Φ) (hU : (U : Set S)ᶜ = P)
    (hU₀ : (U₀ : Set S)ᶜ = P₀) {F E : Type*} (T : Surface.IdealTriangulation U F E)
    {o' : Manifold.Orientation (𝓡∂ 2) U} (ho' : o'.Preserves o Subtype.val)
    (hT : T.IsSmooth (𝓡∂ 2) o') :
    ∃ T₀ : Surface.IdealTriangulation U₀ F E, T₀.side = T.side ∧
      (∀ f x, (T₀.faceMap f x : S) = Φ 1 (T.faceMap f x)) ∧
      T₀.IsSmooth (𝓡∂ 2) (o.restrictOpens U₀) := by
  obtain ⟨φ, hφ, hφo⟩ := h.exists_diffeomorph hU hU₀ ho'
  refine ⟨T.pushforward φ.toHomeomorph, rfl, fun f x => ?_,
    hT.pushforward φ.toHomeomorph φ.contMDiff hφo⟩
  rw [Surface.IdealTriangulation.pushforward_faceMap]
  exact hφ _

end Skein.IsIntervalCollapse
