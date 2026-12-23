/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.Cut.Shrink
import Canon.Lemmas.Skein.Cut.WallCut
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.StatedEmbedding

/-!
# Sheets of a cut map

Let `j : S₁ → S` be a map of surfaces, for instance a cut map (`Skein.IsCutMap`), which glues the
surface `S` from the surface `S₁`.  Over an open set `U` off the wall the surface `S₁` is a
*sheet*: there is a smooth section `s` of `j` over `U`, no other point of `S₁` goes to `U`, and
the section respects the boundary (`Skein.IsSheet`).  The section carries a chart of `S` with
range in `U` to a chart of `S₁`.  So the charts of the pictures of the relations of the stated
skein module which do not meet the wall lift to the cut surface: the coordinate balls and the
charts at the boundary.

## Main definitions

* `Skein.IsSheet I j U s`: `s` is a sheet of the map `j` over `U`.

## Main results

* `Skein.IsCutMap.exists_isSheet`: off the wall the cut surface is a sheet over the surface.
* `Skein.IsSheet.isOrientedBall`, `Skein.IsSheet.isOrientedHalfDisc`: the section carries an
  oriented coordinate ball over `U`, and an oriented chart at the boundary in `U`, to such
  charts of `S₁`.
* `Skein.IsCutMap.exists_isOrientedBall_lift`: an oriented coordinate ball whose standard ball
  does not meet the wall lifts to the cut surface.
* `Skein.IsCutMap.exists_isOrientedHalfDisc_lift`: an oriented chart at the boundary whose
  standard half-ball does not meet the wall lifts to the cut surface.
* `Skein.IsCutMap.noEndBetween`: two consecutive ends stay consecutive in the cut surface.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

section Sheet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₁ : Type*} [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace S₁]
  [ChartedSpace H S₁] {j : S₁ → S} {U : Set S} {s : S → S₁}

variable (I) in
/-- The map `s : S → S₁` is a *sheet* of the map `j : S₁ → S` over the set `U`: it is smooth on
`U` and a section of `j` there, a point of `S₁` that goes to `U` is a point of the sheet, and a
point of the sheet is a boundary point of `S₁` exactly when it lies over a boundary point of
`S`. -/
structure IsSheet (j : S₁ → S) (U : Set S) (s : S → S₁) : Prop where
  contMDiffOn : ContMDiffOn I I ∞ s U
  apply_eq : ∀ x ∈ U, j (s x) = x
  eq_apply : ∀ y, j y ∈ U → s (j y) = y
  mem_boundary_iff : ∀ x ∈ U, (s x ∈ I.boundary S₁ ↔ x ∈ I.boundary S)

namespace IsSheet

/-- The preimage of a set over the set of a sheet is its image under the section. -/
theorem preimage_eq_image (hs : IsSheet I j U s) {B : Set (S × ℝ)} (hB : B ⊆ Prod.fst ⁻¹' U) :
    Prod.map j (id : ℝ → ℝ) ⁻¹' B = Prod.map s (id : ℝ → ℝ) '' B := by
  ext q
  constructor
  · intro hq
    exact ⟨Prod.map j id q, hq, Prod.ext (hs.eq_apply q.1 (hB hq)) rfl⟩
  · rintro ⟨p, hp, rfl⟩
    change (j (s p.1), p.2) ∈ B
    rw [hs.apply_eq p.1 (hB hp)]
    exact hp

/-- The image of a part of a picture under a chart followed by the section of a sheet is the
preimage of its image under a chart that agrees with the first one on the picture and carries
the picture into the set of the sheet. -/
theorem image_comp_eq_preimage (hs : IsSheet I j U s) {X : Type*} {φ φ' : X → S × ℝ}
    {D A : Set X} (hφ : EqOn φ' φ D) (hA : A ⊆ D) (hD : φ '' D ⊆ Prod.fst ⁻¹' U) :
    (Prod.map s (id : ℝ → ℝ) ∘ φ') '' A = Prod.map j (id : ℝ → ℝ) ⁻¹' (φ '' A) := by
  rw [hs.preimage_eq_image ((image_mono hA).trans hD), image_comp, (hφ.mono hA).image_eq]

/-- The images of the parts of the standard pictures in the half-ball under the chart of `S₁`
obtained from a chart `ψ'` with range in the set of the sheet: they are the preimages of their
images under a chart `ψ` which agrees with `ψ'` on the standard half-disc. -/
theorem image_prodMap_comp_eq_preimage (hs : IsSheet I j U s) {ψ ψ' : EuclideanHalfSpace 2 → S}
    {f : ℝ → ℝ} (heq : EqOn ψ' ψ standardHalfDisc) (hr : range ψ' ⊆ U)
    {A : Set (EuclideanHalfSpace 2 × ℝ)} (hA : A ⊆ standardHalfBall) :
    Prod.map (s ∘ ψ') f '' A = Prod.map j (id : ℝ → ℝ) ⁻¹' (Prod.map ψ f '' A) := by
  have heq' : EqOn (Prod.map ψ' f) (Prod.map ψ f) standardHalfBall :=
    fun p hp => Prod.ext (heq hp.1) rfl
  have hD : Prod.map ψ f '' standardHalfBall ⊆ Prod.fst ⁻¹' U := by
    rintro _ ⟨p, hp, rfl⟩
    change ψ p.1 ∈ U
    rw [← heq hp.1]
    exact hr (mem_range_self _)
  exact hs.image_comp_eq_preimage heq' hA hD

/-- The section of a sheet over an open set is differentiable at its points. -/
theorem mdifferentiableAt (hs : IsSheet I j U s) (hU : IsOpen U) {x : S} (hx : x ∈ U) :
    MDifferentiableAt I I s x :=
  (hs.contMDiffOn.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)

variable [IsManifold I ∞ S] [IsManifold I ∞ S₁] {o : Manifold.Orientation I S}
  {o₁ : Manifold.Orientation I S₁}

/-- The section of a sheet of a smooth map that preserves orientation preserves orientation. -/
theorem preservesAt (hs : IsSheet I j U s) (hj : ContMDiff I I ∞ j) (hjo : o₁.Preserves o j)
    (hU : IsOpen U) {x : S} (hx : x ∈ U) : o.PreservesAt o₁ s x := by
  have hid : o.PreservesAt o (j ∘ s) x :=
    (Manifold.Orientation.preservesAt_id o x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => (hs.apply_eq y hy).symm)
  exact Manifold.Orientation.PreservesAt.of_comp_left (hjo (s x)) hid
    (hj.mdifferentiableAt (by simp)) (hs.mdifferentiableAt hU hx)

/-- The section of a sheet carries an oriented coordinate ball of the thickened surface whose
range lies over the open set of the sheet to an oriented coordinate ball of the thickened
surface `S₁ × ℝ`. -/
theorem isOrientedBall [FiniteDimensional ℝ E] (hs : IsSheet I j U s) (hj : ContMDiff I I ∞ j)
    (hjo : o₁.Preserves o j) (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) (hr : range φ ⊆ Prod.fst ⁻¹' U) :
    IsOrientedBall (thickenedOrientation o₁) (Prod.map s (id : ℝ → ℝ) ∘ φ) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hmem : ∀ x, (φ x).1 ∈ U := fun x => hr (mem_range_self x)
  have hsm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map s (id : ℝ → ℝ))
      (U ×ˢ univ) := hs.contMDiffOn.prodMap contMDiffOn_id
  refine ⟨hsm.comp_contMDiff h1 fun x => ⟨hmem x, mem_univ _⟩, fun x => ?_, ?_⟩
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map s (id : ℝ → ℝ))
        (φ x) := (hs.mdifferentiableAt hU (hmem x)).prodMap mdifferentiableAt_id
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.PreservesAt.prodMap (hs.preservesAt hj hjo hU (hmem x))
        (Manifold.Orientation.preservesAt_id _ _) (hs.mdifferentiableAt hU (hmem x))
        mdifferentiableAt_id)
      (h2 x) hd (h1.mdifferentiableAt (by simp))
  · intro x hx y hy hxy
    refine h3 hx hy ?_
    have hxy' : ((s (φ x).1, (φ x).2) : S₁ × ℝ) = (s (φ y).1, (φ y).2) := hxy
    have h4 := congrArg j (Prod.mk.inj hxy').1
    rw [hs.apply_eq _ (hmem x), hs.apply_eq _ (hmem y)] at h4
    exact Prod.ext h4 (Prod.mk.inj hxy').2

/-- The section of a sheet carries an oriented chart at the boundary whose range lies in the
open set of the sheet to an oriented chart at the boundary of `S₁`. -/
theorem isOrientedHalfDisc (hs : IsSheet I j U s) (hj : ContMDiff I I ∞ j)
    (hjo : o₁.Preserves o j) (hU : IsOpen U) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (hr : range ψ ⊆ U) : IsOrientedHalfDisc o₁ (s ∘ ψ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  have hmem : ∀ x, ψ x ∈ U := fun x => hr (mem_range_self x)
  refine ⟨hs.contMDiffOn.comp_contMDiff h1 hmem, fun x => ?_, fun x hx y hy hxy => ?_,
    fun x => (hs.mem_boundary_iff (ψ x) (hmem x)).trans (h4 x)⟩
  · exact Manifold.Orientation.PreservesAt.comp (hs.preservesAt hj hjo hU (hmem x)) (h2 x)
      (hs.mdifferentiableAt hU (hmem x)) (h1.mdifferentiableAt (by simp))
  · have h5 := congrArg j hxy
    simp only [Function.comp_apply] at h5
    rw [hs.apply_eq _ (hmem x), hs.apply_eq _ (hmem y)] at h5
    exact h3 hx hy h5

end IsSheet

end Sheet

/-! ### The sheet of a cut map off the wall -/

/-- The origin of the half-plane lies in the standard half-disc. -/
theorem zero_mem_standardHalfDisc : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc := by
  intro k
  change |(0 : EuclideanSpace ℝ (Fin 2)) k| ≤ 3
  simp

namespace IsCutMap

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}

/-- Off the wall the cut surface is a sheet over the surface: the smooth inverse of a cut map
off the wall is a sheet over the complement of the wall. -/
theorem exists_isSheet (hj : IsCutMap j W) : ∃ g : S → S₁, IsSheet (𝓡∂ 2) j Wᶜ g := by
  obtain ⟨g, h1, h2, h3, h4⟩ := hj.exists_section
  exact ⟨g, h1, h3, h2, h4⟩

/-- **A coordinate ball off the wall lifts to the cut surface.**  Let `φ` be an oriented
coordinate ball of `S × ℝ` the image of whose standard ball does not meet the wall.  Then there
is an oriented coordinate ball `φ₁` of `S₁ × ℝ` which lifts `φ` on the standard ball: the image
under `φ₁` of a part of the standard ball is the preimage of its image under `φ`. -/
theorem exists_isOrientedBall_lift (hj : IsCutMap j W) (hjo : o₁.Preserves o j)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hφW : Disjoint (φ '' standardBall) (Prod.fst ⁻¹' W)) :
    ∃ φ₁ : EuclideanSpace ℝ (Fin 3) → S₁ × ℝ, IsOrientedBall (thickenedOrientation o₁) φ₁ ∧
      ∀ A ⊆ standardBall, φ₁ '' A = Prod.map j (id : ℝ → ℝ) ⁻¹' (φ '' A) := by
  obtain ⟨g, hs⟩ := hj.exists_isSheet
  have hU : IsOpen (Wᶜ : Set S) := hj.isClosed_wall.isOpen_compl
  have hD : φ '' standardBall ⊆ Prod.fst ⁻¹' Wᶜ :=
    fun p hp hpW => Set.disjoint_left.1 hφW hp hpW
  obtain ⟨φ', hφ', heq, hr⟩ := hφ.exists_eqOn_range_subset (hU.preimage continuous_fst) hD
  exact ⟨Prod.map g (id : ℝ → ℝ) ∘ φ', hs.isOrientedBall hj.contMDiff hjo hU hφ' hr,
    fun A hA => hs.image_comp_eq_preimage heq hA hD⟩

/-- **A chart at the boundary off the wall lifts to the cut surface.**  Let `ψ` be an oriented
chart of `S` at a boundary point and `f` a change of heights such that the image of the standard
half-ball under `ψ × f` does not meet the wall.  Then there is an oriented chart `ψ₁` of `S₁` at
a boundary point which lifts `ψ` on the standard half-disc: the image under `ψ₁ × f` of a part
of the standard half-ball is the preimage of its image under `ψ × f`. -/
theorem exists_isOrientedHalfDisc_lift (hj : IsCutMap j W) (hjo : o₁.Preserves o j)
    {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ)
    (hψW : Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' W)) :
    ∃ ψ₁ : EuclideanHalfSpace 2 → S₁, IsOrientedHalfDisc o₁ ψ₁ ∧
      (∀ x ∈ standardHalfDisc, j (ψ₁ x) = ψ x) ∧
      ∀ A ⊆ standardHalfBall, Prod.map ψ₁ f '' A =
        Prod.map j (id : ℝ → ℝ) ⁻¹' (Prod.map ψ f '' A) := by
  obtain ⟨g, hs⟩ := hj.exists_isSheet
  have hU : IsOpen (Wᶜ : Set S) := hj.isClosed_wall.isOpen_compl
  have hD : ψ '' standardHalfDisc ⊆ Wᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxW
    exact Set.disjoint_left.1 hψW
      (mem_image_of_mem (Prod.map ψ f) (show (x, (0 : ℝ)) ∈ standardHalfBall from
        ⟨hx, by norm_num, by norm_num⟩)) hxW
  obtain ⟨ψ', hψ', heq, hr⟩ := hψ.exists_eqOn_range_subset hU hD
  refine ⟨g ∘ ψ', hs.isOrientedHalfDisc hj.contMDiff hjo hU hψ' hr, fun x hx => ?_,
    fun A hA => hs.image_prodMap_comp_eq_preimage heq hr hA⟩
  rw [Function.comp_apply, hs.apply_eq _ (hr (mem_range_self x)), heq hx]

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two ends over a boundary point of the surface, between which no end of `B` lies, have
preimages in the cut surface between which no end of the preimage of `B` lies: a boundary
component of the cut surface through a point over the boundary of the surface lies over one
boundary component of the surface. -/
theorem noEndBetween (hj : IsCutMap j W) {B : Set (S × ℝ)} {y : S₁}
    (hy : j y ∈ (𝓡∂ 2).boundary S) {V₁ V₂ : Set (S × ℝ)}
    (hB : NoEndBetween (𝓡∂ 2) B (j y) V₁ V₂) :
    NoEndBetween (𝓡∂ 2) (Prod.map j (id : ℝ → ℝ) ⁻¹' B) y
      (Prod.map j (id : ℝ → ℝ) ⁻¹' V₁) (Prod.map j (id : ℝ → ℝ) ⁻¹' V₂) := by
  have hyb : y ∈ (𝓡∂ 2).boundary S₁ := hj.mem_boundary y hy
  have hsub : j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) y ⊆
      connectedComponentIn ((𝓡∂ 2).boundary S) (j y) :=
    (hj.image_connectedComponentIn_boundary hyb).resolve_left fun h =>
      Set.disjoint_left.1 hj.disjoint_wall_boundary
        (h (mem_image_of_mem j (mem_connectedComponentIn hyb))) hy
  intro p hp hpb hcomp q hq q' hq'
  have h1 : p.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) y := by
    rw [← hcomp]
    exact mem_connectedComponentIn hpb
  have h2 : j p.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (j y) :=
    hsub (mem_image_of_mem _ h1)
  exact hB (Prod.map j id p) hp (connectedComponentIn_subset _ _ h2)
    (connectedComponentIn_eq h2).symm (Prod.map j id q) hq (Prod.map j id q') hq'

end IsCutMap

end Skein
