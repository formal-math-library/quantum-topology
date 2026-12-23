/-
Gluing two manifolds along open ends with a common parameter space.
-/
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Gluing along ends

An end of a manifold is an injective local diffeomorphism into it of a fixed manifold `Z`, for the
cut-and-paste of four-manifolds `Z = Y × ℝ`.  Two manifolds with such ends are glued by
identifying the images of every point of `Z`.  The glued manifold is Hausdorff when the far side
of the end is closed in the first manifold and the near side is closed in the second, and the
ends that were not used remain ends with closed sides.

## Main results

* `TopologicalFour.CutPaste.endGluing`: the gluing data.
* `TopologicalFour.CutPaste.t2Space_endGluing`, `compactSpace_endGluing`.
* `TopologicalFour.CutPaste.IsEnd.comp_inl`, `isClosed_inl_image`: the remaining ends.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.CutPaste

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
  {A B : Type*} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]

variable (J I) in
/-- The map `e` is an end: an injective local diffeomorphism. -/
structure IsEnd (e : Z → A) : Prop where
  /-- An end is injective. -/
  injective : Injective e
  /-- An end is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph J I ∞ e

namespace IsEnd

variable {e : Z → A} (h : IsEnd J I e)
include h

/-- An end is an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding e :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

/-- The inverse of an end is smooth on its image. -/
theorem contMDiffAt_invFun [Nonempty Z] {x : A} (hx : x ∈ range e) :
    ContMDiffAt I J ∞ (invFun e) x := by
  obtain ⟨z, rfl⟩ := hx
  have hz := h.isLocalDiffeomorph z
  refine hz.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hz.localInverse_open_source.mem_nhds hz.localInverse_mem_source] with y hy
  conv_lhs => rw [← hz.localInverse_right_inv hy]
  exact leftInverse_invFun h.injective _

end IsEnd

variable [Nonempty Z] {eA : Z → A} {eB : Z → B} (hA : IsEnd J I eA) (hB : IsEnd J I eB)

/-- The gluing data identifying `eA z` with `eB z`. -/
def endGluing : Manifold.OpenGluing A B where
  U := ⟨range eA, hA.isLocalDiffeomorph.isOpen_range⟩
  V := ⟨range eB, hB.isLocalDiffeomorph.isOpen_range⟩
  σ := eB ∘ invFun eA
  τ := eA ∘ invFun eB
  σ_mem _ _ := mem_range_self _
  τ_mem _ _ := mem_range_self _
  τ_σ x hx := by
    show eA (invFun eB (eB (invFun eA x))) = x
    rw [leftInverse_invFun hB.injective, invFun_eq hx]
  σ_τ y hy := by
    show eB (invFun eA (eA (invFun eB y))) = y
    rw [leftInverse_invFun hA.injective, invFun_eq hy]
  continuousOn_σ x hx := (hB.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
    (hA.contMDiffAt_invFun hx).continuousAt).continuousWithinAt
  continuousOn_τ y hy := (hA.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
    (hB.contMDiffAt_invFun hy).continuousAt).continuousWithinAt

/-- The gluing of ends is smooth. -/
theorem isSmooth_endGluing : (endGluing hA hB).IsSmooth I ∞ :=
  ⟨fun x hx => (hB.isLocalDiffeomorph.contMDiff _).comp x (hA.contMDiffAt_invFun hx),
    fun y hy => (hA.isLocalDiffeomorph.contMDiff _).comp y (hB.contMDiffAt_invFun hy)⟩

/-- The two images of a point of the parameter space are glued. -/
theorem inl_endGluing_eq_inr (z : Z) :
    (endGluing hA hB).inl (eA z) = (endGluing hA hB).inr (eB z) :=
  (endGluing hA hB).inl_eq_inr_iff.2
    ⟨mem_range_self z, congrArg eB (leftInverse_invFun hA.injective z)⟩

/-- The glued space is Hausdorff if the parameter space is covered by two sets with images
closed in the first and in the second manifold. -/
theorem t2Space_endGluing [T2Space A] [T2Space B] {C D : Set Z} (hCD : C ∪ D = univ)
    (hC : IsClosed (eA '' C)) (hD : IsClosed (eB '' D)) : T2Space (endGluing hA hB).Space := by
  refine (endGluing hA hB).t2Space fun a b ha hb => ⟨(eA '' C)ᶜ, (eB '' D)ᶜ, hC.isOpen_compl,
    hD.isOpen_compl, fun h => ha (image_subset_range _ _ h),
    fun h => hb (image_subset_range _ _ h), ?_⟩
  rintro _ hx ⟨z, rfl⟩ hy
  apply hy
  show eB (invFun eA (eA z)) ∈ eB '' D
  rw [leftInverse_invFun hA.injective]
  exact mem_image_of_mem _ (((hCD ▸ mem_univ z : z ∈ C ∪ D)).resolve_left
    fun hzC => hx (mem_image_of_mem _ hzC))

/-- The glued space is compact if each manifold, its end cut short, is compact. -/
theorem compactSpace_endGluing {C D : Set Z} (hCD : C ∪ D = univ)
    (hC : IsCompact ((range eA)ᶜ ∪ eA '' D)) (hD : IsCompact ((range eB)ᶜ ∪ eB '' C)) :
    CompactSpace (endGluing hA hB).Space := by
  refine (endGluing hA hB).compactSpace hC hD (fun x => ?_) fun y => ?_
  · by_cases hx : x ∈ range eA
    · obtain ⟨z, rfl⟩ := hx
      rcases (hCD ▸ mem_univ z : z ∈ C ∪ D) with hz | hz
      · refine Or.inr ⟨mem_range_self z, Or.inr ?_⟩
        show eB (invFun eA (eA z)) ∈ eB '' C
        rw [leftInverse_invFun hA.injective]
        exact mem_image_of_mem _ hz
      · exact Or.inl (Or.inr (mem_image_of_mem _ hz))
    · exact Or.inl (Or.inl hx)
  · by_cases hy : y ∈ range eB
    · obtain ⟨z, rfl⟩ := hy
      rcases (hCD ▸ mem_univ z : z ∈ C ∪ D) with hz | hz
      · exact Or.inl (Or.inr (mem_image_of_mem _ hz))
      · refine Or.inr ⟨mem_range_self z, Or.inr ?_⟩
        show eA (invFun eB (eB z)) ∈ eA '' D
        rw [leftInverse_invFun hB.injective]
        exact mem_image_of_mem _ hz
    · exact Or.inl (Or.inl hy)

/-- An end of the first manifold is an end of the glued manifold. -/
theorem IsEnd.comp_inl [IsManifold I ∞ A] [IsManifold I ∞ B] {E'' H'' : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} {W : Type*} [TopologicalSpace W] [ChartedSpace H'' W]
    {e : W → A} (he : IsEnd K I e) : IsEnd K I ((endGluing hA hB).inl ∘ e) :=
  ⟨(endGluing hA hB).inl_injective.comp he.injective, fun w =>
    (he.isLocalDiffeomorph w).comp _ _
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (isSmooth_endGluing hA hB) _)⟩

/-- A closed set of the first manifold that misses the glued end stays closed. -/
theorem isClosed_inl_image {S : Set A} (hS : IsClosed S) (hd : Disjoint S (range eA)) :
    IsClosed ((endGluing hA hB).inl '' S) := by
  rw [← isOpen_compl_iff, (endGluing hA hB).isOpen_iff, preimage_compl, preimage_compl,
    (endGluing hA hB).inl_injective.preimage_image]
  refine ⟨hS.isOpen_compl, ?_⟩
  convert isOpen_univ
  rw [compl_univ_iff]
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨s, hs, h⟩ := hy
  exact disjoint_left.1 hd hs ((endGluing hA hB).inl_eq_inr_iff.1 h).1

end TopologicalFour.CutPaste

end
