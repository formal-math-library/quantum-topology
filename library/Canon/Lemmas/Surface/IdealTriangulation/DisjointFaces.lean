/-
Triangulated surfaces none of whose sides are glued: disjoint unions of triangles.
-/
import Canon.Lemmas.Surface.TriangleDiffeomorph

/-!
# Triangulated surfaces without glued sides

When no two sides of the faces of an ideal triangulation carry the same label, the surface is
the disjoint union of its faces: every edge is a boundary edge, and every face is an open
subset of the surface, homeomorphic to the triangle minus its vertices.  If the triangulation
is smooth, a map from such a surface which carries its faces to faces of another smooth
triangulated surface, point by point in barycentric coordinates, is smooth and preserves the
orientations; several faces may go to the same face.

## Main results

* `Surface.IdealTriangulation.isBoundaryEdge_of_injective`: every edge is a boundary edge.
* `Surface.IdealTriangulation.isOpenEmbedding_faceMap_of_injective`,
  `Surface.IdealTriangulation.isClosed_faceSet_of_injective`: the faces are open, closed and
  embedded.
* `Surface.IdealTriangulation.IsSmooth.contMDiff_of_forall_faceMap`,
  `Surface.IdealTriangulation.IsSmooth.preserves_of_forall_faceMap`: a map that matches the
  faces with faces of a smooth triangulation is smooth and preserves orientation.
-/

open Set Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealTriangulation

section Topological

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- When no two sides carry the same label, every edge is a boundary edge. -/
theorem isBoundaryEdge_of_injective
    (hinj : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) (e : E) :
    T.IsBoundaryEdge e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  exact ⟨(f, k), rfl, fun q hq => hinj hq⟩

/-- When no two sides carry the same label, two points of the faces have the same image in the
surface only if they are the same point of the same face. -/
theorem faceMap_eq_faceMap_iff_of_injective
    (hinj : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) {f g : F}
    {x y : idealTriangle} : T.faceMap f x = T.faceMap g y ↔ f = g ∧ x = y := by
  rw [T.faceMap_eq_faceMap_iff]
  exact ⟨fun h => h.resolve_right (not_sideGlued_of_injective (fun p q h => hinj h) _ _), Or.inl⟩

/-- When no two sides carry the same label, the characteristic map of every face is an open
embedding: the surface is the disjoint union of its faces. -/
theorem isOpenEmbedding_faceMap_of_injective
    (hinj : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) (f : F) :
    IsOpenEmbedding (T.faceMap f) := by
  refine .of_continuous_injective_isOpenMap (T.continuous_faceMap f)
    (fun x y h => ((faceMap_eq_faceMap_iff_of_injective hinj).1 h).2) fun U hU => ?_
  rw [T.isOpen_iff_faceMap]
  intro g
  by_cases hg : g = f
  · subst hg
    have : {x : idealTriangle | T.faceMap g x ∈ T.faceMap g '' U} = U := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rwa [← ((faceMap_eq_faceMap_iff_of_injective hinj).1 hyx).2]
      · exact fun hx => ⟨x, hx, rfl⟩
    rw [this]
    exact hU
  · have : {x : idealTriangle | T.faceMap g x ∈ T.faceMap f '' U} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨y, -, hyx⟩
      exact hg ((faceMap_eq_faceMap_iff_of_injective hinj).1 hyx).1.symm
    rw [this]
    exact isOpen_empty

/-- When no two sides carry the same label, every face is an open subset of the surface. -/
theorem isOpen_faceSet_of_injective
    (hinj : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) (f : F) :
    IsOpen (T.faceSet f) :=
  (isOpenEmbedding_faceMap_of_injective hinj f).isOpen_range

/-- When no two sides carry the same label, every face is a closed subset of the surface. -/
theorem isClosed_faceSet_of_injective
    (hinj : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) (f : F) :
    IsClosed (T.faceSet f) := by
  have : T.faceSet f = (⋃ g : {g : F // g ≠ f}, T.faceSet g.1)ᶜ := by
    ext s
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨a, rfl⟩ ⟨g, hg⟩ ⟨b, hb⟩
      exact hg ((faceMap_eq_faceMap_iff_of_injective hinj).1 hb).1
    · intro hs
      obtain ⟨g, a, rfl⟩ := T.exists_faceMap_eq s
      by_cases hg : g = f
      · exact hg ▸ mem_range_self a
      · exact absurd (mem_range_self a) (hs ⟨g, hg⟩)
  rw [this]
  exact (isOpen_iUnion fun g : {g : F // g ≠ f} =>
    isOpen_faceSet_of_injective hinj g.1).isClosed_compl

end Topological

section Smooth

variable {F₁ E₁ F₂ E₂ : Type*}
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ V₁ H₁}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H₁ S₁] [IsManifold I₁ ∞ S₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ V₂ H₂}
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H₂ S₂] [IsManifold I₂ ∞ S₂]
  {o₁ : Manifold.Orientation I₁ S₁} {o₂ : Manifold.Orientation I₂ S₂}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}

/-- **The inverse of a face of a disjoint union of smooth triangles is smooth.**  For a smooth
ideal triangulation in which no two sides carry the same label and a face `f₁`, there is a map
from the surface to the plane, smooth at every point of the face, which sends every point of
the face to the plane coordinates of the point of the triangle above it. -/
theorem IsSmooth.exists_contMDiffAt_planeInverse (h₁ : T₁.IsSmooth I₁ o₁)
    (hinj : Function.Injective fun p : F₁ × Fin 3 => T₁.side p.1 p.2) (f₁ : F₁) :
    ∃ h : S₁ → EuclideanSpace ℝ (Fin 2),
      (∀ s ∈ T₁.faceSet f₁, ContMDiffAt I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ h s) ∧
        ∀ s ∈ T₁.faceSet f₁, ∃ hp : planeToTriangle (h s) ∈ idealTriangle,
          T₁.faceMap f₁ ⟨planeToTriangle (h s), hp⟩ = s := by
  obtain ⟨hrank, hfaces⟩ := h₁
  obtain ⟨g, hg1, hg2, hg3⟩ := hfaces f₁
  have : FiniteDimensional ℝ V₁ := Module.finite_of_finrank_pos (by rw [hrank]; norm_num)
  have : CompleteSpace V₁ := FiniteDimensional.complete ℝ V₁
  have hemb := isOpenEmbedding_faceMap_of_injective hinj f₁
  let e : idealTriangle ≃ₜ range (T₁.faceMap f₁) := hemb.toIsEmbedding.toHomeomorph
  have he : ∀ (s : S₁) (hs : s ∈ range (T₁.faceMap f₁)), T₁.faceMap f₁ (e.symm ⟨s, hs⟩) = s :=
    fun s hs => congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)
  classical
  let h : S₁ → EuclideanSpace ℝ (Fin 2) := fun s =>
    if hs : s ∈ range (T₁.faceMap f₁) then triangleToPlane (e.symm ⟨s, hs⟩ : Fin 3 → ℝ) else 0
  have hh : ∀ (s : S₁) (hs : s ∈ range (T₁.faceMap f₁)),
      h s = triangleToPlane (e.symm ⟨s, hs⟩ : Fin 3 → ℝ) := fun s hs => dif_pos hs
  have hmem : ∀ s ∈ T₁.faceSet f₁, planeToTriangle (h s) ∈ idealTriangle := fun s hs => by
    rw [hh s hs, planeToTriangle_triangleToPlane (e.symm ⟨s, hs⟩).2]
    exact (e.symm ⟨s, hs⟩).2
  have hval : ∀ (s : S₁) (hs : s ∈ T₁.faceSet f₁),
      T₁.faceMap f₁ ⟨planeToTriangle (h s), hmem s hs⟩ = s := fun s hs => by
    have hpt : (⟨planeToTriangle (h s), hmem s hs⟩ : idealTriangle) = e.symm ⟨s, hs⟩ :=
      Subtype.ext ((congrArg planeToTriangle (hh s hs)).trans
        (planeToTriangle_triangleToPlane (e.symm ⟨s, hs⟩).2))
    rw [hpt]
    exact he s hs
  have hcont : ContinuousOn h (T₁.faceSet f₁) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (T₁.faceSet f₁).domRestrict h =
        fun s : range (T₁.faceMap f₁) => triangleToPlane (e.symm s : Fin 3 → ℝ) :=
      funext fun s => hh s.1 s.2
    rw [this]
    exact continuous_triangleToPlane.comp (continuous_subtype_val.comp e.symm.continuous)
  refine ⟨h, fun s hs => ?_, fun s hs => ⟨hmem s hs, hval s hs⟩⟩
  refine contMDiffAt_of_rightInverseOn_of_contMDiffOn uniqueDiffOn_planeTriangle
    ((isOpen_faceSet_of_injective hinj f₁).mem_nhds hs) hg2 hcont hmem
    (fun x hx => (hg1 _ (hmem x hx)).trans (hval x hx)) ?_
  obtain ⟨b, hb, -⟩ := hg3 (h s) (hmem s hs)
  exact bijective_of_basis_eq_apply_single _ b hb

/-- **A map that matches the faces of a disjoint union of smooth triangles with faces of a
smooth triangulation is smooth.**  Let `T₁` be a smooth ideal triangulation in which no two sides
carry the same label, and `T₂` a smooth ideal triangulation.  A map `c` which carries every face
`f` of `T₁` to the face `φ f` of `T₂`, point by point in barycentric coordinates, is smooth. -/
theorem IsSmooth.contMDiff_of_forall_faceMap (h₁ : T₁.IsSmooth I₁ o₁) (h₂ : T₂.IsSmooth I₂ o₂)
    (hinj : Function.Injective fun p : F₁ × Fin 3 => T₁.side p.1 p.2) (φ : F₁ → F₂)
    {c : S₁ → S₂} (hc : ∀ f (x : idealTriangle), c (T₁.faceMap f x) = T₂.faceMap (φ f) x) :
    ContMDiff I₁ I₂ ∞ c := by
  intro s
  obtain ⟨f₁, x, rfl⟩ := T₁.exists_faceMap_eq s
  obtain ⟨h, hh, hhv⟩ := h₁.exists_contMDiffAt_planeInverse hinj f₁
  obtain ⟨hrank₂, hfaces₂⟩ := h₂
  obtain ⟨g₂, hg1, hg2, -⟩ := hfaces₂ (φ f₁)
  have hs : T₁.faceMap f₁ x ∈ T₁.faceSet f₁ := mem_range_self x
  have hW := (isOpen_faceSet_of_injective hinj f₁).mem_nhds hs
  have hEq : c =ᶠ[𝓝 (T₁.faceMap f₁ x)] g₂ ∘ h := by
    filter_upwards [hW] with s' hs'
    obtain ⟨hp, hs''⟩ := hhv s' hs'
    calc c s' = c (T₁.faceMap f₁ ⟨planeToTriangle (h s'), hp⟩) := by rw [hs'']
      _ = T₂.faceMap (φ f₁) ⟨planeToTriangle (h s'), hp⟩ := hc _ _
      _ = g₂ (h s') := (hg1 _ hp).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hEq
  have hcomp : ContMDiffWithinAt I₁ I₂ ∞ (g₂ ∘ h) (T₁.faceSet f₁) (T₁.faceMap f₁ x) :=
    (hg2 _ (hhv _ hs).1).comp _ (hh _ hs).contMDiffWithinAt fun s' hs' => (hhv s' hs').1
  exact hcomp.contMDiffAt hW

/-- **A map that matches the faces of a disjoint union of smooth triangles with faces of a
smooth triangulation preserves orientation.**  Let `T₁` be a smooth ideal triangulation in which
no two sides carry the same label, and `T₂` a smooth ideal triangulation.  A map `c` which
carries every face `f` of `T₁` to the face `φ f` of `T₂`, point by point in barycentric
coordinates, preserves the orientations. -/
theorem IsSmooth.preserves_of_forall_faceMap (h₁ : T₁.IsSmooth I₁ o₁) (h₂ : T₂.IsSmooth I₂ o₂)
    (hinj : Function.Injective fun p : F₁ × Fin 3 => T₁.side p.1 p.2) (φ : F₁ → F₂)
    {c : S₁ → S₂} (hc : ∀ f (x : idealTriangle), c (T₁.faceMap f x) = T₂.faceMap (φ f) x) :
    o₁.Preserves o₂ c := by
  have hcm : ContMDiff I₁ I₂ ∞ c := h₁.contMDiff_of_forall_faceMap h₂ hinj φ hc
  intro s
  obtain ⟨f₁, x, rfl⟩ := T₁.exists_faceMap_eq s
  obtain ⟨h, -, hhv⟩ := h₁.exists_contMDiffAt_planeInverse hinj f₁
  obtain ⟨hrank₁, hfaces₁⟩ := h₁
  obtain ⟨hrank₂, hfaces₂⟩ := h₂
  obtain ⟨g₁, hg₁, hg₁s, hg₁b⟩ := hfaces₁ f₁
  obtain ⟨g₂, hg₂, hg₂s, hg₂b⟩ := hfaces₂ (φ f₁)
  obtain ⟨hp, hs⟩ := hhv _ (mem_range_self x)
  set p := h (T₁.faceMap f₁ x) with hpdef
  have hPp : p ∈ planeToTriangle ⁻¹' idealTriangle := hp
  have hg₁p : g₁ p = T₁.faceMap f₁ x := (hg₁ p hp).trans hs
  have hcg : ∀ q ∈ planeToTriangle ⁻¹' idealTriangle, (c ∘ g₁) q = g₂ q := fun q hq => by
    change c (g₁ q) = g₂ q
    rw [hg₁ q hq, hc, hg₂ q hq]
  obtain ⟨b₁, hb₁, hb₁o⟩ := hg₁b p hPp
  obtain ⟨b₂, hb₂, hb₂o⟩ := hg₂b p hPp
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (planeToTriangle ⁻¹' idealTriangle)
      p := (uniqueDiffOn_planeTriangle p hPp).uniqueMDiffWithinAt
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ (c ∘ g₁)
      (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderiv I₁ I₂ c (g₁ p)).comp (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₁ g₁
          (planeToTriangle ⁻¹' idealTriangle) p) :=
    mfderiv_comp_mfderivWithin p (hcm.mdifferentiableAt (by simp))
      ((hg₁s p hPp).mdifferentiableWithinAt (by simp)) hu
  have hcongr : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ (c ∘ g₁)
      (planeToTriangle ⁻¹' idealTriangle) p =
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ g₂
          (planeToTriangle ⁻¹' idealTriangle) p :=
    mfderivWithin_congr hcg (hcg p hPp)
  have hd : ∀ i, (mfderiv I₁ I₂ c (g₁ p) (b₁ i) : V₂) = b₂ i := fun i => by
    rw [hb₁ i, hb₂ i, ← hcongr, hchain]
    rfl
  have key : o₁.PreservesAt o₂ c (g₁ p) :=
    preservesAt_of_mfderiv_basis (hcg p hPp) hrank₁ hrank₂ b₁ b₂ hb₁o hb₂o hd
  rwa [hg₁p] at key

end Smooth

end IdealTriangulation

end Surface
