/-
Smooth ideal triangulations of punctured bordered surfaces with interior punctures.
-/
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.IdealTriangulation.StarTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.Union
import Canon.Lemmas.Surface.MarkedTriangulation
import Canon.Lemmas.Surface.PuncturedBorderedClopen
import Canon.Lemmas.Surface.PuncturedBorderedComponents

/-!
# Ideal triangulations of punctured bordered surfaces with interior punctures

A punctured bordered surface all of whose components have boundary, minus a finite set of
interior points that meets every component, has a smooth ideal triangulation.

The proof goes from the compact connected case to the general one.

* For a compact connected oriented surface `K` with non-empty boundary and a finite set `P` with
  exactly one point on every boundary circle and at least one interior point, `K ∖ P` has a
  smooth ideal triangulation (`Surface.exists_idealTriangulation_isSmooth_of_marked`).  If `P`
  has several points on some boundary circles, one keeps one point of `P` on every circle and
  all the interior points of `P`; the other points of `P` are boundary points of the
  triangulated surface so obtained, and they are removed by subdividing triangles
  (`Surface.IdealTriangulation.IsSmooth.exists_isSmooth_compl_finite`).

* A connected part of a punctured bordered surface which is open and closed and has a boundary
  point is itself a punctured bordered surface: a compact surface minus a finite set.  The
  compact surface is connected, because the complement of a finite set is dense in it.
* A punctured bordered surface has finitely many components, and smooth ideal triangulations of
  disjoint open pieces fit together.

## Main statements

* `Surface.connectedSpace_of_opens_eq_compl_finite`: a surface is connected if the complement of
  a finite subset is connected.
* `Surface.exists_idealTriangulation_isSmooth_compl_of_connected`: the compact connected case.
* `Surface.IsPuncturedBordered.exists_idealTriangulation_isSmooth_of_isConnected`: one
  component.
* `Surface.IsPuncturedBordered.exists_idealTriangulation_isSmooth_compl`: the general case.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Topology

universe u

namespace Surface

section Connected

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] [T1Space K]

/-- A surface is connected as soon as the complement of a finite subset of it is connected: the
complement is dense. -/
theorem connectedSpace_of_opens_eq_compl_finite {P : Set K} (hP : P.Finite) {U : Opens K}
    (hU : (U : Set K) = Pᶜ) [ConnectedSpace U] : ConnectedSpace K := by
  have h : IsConnected (U : Set K) := isConnected_iff_connectedSpace.2 inferInstance
  have h' := h.closure
  rw [hU, (dense_compl_of_finite hP).closure_eq] at h'
  exact connectedSpace_iff_univ.2 h'

end Connected

/-- A set that meets every boundary circle contains a subset with exactly one point on every
boundary circle and with the same interior points. -/
theorem exists_marked_subset {K : Type*} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] {P : Set K}
    (hP : ∀ y ∈ (𝓡∂ 2).boundary K,
      (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty) :
    ∃ B ⊆ P, P ∩ (𝓡∂ 2).interior K ⊆ B ∧ ∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ B := by
  classical
  rcases ((𝓡∂ 2).boundary K).eq_empty_or_nonempty with hbd | hbd
  · exact ⟨P, subset_rfl, inter_subset_left, fun y hy => absurd hy (hbd ▸ notMem_empty y)⟩
  let pick : Set K → K := fun c => if h : (c ∩ P).Nonempty then h.choose else hbd.choose
  have hpick : ∀ y ∈ (𝓡∂ 2).boundary K,
      pick (connectedComponentIn ((𝓡∂ 2).boundary K) y) ∈
        connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P := fun y hy => by
    simp only [pick, dif_pos (hP y hy)]
    exact (hP y hy).choose_spec
  refine ⟨(P ∩ (𝓡∂ 2).interior K) ∪
    (fun y => pick (connectedComponentIn ((𝓡∂ 2).boundary K) y)) '' (𝓡∂ 2).boundary K, ?_,
    subset_union_left, fun y hy => ⟨pick (connectedComponentIn ((𝓡∂ 2).boundary K) y),
      ⟨(hpick y hy).1, Or.inr ⟨y, hy, rfl⟩⟩, ?_⟩⟩
  · rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hx.1
    · exact (hpick y hy).2
  · rintro x ⟨hxy, hxB⟩
    have hxb : x ∈ (𝓡∂ 2).boundary K := connectedComponentIn_subset _ _ hxy
    rcases hxB with hx | ⟨y', hy', rfl⟩
    · exact absurd hx.2 (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 hxb)
    · have h1 : connectedComponentIn ((𝓡∂ 2).boundary K) y' =
          connectedComponentIn ((𝓡∂ 2).boundary K) y :=
        (connectedComponentIn_eq (hpick y' hy').1).trans (connectedComponentIn_eq hxy).symm
      exact congrArg pick h1

/-- **Triangulation from one point on every circle.**  If `P` contains a set `B` with exactly one
point on every boundary circle and with all the interior points of `P`, and `(K, B)` is not the
monogon, then `K ∖ P` has a smooth ideal triangulation. -/
theorem exists_idealTriangulation_isSmooth_compl_of_marked_subset {K : Type u} [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [ConnectedSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] (oK : Manifold.Orientation (𝓡∂ 2) K) {P B : Set K} (hfin : P.Finite)
    (hbd : ((𝓡∂ 2).boundary K).Nonempty) (hBP : B ⊆ P) (hPB : P ∩ (𝓡∂ 2).interior K ⊆ B)
    (hB : ∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ B)
    (hBne : ¬ IsOfType ↥((𝓡∂ 2).interior K \ B) 0 0 1) (U : Opens K) (hU : (U : Set K) = Pᶜ) :
    ∃ (F E : Type) (lam : IdealTriangulation U F E),
      lam.IsSmooth (𝓡∂ 2) (oK.restrictOpens U) := by
  have hBfin : B.Finite := hfin.subset hBP
  let U₁ : Opens K := ⟨Bᶜ, hBfin.isClosed.isOpen_compl⟩
  obtain ⟨F₁, E₁, lam₁, h₁⟩ :=
    exists_idealTriangulation_isSmooth_of_marked oK hBfin hbd hB hBne U₁ rfl
  -- the other points of `P` are boundary points of `K ∖ B`
  have hZfin : (Subtype.val ⁻¹' P : Set U₁).Finite := hfin.preimage Subtype.val_injective.injOn
  have hZb : (Subtype.val ⁻¹' P : Set U₁) ⊆ (𝓡∂ 2).boundary U₁ := fun z hz => by
    rw [ModelWithCorners.boundary_open]
    by_contra hzb
    have hzi : (z : K) ∈ (𝓡∂ 2).interior K := by
      rw [← ModelWithCorners.compl_boundary]
      exact hzb
    exact z.2 (hPB ⟨hz, hzi⟩)
  let W : Opens U₁ := ⟨(Subtype.val ⁻¹' P)ᶜ, hZfin.isClosed.isOpen_compl⟩
  obtain ⟨F, E, lam, hlam⟩ := h₁.exists_isSmooth_compl_finite hZfin hZb W rfl
  have himg : Subtype.val '' (W : Set U₁) = U := by
    rw [hU]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x, fun h => hx (hBP h)⟩, hx, rfl⟩
  obtain ⟨lam', hlam'⟩ := (IdealTriangulation.exists_isSmooth_iff_of_image_eq
    (fun x _ => Manifold.isLocalDiffeomorph_subtype_val U₁ x) Subtype.val_injective.injOn himg
    fun x _ => oK.restrictOpens_preserves U₁ x).1 ⟨lam, hlam⟩
  exact ⟨F, E, lam', hlam'⟩

/-- **The compact connected case.**  Let `K` be a compact connected oriented surface with
non-empty boundary and `P` a finite set of points of `K` with a point on every boundary circle
and a point in the interior.  Then `K ∖ P` has a smooth ideal triangulation.

One point of `P` is kept on every boundary circle, with all the interior points of `P`: the
complement of these points is triangulated as a glued space of ideal triangles, and the other
points of `P`, which lie on its boundary, are then removed by subdividing triangles. -/
theorem exists_idealTriangulation_isSmooth_compl_of_connected {K : Type u} [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [ConnectedSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] (oK : Manifold.Orientation (𝓡∂ 2) K) {P : Set K} (hfin : P.Finite)
    (hbd : ((𝓡∂ 2).boundary K).Nonempty)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary K,
      (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty)
    (hPi : (P ∩ (𝓡∂ 2).interior K).Nonempty) (U : Opens K) (hU : (U : Set K) = Pᶜ) :
    ∃ (F E : Type) (lam : IdealTriangulation U F E),
      lam.IsSmooth (𝓡∂ 2) (oK.restrictOpens U) := by
  obtain ⟨B, hBP, hPB, hB⟩ := exists_marked_subset hP
  refine exists_idealTriangulation_isSmooth_compl_of_marked_subset oK hfin hbd hBP hPB hB
    (fun h => ?_) U hU
  obtain ⟨x, hx⟩ := hPi
  obtain ⟨y, hy⟩ := hbd
  obtain ⟨z, ⟨hzy, hzB⟩, -⟩ := hB y hy
  have h2 : 1 < B.ncard := (Set.one_lt_ncard (hfin.subset hBP)).2 ⟨x, hPB hx, z, hzB, fun he =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1
      (show x ∈ (𝓡∂ 2).boundary K by rw [he]; exact connectedComponentIn_subset _ _ hzy) hx.2⟩
  obtain ⟨g, hg⟩ := exists_isOfType_interior_diff_of_marked oK (hfin.subset hBP) hB
  have h1 := hg.eulerCharacteristic_eq_of_punctured
  rw [h.eulerCharacteristic_eq_of_punctured] at h1
  push_cast at h1
  omega

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **One component.**  Let `C` be a connected part of a punctured bordered surface `S` that is
open and closed and contains a boundary point, and let `Q` be a finite set of interior points of
`S`, one of them in `C`.  Then `C ∖ Q` has a smooth ideal triangulation.

The part `C` is a compact connected surface `K` minus a finite set `P`, and `C ∖ Q` is `K` minus
`P` and the points of `Q` in `C`. -/
theorem IsPuncturedBordered.exists_idealTriangulation_isSmooth_of_isConnected
    (hS : IsPuncturedBordered o) {C : Set S} (hC : IsClopen C) (hconn : IsConnected C)
    (hbd : (C ∩ (𝓡∂ 2).boundary S).Nonempty) {Q : Set S} (hQ : Q.Finite)
    (hQint : Q ⊆ (𝓡∂ 2).interior S) (hQC : (Q ∩ C).Nonempty) (V : Opens S)
    (hV : (V : Set S) = C \ Q) :
    ∃ (F E : Type) (lam : IdealTriangulation V F E),
      lam.IsSmooth (𝓡∂ 2) (o.restrictOpens V) := by
  let X : Opens S := ⟨C, hC.isOpen⟩
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, -, hb, hU, ho⟩ :=
    hS.restrictOpens_of_isClosed X hC.isClosed hbd
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hconn
  have : ConnectedSpace U := e.surjective.connectedSpace e.continuous
  have : ConnectedSpace K := connectedSpace_of_opens_eq_compl_finite hP hU
  have : T2Space X := e.toHomeomorph.symm.t2Space
  let j : X → K := fun x => (e x : K)
  have hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j := fun x =>
    (e.isLocalDiffeomorph x).comp (𝓡∂ 2) K (Manifold.isLocalDiffeomorph_subtype_val U (e x))
  have hjinj : Function.Injective j := Subtype.val_injective.comp e.injective
  have hjP : ∀ x, j x ∉ P := fun x hx => by
    have h1 : j x ∈ (U : Set K) := (e x).2
    rw [hU] at h1
    exact h1 hx
  have hsurj : ∀ y ∉ P, ∃ x, j x = y := fun y hy => by
    have h1 : y ∈ (U : Set K) := by rw [hU]; exact hy
    exact ⟨e.symm ⟨y, h1⟩, by simp [j]⟩
  have hQX : (Subtype.val ⁻¹' Q : Set X).Finite := hQ.preimage Subtype.val_injective.injOn
  have hfin : (P ∪ j '' (Subtype.val ⁻¹' Q)).Finite := hP.union (hQX.image j)
  have hbdK : ((𝓡∂ 2).boundary K).Nonempty := by
    obtain ⟨x, hxC, hxb⟩ := hbd
    have h1 : (⟨x, hxC⟩ : X) ∈ (𝓡∂ 2).boundary X := by
      rw [ModelWithCorners.boundary_open]
      exact hxb
    rw [← hj.preimage_boundary (by simp)] at h1
    exact ⟨_, h1⟩
  have hPi : ((P ∪ j '' (Subtype.val ⁻¹' Q)) ∩ (𝓡∂ 2).interior K).Nonempty := by
    obtain ⟨q, hqQ, hqC⟩ := hQC
    have h1 : (⟨q, hqC⟩ : X) ∈ (𝓡∂ 2).interior X := by
      rw [ModelWithCorners.interior_open]
      exact hQint hqQ
    rw [← hj.preimage_interior (by simp)] at h1
    exact ⟨_, Or.inr ⟨⟨q, hqC⟩, hqQ, rfl⟩, h1⟩
  obtain ⟨F, E, lam, hlam⟩ := exists_idealTriangulation_isSmooth_compl_of_connected oK hfin hbdK
    (fun y hy => (hb y hy).mono (inter_subset_inter_right _ subset_union_left)) hPi
    ⟨_, hfin.isClosed.isOpen_compl⟩ rfl
  let VX : Opens X := ⟨(Subtype.val ⁻¹' Q)ᶜ, hQX.isClosed.isOpen_compl⟩
  have himg : j '' VX = (P ∪ j '' (Subtype.val ⁻¹' Q))ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rintro (h | ⟨x', hx', hxx⟩)
      · exact hjP x h
      · exact hx (hjinj hxx ▸ hx')
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y fun h => hy (Or.inl h)
      exact ⟨x, fun hx => hy (Or.inr ⟨x, hx, rfl⟩), rfl⟩
  have himg' : Subtype.val '' (VX : Set X) = V := by
    rw [hV]
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨hxC, hxQ⟩
      exact ⟨⟨x, hxC⟩, hxQ, rfl⟩
  have h1 : ∃ lam : IdealTriangulation VX F E,
      lam.IsSmooth (𝓡∂ 2) ((o.restrictOpens X).restrictOpens VX) :=
    (IdealTriangulation.exists_isSmooth_iff_of_image_eq (fun x _ => hj x) hjinj.injOn himg
      fun x _ => ho x).2 ⟨lam, hlam⟩
  obtain ⟨lam', hlam'⟩ := (IdealTriangulation.exists_isSmooth_iff_of_image_eq
    (fun x _ => Manifold.isLocalDiffeomorph_subtype_val X x) Subtype.val_injective.injOn himg'
    fun x _ => o.restrictOpens_preserves X x).1 h1
  exact ⟨F, E, lam', hlam'⟩

/-- **Ideal triangulations of punctured bordered surfaces with interior punctures.**  Let `S₀` be
a punctured bordered surface all of whose components have boundary, and `Q` a finite set of
interior points of `S₀` that meets every component.  Then `S₀ ∖ Q` has a smooth ideal
triangulation: each of the finitely many components of `S₀`, minus its points of `Q`, has one. -/
theorem IsPuncturedBordered.exists_idealTriangulation_isSmooth_compl {S₀ : Type u}
    [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} (hS₀ : IsPuncturedBordered o₀)
    (hbd : ∀ x : S₀, (connectedComponent x ∩ (𝓡∂ 2).boundary S₀).Nonempty)
    {Q : Set S₀} (hQ : Q.Finite) (hQint : Q ⊆ (𝓡∂ 2).interior S₀)
    (hQ1 : ∀ x : S₀, (Q ∩ connectedComponent x).Nonempty)
    (V₀ : Opens S₀) (hV₀ : (V₀ : Set S₀) = Qᶜ) :
    ∃ (F E : Type) (lam : IdealTriangulation V₀ F E),
      lam.IsSmooth (𝓡∂ 2) (o₀.restrictOpens V₀) := by
  have := hS₀.finite_connectedComponents
  have := hS₀.t2Space
  have hopen : ∀ c : ConnectedComponents S₀,
      IsOpen ((ConnectedComponents.mk ⁻¹' {c} : Set S₀) \ Q) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact (isClopen_connectedComponent x).isOpen.sdiff hQ.isClosed
  refine IdealTriangulation.exists_isSmooth_iUnion finrank_euclideanSpace_fin
    (fun c => (⟨_, hopen c⟩ : Opens S₀)) ?_ V₀ ?_ fun c => ?_
  · intro c c' hcc
    refine disjoint_left.2 fun x hx hx' => hcc ?_
    exact hx.1.symm.trans hx'.1
  · rw [hV₀]
    ext x
    simp only [mem_compl_iff, mem_iUnion, Opens.coe_mk, mem_sdiff, mem_preimage,
      mem_singleton_iff]
    exact ⟨fun hx => ⟨_, rfl, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine hS₀.exists_idealTriangulation_isSmooth_of_isConnected (C := connectedComponent x)
      (isClopen_connectedComponent x) isConnected_connectedComponent
      (hbd x) hQ hQint (hQ1 x) _ ?_
    rw [Opens.coe_mk, connectedComponents_preimage_singleton]

end Surface
