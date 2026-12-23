/-
Two families of tori in general position: the setting of the least number of circles.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.SameZeros
import Canon.Manifold3.TorusDecomposition.Proofs.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CircleDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingOfTransverse
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# Sets of tori in general position

Two compact sets in the interior are transverse when they are regular levels of smooth functions
whose differentials are independent at the common points.  Then they cross in the interior in
finitely many circles.  A smooth isotopy makes the tori of one decomposition transverse to those
of another, and a moved copy that agrees near the common points with a transverse one is
transverse.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isMovedTo_isTransverse`: the first position.
* `NormalSurfaces.TorusUniqueness.IsTransverse.exists_crossing`: the crossing and its circles.
* `NormalSurfaces.TorusUniqueness.IsTransverse.of_eventuallyEq`: transversality is local at the
  common points.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.TorusUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Two compact sets of the interior are regular levels of smooth functions with independent
differentials at their common points. -/
structure IsTransverse (S B : Set M) : Prop where
  isCompact_left : IsCompact S
  isCompact_right : IsCompact B
  subset_left : S ⊆ (𝓡∂ 3).interior M
  subset_right : B ⊆ (𝓡∂ 3).interior M
  exists_functions : ∃ (U V : Set M) (F G : M → ℝ), IsOpen U ∧ IsOpen V ∧
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G ∧
    S = {x ∈ U | F x = 0} ∧ B = {x ∈ V | G x = 0} ∧
    (∀ x ∈ S, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x ≠ 0) ∧
    (∀ x ∈ B, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x ≠ 0) ∧
    ∀ x ∈ S ∩ B, ∃ v : E3,
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v = (0 : ℝ) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x v ≠ (0 : ℝ)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Interior points of the smooth manifold are interior points of the space. -/
theorem mem_manifoldInterior {x : M} (hx : x ∈ (𝓡∂ 3).interior M) :
    x ∈ Canon.manifoldInterior 3 M := by
  by_contra h
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
    (Canon.manifoldBoundary_eq_boundary.subset h)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A functional with a value other than zero. -/
theorem exists_apply_ne_zero {G : M → ℝ} {x : M} (h : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x ≠ 0) :
    ∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x w ≠ (0 : ℝ) := by
  by_contra hno
  push Not at hno
  exact h (ContinuousLinearMap.ext hno)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The relation does not depend on the order of the sets. -/
theorem IsTransverse.symm {S B : Set M} (h : IsTransverse S B) : IsTransverse B S := by
  obtain ⟨hS, hB, hSi, hBi, U, V, F, G, hU, hV, hF, hG, hSU, hBV, hFr, hGr, hind⟩ := h
  refine ⟨hB, hS, hBi, hSi, V, U, G, F, hV, hU, hG, hF, hBV, hSU, hGr, hFr, fun x hx => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hind x ⟨hx.2, hx.1⟩
  obtain ⟨w, hw⟩ := exists_apply_ne_zero (hGr x hx.1)
  let f : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x
  let g : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x
  have hfv : f v ≠ 0 := hv'
  have hgv : g v = 0 := hv
  refine ⟨w - (f w / f v) • v, ?_, ?_⟩
  · show f (w - (f w / f v) • v) = 0
    simp [div_mul_cancel₀ _ hfv]
  · show g (w - (f w / f v) • v) ≠ 0
    rw [map_sub, map_smul, hgv, smul_zero, sub_zero]
    exact hw

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A moved set is the image of the set under a diffeomorphism. -/
theorem IsMovedTo.exists_diffeomorph {U A B : Set M} (h : IsMovedTo U A B) :
    ∃ φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, φ '' A = B :=
  let ⟨_, ψ, _, _, _, _, _, _, h1⟩ := h
  ⟨ψ 1, h1⟩

/-- A smooth isotopic copy of the tori of a decomposition is the union of those of one. -/
theorem IsMovedTo.exists_isTorusDecomposition {U B : Set M} {𝒯 : Set (Set M)}
    (h : IsMovedTo U (⋃₀ 𝒯) B) (h' : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    ∃ 𝒮 : Set (Set M), Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮 ∧ ⋃₀ 𝒮 = B := by
  obtain ⟨φ, hφ⟩ := h.exists_diffeomorph
  exact ⟨image φ '' 𝒯, TorusFamily.isTorusDecomposition_image φ h', by
    rw [← hφ, image_sUnion]⟩

variable [T2Space M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The union of the tori of a decomposition is a compact subset of the interior. -/
theorem isCompact_sUnion_tori {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    IsCompact (⋃₀ 𝒯) ∧ ⋃₀ 𝒯 ⊆ (𝓡∂ 3).interior M :=
  ⟨(TorusFamily.finite h).isCompact_sUnion fun _ hT =>
      TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hT),
    sUnion_subset fun _ hT =>
      TorusFamily.subset_interior_of_mem h hT⟩

/-- **The first position**: the tori of the second decomposition can be moved transverse to
those of the first. -/
theorem exists_isMovedTo_isTransverse [SecondCountableTopology M] [CompactSpace M]
    {𝒯 𝒯' : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯') :
    ∃ B, IsMovedTo univ (⋃₀ 𝒯') B ∧ IsTransverse (⋃₀ 𝒯) B := by
  obtain ⟨φ, hmov, U, V, F, G, hfun⟩ := TorusFamily.exists_transverse_image h' h
  obtain ⟨hB, hBi⟩ := isCompact_sUnion_tori (TorusFamily.isTorusDecomposition_image φ h')
  obtain ⟨hS, hSi⟩ := isCompact_sUnion_tori h
  exact ⟨_, hmov, IsTransverse.symm ⟨hB, hS, hBi, hSi, U, V, F, G, hfun⟩⟩

/-- **Transversality is local at the common points.** -/
theorem IsTransverse.of_eventuallyEq
    {𝒮 : Set (Set M)} {S B : Set M} (h : IsTransverse S B)
    (h' : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hloc : ∀ x ∈ S ∩ ⋃₀ 𝒮, ∀ᶠ y in 𝓝 x, (y ∈ ⋃₀ 𝒮 ↔ y ∈ B)) :
    IsTransverse S (⋃₀ 𝒮) := by
  obtain ⟨hS, -, hSi, -, U, V, F, G, hU, hV, hF, hG, hSU, hBV, hFr, hGr, hind⟩ := h
  obtain ⟨V', G', hV', hG', hBV', hG'r⟩ := TorusFamily.exists_definingFunction_tori h'
  obtain ⟨hB', hB'i⟩ := isCompact_sUnion_tori h'
  refine ⟨hS, hB', hSi, hB'i, U, V', F, G', hU, hV', hF, hG', hSU, hBV', hFr, hG'r,
    fun x hx => ?_⟩
  have hxB : x ∈ B := (hloc x hx).self_of_nhds.1 hx.2
  obtain ⟨v, hv, hv'⟩ := hind x ⟨hx.1, hxB⟩
  obtain ⟨hxV, hxG⟩ := hBV.subset hxB
  refine ⟨v, mfderiv_eq_zero_of_same_zeros hV hG.contMDiffOn hG' hxV (hSi hx.1) hxG
    (exists_apply_ne_zero (hGr x hxB)) ?_ hv, hv'⟩
  filter_upwards [hloc x hx, hV.mem_nhds hxV] with y hy hyV hy0
  exact (hBV'.subset (hy.2 (hBV.superset ⟨hyV, hy0⟩))).2

/-- A transverse set is a smooth two-sided surface. -/
theorem IsTransverse.isSmoothTwoSidedSurface {S B : Set M} (h : IsTransverse S B) :
    Canon.IsSmoothTwoSidedSurface S := by
  obtain ⟨hS, -, hSi, -, U, -, F, -, hU, -, hF, -, hSU, -, hFr, -, -⟩ := h
  refine ⟨hS.isClosed, U, F, hU, hF.contMDiffOn, hSU, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := exists_apply_ne_zero (hFr x hx)
  exact ⟨w, fun hb => absurd hb
    (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hSi hx)), hw⟩

/-- A transverse set has plane charts. -/
theorem IsTransverse.hasPlaneCharts {S B : Set M}
    (h : IsTransverse S B) :
    Canon.HasPlaneCharts ↥(S ∩ Canon.manifoldInterior 3 M) := by
  have hs := h.isSmoothTwoSidedSurface
  have hint : Canon.manifoldInterior 2 S = univ := by
    refine Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun x hx => ?_)
    exact (hs.mem_boundary_iff x).1 hx (mem_manifoldInterior (h.subset_left x.2))
  intro z
  obtain ⟨c, hc⟩ := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hint ⟨z.1, z.2.1⟩
  refine ⟨(Homeomorph.setCongr (inter_eq_left.2 fun x hx =>
    mem_manifoldInterior (h.subset_left hx))).toOpenPartialHomeomorph.trans c, ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
  exact ⟨trivial, hc⟩

/-- **Transverse sets cross in circles.** -/
theorem IsTransverse.exists_crossing [CompactSpace M] {S B : Set M}
    (h : IsTransverse S B) :
    Nonempty (Canon.Crossing S B (Canon.manifoldInterior 3 M)) ∧
      ∀ p ∈ S ∩ B, ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ B := by
  obtain ⟨hS, hB, hSi, hBi, U, V, F, G, hU, hV, hF, hG, rfl, rfl, hFr, hGr, hind⟩ := h
  have hcap : {x ∈ U | F x = 0} ∩ {x ∈ V | G x = 0} ∩ Canon.manifoldInterior 3 M =
      {x ∈ U | F x = 0} ∩ {x ∈ V | G x = 0} :=
    inter_eq_left.2 fun x hx => mem_manifoldInterior (hSi hx.1)
  have hnb : ∀ {x}, x ∈ (𝓡∂ 3).interior M → x ∉ (𝓡∂ 3).boundary M := fun {x} hx =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
  have hC : IsCompact ({x ∈ U | F x = 0} ∩ {x ∈ V | G x = 0}) := hS.inter_right hB.isClosed
  obtain ⟨X, -⟩ := Canon.exists_crossing_of_transverse hU hF.contMDiffOn hS.isClosed
    (fun x hx => (exists_apply_ne_zero (hFr x hx)).imp fun w hw =>
      ⟨fun hb => absurd hb (hnb (hSi hx)), hw⟩)
    hV hG.contMDiffOn hB.isClosed
    (fun x hx => (exists_apply_ne_zero (hGr x hx)).imp fun w hw =>
      ⟨fun hb => absurd hb (hnb (hBi hx)), hw⟩)
    (hcap.symm ▸ hC) isOpen_univ isClosed_empty (fun _ h => h.2.elim)
    fun x hx => hind x hx.1
  have harcs := Canon.hasArcs_transverse_inter hU hF.contMDiffOn hV hG.contMDiffOn
    (fun x hx => exists_apply_ne_zero (hGr x hx.1.2)) fun x hx => hind x hx.1
  rw [hcap] at harcs
  exact ⟨⟨X⟩, fun p hp => harcs.exists_circle_mem hC hp⟩

/-- The circles of two transverse sets are finitely many. -/
theorem IsTransverse.finite_circlesIn [SecondCountableTopology M] [CompactSpace M] {S B : Set M}
    (h : IsTransverse S B) : (Canon.circlesIn (S ∩ B)).Finite := by
  obtain ⟨⟨X⟩, hcirc⟩ := h.exists_crossing
  have hcap : S ∩ B ∩ Canon.manifoldInterior 3 M = S ∩ B :=
    inter_eq_left.2 fun x hx => mem_manifoldInterior (h.subset_left hx.1)
  rw [← hcap]
  refine X.finite_circlesIn h.hasPlaneCharts fun p hp => ?_
  obtain ⟨γ, hγ, hp', hsub⟩ := hcirc p hp.1
  exact ⟨_, ⟨γ, hγ, rfl, hsub.trans hcap.ge⟩, hp'⟩

end NormalSurfaces.TorusUniqueness
