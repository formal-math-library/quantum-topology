/-
The manifolds of mapping classes: orientation and the Torelli group.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.IsotopicGluing
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.StableMappingClass.BirmanCraggs.HomologySphere
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Regluing
import Canon.Lemmas.StableMappingClass.BirmanCraggs.TorelliExtension
import Canon.Lemmas.Surface.MappingClassRegluingRepresentative

/-!
# The manifold of a mapping class with its orientation, and Torelli classes

Two manifolds of one mapping class are homeomorphic by a map that, on an open subset, is smooth
and carries the one orientation to the other.  For a surface with one boundary circle in the
Heegaard surface of a simply connected manifold, the manifolds of Torelli classes are integral
homology spheres.

## Main results

* `Surface.IsMappingClassRegluing.exists_homeomorph_preservesAt`: independence of the
  representative, with orientation.
* `Surface.IsMappingClassRegluing.forall_hom_eq_one_of_mem_torelliGroup`: the group of the
  manifold of a Torelli class has no homomorphism to a commutative group other than the trivial
  one.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface.IsMappingClassRegluing

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {H₁ H₂ : Set M}

/-- The manifold of a mapping class is Hausdorff and compact. -/
theorem t2Space_compactSpace {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold J ∞ S] {o : Manifold.Orientation J S} {e : S → M} {φ : Mod o (∅ : Set S)}
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) : T2Space N ∧ CompactSpace N := by
  obtain ⟨-, ⟨g, hH⟩, -, -, f, ψ, -, -, -, hs, -, j₁, j₂, h₁, h₂, hu, -⟩ := h
  have := hH.compactSpace
  have : CompactSpace H₁ := isCompact_iff_compactSpace.1 hs.1.isCompact
  have : CompactSpace H₂ := isCompact_iff_compactSpace.1 hs.2.1.isCompact
  have hc := h₁.continuous.sumElim h₂.continuous
  have hsurj : Surjective (Sum.elim (H₁.domRestrict j₁) (H₂.domRestrict j₂)) := by
    intro y
    rcases hu.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  exact ⟨StableMappingClass.BirmanCraggs.t2Space_of_isClosedMap hc
    (h₁.isClosedMap.sumElim h₂.isClosedMap) hsurj, hsurj.compactSpace hc⟩

/-- **The oriented manifold of a mapping class does not depend on the representative**: two such
manifolds are connected and homeomorphic by a map that, on a nonempty open set, is smooth and
carries the one orientation to the other. -/
theorem exists_homeomorph_preservesAt {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold J ∞ S] {o : Manifold.Orientation J S} {e : S → M} {φ : Mod o (∅ : Set S)}
    {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    [IsManifold (𝓡 3) ∞ N'] {oN' : Manifold.Orientation (𝓡 3) N'}
    (hfr : ∀ x : S, e x ∈ closure ((H₁ ∩ H₂) \ range e) → x ∈ J.boundary S)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') :
    ConnectedSpace N ∧ ∃ (Φ : N ≃ₜ N') (U : Set N), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y ∧ oN.PreservesAt oN' Φ y := by
  have := h'.t2Space_compactSpace.1
  obtain ⟨hcS, ⟨g, hH⟩, he, hr, f, ψ, hf, hψe, hψi, hN⟩ := h
  obtain ⟨-, -, -, -, f', ψ', hf', hψe', hψi', hN'⟩ := h'
  have := hH.compactSpace
  obtain ⟨L, hLb, hL0, hL1⟩ :=
    exists_isotopy_extension hfr he hr (hf.trans hf'.symm) hψe hψi hψe' hψi'
  obtain ⟨hs, -, j₁, j₂, hd⟩ := FiniteTypeFoundations.Regluing.isOrientedRegluing_iff.1 hN
  obtain ⟨-, -, j₁', j₂', hd'⟩ := FiniteTypeFoundations.Regluing.isOrientedRegluing_iff.1 hN'
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hs.2.2.2.1
  let p : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one t
  let Γ : ℝ → (↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) := fun t =>
    (show Continuous (Equiv.ofBijective _ (hLb (p t))) from
      L.continuous.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
  obtain ⟨Φ, hΦ⟩ := hd.exists_homeomorph_of_isotopy hs hd' Γ
    (L.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
    (Homeomorph.ext fun x => by
      show L (p 0, x) = ψ x
      simpa [p] using hL0 x)
    (Homeomorph.ext fun x => by
      show L (p 1, x) = ψ' x
      simpa [p] using hL1 x)
  have hint : (interior H₁).Nonempty := by
    obtain ⟨c, hc⟩ := FiniteTypeFoundations.Regluing.exists_isBicollar hs
    obtain ⟨z⟩ : Nonempty ↥(H₁ ∩ H₂) := hH.isConnected_inter.nonempty.to_subtype
    refine ⟨c (z, -1), ?_⟩
    rw [FiniteTypeFoundations.Regluing.interior_fst_eq hs]
    exact ⟨(hc.mem_fst_iff z _).2 (by norm_num),
      fun hh => absurd ((hc.mem_snd_iff z _).1 hh) (by norm_num)⟩
  have hopen : IsOpen (j₁ '' interior H₁) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨P, hxP, hP⟩ := hd.isLocalDiffeomorphAt_fst hx
    have hsub : P '' (P.source ∩ interior H₁) ⊆ j₁ '' interior H₁ := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu.2, hP hu.1⟩
    refine mem_of_superset ((P.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (P.open_source.inter isOpen_interior) inter_subset_left).mem_nhds ?_) hsub
    exact ⟨x, ⟨hxP, hx⟩, (hP hxP).symm⟩
  refine ⟨hd.connectedSpace hH, Φ, j₁ '' interior H₁, hopen, hint.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hev : ∀ᶠ u in 𝓝 x, Φ (j₁ u) = j₁' u := by
    filter_upwards [isOpen_interior.mem_nhds hx] with u hu using hΦ u (interior_subset hu)
  have hl := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (hd.isLocalDiffeomorphAt_fst hx) (hd'.isLocalDiffeomorphAt_fst hx) hev
  refine ⟨hl.contMDiffAt, Manifold.Orientation.PreservesAt.of_comp_right (hd.preservesAt x hx)
    ((hd'.preservesAt x hx).congr_of_eventuallyEq (hev.mono fun u hu => hu.symm))
    (hl.contMDiffAt.mdifferentiableAt (by simp))
    ((hd.smooth_fst x hx).mdifferentiableAt (by simp))⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A one-holed surface meets the rest of the Heegaard surface only in its boundary circle. -/
theorem mem_boundary_of_isOfType {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g g' : ℕ}
    (hS : IsOfType S g 1 0) (hH : Manifold3.IsHeegaardSplitting g' H₁ H₂) {e : S → M}
    (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂) (x : S)
    (hx : e x ∈ closure ((H₁ ∩ H₂) \ range e)) : x ∈ (𝓡∂ 2).boundary S := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  by_contra hb
  have := hS.compactSpace
  let e' : S → ↥(H₁ ∩ H₂) := fun s => ⟨e s, hr (mem_range_self s)⟩
  have he' : IsEmbedding e' := he.codRestrict _ fun s => hr (mem_range_self s)
  have ho := StableMappingClass.BirmanCraggs.isOpen_image_compl_boundary hS.isTopologicalManifold
    (StableMappingClass.BirmanCraggs.exists_chart_inter hH) he'
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 ho
  have hxV : e x ∈ V := by
    have : e' x ∈ Subtype.val ⁻¹' V := hVe ▸ mem_image_of_mem _ hb
    exact this
  obtain ⟨y, hyV, hy, hyr⟩ := mem_closure_iff.1 hx V hV hxV
  obtain ⟨s, -, hs⟩ := hVe.subset (show (⟨y, hy⟩ : ↥(H₁ ∩ H₂)) ∈ Subtype.val ⁻¹' V from hyV)
  exact hyr ⟨s, congrArg Subtype.val hs⟩

/-- **The group of the manifold of a Torelli class has no homomorphism to a commutative group
other than the trivial one**, for a one-holed surface in a splitting of a simply connected
manifold. -/
theorem forall_hom_eq_one_of_mem_torelliGroup [SimplyConnectedSpace M] {S : Type}
    [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} (hS : IsOfType S g 1 0)
    {e : S → M} {φ : Mod o (∅ : Set S)} (hφ : φ ∈ torelliGroup o)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) :
    ∃ n₀ : N, PathConnectedSpace N ∧
      ∀ (A : Type) [CommGroup A] (χ : FundamentalGroup N n₀ →* A), χ = 1 := by
  have := h.t2Space_compactSpace.1
  obtain ⟨hcS, ⟨g', hH⟩, he, hr, f, ψ, hf, hψe, hψi, hN⟩ := id h
  subst hf
  obtain ⟨y₀, hy₀, hψ⟩ := StableMappingClass.BirmanCraggs.exists_fixed_forall_hom_eq o hS hH he hr
    hφ hψe hψi
  exact StableMappingClass.BirmanCraggs.exists_forall_hom_eq_one hH
    (isRegluing_extension (mem_boundary_of_isOfType hS hH he hr) h rfl hψe hψi) hy₀ hψ

end Surface.IsMappingClassRegluing
