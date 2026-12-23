import Canon.Export.CGP.IsotopyOff
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherNotions.KirbySlide.ImplantedIsotopy
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Topology.Knot.Khovanov.BarNatan.Movie

/-!
# Sets moved by an isotopy inside a region

The proofs on torus decompositions move subsets of a three-manifold by isotopies supported in a
region, `IsMovedTo`.  These are the stages of the isotopies `Export.IsIsotopicToIdOff`, and read in
a coordinate patch they are the ambient isotopies `BarNatan.IsotopicIn` of `Y × ℝ` whose region is
compact.

## Main results

* `Published3.Links.isMovedTo_iff_exists_isIsotopicToIdOff`: in every three-manifold.
* `Published3.Links.isMovedTo_image_iff`: in a coordinate patch.
-/

open Function Manifold Set NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A set is moved to another one inside `U` exactly when a map carries it there which is isotopic
to the identity in the complement of the points that are off `U` or on the boundary. -/
theorem isMovedTo_iff_exists_isIsotopicToIdOff {U A B : Set M} :
    IsMovedTo U A B ↔ ∃ h : M → M,
      Export.IsIsotopicToIdOff (𝓡∂ 3) (U ∩ (𝓡∂ 3).interior M)ᶜ h ∧ h '' A = B := by
  constructor
  · rintro ⟨K, ψ, hK, hU, hI, hfix, hs, h0, hB⟩
    exact ⟨ψ 1, ⟨ψ, ⟨hs, h0, K, hK, fun t x hx => hfix t hx⟩,
      ⟨K, hK, disjoint_compl_right_iff_subset.2 (subset_inter hU hI), fun t x hx => hfix t hx⟩,
      rfl⟩, hB⟩
  · rintro ⟨_, ⟨ψ, hψ, ⟨K, hK, hd, hfix⟩, rfl⟩, hB⟩
    have hKU := disjoint_compl_right_iff_subset.1 hd
    exact ⟨K, ψ, hK, hKU.trans inter_subset_left, hKU.trans inter_subset_right,
      fun t x hx => hfix t x hx, hψ.1, hψ.2.1, hB⟩

/-- **Moves in a coordinate patch.**  Let `q` map the product `Y × ℝ` diffeomorphically onto an open
subset of a three-manifold.  Then the image of `A` is moved to the image of `B` inside the image of
`U` exactly when `A` and `B` are ambient isotopic in a compact subset of `U`. -/
theorem isMovedTo_image_iff [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : Y × ℝ → M}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, Y × ℝ) (𝓡∂ 3) ∞ q) (hinj : Injective q)
    {U A B : Set (Y × ℝ)} : IsMovedTo (q '' U) (q '' A) (q '' B) ↔
      ∃ K ⊆ U, IsCompact K ∧ BarNatan.IsotopicIn K A B := by
  have hint : ∀ z, (𝓡∂ 3).IsInteriorPoint (q z) := fun z =>
    ((hq z).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  constructor
  · rintro ⟨K, ψ, hK, hKU, -, hfix, hs, h0, hB⟩
    have hg : ∀ {y}, y ∈ range q → ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Y × ℝ) ∞ (invFunOn q univ) y := by
      rintro _ ⟨z, rfl⟩
      exact (isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ z)
        (hq z)).contMDiffAt
    have hgq : ∀ z, invFunOn q univ (q z) = z := fun z =>
      hinj.injOn.leftInvOn_invFunOn (mem_univ z)
    have hqg : ∀ {y}, y ∈ range q → q (invFunOn q univ y) = y := by
      rintro _ ⟨z, rfl⟩
      rw [hgq]
    have hKr : K ⊆ range q := hKU.trans (image_subset_range q U)
    have hr : ∀ s z, ψ s (q z) ∈ range q := fun s z => by
      by_contra h
      have h' : ψ s (q z) = q z := (ψ s).injective (hfix s fun hy => h (hKr hy))
      exact h ((congrArg (· ∈ range q) h').mpr (mem_range_self z))
    have hr' : ∀ s z, (ψ s).symm (q z) ∈ range q := fun s z => by
      by_contra h
      have h' : ψ s ((ψ s).symm (q z)) = (ψ s).symm (q z) := hfix s fun hy => h (hKr hy)
      rw [Diffeomorph.apply_symm_apply] at h'
      exact h (h' ▸ mem_range_self z)
    have hp : ContMDiff 𝓘(ℝ, ℝ × (Y × ℝ)) (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ∞
        fun p : ℝ × (Y × ℝ) => (p.1, q p.2) :=
      contDiff_fst.contMDiff.prodMk (hq.contMDiff.comp contDiff_snd.contMDiff)
    refine ⟨q ⁻¹' K, fun z hz => ?_, ?_, fun p => invFunOn q univ (ψ p.1 (q p.2)),
      fun p => invFunOn q univ ((ψ p.1).symm (q p.2)), contMDiff_iff_contDiff.1 fun p => ?_,
      contMDiff_iff_contDiff.1 fun p => ?_, fun s x => ⟨?_, ?_⟩, fun x => ?_, fun s x hx => ?_, ?_⟩
    · exact hinj.mem_set_image.1 (hKU hz)
    · exact (hq.isLocalHomeomorph.isOpenEmbedding_of_injective
        hinj).isInducing.isCompact_preimage' hK hKr
    · exact (hg (hr p.1 p.2)).comp p (hs.comp hp p)
    · refine (hg (hr' p.1 p.2)).comp p ((contMDiffAt_symm_family hs ?_).comp p (hp p))
      obtain ⟨z, hz⟩ := hr' p.1 p.2
      exact hz ▸ hint z
    · simp only [hqg (hr s x), Diffeomorph.symm_apply_apply, hgq]
    · simp only [hqg (hr' s x), Diffeomorph.apply_symm_apply, hgq]
    · simp only [h0, Diffeomorph.coe_refl, id, hgq]
    · simp only [hfix s hx, id, hgq]
    · refine hinj.image_injective (Eq.trans ?_ hB)
      rw [image_image, image_image]
      exact image_congr fun z _ => hqg (hr 1 z)
  · rintro ⟨K, hKU, hK, Φ, Ψ, hΦ, hΨ, hinv, h0, hfix, rfl⟩
    obtain ⟨ψ, ⟨h1, h2, -⟩, h3, h4⟩ := FurtherNotions.exists_isCompactlySupportedIsotopy
      (Θ := fun s x => Φ (s, x)) (q := q) (U := univ) ⟨hΦ, h0, ⟨fun s x => Ψ (s, x), hΨ, hinv⟩,
        K, hK, subset_univ K, fun s x hx => hfix s x hx⟩ isOpen_univ (fun z _ => hq z)
      hinj.injOn
    refine ⟨q '' K, ψ, hK.image hq.contMDiff.continuous, image_mono hKU, ?_, fun t y hy => ?_, h1,
      h2, ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      exact hint z
    · by_cases h : y ∈ q '' univ
      · obtain ⟨z, -, rfl⟩ := h
        rw [h4 t z (mem_univ z), hfix t z fun hz => hy (mem_image_of_mem q hz), id]
      · exact h3 t y h
    · rw [image_image, image_image]
      exact image_congr fun z _ => h4 1 z (mem_univ z)

end Published3.Links
