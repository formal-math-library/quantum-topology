/-
The manifold of a mapping class does not depend on the representative.
-/
import Canon.Lemmas.Manifold3.RegluingIsotopy
import Canon.Lemmas.Manifold3.RegluingPieces
import Canon.Lemmas.Surface.ExtensionIsotopy
import Canon.Surface.MappingClassRegluing

/-!
# Independence of the representative

Two representatives of a mapping class of a compact surface are joined by an isotopy fixing the
boundary.  When the surface meets the rest of the splitting surface only in its boundary, the
stages extend by the identity, so the two regluings are homeomorphic.

## Main results

* `Surface.IsMappingClassRegluing.isRegluing_extension`: the manifold of a mapping class is the
  regluing by the extension of every representative.
* `Surface.IsMappingClassRegluing.nonempty_homeomorph`: the manifold of a mapping class is
  well defined up to homeomorphism.
* `Surface.IsMappingClassRegluing.nonempty_homeomorph_of_range_eq`: in particular for a class of
  the whole splitting surface.
-/

open Set Function Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Surface.IsMappingClassRegluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  {o : Manifold.Orientation J S}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] {oN' : Manifold.Orientation (𝓡 3) N'}
  {H₁ H₂ : Set M} {e : S → M} {φ : Mod o (∅ : Set S)}

/-- **The manifold of a mapping class is the regluing by the extension of any representative**,
for a compact surface that meets the rest of the splitting surface only in its boundary. -/
theorem isRegluing_extension [CompactSpace S]
    (hfr : ∀ x : S, e x ∈ closure ((H₁ ∩ H₂) \ range e) → x ∈ J.boundary S)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) {f' : diffeoGroup o (∅ : Set S)}
    (hf' : QuotientGroup.mk f' = φ) {ψ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (hψe' : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ' y : M) = e ((f' : S ≃ₜ S) x))
    (hψi' : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ' y = y) :
    Manifold3.IsRegluing H₁ H₂ ψ' N := by
  obtain ⟨-, -, he, hr, f, ψ, hf, hψe, hψi, hN⟩ := h
  obtain ⟨L, hLb, hL0, hL1⟩ :=
    exists_isotopy_extension hfr he hr (hf.trans hf'.symm) hψe hψi hψe' hψi'
  obtain ⟨hs, -, j₁, j₂, h₁, h₂, hu, hi, hg, -, -⟩ := hN
  refine Manifold3.IsRegluing.nonempty_homeomorph_of_isotopic hs L hLb hL0 hL1
    (.of_isClosedEmbedding h₁ h₂ ?_ ?_ hg) ⟨Homeomorph.refl _⟩
  · rwa [range_domRestrict, range_domRestrict]
  · rw [range_domRestrict, range_domRestrict, hi]
    ext y
    simp [Set.domRestrict, and_comm]

/-- **The manifold of a mapping class does not depend on the representative.** -/
theorem nonempty_homeomorph [CompactSpace S]
    (hfr : ∀ x : S, e x ∈ closure ((H₁ ∩ H₂) \ range e) → x ∈ J.boundary S)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') : Nonempty (N ≃ₜ N') := by
  obtain ⟨-, -, -, -, f, ψ, hf, hψe, hψi, -⟩ := id h
  obtain ⟨g⟩ := isRegluing_extension hfr h hf hψe hψi
  obtain ⟨g'⟩ := isRegluing_extension hfr h' hf hψe hψi
  exact ⟨g.trans g'.symm⟩

/-- **For a class of the whole splitting surface the manifold does not depend on the
representative.** -/
theorem nonempty_homeomorph_of_range_eq [CompactSpace S] (he : range e = H₁ ∩ H₂)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') : Nonempty (N ≃ₜ N') :=
  nonempty_homeomorph (fun x hx => by simp [he] at hx) h h'

end Surface.IsMappingClassRegluing
