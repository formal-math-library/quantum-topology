/-
Isotopy of ideal triangulations in the two parts of the library.
-/
import Canon.Lemmas.SharedLemmasB.PunctureIsotopy
import Canon.Lemmas.Links3.Proofs.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Moves

/-!
# Isotopic ideal triangulations

`Canon.IdealTriangulation.IsIsotopic` asks for an isotopy of the closed surface that fixes the
marked points and carries the edges of one triangulation to those of the other.
`Surface.IdealTriangulation.IsIsotopic` asks for an isotopy of the surface without its marked
points.  An isotopy of the punctured surface extends over the punctures, so the two relations are
the same.

## Main results

* `Published3.Links.isReindexing_iff`: triangulations that agree up to isotopy and re-indexing.
* `Published3.Links.isIsotopic_iff`: isotopic triangulations.
-/

open Set
open scoped Manifold

namespace Published3.Links

variable {M : Canon.MarkedSurface}

/-- A homeomorphism of the punctured surface is isotopic to the identity exactly when it is the
restriction of a homeomorphism of the closed surface isotopic to the identity relative to the
marked points. -/
theorem isotopicB_refl_iff_isIsotopicToId {h : M.punctured ≃ₜ M.punctured} :
    (Homeomorph.refl M.punctured).IsotopicB h ↔
      ∃ φ : M.carrier ≃ₜ M.carrier, Canon.MarkedSurface.IsIsotopicToId φ ∧
        ∀ x : M.punctured, φ x = h x := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M.carrier
  have hmem : ∀ x, x ∉ M.punctured ↔ x ∈ M.marked := fun x => not_not
  have hfin : (M.punctured : Set M.carrier)ᶜ.Finite :=
    M.marked.finite_toSet.subset fun x hx => (hmem x).1 hx
  rw [SharedLemmasB.PunctureIsotopy.isotopicB_refl_iff hfin]
  constructor
  · rintro ⟨φ, F, hφ, h1, h2, h3, h4⟩
    exact ⟨φ, ⟨F, h1, h2, h3, fun t p hp => h4 t p ((hmem p).2 hp)⟩, hφ⟩
  · rintro ⟨φ, ⟨F, h1, h2, h3, h4⟩, hφ⟩
    exact ⟨φ, F, hφ, h1, h2, h3, fun t p hp => h4 t p ((hmem p).1 hp)⟩

/-- A homeomorphism isotopic to the identity relative to the marked points restricts to the
punctured surface. -/
theorem exists_restriction {φ : M.carrier ≃ₜ M.carrier}
    (hφ : Canon.MarkedSurface.IsIsotopicToId φ) :
    ∃ h : M.punctured ≃ₜ M.punctured, ∀ x : M.punctured, φ x = h x := by
  refine ⟨φ.subtype fun x => ?_, fun x => rfl⟩
  have hfix : ∀ p ∈ M.marked, φ p = p := fun p hp => hφ.apply_marked hp
  change x ∉ M.marked ↔ φ x ∉ M.marked
  refine not_congr ⟨fun hx => by rwa [hfix x hx], fun hx => ?_⟩
  rwa [← φ.injective (hfix _ hx)]

/-- **Re-indexed triangulations.**  Up to an isotopy relative to the marked points `T'` is `T` with
its edges re-indexed by `σ` exactly when the two triangulations of the punctured surface are
isotopic along `σ`. -/
theorem isReindexing_iff (T T' : Canon.IdealTriangulation M)
    (σ : Fin T'.numEdges ≃ Fin T.numEdges) :
    T.IsReindexing T' σ ↔ (idealTriangulation T').IsIsotopic (idealTriangulation T) σ := by
  have key : ∀ (φ : M.carrier ≃ₜ M.carrier) (h : M.punctured ≃ₜ M.punctured),
      (∀ x : M.punctured, φ x = h x) → ∀ i,
      (φ '' (T'.edge i).inner = (T.edge (σ i)).inner ↔
        h '' (idealTriangulation T').edgeSet i = (idealTriangulation T).edgeSet (σ i)) := by
    intro φ h hφ i
    rw [← coe_image_edgeSet, ← coe_image_edgeSet, image_image, image_congr fun x _ => hφ x,
      ← image_image Subtype.val h, Subtype.val_injective.image_injective.eq_iff]
  constructor
  · rintro ⟨φ, hφ, he⟩
    obtain ⟨h, hh⟩ := exists_restriction hφ
    exact ⟨h, isotopicB_refl_iff_isIsotopicToId.2 ⟨φ, hφ, hh⟩, fun i => (key φ h hh i).1 (he i)⟩
  · rintro ⟨h, hh, he⟩
    obtain ⟨φ, hφ, hφh⟩ := isotopicB_refl_iff_isIsotopicToId.1 hh
    exact ⟨φ, hφ, fun i => (key φ h hφh i).2 (he i)⟩

/-- **Isotopic triangulations.**  Two ideal triangulations of a marked surface are isotopic exactly
when they are isotopic as triangulations of the punctured surface, edges with the same index
corresponding to each other. -/
theorem isIsotopic_iff (T T' : Canon.IdealTriangulation M) :
    T.IsIsotopic T' ↔ ∃ h : T'.numEdges = T.numEdges,
      (idealTriangulation T').IsIsotopic (idealTriangulation T) (finCongr h) :=
  exists_congr fun _ => isReindexing_iff T T' _

end Published3.Links
