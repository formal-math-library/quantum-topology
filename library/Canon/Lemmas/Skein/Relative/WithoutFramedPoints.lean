/-
Relative framed links without framed points: directions and transversality are void.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# Relative framed links without framed points

Without framed points the bands of a relative framed link are closed annuli in the interior of the
region.  There is no rectangle, so nothing has to be transverse to the boundary or to respect a
direction, and all notions of relative framed link and of isotopy agree.

## Main results

* `Skein.isRelBandSystem_fin_zero_iff`: the conditions on the bands.
* `Skein.isDirectedRelLink_fin_zero_iff`, `Skein.isRelLink_fin_zero_iff_directed`,
  `Skein.IsRelLink.subset_interior_of_fin_zero`: the links.
* `Skein.relBandIsotopic_fin_zero_iff_directed`, `Skein.relIsotopic_fin_zero_iff_directed`: the
  isotopies.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {ξ : Fin 0 → ℝ → W}

/-- Without framed points a family of bands in either direction is a family which respects the
directions. -/
theorem isRelBandSystem_fin_zero_iff {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} :
    IsRelBandSystem I N ξ b a ↔ IsRelLinkParam I N ξ b a := by
  have hξ : ∀ δ : Fin 0 → ℝ, (fun i t => ξ i (δ i * t)) = ξ := fun δ => funext fun i => i.elim0
  constructor
  · rintro ⟨⟨δ, -, h⟩, -⟩
    rwa [hξ δ] at h
  · intro h
    have hm : IsEmpty (Fin m) := ⟨fun j => (h.2.2.2.2.2.2.2.1 j).choose.elim0⟩
    exact ⟨⟨fun _ => 1, fun i => i.elim0, by rwa [hξ]⟩, isTransverseToBoundary_of_isEmpty N a⟩

/-- Without framed points, bands which respect the directions are bands in either direction. -/
instance {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} :
    Coe (IsRelLinkParam I N ξ b a) (IsRelBandSystem I N ξ b a) :=
  ⟨isRelBandSystem_fin_zero_iff.2⟩

/-- Without framed points every relative framed link respects the directions of the framed
points. -/
theorem isDirectedRelLink_fin_zero_iff {L : Set W} :
    IsDirectedRelLink I N ξ L ↔ IsRelLink I N ξ L := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨n, m, b, a, hp, hL⟩ := h
  exact ⟨n, m, b, a, isRelBandSystem_fin_zero_iff.1 hp, hL⟩

/-- Without framed points a relative framed link lies in the interior of its region. -/
theorem IsRelLink.subset_interior_of_fin_zero {L : Set W} (h : IsRelLink I N ξ L) :
    L ⊆ interior N := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  rw [isRelBandSystem_fin_zero_iff] at hp
  rintro _ (⟨i, s, t, ht, rfl⟩ | ⟨j, -⟩)
  · exact hp.2.1 i s t ht
  · exact (hp.2.2.2.2.2.2.2.1 j).choose.elim0

/-- Without framed points the relative framed links whose bands may touch the boundary are the
relative framed links. -/
theorem isRelLink_fin_zero_iff_directed {L : Set W} :
    IsRelLink I N ξ L ↔ Directed.IsRelLink I N ξ L := by
  simp only [IsRelLink, Directed.IsRelLink, isRelBandSystem_fin_zero_iff]

/-- Without framed points the isotopies of bands agree. -/
theorem relBandIsotopic_fin_zero_iff_directed {L L' : Set W} :
    RelBandIsotopic I N ξ L L' ↔ Directed.RelBandIsotopic I N ξ L L' := by
  simp only [RelBandIsotopic, Directed.RelBandIsotopic, isRelBandSystem_fin_zero_iff]

/-- Without framed points the isotopies agree. -/
theorem relIsotopic_fin_zero_iff_directed {L L' : Set W} (h : IsRelLink I N ξ L)
    (h' : IsRelLink I N ξ L') (g : Directed.IsRelLink I N ξ L) (g' : Directed.IsRelLink I N ξ L') :
    RelIsotopic I N ξ ⟨L, h⟩ ⟨L', h'⟩ ↔ Directed.RelIsotopic I N ξ ⟨L, g⟩ ⟨L', g'⟩ := by
  constructor
  · intro hiso
    have key : ∀ K K' : RelLink I N ξ, RelIsotopic I N ξ K K' →
        Directed.RelIsotopic I N ξ ⟨K.1, isRelLink_fin_zero_iff_directed.1 K.2⟩
          ⟨K'.1, isRelLink_fin_zero_iff_directed.1 K'.2⟩ := by
      intro K K' hK
      induction hK with
      | rel K K' hK => exact .rel _ _ (relBandIsotopic_fin_zero_iff_directed.1 hK)
      | refl K => exact .refl _
      | symm K K' _ ih => exact .symm _ _ ih
      | trans K K' K'' _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact key _ _ hiso
  · intro hiso
    have key : ∀ K K' : Directed.RelLink I N ξ, Directed.RelIsotopic I N ξ K K' →
        RelIsotopic I N ξ ⟨K.1, isRelLink_fin_zero_iff_directed.2 K.2⟩
          ⟨K'.1, isRelLink_fin_zero_iff_directed.2 K'.2⟩ := by
      intro K K' hK
      induction hK with
      | rel K K' hK => exact .rel _ _ (relBandIsotopic_fin_zero_iff_directed.2 hK)
      | refl K => exact .refl _
      | symm K K' _ ih => exact .symm _ _ ih
      | trans K K' K'' _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact key _ _ hiso

end Skein
