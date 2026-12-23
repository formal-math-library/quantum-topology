/-
Cappings pulled back between diagrams with one surface.
-/
import Canon.Lemmas.Surface.CapOff.Transported
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.Isotopy.SurfaceIdentification

/-!
# Cappings of diagrams with one surface

Let two balanced diagrams have the same surface in the manifold.  A capping of one around a
compact set that holds the circles of the other gives a capping of the other, whose closed
surface is the first one up to an orientation preserving diffeomorphism over the surface.  This
is how moves that change the circles on one surface are read on one closed surface.

## Main results

* `Sutured.BalancedDiagram.exists_capping_of_range_eq`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A capping pulled back.**  It holds the preimage of the compact set, its basepoint is the
old one, and its circles are the images of the circles read in the old closed surface. -/
theorem exists_capping_of_range_eq {D D' : BalancedDiagram γ}
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : ∀ x, D'.inclusion (e x) = D.inclusion x)
    (hrange : range D'.inclusion = range D.inclusion) {K : Set D'.Surface} (hK : IsCompact K)
    (hcirc : ∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ K) (C : D'.Capping K) :
    ∃ (C₀ : D.Capping (e ⁻¹' K)) (f : C.Closed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C₀.Closed),
      (∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det) ∧
      f C.base = C₀.base ∧
      (∀ i, range (C₀.lower i) = f '' range (C.map ∘ e ∘ D.lower i)) ∧
      (∀ i, range (C₀.upper i) = f '' range (C.map ∘ e ∘ D.upper i)) ∧
      ∀ x, x ∈ C₀.map.source → e x ∈ C.map.source ∧ C₀.map x = f (C.map (e x)) := by
  obtain ⟨e', hor, he'⟩ := exists_diffeomorph_of_range_eq D' D hrange.symm
  have hinv : ∀ y, e (e' y) = y := fun y =>
    D'.isEmbedding.injective ((he _).trans (he' y))
  have hinv' : ∀ x, e' (e x) = x := fun x =>
    D.isEmbedding.injective ((he' _).trans (he x))
  set L := K ∪ ((⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j))
  obtain ⟨Y', _, _, _, _, _, f, ι', hdet, hι', hmap, hbase⟩ :=
    Surface.CapOff.exists_transported C.isCapOff
      (hK.union ((D'.isCompact_iUnion_range D'.isCurveFamily_lower).union
        (D'.isCompact_iUnion_range D'.isCurveFamily_upper))) e' fun s => hor s (mem_univ s)
  have hmem : ∀ x, e x ∈ K → x ∈ e' '' L := fun x hx => ⟨e x, Or.inl hx, hinv' x⟩
  have hι : Surface.CapOff.IsCapOff
      (e ⁻¹' K ∪ ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))) ι' := by
    refine ⟨fun x hx => hι'.subset_source (hmem x ?_), hι'.isCompact_closure,
      hι'.mdifferentiableOn, hι'.mdifferentiableOn_symm, hι'.isConnected_compl,
      hι'.interior_compl_nonempty⟩
    rcases hx with hx | hx | hx
    · exact hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact hcirc i (Or.inl ⟨t, rfl⟩)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact hcirc i (Or.inr ⟨t, rfl⟩)
  have hpoint : ∀ x ∈ ι'.source, e x ∈ C.map.source ∧ ι' x = f (C.map (e x)) := fun x hx => by
    obtain ⟨h1, h2⟩ := hmap (e x) (by rwa [hinv' x])
    exact ⟨h1, by rw [← h2, hinv' x]⟩
  have hrng : ∀ c : Circle → D.Surface, range c ⊆ ι'.source →
      range (ι' ∘ c) = f '' range (C.map ∘ e ∘ c) := fun c hc => by
    rw [← range_comp]
    exact congrArg range (funext fun t => (hpoint _ (hc (mem_range_self t))).2)
  refine ⟨⟨Y', ι', hι, f C.base, hbase _ C.base_notMem⟩, f, hdet, rfl,
    fun i => hrng _ fun x hx => ?_, fun i => hrng _ fun x hx => ?_, hpoint⟩
  · exact hι.subset_source (Or.inr (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))
  · exact hι.subset_source (Or.inr (Or.inr (mem_iUnion.2 ⟨i, hx⟩)))

end Sutured.BalancedDiagram
