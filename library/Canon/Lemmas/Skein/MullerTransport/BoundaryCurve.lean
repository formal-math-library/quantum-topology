/-
The boundary curves of a marked surface and their classes under isomorphisms of marked surfaces.
-/
import Canon.Lemmas.Skein.MullerTransport.BraceletClass
import Canon.Skein.Muller.LocalizedSkein

/-!
# Boundary curves under isomorphisms of marked surfaces

An isomorphism of marked surfaces carries boundary curves to boundary curves, and the induced
homomorphism of the skein algebras carries their classes to such classes.

## Main results

* `Skein.MullerSkein.IsBoundaryCurve.image`;
* `Skein.MullerSkein.map_mem_boundaryCurveClasses`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] {P : Set S} {P' : Set S'}

/-- A homeomorphism that keeps the marked points carries homotopies of curves to such homotopies. -/
theorem IsBoundaryCurve.IsHomotopy.image (Φ : S ≃ₜ S') (hP : ∀ x, Φ x ∈ P' ↔ x ∈ P) {γ : ℝ → S}
    {G : ℝ × ℝ → S} (h : IsBoundaryCurve.IsHomotopy P γ G) :
    IsBoundaryCurve.IsHomotopy P' (Φ ∘ γ) (Φ ∘ G) :=
  ⟨Φ.continuous.comp_continuousOn h.1, fun t ht => congrArg Φ (h.2.1 t ht), fun s hs =>
    ⟨fun e => congrArg Φ ((h.2.2 s hs).1 (Φ.injective e)),
      fun e => congrArg Φ ((h.2.2 s hs).2.1 ((hP _).1 e)),
      fun e => congrArg Φ ((h.2.2 s hs).2.2 ((hP _).1 e))⟩⟩

/-- A homeomorphism that keeps the marked points and the boundary carries boundary curves to
boundary curves. -/
theorem IsBoundaryCurve.image (Φ : S ≃ₜ S') (hP : ∀ x, Φ x ∈ P' ↔ x ∈ P)
    (hB : ∀ x ∈ I.boundary S, Φ x ∈ I'.boundary S') {γ : ℝ → S} (h : IsBoundaryCurve I P γ) :
    IsBoundaryCurve I' P' (Φ ∘ γ) := by
  obtain ⟨⟨G, hG, hGP, hGB⟩, hnull⟩ := h
  refine ⟨⟨Φ ∘ G, hG.image Φ hP, fun s hs t ht e => (hP _).2 (hGP s hs t ht ((hP _).1 e)),
    fun t ht => hB _ (hGB t ht)⟩, ?_⟩
  rintro ⟨G', hG', hc⟩
  refine hnull ⟨Φ.symm ∘ G', ?_, fun t ht => congrArg Φ.symm (hc t ht)⟩
  have h := hG'.image Φ.symm (P' := P) fun x => by rw [← hP, Φ.apply_symm_apply]
  rwa [← Function.comp_assoc, Φ.symm_comp_self, Function.id_comp] at h

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {R : Type*} [CommRing R]

/-- The homomorphism of the skein algebras that an isomorphism of marked surfaces induces carries
the classes of the boundary curves to such classes. -/
theorem map_mem_boundaryCurveClasses (Φ : S ≃ₜ S') (hj : IsMarkedInclusion o o' P P' Φ)
    (hinv : IsMarkedInclusion o' o P' P Φ.symm) (hB : ∀ x ∈ I.boundary S, Φ x ∈ I'.boundary S')
    {q : Rˣ} {x : MullerSkein o P R q} (hx : x ∈ boundaryCurveClasses o P R q) :
    map hj R q x ∈ boundaryCurveClasses o' P' R q := by
  obtain ⟨T, γ, η, r, hT, hγ, rfl⟩ := hx
  exact ⟨T.image hj, Φ ∘ γ, η, r, hT.image hj,
    hγ.image Φ (mem_iff_of_isMarkedInclusion Φ hj hinv) hB, map_apply_mk hj q T⟩

end Skein.MullerSkein
