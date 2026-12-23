/-
The complexes of interleaved loops of the free model are acyclic.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.LoopsAcyclic
import Canon.Lemmas.StableMappingClass.ArcComplex.PairsAssembly
import Canon.Lemmas.StableMappingClass.FreeModel.Independent
import Canon.Lemmas.StableMappingClass.FreeModel.InterleavedAcyclic
import Canon.Lemmas.StableMappingClass.FreeModel.ModelInputs

/-!
# Acyclicity in the free model

With the genus of regions as genus, the free model satisfies all inputs of the complexes of
interleaved loops: a system cuts nothing exactly when its classes are independent.  So the loops
above `p` protected ones form a complex acyclic up to `⌊(g - #p - 3) / 2⌋`, and those before a
given one up to `⌊(g - #p - 4) / 2⌋`.

## Main results

* `StableMappingClass.FreeModel.acyclic_interleaved`,
  `StableMappingClass.FreeModel.acyclic_interleaved_before`.
-/

namespace StableMappingClass.FreeModel

open Chord Connectivity Finset Surface Surface.Johnson
open scoped Classical

attribute [local instance] ribbonLinearOrder

variable {g : ℕ}

/-- The free model has three points. -/
theorem exists_three_points (hg : 0 < g) : ∃ a ∈ (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g))),
    ∃ b ∈ (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g))),
      ∃ c ∈ (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g))), a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨1, trivial, _, trivial, _, trivial, (FreeGroup.of_ne_one (Sum.inl ⟨0, hg⟩)).symm,
    fun e => absurd (FreeGroup.of_injective e) (by simp),
    (FreeGroup.of_ne_one (Sum.inr (⟨0, hg⟩ : Fin g))).symm⟩

/-- A system of arcs cuts nothing exactly when its classes are independent. -/
theorem stays_iff_linearIndepOn (hg : 0 < g) (D : Finset (loopData hg).Dart)
    (hinj : Set.InjOn (loopData hg).arc D)
    (hsys : (loopData hg).IsSystem (D.image (loopData hg).arc)) :
    (loopModel hg (isRegionGenus_genus (isSurface_freeGroup hg))
        (exists_card_arcs_bound (isSurface_freeGroup hg))).Stays ∅
      (D.image (loopData hg).arc) ↔
      LinearIndepOn ℚ (homClass ∘ loopOf) (D : Set (loopData hg).Dart) := by
  refine ⟨fun h => linearIndepOn_of_stays (hgen := isRegionGenus_genus (isSurface_freeGroup hg))
    (hbound := exists_card_arcs_bound (isSurface_freeGroup hg)) hinj hsys h, fun h => ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, -⟩
  · simpa using ArcModel.stays_refl ∅
  refine (stays_empty_iff_singleOrbit (isRegionGenus_genus (isSurface_freeGroup hg))
    (exists_card_arcs_bound (isSurface_freeGroup hg)) hsys d₀).2 ?_
  rw [chordsOf_eq_loopChords]
  exact singleOrbit_of_linearIndependent hg (isLoopSystem_loopOf hinj hsys) h

/-- **Interleaved loops above protected ones are acyclic.** -/
theorem acyclic_interleaved {p : Finset (FreeGroup (Fin g ⊕ Fin g))} (hg : 0 < g)
    (hp : IsIndependentSystem p) : Acyclic (interleavedFaces p) ((g - p.card + 1) / 2) :=
  acyclic_interleavedFaces (hg := hg) (hgen := isRegionGenus_genus (isSurface_freeGroup hg))
    (hbound := exists_card_arcs_bound (isSurface_freeGroup hg))
    (loopsAcyclic_arcModel (hS := isSurface_freeGroup hg) (exists_three_points hg) _)
    (pairsAcyclicOrSlide_arcModel (isRegionGenus_genus (isSurface_freeGroup hg))
      (exists_card_arcs_bound (isSurface_freeGroup hg))) (stays_iff_linearIndepOn hg)
          (le_genus_univ hg) hp

/-- **Interleaved loops before a given one are acyclic.** -/
theorem acyclic_interleaved_before {p : Finset (FreeGroup (Fin g ⊕ Fin g))} (hg : 0 < g)
    (hp : IsIndependentSystem p) {y : FreeGroup (Fin g ⊕ Fin g)}
    (hy : {y} ∈ interleavedFaces p) :
    Acyclic {s | y ∉ s ∧ insert y s ∈ interleavedFaces p ∧
      ∀ x ∈ s, ribbonKey x < ribbonKey y} ((g - p.card) / 2) :=
  acyclic_interleavedFaces_before (hg := hg)
    (hgen := isRegionGenus_genus (isSurface_freeGroup hg))
    (hbound := exists_card_arcs_bound (isSurface_freeGroup hg))
    (loopsAcyclic_arcModel (hS := isSurface_freeGroup hg) (exists_three_points hg) _)
    (pairsAcyclicOrSlide_arcModel (isRegionGenus_genus (isSurface_freeGroup hg))
      (exists_card_arcs_bound (isSurface_freeGroup hg))) (stays_iff_linearIndepOn hg)
          (le_genus_univ hg) hp hy

end StableMappingClass.FreeModel
