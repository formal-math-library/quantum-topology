/-
The two crossing arches with the crossing switched: diagram position, and changes of heights.
-/
import Canon.Lemmas.Skein.DiagramClass.ArchPairStrands

/-!
# The crossing change of two crossing arches

The tangle of the two crossing arches of the half-plane (`Skein.ArchPair.tangle`) and the tangle
with the crossing switched (`Skein.ArchPair.mirror`) stand over the same two arches: in the
first one the first arch passes over the second at the crossing point, in the second one it
passes under it.

## Main statements

* `Skein.ArchPair.isDiagramPosition_verticalBand`: vertical bands over the two arches that
  parametrise a tangle stand in diagram position, whatever their heights are.
* `Skein.ArchPair.isInDiagramPosition_mirror`: the tangle with the crossing switched stands in
  diagram position.
* `Skein.ArchPair.not_image_tangle_subset_mirror`: no change of heights that is increasing on
  the vertical line over the crossing point carries the tangle of the two crossing arches into
  the tangle with the crossing switched.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.ArchPair

/-- Vertical bands of half-width `1 / 2` over the two crossing arches that parametrise a tangle
stand in diagram position, whatever their heights `η` are: the arches are immersed, and they
meet in one point, which is not on the boundary line and where they cross transversally. -/
theorem isDiagramPosition_verticalBand {η : Fin 2 → ℝ → ℝ}
    (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
    (hparam : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c
      fun j => verticalBand (curve j) (η j) (1 / 2)) :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c
      fun j => verticalBand (curve j) (η j) (1 / 2) := by
  have hcross : ∀ j : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, curve j t = crossPoint →
      (j, t) = ((0 : Fin 2), (5 / 8 : ℝ)) ∨ (j, t) = ((1 : Fin 2), (3 / 8 : ℝ)) := by
    intro j t ht h
    rcases eq_or_of_curve_eq ht five_eighths_mem.1 h with
      ⟨rfl, rfl⟩ | ⟨-, h1, -, -⟩ | ⟨rfl, -, rfl, -⟩
    · exact Or.inl rfl
    · exact absurd h1 (by decide)
    · exact Or.inr rfl
  refine isDiagramPosition_verticalArcs (γ := curve) (η := η) (r := fun _ => 1 / 2) c hparam
    (fun j t ht => mfderivWithin_arch_ne_zero (contDiff_coord j) ht
      (Or.inr (by rw [deriv_coord]; exact one_ne_zero))) ?_ ?_
  · refine (finite_singleton crossPoint).subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    rcases eq_or_of_curve_eq ht ht' (hz.trans hz'.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · exact hz.symm
    · exact hz.symm.trans curve_one_eq_crossPoint
  · intro j j' t ht t' ht' hne heq
    rcases eq_or_of_curve_eq ht ht' heq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · refine ⟨fun hb => ?_, ?_, hcross⟩
      · have := (arch_mem_boundary_iff (coord 0) ht).1 hb
        norm_num at this
      · exact linearIndependent_arch (contDiff_coord 0) (contDiff_coord 1) ht ht' heq
          (by rw [deriv_coord, deriv_coord]; norm_num)
    · refine ⟨fun hb => ?_, ?_, fun j'' t'' ht'' h'' => ?_⟩
      · have := (arch_mem_boundary_iff (coord 1) ht).1 hb
        norm_num at this
      · exact linearIndependent_arch (contDiff_coord 1) (contDiff_coord 0) ht ht' heq
          (by rw [deriv_coord, deriv_coord]; norm_num)
      · exact (hcross j'' t'' ht'' (h''.trans curve_one_eq_crossPoint)).symm

/-- The tangle of the two crossing arches with the crossing switched stands in diagram
position. -/
theorem isInDiagramPosition_mirror {L : Type*} (σ : Fin 2 → Bool → L) :
    (mirror σ).IsInDiagramPosition :=
  ⟨0, 2, fun i => i.elim0, mirrorBands, σ,
    isDiagramPosition_verticalBand _ (isTangleParam_mirror _), rfl⟩

/-- **A change of heights does not switch a crossing.**  A continuous map
`(z, h) ↦ (z, f (z, h))` of the thickened half-plane that is increasing on the vertical line
over the crossing point does not carry the bands of the tangle of the two crossing arches into
the bands of the tangle with the crossing switched: it would carry the strand of the first
arch, which passes at the height `7` over the strand of the second at the height `5`, to the
strand of the first arch at the height `18`, under the strand of the second at the height
`20`. -/
theorem not_image_tangle_subset_mirror {L L' : Type*} (σ : Fin 2 → Bool → L)
    (σ' : Fin 2 → Bool → L') {f : EuclideanHalfSpace 2 × ℝ → ℝ} (hf : Continuous f)
    (hmono : StrictMono fun t => f (crossPoint, t)) :
    ¬ (fun p : EuclideanHalfSpace 2 × ℝ => (p.1, f p)) '' (tangle σ).1.1 ⊆ (mirror σ').1.1 := by
  intro hsub
  have key := abs_sub_le_of_forall_exists (η := height) (η' := mirrorHeight)
    (fun j => by unfold height; fun_prop) (fun j => by unfold mirrorHeight; fun_prop) hf
    (fun j t ht => by
      have hmem : (curve j t, height j t) ∈ (tangle σ).1.1 :=
        (mem_tangle_iff σ _).2 ⟨j, t, ht, rfl, by simp⟩
      exact (mem_mirror_iff σ' _).1 (hsub ⟨_, hmem, rfl⟩))
  have h7 : height 0 (5 / 8) = 7 := by norm_num [height]
  have h5 : height 1 (3 / 8) = 5 := by norm_num [height]
  have h18 : mirrorHeight 0 (5 / 8) = 18 := by norm_num [mirrorHeight]
  have h20 : mirrorHeight 1 (3 / 8) = 20 := by norm_num [mirrorHeight]
  rw [h7, h5, h18, h20] at key
  have hlt : f (crossPoint, 5) < f (crossPoint, 7) := hmono (by norm_num)
  have k1 := (abs_le.1 key.1).2
  have k2 := (abs_le.1 key.2).1
  linarith

end Skein.ArchPair
