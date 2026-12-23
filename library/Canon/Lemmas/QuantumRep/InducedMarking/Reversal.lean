/-
The markings of a surface that reverse its orientation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingArea

/-!
# An automorphism of the extended surface group that reverses the orientation

Exchanging the two generators of every handle and reversing the order of the handles turns the
relator of the surface group into its inverse.  The polygon of the relator is then run through
backwards, and its area changes its sign.

## Main definitions and results

* `FurtherTheory.Faithful.Marking.reversal`: the automorphism.
* `FurtherTheory.Faithful.Marking.relatorArea_comp_reversal`: it negates the area.
* `FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp_reversal`: it makes a discrete faithful
  representation of negative area a point of Teichmüller space.
* `FurtherTheory.Faithful.Marking.exists_isProperCocompact`: these representations act properly and
  cocompactly, so that their area is not zero.
-/

open FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn Surface.PunctureMarking UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Marking

variable {g : ℕ}

/-- The generators with the handles in reverse order and the two curves of each exchanged. -/
def reverseIndex (x : Fin g × Fin 2) : Fin g × Fin 2 :=
  (x.1.rev, x.2.rev)

/-- The relator becomes its inverse. -/
theorem map_reverseIndex_surfaceWord :
    FreeGroup.map reverseIndex (FreeGroup.mk (surfaceWord g)) =
      (FreeGroup.mk (surfaceWord g))⁻¹ := by
  rw [FreeGroup.map.mk, FreeGroup.inv_mk]
  congr 1
  simp only [surfaceWord, FreeGroup.invRev, List.map_flatMap, List.reverse_flatMap,
    List.finRange_reverse, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp [reverseIndex]

/-- The automorphism of the extended surface group that reverses the orientation. -/
def reversal (g : ℕ) : SurfaceGroupExtension g →* SurfaceGroupExtension g :=
  PresentedGroup.toGroup (f := fun o => o.elim (SurfaceGroupExtension.centre g)⁻¹
      fun x => PresentedGroup.of (some (reverseIndex x))) <| by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, Option.elim_none,
        ← MonoidHom.comp_apply, ← freeToExtension_word, ← map_inv, ← map_reverseIndex_surfaceWord,
        ← MonoidHom.comp_apply]
      congr 1
      exact FreeGroup.ext_hom _ _ fun x => by simp [freeToExtension]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_none, Option.elim_some]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact (Subgroup.mem_center_iff.1 (inv_mem (centre_mem_center g)) _).symm

@[simp] theorem reversal_centre :
    reversal g (SurfaceGroupExtension.centre g) = (SurfaceGroupExtension.centre g)⁻¹ :=
  PresentedGroup.toGroup.of _

@[simp] theorem reversal_of (x : Fin g × Fin 2) : reversal g (PresentedGroup.of (some x)) =
    PresentedGroup.of (some (reverseIndex x)) :=
  PresentedGroup.toGroup.of _

/-- Done twice it is the identity. -/
theorem reversal_reversal (y : SurfaceGroupExtension g) : reversal g (reversal g y) = y := by
  refine DFunLike.congr_fun (f := (reversal g).comp (reversal g)) (g := MonoidHom.id _)
    (PresentedGroup.ext fun o => ?_) y
  rcases o with - | x
  · change reversal g (reversal g (SurfaceGroupExtension.centre g)) = SurfaceGroupExtension.centre g
    simp
  · simp [reverseIndex]

/-- **It negates the area of the relator polygon.** -/
theorem relatorArea_comp_reversal {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) :
    relatorArea (h.comp (reversal g)) I = -relatorArea h I := by
  have hc' : h.comp (reversal g) (SurfaceGroupExtension.centre g) = 1 := by simp [hc]
  have e : FreeGroup.lift (fun x => flatLift (markedGenerator (h.comp (reversal g)) x)) =
      (FreeGroup.lift fun x => flatLift (markedGenerator h x)).comp
        (FreeGroup.map reverseIndex) :=
    FreeGroup.ext_hom _ _ fun x => by simp [markedGenerator]
  have e' := lift_flatLift_surfaceWord hc'
  rw [e, MonoidHom.comp_apply, map_reverseIndex_surfaceWord, map_inv,
    lift_flatLift_surfaceWord hc] at e'
  exact (congrArg AreaLift.area e').symm

/-- **A discrete faithful representation with negative area is a point of Teichmüller space in the
reversed marking.** -/
theorem isTeichmullerPoint_comp_reversal {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hk : (Subgroup.center SL(2, ℝ)).comap h =
      Subgroup.zpowers (SurfaceGroupExtension.centre g))
    (hd : DiscreteTopology h.range) (ha : relatorArea h I < 0) :
    IsTeichmullerPoint (h.comp (reversal g)) ∧ (h.comp (reversal g)).range = h.range := by
  have hr : (h.comp (reversal g)).range = h.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 fun y => ⟨_, reversal_reversal y⟩,
      ← MonoidHom.range_eq_map]
  refine ⟨⟨by simp [hc], ?_, hr ▸ hd, ?_⟩, hr⟩
  · rw [← Subgroup.comap_comap, hk]
    ext y
    simp only [Subgroup.mem_comap, Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩
    · rw [← reversal_reversal y, ← hk, map_zpow, reversal_centre, inv_zpow, zpow_neg]
    · rw [← hk, map_zpow, reversal_centre, inv_zpow, zpow_neg]
  · rw [relatorArea_comp_reversal hc]
    exact neg_pos.2 ha

/-- A discrete faithful representation acts properly and cocompactly on the half-plane. -/
theorem exists_isProperCocompact (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hk : (Subgroup.center SL(2, ℝ)).comap h =
      Subgroup.zpowers (SurfaceGroupExtension.centre g))
    (hd : DiscreteTopology h.range) :
    ∃ ι : RelatorGroup g →* SL(2, ℝ), inflate ι = h ∧ IsProperCocompact ι := by
  obtain ⟨ι, rfl⟩ := exists_inflate_eq hc
  obtain ⟨h1, K₀, hK₀, h2⟩ := isProperCocompact_of_isDiscreteFaithful hg
    (isDiscreteFaithful_projectivise (range_inflate ι ▸ hd) fun γ hγ => by
      obtain ⟨y, rfl⟩ := toSurfaceGroup_surjective g γ
      rw [← MonoidHom.mem_ker, ker_toSurfaceGroup, ← hk]
      exact hγ)
  have hK : ∀ K : Set ℂ, IsCompact K → K ⊆ upperHalfPlaneSet →
      IsCompact (((↑) : ℍ → ℂ) ⁻¹' K) := fun K hK hK' =>
    (isEmbedding_coe.isInducing.isCompact_preimage_iff fun z hz => ⟨⟨z, hK' hz⟩, rfl⟩).2 hK
  refine ⟨ι, rfl, fun K L hKc hK' hL hL' => (h1 _ _ (hK K hKc hK') (hK L hL hL')).subset ?_,
    ((↑) : ℍ → ℂ) '' K₀, hK₀.image continuous_coe, ?_, fun z hz => ?_⟩
  · rintro γ ⟨z, hz, hγ⟩
    exact ⟨⟨z, hK' hz⟩, hz, (moebius_coe (ι γ) ⟨z, hK' hz⟩ ▸ hγ :)⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.im_pos
  · obtain ⟨γ, hγ⟩ := h2 ⟨z, hz⟩
    exact ⟨γ, _, hγ, (moebius_coe _ _).symm⟩

end FurtherTheory.Faithful.Marking
