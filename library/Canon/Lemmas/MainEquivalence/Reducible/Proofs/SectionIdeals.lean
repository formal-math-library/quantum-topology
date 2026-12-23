import Canon.Lemmas.MainEquivalence.Reducible.CoefficientIdeals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SliceFunctions
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.BundleSections

/-!
# The ideals of the coefficients of a section of a vector bundle

A section `κ : 𝒪 ⟶ E` of a vector bundle on a prestack has an ideal at each point: the values there
of the maps `E ⟶ 𝒪` on `κ`. These ideals go along the maps of points. At a point the ideal is the
whole ring exactly when `κ` splits there, and it is zero only if `κ` is zero there.

## Main results

* `MainEquivalence.exists_pointIdeals_of_section`: the ideals.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor

namespace MainEquivalence

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The ideals of the coefficients of a section of a vector bundle.** -/
theorem exists_pointIdeals_of_section {Y : Prestack k} {E : ColoursQCoh hm Y}
    (hE : toSkeleton E ∈ bundleClasses Y) (κ : 𝟙_ _ ⟶ E) :
    ∃ J : ∀ z : Y.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Y.proj z),
      (∀ ⦃z z' : Y.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Y.proj e).hom = J z') ∧
      (∀ z, J z = ⊤ ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Y z)).map κ)) ∧
      ∀ z, J z = ⊥ → (pullbackColourMap hm (pointSlice.toBase Y z)).map κ = 0 := by
  obtain ⟨a, ha, ham⟩ := exists_sliceScalars Y
  let L := toColours hm Y
  let p z := pointSlice.toBase Y z
  let W z := L.inv ⋙ hoPull (p z)
  let ω z : W z ⋙ toColours hm (pointSlice Y z) ≅ pullbackColourMap hm (p z) :=
    Functor.isoWhiskerLeft L.inv (toColoursPull hm (p z)) ≪≫
      Functor.isoWhiskerRight L.asEquivalence.counitIso (pullbackColourMap hm (p z))
  have hU z : Nonempty ((W z).obj (𝟙_ _) ≅ CoarseFunctor.unitObject (pointSlice Y z)) := by
    obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Y
    exact ⟨(W z).mapIso u.symm ≪≫ (hoPull (p z)).mapIso (L.asEquivalence.unitIso.app _).symm ≪≫
      eqToIso (hoPull_obj_unitObject (p z))⟩
  have hB z : ∃ (n : ℕ) (s : Fin n → ((W z).obj E ⟶ (W z).obj (𝟙_ _)))
      (q : Fin n → ((W z).obj (𝟙_ _) ⟶ (W z).obj E)), ∑ i, s i ≫ q i = 𝟙 ((W z).obj E) := by
    obtain ⟨v, -, -, hv, -⟩ := exists_initialDGPoint (isEquivalence_toAnimated k) Y z
    obtain ⟨n, q, s, h⟩ := exists_coordinates (hm := hm)
      (toSkeleton_pullbackColourMap hm (p z) E ▸ pullbackClass_mem_bundleClasses (p z) hE) hv
    exact ⟨n, exists_dualBasis_of_map (T := toColours hm (pointSlice Y z))
      ((ω z).app (𝟙_ _) ≪≫ (Functor.Monoidal.εIso _).symm) ((ω z).app E) h⟩
  refine ⟨fun z => coefficientIdeal (a z _) ((W z).map κ), fun z z' e => ?_, fun z => ?_,
    fun z h => ?_⟩
  · obtain ⟨m, hm', hc⟩ := ham e
    obtain ⟨n, s, q, h⟩ := hB z
    have hW : W z ⋙ hoPull m = W z' := by
      have h : hoPull (m ≫ p z) = hoPull (p z) ⋙ hoPull m :=
        (congrArg (StableHomotopy.map _ _) (underlyingPullback_comp m (p z))).trans
          (StableHomotopy.map_comp _ _)
      rw [hm'] at h
      exact congrArg (L.inv ⋙ ·) h.symm
    have key (V : ColoursQCoh hm Y ⥤ StableHomotopy (isStableCategory_qcoh (pointSlice Y z')))
        (hV : W z ⋙ hoPull m = V) (hb : Function.Bijective (a z' (V.obj (𝟙_ _)))) :
        (coefficientIdeal (a z _) ((W z).map κ)).map
          (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom =
            coefficientIdeal (a z' _) (V.map κ) := by
      subst hV
      exact map_coefficientIdeal (ha z _ (hU z)).2 h hb _ (hc _)
    exact key _ hW (ha z' _ (hU z'))
  · exact coefficientIdeal_eq_top_iff.trans (((toColours hm _).isSplitMono_iff _).symm.trans
      ⟨isSplitMono_map_of_iso (ω z), isSplitMono_map_of_iso (ω z).symm⟩)
  · obtain ⟨n, s, q, hn⟩ := hB z
    have h₀ := eq_zero_of_coefficientIdeal_eq_bot (ha z _ (hU z)).2 hn h
    rw [← NatIso.naturality_1 (ω z) κ, Functor.comp_map, h₀, Functor.map_zero, zero_comp, comp_zero]

end MainEquivalence
