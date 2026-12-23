import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ZeroSectionSheaves
import Canon.Lemmas.MainEquivalence.Coherent.Proofs.SmoothPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AtlasBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.AbsoluteLimits

/-!
# The subcategory of coherent sheaves

The coherent sheaves with prescribed singular support on a quasi-smooth stack form a triangulated
subcategory of the quasi-coherent sheaves.  If the stack is quasi-compact, coherent sheaves are
bounded below.

## Main results

* `SatakeTheory.MainEquivalence.isTriangulated_coherentSheaves`
* `SatakeTheory.MainEquivalence.exists_ge_of_coherentSheaves`
-/

universe u

open CategoryTheory Triangulated Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The coherent sheaves with prescribed singular support. -/
abbrev coherentSheaves (N : SupportCondition Y) :
    ObjectProperty (StableHomotopy (isStableCategory_qcoh Y)) :=
  fun M => M.as.as ∈ (supportedCoherent Y N).obj (op ⦋0⦌)

instance (N : SupportCondition Y) : (coherentSheaves N).IsClosedUnderIsomorphisms :=
  ⟨fun e h => mem_supportedCoherent_of_iso e.symm h⟩

/-- Singular supports may grow. -/
theorem coherentSheaves_le {N N' : SupportCondition Y} (h : ∀ y, N y ⊆ N' y) :
    coherentSheaves N ≤ coherentSheaves N' := fun _ hM =>
  (vertex_mem_fullSubcomplex_iff _).2 fun y =>
    ((vertex_mem_fullSubcomplex_iff _).1 hM y).mono (h y)

/-- **Coherent sheaves with prescribed singular support** form a triangulated subcategory. -/
theorem isTriangulated_coherentSheaves (hY : IsQuasiSmoothStack Y) (N : SupportCondition Y) :
    (coherentSheaves N).IsTriangulated := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh Y
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  obtain ⟨hs, hr, -⟩ := isStableCategory_isExact_supportedCoherent (N := N)
    (isStableCategory_qcoh Y) (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange Y).2.2
    fun y => have := hft y; Algebra.FiniteType.isNoetherianRing k _
  let F := StableHomotopy.map hs (isStableCategory_qcoh Y) (supportedCoherent Y N).ι
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hs
    (isStableCategory_qcoh Y) hr
  have : F.Full := (OneLabel.full_faithful_fullSubcomplex_ι _).1
  have e : coherentSheaves N = F.essImage := funext fun M => propext
    ⟨fun h => ⟨hoObj ⟨M.as.as, h⟩, ⟨Iso.refl _⟩⟩,
      fun ⟨K, ⟨i⟩⟩ => mem_supportedCoherent_of_iso i.symm K.as.as.2⟩
  exact e ▸ inferInstance

/-- **Coherent sheaves on a quasi-compact stack** are bounded below. -/
theorem exists_ge_of_coherentSheaves (hY : IsArtinStack Y) {u : PUnit.{u + 2} → Y.points _⦋0⦌}
    (hu : IsSmoothAtlas Y u) {T : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves Y)
    {M : StableHomotopy (isStableCategory_qcoh Y)} (hM : coherentSheaves ⊤ M) :
    ∃ a : ℤ, T.ge a M := by
  have := pointSlice.quasicategory_base Y
  have := quasicategory_smoothPoints Y
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model (isEquivalence_toAnimated k) (u ⟨⟩)
  have hw : IsSmoothPoint Y ((dgPoints.point Y).app _ w) :=
    IsSmoothPoint.of_isInvertibleEdge (hu.1 ⟨⟩) j hj
  have h := mem_supportedCoherent_top_iff.1 hM ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ w)
  have e := valueTuple_eq_pointValue hR.symm M.as.as
  obtain ⟨⟨l, m, hl⟩, -⟩ := (congrArg (fun T : SemifreeTuple k =>
    ∀ a, (T.obj a).toDGModule.IsCoherent) e).mp h (0 : Fin 1)
  obtain ⟨P, Q, hPQ, hP⟩ := exists_isTStructure_eq_atlas (isEquivalence_toAnimated k)
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)
  obtain ⟨rfl, rfl⟩ := hP _ u hu
  obtain ⟨t, ht, ht'⟩ :=
    CoarseFunctor.exists_tStructure_stableHomotopy (isStableCategory_qcoh Y) hPQ
  let := suspensionHasShift (isStableCategory_qcoh Y)
  have h₀ : t.IsGE (M⟦-m⟧) 0 := ⟨(ht' _).2 fun _ => ⟨w, nonempty_iso_of_isInvertibleEdge j hj,
    fun a n hn => (homologyVanishes_valueTuple_shift_iff
      (suspensionShiftIso (isStableCategory_qcoh Y)) M w (-m) n).2 ((congrArg
        (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes _) e).mpr
          fun _ => hl _ (Or.inr (by lia))) a⟩⟩
  have h₁ := t.isGE_of_shift M (-m) (-m) 0
  refine ⟨-m, ((T.isGE_iff_orthogonal (-m - 1) (-m) (by lia) _).2 fun X f hX => ?_).ge⟩
  have h₂ : t.IsLE (X⟦-m - 1⟧) 0 := ⟨(ht _).2 (connectiveSheaves_eq_atlasConnective hu ▸
    (hT _).1 (T.isLE_shift X (-m - 1) (-m - 1) 0).le)⟩
  have := t.isLE_of_shift X (-m - 1) (-m - 1) 0
  exact t.zero f (-m - 1) (-m)

end SatakeTheory.MainEquivalence

end
