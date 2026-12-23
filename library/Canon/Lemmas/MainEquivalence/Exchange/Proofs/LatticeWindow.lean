import Canon.Lemmas.MainEquivalence.Exchange.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers

/-!
# The lattices of a level as a window

A prestack that covers a locus of a prestack and a closed part of a smooth scheme, with the same
maps as both, is a window for the crystals in this scheme.  The lattices of a given level are a
window for the crystals on the affine Grassmannian.

## Main results

* `SatakeTheory.MainEquivalence.isCrystalWindow_of_covers`: windows from common covers.
* `SatakeTheory.MainEquivalence.isCrystalWindow_framedLines`: the lattices of a level.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  HopfAlgebra SSet Simplicial
open ClassicalLanglands (dimensionLocus)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory LanglandsTheory.CrystalPoint
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveCrystals

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S P : ClassicalPrestack k}
  {W : (smoothSeparatedFiniteType k).FullSubcategory} [HasDerivedCategory.{w} (DModule W.obj)]
  {E : DerivedCategory (DModule W.obj) ⥤ HoCrystals (schemePrestack W.obj)}
  {p : S.toBasedCategory ⥤ᵇ P.toBasedCategory} {O : Set P.obj} {U : W.obj.left.Opens} {d : ℕ}
  {q : S.toBasedCategory ⥤ᵇ (schemePrestack W.obj).toBasedCategory}

/-- **Common covers** of a locus of a prestack and of a closed part of a smooth scheme are
windows. -/
theorem isCrystalWindow_of_covers (hE : IsCrystalComparison W E)
    (hp : IsLocusCover p O) (hq : IsLocusCover q {x | Set.range x.2.left ⊆ U})
    (hU : (U : Set W.obj.left)ᶜ ⊆ dimensionLocus W.obj d) :
    IsCrystalWindow (-1) (fun F => ZeroOver O F) (hoPullback p) (dModulesOff W U)
      (E ⋙ hoPullback q) d := by
  have := hE.isEquivalence
  have hz {K : DerivedCategory (DModule W.obj)} (hK : withCohomology (dModulesOff W U) K) :
      (E.obj K).as.as ∈
        Kashiwara.zeroCrystals (schemePrestack W.obj) {a | Set.range a.2.left ⊆ U} :=
    (hE.withCohomology_dModulesOff_iff (Iso.refl (E.obj K))).1 hK
  obtain ⟨Z, hZ, hpZ⟩ := hp.exists_coversLocus
  obtain ⟨Z', hZ', hqZ⟩ := hq.exists_coversLocus
  have hS {G : (QCoh S.deRham : SSet.{u + 1}) _⦋0⦌} {K : DerivedCategory (DModule W.obj)}
      (hK : withCohomology (dModulesOff W U) K) (e : hoObj G ≅ (hoPullback q).obj (E.obj K))
      (s : ℤ) : HasChartBound S s G ↔ K.IsGE (d - s) := by
    rw [← hE.hasChartBound_iff (Iso.refl (E.obj K)) hU hK s]
    exact ⟨fun h => hasChartBound_of_pullback q hZ' hqZ (hz hK) (h.of_retract (.ofIso e.symm)),
      fun h => (h.pullback q fun a b _ ⟨i⟩ => Kashiwara.nonempty_iso_of_bijective_map q.toFunctor
        (hq.bijective_map a) (hq.bijective_map b) i).of_retract (.ofIso e)⟩
  refine ⟨fun F _ => rfl, dModulesOff_of_mono,
    fun {F G} hF _ => hp.bijective_crystalPullback_map hF G, fun {K L} hK => ?_,
    fun {K} _ => hp.exists_crystalPullback_iso _, fun {G} _ => ?_, fun {G K s} _ hK e h => ?_,
    fun {G K s} hG hK e h => ?_⟩
  · exact (hq.bijective_crystalPullback_map (mem_zeroCrystals_iff.1 (hz hK)) _).comp
      ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective K L)
  · obtain ⟨M, hM, ⟨i⟩⟩ := hq.exists_crystalPullback_iso ((hoPullback p).obj G)
    exact ⟨E.objPreimage M, (hE.withCohomology_dModulesOff_iff (E.objObjPreimageIso M)).2
      (mem_zeroCrystals_iff.2 hM), ⟨i.symm ≪≫
        (hoPullback q).mapIso (E.objObjPreimageIso M).symm⟩⟩
  · exact (hS hK e s).1 (h.pullback p fun a b _ ⟨i⟩ => Kashiwara.nonempty_iso_of_bijective_map
      p.toFunctor (hp.bijective_map a) (hp.bijective_map b) i)
  · exact hasChartBound_of_pullback p hZ hpZ ((mem_zeroCrystals_iff (M := hoObj G)).2 hG)
      ((hS hK e s).2 h)

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y)) (hρ : IsSelfDual ρ)

include hH hE hρ in
/-- **The lattices of a level are a window** for crystals on the affine Grassmannian. -/
theorem isCrystalWindow_framedLines (P : BorelTorus k H X) (N : ℕ) :
    IsCrystalWindow (P := framedChains k H 1) (-1)
      (fun F => ZeroOver ((framedToLoops k H 1).obj ⁻¹' offLevel ρ N) F)
      (hoPullback (framedLevelι ρ N)) (dModulesOff (ambientSmooth ρ N) (latticeLocus ρ N N).compl)
      (E (ambientSmooth ρ N) ⋙ hoPullback (framedLinePoint ρ N).functor) (levelDegree ρ N) :=
  isCrystalWindow_of_covers (hE _) isLocusCover_lines (isLocusCover_framedLinePoint hH P)
    ((compl_compl _).trans_subset (hρ.closure_loopClosedPoint_subset le_rfl))

end SatakeTheory.MainEquivalence

end
