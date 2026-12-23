import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Biproduct
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Invariant D-modules from crystals

Let two smooth maps `a, p : Z → W` of smooth schemes have the same preimage of an open part `U` of
`W`, and let a complex of D-modules on `W` have its cohomology supported off `U`.  If the pullbacks
of its crystal along `a` and `p` agree on points that cover the complement of this preimage, the
cohomology of the complex is invariant along `a` and `p`.

## Main definitions and results

* `SatakeTheory.schemeMap`: the map of points of a map of schemes.
* `SatakeTheory.mem_zeroCrystals_hoPullback`: supports of pullbacks.
* `SatakeTheory.isInvariantAlong_of_points`: invariance.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsTheory.CrystalPoint
open ClassicalLanglands (IsInvariantAlong)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

namespace SatakeTheory

/-- The map of points of a map of schemes. -/
@[reducible]
def schemeMap {k : Type u} [Field k] {Z W : Over (Spec (CommRingCat.of k))} (a : Z ⟶ W) :
    (schemePrestack Z).toBasedCategory ⥤ᵇ (schemePrestack W).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map a)

variable {k : Type u} [Field k] [CharZero k]

/-- Pullbacks of crystals without values over a set have none over its preimage. -/
theorem mem_zeroCrystals_hoPullback {A B : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {O : Set B.obj} {M : HoCrystals B}
    (hM : M.as.as ∈ zeroCrystals B O) :
    ((hoPullback F).obj M).as.as ∈ zeroCrystals A (F.obj ⁻¹' O) :=
  Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n => by
    have h := Prestack.valueTuple_pullback (ClassicalPrestack.deRhamMap F) M.as.as y
    have h' := homologyVanishes_of_mem_zeroCrystals hM
      (y := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)).app _ y)
      (by rw [classicalPointAt_dgPointsMap]; exact hy) n
    rw [← h] at h'
    exact h'

/-- D-modules with isomorphic inverse images are invariant. -/
theorem isInvariantAlong_of_iso {W Z : Over (Spec (CommRingCat.of k))} [Smooth W.hom]
    [Smooth Z.hom] {a p : Z ⟶ W} {M : DModule W}
    (e : (transferDModule a).obj M ≅ (transferDModule p).obj M) : IsInvariantAlong a p M.obj :=
  ⟨_, _, _, (ClassicalLanglands.isUniversal_transferUnit a M.property).postHom_iso
    ((isQuasicoherentDModule Z).ι.mapIso e),
    ClassicalLanglands.isUniversal_transferUnit p M.property⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ (SSet.hoFunctor.map
        (Prestack.underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull in
/-- **D-modules are invariant when their crystals are** on a cover of their support. -/
theorem isInvariantAlong_of_points {W Z : (smoothSeparatedFiniteType k).FullSubcategory}
    {a p : Z ⟶ W} [Smooth a.hom.left] [Smooth p.hom.left] {U : W.obj.left.Opens}
    (hU : a.hom.left ⁻¹ᵁ U = p.hom.left ⁻¹ᵁ U) {S : ClassicalPrestack k}
    {w : S.toBasedCategory ⥤ᵇ (schemePrestack Z.obj).toBasedCategory}
    (hff : ∀ b c : S.obj, IsReduced (S.p.obj c) → Function.Bijective (w.map : (b ⟶ c) → _))
    (hw : CoversLocus w {x | Set.range x.2.left ⊆ (a.hom.left ⁻¹ᵁ U : Set Z.obj.left)ᶜ})
    {K : DerivedCategory (DModule W.obj)} (hK : withCohomology (dModulesOff W U) K)
    (i : (hoPullback (w.comp (schemeMap a.hom))).obj ((E W).obj K) ≅
      (hoPullback (w.comp (schemeMap p.hom))).obj ((E W).obj K)) (d : ℤ) :
    IsInvariantAlong a.hom p.hom
      ((DerivedCategory.homologyFunctor (DModule W.obj) d).obj K).obj := by
  have hK' := ((hE W).withCohomology_dModulesOff_iff (Iso.refl ((E W).obj K))).1 hK
  have hoff : ∀ f : Z ⟶ W, a.hom.left ⁻¹ᵁ U = f.hom.left ⁻¹ᵁ U →
      ((hoPullback (schemeMap f.hom)).obj ((E W).obj K)).as.as ∈ zeroCrystals (schemePrestack Z.obj)
        {x | Set.range x.2.left ⊆ (a.hom.left ⁻¹ᵁ U : Set Z.obj.left)} := fun f hf => by
    have h := mem_zeroCrystals_hoPullback (schemeMap f.hom) (M := (E W).obj K) hK'
    convert h using 2
    rw [hf]
    exact Set.ext fun x => Set.range_subset_iff.trans
      (Set.range_subset_iff (f := (x.2.left ≫ f.hom.left : _ ⟶ _)) (s := (U : Set _))).symm
  have hiso : ∀ (f : Z ⟶ W) [Smooth f.hom.left] [PreservesFiniteLimits (transferDModule f.hom)]
      [PreservesFiniteColimits (transferDModule f.hom)], Nonempty
      ((E Z).obj ((transferDModule f.hom).mapDerivedCategory.obj K) ≅
        (hoPullback (schemeMap f.hom)).obj ((E W).obj K)) := fun f _ _ _ => by
    have := hloc W
    obtain ⟨e⟩ := nonempty_mapDerivedCategory_transferDModule_iso f.hom (hpull f).some
    exact ⟨e.app K⟩
  have := preservesFiniteLimits_transferDModule a.hom
  have := preservesFiniteColimits_transferDModule a.hom
  have := preservesFiniteLimits_transferDModule p.hom
  have := preservesFiniteColimits_transferDModule p.hom
  have := (hE Z).isEquivalence
  obtain ⟨ea⟩ := hiso a
  obtain ⟨ep⟩ := hiso p
  rw [← hoPullback_comp, ← hoPullback_comp] at i
  obtain ⟨j⟩ := Kashiwara.nonempty_iso_of_bijective_map (hoPullback w)
    (fun L => hw.bijective_hoPullback_map hff (cutOut_range Z (a.hom.left ⁻¹ᵁ U)) (hoff a rfl))
    (fun L => hw.bijective_hoPullback_map hff (cutOut_range Z (a.hom.left ⁻¹ᵁ U)) (hoff p hU)) i
  exact isInvariantAlong_of_iso (((transferDModule a.hom).mapDerivedHomologyIso d).symm.app K ≪≫
    (DerivedCategory.homologyFunctor (DModule Z.obj) d).mapIso
      ((E Z).preimageIso (ea ≪≫ j ≪≫ ep.symm)) ≪≫
        ((transferDModule p.hom).mapDerivedHomologyIso d).app K)

end SatakeTheory

end
