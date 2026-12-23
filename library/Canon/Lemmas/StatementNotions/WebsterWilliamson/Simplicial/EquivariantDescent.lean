import Canon.Lemmas.CategoryTheory.Abelian.TorsionMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.CartesianExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.EquivariantSheaf
import Canon.Lemmas.WebsterWilliamson.CechSystems
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ConstructibleComplexes

/-!
# Constructible sheaves on a quotient stack and on its simplicial scheme

On the Čech nerve of the atlas of a quotient stack, the constructible sheaves on the quotient stack
and those on its simplicial scheme have the same inverse images. The same holds for constructible
`ℓ`-adic sheaves without torsion.

## Main definitions

* `WebsterWilliamson.Adic.cechModule S E`: the inverse image of `ℓ`-adic sheaves on the Čech nerve.
* `WebsterWilliamson.Adic.restrictModule S E`: the restriction of `ℓ`-adic sheaves on the quotient
  stack to the simplicial scheme.

## Main results

* `WebsterWilliamson.SimplicialEtale.map_isConstructibleSheaf_eq`
* `WebsterWilliamson.Adic.map_torsionFreeBaseSheaf_eq`
-/

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace WebsterWilliamson

open QuotientStack SchemeSite

/-- A map of sheaves of modules vanishes on the elements that a number kills if and only if it
vanishes on such sections. -/
theorem torsionMaps_iff {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Type} [Ring R]
    [HasSheafify J (ModuleCat.{0} R)] {K L : Sheaf J (ModuleCat.{0} R)} {π : K ⟶ L} {N : ℕ} :
    torsionMaps N π ↔ ∀ (q : Cᵒᵖ) (s : K.obj.obj q), N • s = 0 → π.hom.app q s = 0 := by
  refine ⟨fun h q s hs ↦ ?_, fun h M f hf ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ h q _ congr(($hf).hom.app q s))))⟩
  have h₁ : N • StatementNotions.WebsterWilliamson.kernelSheafι (N • 𝟙 K) = 0 := by
    rw [← StatementNotions.WebsterWilliamson.kernelSheafι_comp (N • 𝟙 K), Preadditive.comp_nsmul,
      Category.comp_id]
  exact congr(($(h _ h₁)).hom.app q ⟨s, hs⟩)

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic]

namespace SimplicialEtale

/-- Every point of a scheme over the quotient stack has an open neighbourhood with a map to a scheme
that is étale over the simplicial scheme. -/
theorem exists_isOpenEmbedding (p : LisseEtale S k) (T : PrimeSpectrum p.ring) :
    ∃ (p' : LisseEtale S k) (a : p' ⟶ p) (r : SimplicialEtale S.simplicialScheme),
      LisseEtale.IsEtale a ∧ Topology.IsOpenEmbedding ((LisseEtale.toTop S k).map a) ∧
        T ∈ Set.range ((LisseEtale.toTop S k).map a) ∧ Nonempty (p' ⟶ (lisseFunctor S).obj r) := by
  let P : CechSite S.atlasLifts := CechSite.point (c := p) (Classical.arbitrary _)
  obtain ⟨b, hb, r, a, -⟩ := exists_hom_cechFunctor P T
  exact ⟨_, P.base.ofEtaleMap (Localization.Away b), r, P.base.isEtale_ofEtaleMap _,
    (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away b) b :),
    (PrimeSpectrum.localization_away_comap_range (Localization.Away b) b).ge hb, ⟨a.base⟩⟩

variable {R : Type} [CommRing R]

/-- If a sheaf on the quotient stack is compatible with inverse images, then so is its restriction
to the simplicial scheme. -/
theorem isCartesian_restriction {K : (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R}
    (hK : Presheaf.IsCartesian (lisseEtaleTopology S k) (LisseEtale.etale S k) K) :
    Presheaf.IsCartesian (topology S.simplicialScheme) (etale _) ((lisseFunctor S).op ⋙ K) :=
  (isSchemeSite _).isCartesian_iff.2 fun f ↦
    (isEtaleFibration_lisseFunctor S).isInverseImage (Sp := LisseEtale.toTop S k)
      ((LisseEtale.isSchemeSite S k).isCartesian_iff.1 hK ((lisseFunctor S).map f))

variable {K : Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)}
  {Q : Sheaf (topology S.simplicialScheme) (ModuleCat.{0} R)}

/-- If a sheaf on the quotient stack and one on the simplicial scheme have the same inverse image on
the Čech nerve, and the second is compatible with inverse images, then so is the first. -/
theorem isCartesian_of_iso
    (i : (CechSite.pullbackSheaf S.atlasLifts _ _).obj K ≅ (cechPullback S R).obj Q)
    (hQ : Presheaf.IsCartesian (topology S.simplicialScheme) (etale _) Q.obj) :
    Presheaf.IsCartesian (lisseEtaleTopology S k) (LisseEtale.etale S k) K.obj :=
  CechSite.isCartesian_of_comp_proj
    ((isCartesian_cechPullback hQ).of_iso ((sheafToPresheaf _ _).mapIso i).symm)

/-- If a sheaf on the quotient stack and one on the simplicial scheme have the same inverse image on
the Čech nerve, then they are both constructible or both not. -/
theorem isConstructibleSheaf_iff
    (i : (CechSite.pullbackSheaf S.atlasLifts _ _).obj K ≅ (cechPullback S R).obj Q) :
    IsConstructibleSheaf (LisseEtale.toTop S k) (LisseEtale.etale S k) K ↔
      IsConstructibleSheaf (spectrum _) (etale _) Q := by
  have hρ := isEtaleFibration_lisseFunctor S
  have hC := LisseEtale.isSchemeSite S k
  let j : (lisseFunctor S).op ⋙ K.obj ≅ Q.obj := (sheafToPresheaf _ _).mapIso
    ((cechRestriction S R).mapIso i ≪≫ (asIso ((cechAdjunction S R).unit.app Q)).symm)
  refine ⟨fun ⟨h, hK⟩ ↦ ⟨fun q Z hZ hZ' ↦ ?_, (isSchemeSite _).isCartesian_iff.1
    ((isCartesian_restriction (hC.isCartesian_iff.2 hK)).of_iso j)⟩, fun ⟨h, hQ⟩ ↦ ?_⟩
  · obtain ⟨U, hU, hU', h⟩ := h ((lisseFunctor S).obj q) Z hZ hZ'
    exact ⟨U, hU, hU', ((hρ.isLocallyConstantOn_iff hC).2 h).of_iso j⟩
  · have hK := isCartesian_of_iso i ((isSchemeSite _).isCartesian_iff.2 hQ)
    refine ⟨fun p Z _ hZ ↦ hρ.exists_isLocallyConstantOn hC (hC.isCartesian_iff.1 hK)
      exists_isOpenEmbedding (fun q Z hZ hZ' ↦ ?_) p Z hZ, hC.isCartesian_iff.1 hK⟩
    obtain ⟨U, hU, hU', h⟩ := h q Z hZ hZ'
    exact ⟨U, hU, hU', h.of_iso j.symm⟩

/-- A sheaf on the simplicial scheme that is compatible with inverse images has, on the Čech nerve,
the same inverse image as a sheaf on the quotient stack. -/
theorem essImage_pullbackSheaf
    (hQ : Presheaf.IsCartesian (topology S.simplicialScheme) (etale _) Q.obj) :
    (CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k) (ModuleCat.{0} R)).essImage
      ((cechPullback S R).obj Q) :=
  (CechSite.essImage_pullbackSheaf _).2
    (CechSite.isCartesian_of_vertical (isCartesian_cechPullback hQ))

variable (S R) in
/-- On the Čech nerve, the constructible sheaves on a quotient stack and those on its simplicial
scheme have the same inverse images. -/
theorem map_isConstructibleSheaf_eq :
    (IsConstructibleSheaf (LisseEtale.toTop S k) (LisseEtale.etale S k)).map
        (CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k) (ModuleCat.{0} R)) =
      (IsConstructibleSheaf (spectrum _) (etale _)).map (cechPullback S R) := by
  refine funext fun V ↦ propext ⟨?_, ?_⟩
  · rintro ⟨K, hK, ⟨e⟩⟩
    have := isIso_counit_app_of_isCartesian ((LisseEtale.isSchemeSite S k).isCartesian_iff.2 hK.2)
    let i := asIso ((cechAdjunction S R).counit.app
      ((CechSite.pullbackSheaf S.atlasLifts _ _).obj K))
    exact ⟨_, (isConstructibleSheaf_iff i.symm).1 hK, ⟨i ≪≫ e⟩⟩
  · rintro ⟨Q, hQ, ⟨e⟩⟩
    obtain ⟨K, ⟨i⟩⟩ := essImage_pullbackSheaf ((isSchemeSite _).isCartesian_iff.2 hQ.2)
    exact ⟨K, (isConstructibleSheaf_iff i).2 hQ, ⟨i ≪≫ e⟩⟩

end SimplicialEtale

namespace Adic

open SimplicialEtale

variable [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

variable (S E) in
/-- The inverse image of `ℓ`-adic sheaves on the Čech nerve of the atlas of a quotient stack. -/
abbrev cechModule : BaseModule S (IntegerRing E) ℓ ⥤
    PowerSystem (Sheaf (cechTopology S) (ModuleCat.{0} (IntegerRing E))) ℓ :=
  mapPowerSystem ℓ (CechSite.pullbackSheaf S.atlasLifts _ _)

variable (S E) in
/-- The restriction of `ℓ`-adic sheaves on a quotient stack to the simplicial scheme. -/
abbrev restrictModule : BaseModule S (IntegerRing E) ℓ ⥤ EquivariantModule S E :=
  cechModule S E ⋙ mapPowerSystem ℓ (cechRestriction S (IntegerRing E))

/-- If an `ℓ`-adic sheaf on a quotient stack and one on its simplicial scheme have the same inverse
image on the Čech nerve, then they are both constructible without torsion or both not. -/
theorem torsionFreeBaseSheaf_iff {K : BaseModule S (IntegerRing E) ℓ} {Q : EquivariantModule S E}
    (i : (cechModule S E).obj K ≅ (mapPowerSystem ℓ (cechPullback S (IntegerRing E))).obj Q) :
    torsionFreeBaseSheaf S E K ↔ torsionFreeEquivariantSheaf S E Q := by
  let a := CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k)
    (ModuleCat.{0} (IntegerRing E))
  let L := cechPullback S (IntegerRing E)
  let j : K.obj ⋙ a ≅ Q.obj ⋙ L := (ObjectProperty.ι _).mapIso i
  have e (m : ℕ) : Arrow.mk (a.map (K.obj.map (homOfLE m.le_succ).op)) ≅
      Arrow.mk (L.map (Q.obj.map (homOfLE m.le_succ).op)) :=
    Arrow.isoMk (j.app _) (j.app _) (j.hom.naturality _).symm
  refine and_congr (forall_congr' fun m ↦ and_assoc.symm.trans
    (and_congr (isConstructibleSheaf_iff (j.app _)) ?_)) (forall_congr' fun m ↦ ?_)
  · exact (quotientMaps_map_iff a).symm.trans
      (((quotientMaps _).arrow_mk_iso_iff (e m)).trans (quotientMaps_map_iff L))
  · exact torsionMaps_iff.symm.trans ((torsionMaps_map_iff a).symm.trans
      (((torsionMaps _).arrow_mk_iso_iff (e m)).trans ((torsionMaps_map_iff L).trans
        torsionMaps_iff)))

/-- A constructible `ℓ`-adic sheaf without torsion on a quotient stack has, on the Čech nerve, the
same inverse image as its restriction to the simplicial scheme. -/
def cechModuleIso {K : BaseModule S (IntegerRing E) ℓ} (hK : torsionFreeBaseSheaf S E K) :
    (mapPowerSystem ℓ (cechPullback S (IntegerRing E))).obj ((restrictModule S E).obj K) ≅
      (cechModule S E).obj K :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun m ↦ @asIso _ _ _ _ _ (isIso_counit_app_of_isCartesian
      ((LisseEtale.isSchemeSite S k).isCartesian_iff.2 (hK.1 m.unop).2.1)))
    fun _ ↦ (cechAdjunction S (IntegerRing E)).counit.naturality _)

variable (S E) in
/-- On the Čech nerve, the constructible `ℓ`-adic sheaves without torsion on a quotient stack and
those on its simplicial scheme have the same inverse images. -/
theorem map_torsionFreeBaseSheaf_eq :
    (torsionFreeBaseSheaf S E).map (cechModule S E) =
      (torsionFreeEquivariantSheaf S E).map
        (mapPowerSystem ℓ (cechPullback S (IntegerRing E))) := by
  let a := CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k)
    (ModuleCat.{0} (IntegerRing E))
  let L := cechPullback S (IntegerRing E)
  refine funext fun V ↦ propext ⟨?_, ?_⟩
  · rintro ⟨K, hK, ⟨e⟩⟩
    exact ⟨_, (torsionFreeBaseSheaf_iff (cechModuleIso hK).symm).1 hK, ⟨cechModuleIso hK ≪≫ e⟩⟩
  · rintro ⟨Q, hQ, ⟨e⟩⟩
    have h (m : ℕᵒᵖ) : a.essImage ((Q.obj ⋙ L).obj m) :=
      essImage_pullbackSheaf ((isSchemeSite _).isCartesian_iff.2 (hQ.1 m.unop).1.2)
    let K := Functor.essImage.liftFunctor (Q.obj ⋙ L) a h
    let i : K ⋙ a ≅ Q.obj ⋙ L := Functor.essImage.liftFunctorCompIso (Q.obj ⋙ L) a h
    have hL := (IsPowerSystem ℓ).prop_of_iso i.symm (isPowerSystem_comp Q.property L)
    have hK : IsPowerSystem ℓ K := fun m ↦ a.map_injective (by
      rw [a.map_nsmul, a.map_id, a.map_zero]
      exact hL m)
    let j : (cechModule S E).obj ⟨K, hK⟩ ≅ (mapPowerSystem ℓ L).obj Q := ObjectProperty.isoMk _ i
    exact ⟨_, (torsionFreeBaseSheaf_iff j).2 hQ, ⟨j ≪≫ e⟩⟩

end Adic

end WebsterWilliamson
