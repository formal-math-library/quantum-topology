import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SpectralUnits

/-!
# Pushforward keeps the parts on which sheaves vanish

Pushforward along a map with compact units commutes with restriction along left fibrations.  So a
sheaf that is pulled back and pushed forward vanishes wherever it did.

## Main results

* `SatakeTheory.HasCompactUnits.exists_localPush`: families of modules.
* `SatakeTheory.exists_localPush_of_hasCompactUnits`: sheaves on prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves DerivedGeometry

noncomputable section

namespace SatakeTheory

section

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  {hp : IsModuleFamily p}

omit [Quasicategory S] in
/-- In a square of left adjoints with invertible exchange map an object that `a` sends to zero goes
to zero after the monad of the first adjunction as well. -/
theorem isZero_of_isExchangeEquivalence {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    {F' : C' ⟶ D'} {G' : D' ⟶ C'} {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} {a : C ⟶ C'} {b : D ⟶ D'} {α : C.obj ⊗ Δ[1] ⟶ D'.obj}
    (w : F.hom ≫ b.hom = a.hom ≫ F'.hom) (h : IsExchangeEquivalence adj adj' a b α)
    [Limits.HasZeroObject ((truncation 2).obj C'.obj).HomotopyCategory]
    [Limits.HasZeroObject ((truncation 2).obj D'.obj).HomotopyCategory]
    {N : C.obj _⦋0⦌} (hN : Limits.IsZero (hoObj (a.hom.app _ N))) :
    Limits.IsZero (hoObj (a.hom.app _ (G.hom.app _ (F.hom.app _ N)))) := by
  have := C'.property
  have := D.property
  obtain ⟨d, hd, hi⟩ := h
  obtain ⟨i⟩ := nonempty_iso_hoObj (f := (G ≫ a).hom) (g := (b ≫ G').hom)
    ⟨d, hd.2.2.1, hd.2.2.2.1, hi⟩ (F.hom.app _ N)
  have h₀ : Limits.IsZero (hoObj (F'.hom.app _ (a.hom.app _ N))) :=
    isZero_obj_of_leftAdjoint adj'.homotopyCategoryAdjunction hN
  have h₁ : b.hom.app _ (F.hom.app _ N) = F'.hom.app _ (a.hom.app _ N) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) N
  have h₂ : Limits.IsZero (hoObj (G'.hom.app _ (b.hom.app _ (F.hom.app _ N)))) :=
    isZero_obj_of_rightAdjoint adj'.homotopyCategoryAdjunction
      (Y := hoObj (b.hom.app _ (F.hom.app _ N))) (h₁ ▸ h₀)
  exact h₂.of_iso i

/-- **Pushing forward what is pulled back** keeps the parts on which a sheaf vanishes. -/
theorem HasCompactUnits.exists_localPush (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    [Quasicategory K] {v : K ⟶ S} (hv : leftFibrations v) {z : L ⟶ K} (hz : leftFibrations z)
    (h : HasCompactUnits hp v z) :
    ∃ (G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v))
      (_ : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G),
      ∀ {K' : SSet.{u + 1}} (g : K' ⟶ K), leftFibrations g →
        ∀ N : (underlyingQCat (sheaves hp.family v)).obj _⦋0⦌,
          Limits.IsZero (hoObj ((pullbackFunctor hp.family g (rfl : g ≫ v = _)).hom.app _ N)) →
            Limits.IsZero (hoObj ((pullbackFunctor hp.family g (rfl : g ≫ v = _)).hom.app _
              (G.hom.app _ ((pullbackFunctor hp.family z (rfl : z ≫ v = _)).hom.app _ N)))) := by
  obtain ⟨hext, G, adj, -, -⟩ := h.exists_pushforward hgen hS hv hz
  refine ⟨G, adj, fun {K'} g hg N hN => ?_⟩
  have hq : ∀ C : SSet.QCat.{u + 1}, Quasicategory C.obj := fun C => C.property
  have hsq := IsPullback.of_hasPullback z g
  have := hg.innerFibration
  have : Quasicategory K' := quasicategory_of_innerFibration g
  obtain ⟨-, G', adj', -⟩ := (h.of_isPullback hsq hg).exists_pushforward hgen hS
    (leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg hv)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hsq hz)
  have hz : ∀ {C : SSet.{u + 1}} (w : C ⟶ S), Limits.HasZeroObject
      ((truncation 2).obj (underlyingQCat (sheaves hp.family w)).obj).HomotopyCategory := fun w =>
    have := (hp.isStableCategory_sheaves w).quasicategory
    hasZeroObject_hoFunctor (hp.isStableCategory_sheaves w).exists_zero
  have := hz (g ≫ v)
  have := hz (Limits.pullback.snd z g ≫ g ≫ v)
  exact isZero_of_isExchangeEquivalence (pullbackFunctor_square hp.family hsq.w)
    (adj.isExchangeEquivalence_of_isStronglyFinal adj' _ _ (pullbackFunctor_square hp.family hsq.w)
      fun y => isStronglyFinal_mapSquare_counitObject hp.family z hext adj hg hsq y) hN

end

section

variable {k : Type u} [Field k] [CharZero k] {U Q V : Prestack k}

open Prestack in
/-- **Pushing forward what is pulled back** along a map of prestacks with compact units, up to an
equivalence, keeps the parts on which a sheaf vanishes. -/
theorem exists_localPush_of_hasCompactUnits [Quasicategory (DGAlgebra k)] {l : U ⟶ Q}
    (hl : IsPointwiseEquivalence l) {f : Q ⟶ V} (hf : leftFibrations (dgPointsMap f))
    (h : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V) (dgPointsMap f)) :
    ∃ (G : qcohHo.obj (op U) ⥤ qcohHo.obj (op V)) (_ : sheafPullback (l ≫ f) ⊣ G),
      ∀ {P : Prestack k} (g : P ⟶ V), leftFibrations (dgPointsMap g) → ∀ N,
        Limits.IsZero ((sheafPullback g).obj N) →
          Limits.IsZero ((sheafPullback (l ≫ f) ⋙ G ⋙ sheafPullback g).obj N) := by
  have hv := leftFibrations_dgPointsAlgebra V
  have := hv.innerFibration
  have : Quasicategory (Prestack.dgPoints V : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra V)
  have key := h.exists_localPush (unitGenerates_moduleFamily k) (hasPushouts_dgAlgebra k)
    hv hf
  have gen : ∀ w (hw : dgPointsMap f ≫ dgPoints.algebra V = w),
      ∃ (G : underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family w) ⟶
          underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family (dgPoints.algebra V)))
        (_ : InfinityCat.Adjunction (pullbackFunctor (isModuleFamily_moduleFamilyProj k).family
          (dgPointsMap f) hw) G),
        ∀ {K' : SSet.{u + 1}} (g : K' ⟶ dgPoints V), leftFibrations g → ∀ v' (hv' : g ≫ _ = v') N,
          Limits.IsZero (hoObj ((pullbackFunctor (isModuleFamily_moduleFamilyProj k).family g
            hv').hom.app _ N)) → Limits.IsZero (hoObj ((pullbackFunctor
              (isModuleFamily_moduleFamilyProj k).family g hv').hom.app _ (G.hom.app _
                ((pullbackFunctor (isModuleFamily_moduleFamilyProj k).family
                  (dgPointsMap f) hw).hom.app _ N)))) := by
    rintro _ rfl
    obtain ⟨G, adj, hG⟩ := key
    refine ⟨G, adj, fun g hg => ?_⟩
    rintro _ rfl
    exact hG g hg
  obtain ⟨G, adj, hG⟩ := gen _ (dgPointsMap_algebra f)
  have hM := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (sheafPullback l).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlying_pullback_of_fibrewise l hl)
  let A := (sheafPullback l).asEquivalence
  let adj₀ : sheafPullback f ⊣ (hoFunctor.map G.hom).toFunctor := adj.homotopyCategoryAdjunction
  refine ⟨A.inverse ⋙ (hoFunctor.map G.hom).toFunctor,
    (adj₀.comp A.toAdjunction).ofNatIsoLeft (eqToIso (sheafPullback_comp l f).symm),
    fun {P} g hg N hN => ?_⟩
  have h₀ : Limits.IsZero ((sheafPullback g).obj ((hoFunctor.map G.hom).toFunctor.obj
      ((sheafPullback f).obj N))) := hG (dgPointsMap g) hg _ (dgPointsMap_algebra g) N.as.as hN
  have i : A.inverse.obj ((sheafPullback (l ≫ f)).obj N) ≅ (sheafPullback f).obj N :=
    eqToIso (congrArg (fun F => A.inverse.obj (F.obj N)) (sheafPullback_comp l f)) ≪≫
      (A.unitIso.app ((sheafPullback f).obj N)).symm
  exact h₀.of_iso (((hoFunctor.map G.hom).toFunctor ⋙ sheafPullback g).mapIso i)

end

end SatakeTheory
