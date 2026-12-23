import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact
import Canon.Lemmas.SatakeTheory.Existence.Gluing.LocalObjects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CompactMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.FramedLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SatakeProducts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.SmoothCharts

/-!
# Crystals of the Satake category on framed chains

The crystals of coherent D-modules are compact, and in one degree they have no maps to the loops of
each other.  So a crystal on chains of two bundles is that of an object of the Satake category as
soon as it is on framed chains.

## Main results

* `SatakeTheory.IsCrystalComparison.factorsFiniteSums_single`,
  `SatakeTheory.IsCrystalComparison.subsingleton_hom_single`: crystals of D-modules.
* `SatakeTheory.OneLabel.nonempty_iso_satakeCrystal`: crystals on chains.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  HopfAlgebra InfinityCat Simplicial SSet
open CategoryTheory.Triangulated (factorsFiniteSums_obj)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open ClassicalLanglands (pushforwardDModule IsCoherentDModule isNoetherian_left_of_smooth)
open DerivedCategory (singleFunctor TStructure.t)
open DerivedGeometry.ClassicalPrestack (dmodPullback restrictPointsι)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh isCocomplete_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.OneLabel (Crystals crystalPullback)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveCrystals

section

variable {k : Type u} [Field k] [CharZero k] {W : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule W.obj)] {E : DerivedCategory (DModule W.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1})}
  (hE : IsCrystalComparison W E)

include hE

/-- **Crystals of coherent D-modules are compact.** -/
theorem IsCrystalComparison.factorsFiniteSums_single {M : DModule W.obj}
    (hM : IsCoherentDModule M.obj) (d : ℤ) :
    factorsFiniteSums.{u} (HoCrystals (schemePrestack W.obj))
      (E.obj ((singleFunctor _ d).obj M)) := by
  have := hE.isEquivalence
  have := W.property.2.2
  have := isNoetherian_left_of_smooth (X := W.obj)
  have : W.obj.left.IsSeparated := ⟨by rw [← terminal.comp_from W.obj.hom]; infer_instance⟩
  have h := factorsFiniteSums_of_isCoherentDModule (boundedHomologyIn_single
    (S := coherentDModules W.obj) (M := M) hM d)
  have : E.asEquivalence.functor.Additive := OneLabel.additive_of_isEquivalence E
  exact factorsFiniteSums_obj E.asEquivalence.toAdjunction h

/-- **Crystals of D-modules in one degree** have no maps to the loops of each other. -/
theorem IsCrystalComparison.subsingleton_hom_single {M N : DModule W.obj} {d : ℤ} {n : ℕ}
    {K : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsIteratedSuspension _ (n + 1) K
      (E.obj ((singleFunctor _ d).obj N)).as.as) :
    Subsingleton (E.obj ((singleFunctor _ d).obj M) ⟶ hoObj K) := by
  have := hE.isEquivalence
  let K' := ((singleFunctor (DModule W.obj) d).obj N)⟦Int.negSucc n⟧
  obtain ⟨i⟩ := IsShift.nonempty_iso (isStableCategory_qcoh _) (n := Int.negSucc n) (Iso.refl _)
    (hE.isShift (K' := K') (Iso.refl _) (Iso.refl _)
      (show E.obj K' ≅ hoObj (E.obj K').as.as from Iso.refl _)) h
  have : K'.IsGE (d + (n + 1)) := TStructure.t.isGE_shift _ d (Int.negSucc n) _ (by lia)
  have : Subsingleton ((singleFunctor (DModule W.obj) d).obj M ⟶ K') :=
    subsingleton_of_forall_eq 0 fun f => TStructure.t.zero f d (d + (n + 1))
  exact ((Iso.refl _).homCongr i).symm.trans
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm |>.subsingleton

end

/-- An object that is a value of a composite is so for an equal first functor. -/
theorem eq_obj_obj_of_eq {A B C : Type*} [Category* A] [Category* B] [Category* C] (G : B ⥤ C)
    {F F' : A ⥤ B} {X : A} {Y : C} (hY : Y = G.obj (F.obj X)) (h : F = F') :
    Y = G.obj (F'.obj X) :=
  h ▸ hY

/-- Preimages under a functor that keeps colimits of a class that is closed under coproducts. -/
theorem mem_preimage_of_preservesSmallColimits {C D : SSet.{u + 1}} [Quasicategory C]
    [Quasicategory D] {R : C ⟶ D} (hR : SSet.PreservesSmallColimits.{u} R)
    (hC : SSet.IsCocomplete.{u} C) {𝒩 : Set (D _⦋0⦌)}
    (h𝒩 : ∀ (J : Type u) (N : J → D _⦋0⦌) (N' : D _⦋0⦌), (∀ j, N j ∈ 𝒩) →
      (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N', Nonempty (IsColimit (Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    {J : Type u} {N : J → C _⦋0⦌} {N' : C _⦋0⦌} (hN : ∀ j, N j ∈ R.app _ ⁻¹' 𝒩)
    {c : ∀ j, hoObj (N j) ⟶ hoObj N'} (hc : IsColimit (Cofan.mk (hoObj N') c)) :
    N' ∈ R.app _ ⁻¹' 𝒩 := by
  have : PreservesColimitsOfShape (Discrete J) (hoFunctor.map R).toFunctor :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ hC (fun S hS =>
      (preservesSmallColimits_iff _).1 hR _ fun _ => hS) J
  exact h𝒩 J (fun j => R.app _ (N j)) _ hN ⟨fun j => (hoFunctor.map R).toFunctor.map (c j),
    ⟨isColimitCofanMkObjOfIsColimit (hoFunctor.map R).toFunctor _ _ hc⟩⟩

namespace OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)

include hH hE hLE

/-- **A class of crystals on framed chains** that contains that of an object of the Satake category
and has no maps from it to its loops. -/
theorem exists_framedClass (A : ρ.SatakeCategory P) :
    ∃ 𝒩 : Set ((QCoh (framedChains k H 1).deRham : SSet.{u + 1}) _⦋0⦌),
      (∀ (J : Type u) (N : J → (QCoh (framedChains k H 1).deRham : SSet.{u + 1}) _⦋0⦌)
        (N' : (QCoh (framedChains k H 1).deRham : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
          (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
            Nonempty (IsColimit (Cofan.mk (hoObj N') c))) → N' ∈ 𝒩) ∧
      (∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩) ∧
      ∀ K : Crystals (framedChains k H 1), Nonempty (K ≅
        (crystalPullback (framedToLoops k H 1)).obj ((satakeCrystal L).obj A)) →
          K.as.as ∈ 𝒩 ∧ K.as.as ∈ leftOrthogonal _ 𝒩 := by
  let n := LevelFunctors.start A
  let M : (ρ.IsSatakeModule P n).FullSubcategory := ⟨_, LevelFunctors.mem (le_refl n)⟩
  let q := framedLinePoint ρ n
  have hc := (hE (ambientSmooth ρ n)).factorsFiniteSums_single (M := satakeModule M)
    M.property.1.1 (levelDegree ρ n)
  have hs (m : ℕ)
      (K : (QCoh (schemePrestack (ambientSmooth ρ n).obj).deRham : SSet.{u + 1}) _⦋0⦌) :=
    (hE (ambientSmooth ρ n)).subsingleton_hom_single (M := satakeModule M) (N := satakeModule M)
      (d := levelDegree ρ n) (n := m) (K := K)
  have hLC := eq_obj_obj_of_eq (E (ambientSmooth ρ n))
    (crystal_obj_eq hLE M) (F' := singleFunctor _ (levelDegree ρ n)) rfl
  generalize (E (ambientSmooth ρ n)).obj
    ((singleFunctor _ (levelDegree ρ n)).obj (satakeModule M)) = C at hc hs hLC
  have hq := isLocusCover_framedLinePoint (ρ := ρ) (N := n) hH P
  obtain ⟨𝒩, h₁, h₂, h₃, h₄⟩ := exists_loopClass
    (hC := isStableCategory_qcoh (schemePrestack (ambientSmooth ρ n).obj).deRham)
    (hD := isStableCategory_qcoh (framedLines ρ n).deRham)
    (F := dmodPullback q.functor)
    (preservesSmallColimits_underlyingPullback_field _) (isCocomplete_qcoh _) (x := C.as.as)
    (y := C.as.as) hc (fun Z => hq.bijective_crystalPullback_map
      ((congrArg (ZeroOver _) hLC).mp (zeroOver_crystal hE hLE M)) Z)
    (fun K => (hq.exists_crystalPullback_iso K).imp fun _ h => h.2) hs
  let p := restrictPointsι (framedChains k H 1) (lineLevel ρ n) lineLevel_of_hom
  have := (isStableCategory_qcoh (framedChains k H 1).deRham).quasicategory
  have := (isStableCategory_qcoh (framedLines ρ n).deRham).quasicategory
  obtain ⟨j⟩ := L.nonempty_framedLines_iso (R := k) (A := A) (le_refl n)
  rw [crystalPullback_comp] at j
  refine ⟨(dmodPullback p).app _ ⁻¹' 𝒩, fun J N N' hN ⟨c, ⟨hc⟩⟩ =>
    mem_preimage_of_preservesSmallColimits (preservesSmallColimits_underlyingPullback_field _)
      (isCocomplete_qcoh _) h₁ hN hc,
    fun N N' hN h => h₂ _ _ hN (isSuspension_underlyingPullback _ h), fun K ⟨e⟩ => ?_⟩
  have i : (crystalPullback q.functor).obj C ≅ (crystalPullback p).obj K :=
    eqToIso (congrArg (crystalPullback _).obj hLC.symm) ≪≫ j.symm ≪≫
      (crystalPullback p).mapIso e.symm
  have hK := (zeroOver_crystalPullback (fun _ hx => hx) (mem_zeroCrystals_iff.1
    (L.supportedAt_toCrystals_of_start_le _ 0 1 (le_refl n)))).of_iso e.symm
  refine ⟨h₄ _ ⟨i⟩, fun N hN N' h => ?_⟩
  have : Subsingleton ((crystalPullback p).obj K ⟶ (crystalPullback p).obj (hoObj N')) :=
    h₃ _ ⟨i⟩ _ hN _ (isSuspension_underlyingPullback _ h)
  exact (isLocusCover_lines.bijective_crystalPullback_map hK (hoObj N')).1.subsingleton

/-- **Crystals that agree with one of the Satake category on framed chains** are isomorphic to
it. -/
theorem nonempty_iso_satakeCrystal {A : ρ.SatakeCategory P}
    {N : Crystals (loopPrestack k H (Fin 2))}
    (e : Nonempty ((crystalPullback (framedToLoops k H 1)).obj N ≅
      (crystalPullback (framedToLoops k H 1)).obj ((satakeCrystal L).obj A))) :
    Nonempty (N ≅ (satakeCrystal L).obj A) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨𝒩, h₁, h₂, h₃⟩ := exists_framedClass hH hE hLE A
  have h (M : Crystals (loopPrestack k H (Fin 2)))
      (hM : M ∈ ({N, (satakeCrystal L).obj A} : Set (Crystals (loopPrestack k H (Fin 2))))) :
      Nonempty ((crystalPullback (framedToLoops k H 1)).obj M ≅
        (crystalPullback (framedToLoops k H 1)).obj ((satakeCrystal L).obj A)) := by
    obtain rfl | rfl := hM
    exacts [e, ⟨Iso.refl _⟩]
  refine nonempty_iso_of_bijective_map (fun M hM M' hM' => ?_) e
  exact bijective_hoPullback_framedToLoops h₁ h₂ (h₃ _ (h M hM)).2 (h₃ _ (h M' hM')).1

end OneLabel

end SatakeTheory

end
