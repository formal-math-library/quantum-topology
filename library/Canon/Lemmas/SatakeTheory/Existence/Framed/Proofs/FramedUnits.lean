import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.DatumFunctors
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedClass
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedSteps
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.UnitLaw
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitRestriction

/-!
# The unit law on framed chains

A functor of one label to the sheaves on the local Hecke spaces gives one to the sheaves on framed
chains.  When its value at the unit is the half-twisted sheaf of a crystal on pairs of loops that
vanishes off the trivial ones and is the structure sheaf there, this value may be dropped after
half-twisted sheaves on framed chains, too.

## Main results

* `SatakeTheory.nonempty_newStep_framed_iso`: the crystal at a new step.
* `SatakeTheory.exists_dropFramedUnit`: values that can be dropped.
* `SatakeTheory.keepsUnitsIn_framedTwisted`: the unit law.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  MonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  Simplicial FactorisationOperad SatakeTheory.LocalHecke
open LanglandsTheory.Kashiwara (avoiding)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation
open SatakeTheory.OneLabel (ZeroOver loopPrestack Crystals)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

section Crystals

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k} {K K' : SSet.{u + 1}}
  {hK : IsStableCategory K} {hK' : IsStableCategory K'}
  {g : K' ⟶ (Prestack.QCoh E.deRham : SSet.{u + 1})} {G : E.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- The values of equivalent functors to crystals, one of them through a pullback. -/
theorem nonempty_map_app_iso {f : K ⟶ K'} {c : K ⟶ (Prestack.QCoh P.deRham : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (f ≫ g) (c ≫ ClassicalPrestack.dmodPullback G))
    (A : StableHomotopy hK) :
    Nonempty ((StableHomotopy.map hK' (Prestack.isStableCategory_qcoh E.deRham) g).obj
      (hoObj (f.app _ A.as.as)) ≅ (hoPullback G).obj
        ((StableHomotopy.map hK (Prestack.isStableCategory_qcoh P.deRham) c).obj A)) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hK)
    (hD := Prestack.isStableCategory_qcoh E.deRham) h
  exact ⟨i.app A⟩

variable {M : StableHomotopy (Prestack.isStableCategory_qcoh P.deRham)} {A : StableHomotopy hK'}
  (e : (StableHomotopy.map hK' (Prestack.isStableCategory_qcoh E.deRham) g).obj A ≅
    (hoPullback G).obj M)

include e

/-- Values that are pullbacks of a crystal vanish where it vanishes. -/
theorem zeroOver_app_of_iso {S : Set P.obj} (hS : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ S → b ∈ S)
    (hM : ZeroOver (avoiding P S) M) :
    ZeroOver (avoiding E {b | G.obj b ∈ S}) (hoObj (g.app _ A.as.as)) :=
  (OneLabel.ZeroOver.pullback G hS hM).of_iso e.symm

/-- Values that are pullbacks of a crystal are units where it is the structure sheaf. -/
theorem isUnitVertex_app_of_iso {B E' Q : ClassicalPrestack k}
    {φ : B.toBasedCategory ⥤ᵇ E.toBasedCategory} {ψ : E'.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {c : E'.toBasedCategory ⥤ᵇ Q.toBasedCategory} {t : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (α : (ψ.comp φ).comp G ⟶ c.comp t)
    (h : Nonempty ((hoPullback t).obj M ≅ hoObj (Prestack.structureSheaf Q.deRham))) :
    IsUnitVertex (Prestack.qcohProj E'.deRham)
      ((g ≫ ClassicalPrestack.dmodPullback φ ≫ ClassicalPrestack.dmodPullback ψ).app _
        A.as.as).1 := by
  obtain ⟨i⟩ := nonempty_structureSheaf_iso_of_square (M := M.as.as) (N := g.app _ A.as.as) e α h
  exact isUnitVertex_pullback_of_iso g φ ψ A.as.as (Iso.refl _) i

end Crystals

/-- The class of a product of two crystals, the first of them a pullback. -/
theorem sheafClass_eq_mul {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
    {K : SSet.{u + 1}} {a : Fin 2 → (K ⟶ (Prestack.QCoh E.deRham : SSet.{u + 1}))}
    {x : K ⟶ (Prestack.QCohTensor E.deRham : SSet.{u + 1})}
    {r : Fin 2 → (K ⊗ Δ[1] ⟶ (Prestack.QCohTensor E.deRham : SSet.{u + 1}))}
    {b : K ⟶ (Prestack.QCoh E.deRham : SSet.{u + 1})}
    {t : K ⊗ Δ[1] ⟶ (Prestack.QCohTensor E.deRham : SSet.{u + 1})}
    (h : IsPointwiseTensorOf (Prestack.qcohProj E.deRham) a x r b t)
    {g : K ⟶ (Prestack.QCoh P.deRham : SSet.{u + 1})} {G : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (ha : a 0 = g ≫ ClassicalPrestack.dmodPullback G) (v : K _⦋0⦌) :
    Prestack.sheafClass (b.app _ v) =
      Prestack.sheafClass ((ClassicalPrestack.dmodPullback G).app _ (g.app _ v)) *
        Prestack.sheafClass ((a 1).app _ v) := by
  rw [sheafClass_eq_prod h v, Fin.prod_univ_two, ha]
  rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (datumSheaves.proj (framedSpace k H X).hom)]

/-- **The crystal at the new step of a sheaf on framed chains** with the value of a sheaf on the
local Hecke spaces. -/
theorem nonempty_newStep_framed_iso {Y : FactorisationOperad.{u + 1}}
    {B : HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X))}
    {A₀ : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (addStep Y))}
    {α₀ : (fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (addStep Y)).obj A₀ ⟶ B}
    (hα₀ : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (addedStep Y) α₀)
    {A : StableHomotopy (isStableCategory_fibreQCat (elementOperation (startFrames k H X))
      (elementAlgebras (startFrames k H X)) (addStep Y))}
    {α : (fibreHo (datumSheaves.proj (framedSpace k H X).hom) (addStep Y)).obj A ⟶
      (mapHomotopyCategory ((truncation 2).map
        (datumSheaves.fromChains (framedSpace k H X).hom))).obj B}
    (hα : (indexFunctor (datumSheaves.proj (framedSpace k H X).hom)).IsStronglyCocartesian
      (addedStep Y) α) :
    Nonempty ((elementCrystalHo hL (startFrames k H X) (addStep Y) (newStep Y)).obj A ≅
      (hoPullback (elementForget hL (startFrames k H X)
        (colourIdentity (addStep Y) (newStep Y)))).obj
          ((colourCrystalHo hL hH (addStep Y) (newStep Y)).obj A₀)) := by
  have hφ (a : Fin (addStep Y).index.card) : InfinityCat.positionMap FactorisationOperad.toFinPtd
      (addedStep Y) a = some (0 : Fin 1) ↔ a = newStep Y :=
    index_positionMap (Y := addStep Y) (c := (0 : Fin 1))
  have h := keepsColours_positionMap (addStep Y) (newStep Y)
  have : (elementPullbackHo hL (startFrames k H X)
      (toOutputIdentity (0 : Fin 1) (addedStep Y))).IsEquivalence :=
    isEquivalence_hoPullback_framedTransport hL hH h (keepsColours_id _)
  have : (elementPullbackHo hL (startFrames k H X)
      (toInputIdentity ((hφ _).2 rfl))).IsEquivalence :=
    isEquivalence_hoPullback_framedTransport hL hH (keepsColours_id _) h
  obtain ⟨e'⟩ := nonempty_map_app_iso (areNaturallyEquivalent_fibreMap_elementCrystal hL hH
    (startFrames k H X) (addStep Y) (newStep Y)) A₀
  obtain ⟨e⟩ := OperationFibre.nonempty_colourCrystal_iso_of_arrows
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL (startFrames k H X)))
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _
      (leftFibrations_elementBase hL (startFrames k H X)))
    (isPullback_elementChains (startFrames k H X))
    (leftFibrations_elementPoints hL (startFrames k H X))
    ((isChainDatum_framedSpace k H X).isCoCartesianFibration hH)
    (fun r => isUniversallyLeftAdjointable_framedTransport hL hH (addedStep Y) r) hφ
    (A' := hoObj ((fibreMap (sheafFamily.pullback (framedSpace k H X).hom rfl rfl)
      (sheafFamily.pullback_proj _ _ _) (nerveEquiv.symm (addStep Y))).app _ A₀.as.as)) hα
    ((isChainDatum_framedSpace k H X).keepsAt_fromChains hH (addedStep Y) _ α₀ hα₀)
  exact ⟨e.trans e'⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section

variable {c : FactorisationColour.{u + 1}} {hc : c.isHecke = true} {j : c.Label}
  (J : StepInsertion hL (follows_attachStep_output hc j (Equiv.swap 0 1))
    (follows_attachStep_input hc j (Equiv.swap 0 1)))
  {F : OneLabelFunctor C (indexFunctor (datumSheaves.proj (framedSpace k H X).hom))}
  (hP : HasTuples (indexFunctor (datumSheaves.proj (framedSpace k H X).hom)))

include J in
/-- **A value that is the unit can be dropped** after half-twisted sheaves on framed chains. -/
theorem exists_dropFramedUnit {V : C}
    {B : HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X))}
    (hV : F.toFunctor.obj V = (mapHomotopyCategory ((truncation 2).map
      (datumSheaves.fromChains (framedSpace k H X).hom))).obj B) (hB : halfTwisted k H X B)
    {A₀ : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (addStep (single c)))}
    {α₀ : (fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (addStep (single c))).obj A₀ ⟶ B}
    (hα₀ : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (addedStep (single c)) α₀)
    (hz : ZeroOver (avoiding _ (agreeing hL Set.univ))
      ((colourCrystalHo hL hH (addStep (single c)) (newStep (single c))).obj A₀))
    (hu : Nonempty ((hoPullback ((insertedStep J).comp (localTransport hL (toInputIdentity
      (f := attachStep hc j (Equiv.swap 0 1)) (r := newStep (single c)) rfl)))).obj
        ((colourCrystalHo hL hH (addStep (single c)) (newStep (single c))).obj A₀) ≅
          hoObj (Prestack.structureSheaf (localFibre hL (forgetOperation c)).deRham))) :
    ∃ u : ∀ N, (indexFunctor (datumSheaves.proj (framedSpace k H X).hom)).obj N = single c →
        framedTwisted hL N → (F.add hP N V ⟶ N),
      (∀ N hN h, (indexFunctor (datumSheaves.proj (framedSpace k H X).hom)).IsStronglyCocartesian
        (attachStep hc j (Equiv.swap 0 1)) (u N hN h)) ∧
        ∀ N N' hN hN' h h' (f : N ⟶ N'), (indexFunctor (datumSheaves.proj
          (framedSpace k H X).hom)).IsHomLift (𝟙 (single c)) f →
            F.addMap hP f (𝟙 V) ≫ u N' hN' h' = u N hN h ≫ f := by
  let r : Fin (single c).index.card := (0 : Fin 1)
  have hr (r') : r' = r := Subsingleton.elim (α := Fin 1) _ _
  have hf := forgetStep_single c
  have hφ (a) : InfinityCat.positionMap FactorisationOperad.toFinPtd (forgetStep (single c)) a =
      some r ↔ a = keptStep (single c) r :=
    hf ▸ index_positionMap (Y := addStep (single c)) (c := (0 : Fin 1))
  have hV' : framedTwisted hL (F.toFunctor.obj V) :=
    hV ▸ framedTwisted_of_halfTwisted (hL := hL) hH hB
  refine OperationFibre.exists_dropValue (p := elementBase (startFrames k H X))
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL (startFrames k H X)))
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _
      (leftFibrations_elementBase hL (startFrames k H X)))
    (isPullback_elementChains (startFrames k H X))
    (leftFibrations_elementPoints hL (startFrames k H X))
    ((isChainDatum_framedSpace k H X).isCoCartesianFibration hH)
    (fun f r => isUniversallyLeftAdjointable_framedTransport hL hH f r)
    (isEquivalence_hoPullback_framedTransport hL hH) hP V (isTupleClass_framedTwisted hH) hV'
    hr (hf ▸ keepsColours_positionMap _ _) (fun _ => rfl) hφ (S := framedStep J)
      (J.elementsOver_union (keepsStarts_attachReading hc j _) hc
        ((keepsFrames_of_post_eq_id _ rfl).keepsStart hc)
          ((keepsFrames_of_post_eq_id _ rfl).keepsStart hc))
      (J.elementsOver_kept (keepsStarts_attachReading hc j _) hc (keepsStart_attachStep hc j)
        (keepsStart_forgetStep hc ((hφ _).2 rfl)))
      (fun A hA => ?_) fun hb A B hA hB hα => ?_
  · obtain ⟨α, hα⟩ := hV ▸ hA
    obtain ⟨e⟩ := nonempty_newStep_framed_iso hH hα₀ hα
    have β : ((framedStep J).comp (elementTransport hL (startFrames k H X)
        (toInputIdentity (f := attachStep hc j (Equiv.swap 0 1)) (r := newStep (single c))
          rfl))).comp (elementForget hL (startFrames k H X) _) ⟶
        (elementForget hL (startFrames k H X) _).comp ((insertedStep J).comp (localTransport hL
          (toInputIdentity (f := attachStep hc j (Equiv.swap 0 1)) (r := newStep (single c))
            rfl))) :=
      BasedCategory.whiskerLeft (framedStep J)
        (elementForgetTransport hL (startFrames k H X) (toInputIdentity rfl)).hom
    exact isUnitVertex_app_of_iso e β hu
  · obtain ⟨α, hα⟩ := hV ▸ hα
    obtain ⟨e⟩ := nonempty_newStep_framed_iso hH hα₀ hα
    have hQ (ρ) := (Prestack.isStableCategory_qcoh
      (elementFibre hL (startFrames k H X) ρ).deRham).quasicategory
    have hM := negatedCrystals_of_isTensorOf hL startFrames_map_markNeg
      (attachStep_eq_some_iff hc j _ r) (injective_newStep_keptStep r)
        (framedTwisted_fibreHo_iff.1 hA) (isTensorOf_app hb A.as.as) (a := newStep (single c)) rfl
          rfl
    have hN := negatedCrystals_hoPullback (A := framedFibre hL (otherOperation (forgetOperation c)
      (attachStep hc j (Equiv.swap 0 1)))) (elementTransport hL (startFrames k H X)
        (ρ := otherOperation (forgetOperation c) (attachStep hc j (Equiv.swap 0 1)))
          (σ := colourIdentity (single c) r) (toOutputIdentity r _))
      (β := framedCentre (ρ := otherOperation (forgetOperation c) (attachStep hc j
        (Equiv.swap 0 1))) hL (a := newStep (single c)) rfl)
      (elementTransport_map_elementCentre hL (startFrames k H X) (toOutputIdentity r _)
        (a := newStep (single c)) rfl startFrames_map_markNeg (b := r) hc rfl)
          (framedTwisted_fibreHo_iff.1 hB r hc)
    have hz' : ZeroOver (avoiding _ {b | (elementForget hL (startFrames k H X) (colourIdentity
        (addStep (single c)) (newStep (single c)))).obj b ∈ agreeing hL Set.univ})
          (hoObj ((elementCrystal hL (startFrames k H X) (addStep (single c))
            (newStep (single c))).app _ A.as.as)) :=
      zeroOver_app_of_iso e (fun g => mem_agreeing_of_hom hL g) hz
    have hmul := sheafClass_eq_mul hb (g := elementCrystal hL (startFrames k H X)
      (addStep (single c)) (newStep (single c))) (G := elementTransport hL (startFrames k H X)
        (toInputIdentity (f := attachStep hc j (Equiv.swap 0 1)) (r := newStep (single c)) rfl)) rfl
          A.as.as
    exact bijective_map_framedStep J hH (mem_zeroCrystals_of_sheafClass_eq_mul
      (elementTransport hL (startFrames k H X) (toInputIdentity (f := attachStep hc j
        (Equiv.swap 0 1)) (r := newStep (single c)) rfl))
      (fun g => mem_agreeing_of_hom hL ((elementForget hL (startFrames k H X) (colourIdentity
        (addStep (single c)) (newStep (single c)))).map g))
      (cutOut_preimage_avoiding (elementForget hL (startFrames k H X) (colourIdentity
        (addStep (single c)) (newStep (single c)))) (fun g => mem_agreeing_of_hom hL g)
          (cutOut_agreeing hL Set.univ))
      (fun b hb => mem_idleLocus (mem_agreeing_of_hom hL (((BasedNatTrans.forgetful _ _).mapIso
        (elementForgetTransport hL (startFrames k H X) (toInputIdentity (f := attachStep hc j
          (Equiv.swap 0 1)) (r := newStep (single c)) rfl))).hom.app b) hb)) hz' hmul) hM hN

end

variable (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  {𝒜 : HalfFormAtlas X} {F₀ : AdjointForm k H} {σ : MatrixRealisation k H}
  {N : Crystals (loopPrestack k H (Fin 2))} (hN : IsUnitCrystal σ 0 1 N)
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}
  (hF : F.toFunctor.obj (𝟙_ C) = (stepSheaf hH 𝒜 F₀ hL).obj N)

include hq hN hF in
/-- **The unit law on framed chains.** -/
theorem keepsUnitsIn_framedTwisted :
    ((isChainDatum_framedSpace k H X).functor hH F).KeepsUnitsIn (framedTwisted hL)
      ((isChainDatum_framedSpace k H X).hasTuples hH) := fun c hc j => by
  obtain ⟨J⟩ := nonempty_stepInsertion hH hL (follows_attachStep_output hc j (Equiv.swap 0 1))
    (follows_attachStep_input hc j _) (isStepSpan_attachStep hc j _)
  obtain ⟨A₀, α₀, hα₀⟩ := hF ▸ OperationFibre.exists_addedValue (F := F)
    (hasTuples_localHeckeSheaves hH) (𝟙_ C) (single c)
  obtain ⟨i⟩ := IsUnitVertex.nonempty_iso (Prestack.isSymmetricMonoidal_qcoh _)
    (isUnitVertex_insertedStep hH 𝒜 F₀ hq J hN hα₀) (Prestack.isUnitVertex_structureSheaf _)
  have e := CategoryTheory.Functor.congr_obj (hoPullback_comp (insertedStep J) (localTransport hL
    (toInputIdentity (f := attachStep hc j (Equiv.swap 0 1)) (r := newStep (single c)) rfl)))
      ((colourCrystalHo hL hH (addStep (single c)) (newStep (single c))).obj A₀)
  have hV : ((isChainDatum_framedSpace k H X).functor hH F).toFunctor.obj (𝟙_ C) =
      (mapHomotopyCategory ((truncation 2).map
        (datumSheaves.fromChains (framedSpace k H X).hom))).obj ((stepSheaf hH 𝒜 F₀ hL).obj N) :=
    congrArg (mapHomotopyCategory ((truncation 2).map
      (datumSheaves.fromChains (framedSpace k H X).hom))).obj hF
  exact exists_dropFramedUnit hH J _ hV (halfTwisted_stepSheaf hH 𝒜 F₀ hL N) hα₀
    (isChainUnit_newStep hq hN hα₀).zeroOver ⟨(eqToIso e).symm ≪≫ i⟩

end SatakeTheory

end
