import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.CutOutEquivalence
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.AttachedMembers
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.OperationCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportVanishing

/-!
# Crystals that vanish over a set of points, on objects over operations

Let points over operations be the points of objects of a category cofibred in groupoids over
operations and algebras.  Transport of sheaves keeps vanishing of their crystals over the complement
of a cut-out locus.  Along an operator with one input whose output has the same objects the crystals
at the two ends agree on the objects over the operation.

## Main results

* `SatakeTheory.OneLabel.ZeroOver.of_pullback_iso`: vanishing is seen on covers.
* `SatakeTheory.exists_sheafTransport_attachStep`: joining a value is transport.
* `SatakeTheory.OperationFibre.nonempty_transportPullback_iso`: operators with one input.
* `SatakeTheory.OperationFibre.mem_zeroCrystals_sheafTransport`: transport.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat ClassicalLanglands Limits
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke FactorisationOperad
  CartesianMonoidalCategory MonoidalCategory
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback classicalPointAt restrictPointsLift
  restrictPointsι isConservative_dmodPullback_of_reached)
open SatakeTheory.LocalHecke (toInputIdentity toOutputIdentity colourIdentity)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (Crystals crystalPullback ZeroOver homologyVanishes_crystalPullback_iff)

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {A : Set P.obj} {M : Crystals P}

/-- **Crystals vanish over a set of points as soon as their pullbacks to a cover do**. -/
theorem OneLabel.ZeroOver.of_preimage (h : CoversLocus Φ Set.univ)
    (hA : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ A → b ∈ A)
    (hM : ZeroOver (Φ.obj ⁻¹' A) ((crystalPullback Φ).obj M)) : ZeroOver A M := by
  let q := restrictPointsι P (· ∈ A) hA
  let q' := restrictPointsι E (Φ.obj · ∈ A) fun f => hA (Φ.map f)
  let Φ' := restrictPointsLift (hP := hA) (q'.comp Φ) fun e => e.property
  have hz' : Limits.IsZero ((crystalPullback q').obj ((crystalPullback Φ).obj M)) :=
    (Tori.isZero_iff_forall_homologyVanishes _).2 fun w n =>
      (homologyVanishes_crystalPullback_iff q' _ w n).2 (hM _ (by
        rw [classicalPointAt_dgPointsMap]
        exact (classicalPointAt w).property) n)
  have hz : Limits.IsZero ((crystalPullback q).obj M) := by
    refine SatakeTheory.Tori.isZero_of_isZero_obj_sheafPullback (q := Φ')
      (isConservative_dmodPullback_of_reached Φ' fun x hx p => ?_)
      (hz'.of_iso (eqToIso (Functor.congr_obj
        ((OneLabel.crystalPullback_comp Φ' q).symm.trans (OneLabel.crystalPullback_comp q' Φ)) M)))
    obtain ⟨b, m, hm⟩ := h.exists_smooth x.obj trivial hx p
    exact ⟨⟨b, hA m x.property⟩, ⟨Φ.obj b, hA m x.property⟩, ObjectProperty.homMk m, ⟨𝟙 _⟩, hm⟩
  intro y hy n
  obtain ⟨z, rfl, -⟩ := exists_dgPoint_lift q y (w := ⟨_, hy⟩) rfl
  exact (homologyVanishes_crystalPullback_iff q M z n).1
    ((Tori.isZero_iff_forall_homologyVanishes _).1 hz z n)

/-- **Crystals with isomorphic pullbacks to a cover** vanish over corresponding sets of points. -/
theorem OneLabel.ZeroOver.of_pullback_iso {P' : ClassicalPrestack k} {O : Set P'.obj}
    {N : Crystals P'} (h : CoversLocus Φ Set.univ) (hA : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ A → b ∈ A)
    {Ψ : E.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    (e : (crystalPullback Ψ).obj N ≅ (crystalPullback Φ).obj M)
    (hO : ∀ b, Φ.obj b ∈ A → Ψ.obj b ∈ O) (hN : ZeroOver O N) : ZeroOver A M :=
  .of_preimage h hA fun y hy n => (forall_homologyVanishes_iff_of_hoObj_iso e y n).1
    ((homologyVanishes_crystalPullback_iff Ψ N y n).2 (hN _ (by
      rw [classicalPointAt_dgPointsMap]
      exact hO _ hy) n))

end

section

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a))

/-- **Joining a value is transport of a pair** whose kept member is the given sheaf. -/
theorem exists_sheafTransport_attachStep {C : Type*} [Category* C] [MonoidalCategory C]
    {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj ω a))} {hP : HasTuples _}
    {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true) {j : c.Label} {o : Equiv.Perm (Fin 2)}
    {N J : StableHomotopy (isStableCategory_fibreQCat ω a (single c))} {W : C}
    {i : F.add hP ((fibreHo (sheafFamily.proj ω a) (single c)).obj N) W ⟶
      (fibreHo (sheafFamily.proj ω a) (single c)).obj J}
    (hi : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian (attachStep hc j o) i) :
    ∃ (B : StableHomotopy (isStableCategory_fibreQCat ω a (addStep (single c))))
      (φ : (fibreHo (sheafFamily.proj ω a) _).obj B ⟶ (fibreHo (sheafFamily.proj ω a) _).obj N),
      (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian
        (SatakeTheory.positionMap (addStep (single c)) (keptStep (single c) (0 : Fin 1))) φ ∧
      Nonempty (J ≅ (sheafTransport hq (attachStep hc j o)).obj B) := by
  have h₀ : forgetStep (single c) =
      SatakeTheory.positionMap (addStep (single c)) (keptStep (single c) (0 : Fin 1)) :=
    (Category.comp_id _).symm.trans ((congrArg (forgetStep (single c) ≫ ·)
      (positionMap_single c)).symm.trans (forgetStep_positionMap (single c) (0 : Fin 1)))
  have hX (Z) := isFibreModel_fibreHo (p := sheafFamily.proj ω a) Z
  have hN : (indexFunctor (sheafFamily.proj ω a)).obj
      ((fibreHo (sheafFamily.proj ω a) (single c)).obj N) = single c :=
    have := (hX (single c)).isHomLift (𝟙 N)
    IsHomLift.domain_eq _ (𝟙 (single c)) ((fibreHo (sheafFamily.proj ω a) (single c)).map (𝟙 N))
  obtain ⟨B, hB⟩ := (hX _).exists_obj_eq _ (F.obj_add hP hN W)
  have hφ : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian (SatakeTheory.positionMap
      (addStep (single c)) (keptStep (single c) (0 : Fin 1))) (F.base hP _ W) :=
    h₀ ▸ F.isStronglyCocartesian_base hP hN
  generalize F.base hP ((fibreHo (sheafFamily.proj ω a) (single c)).obj N) W = φ at hφ
  generalize F.add hP ((fibreHo (sheafFamily.proj ω a) (single c)).obj N) W = A at hB i φ hi hφ
  subst hB
  refine ⟨B, φ, hφ, ?_⟩
  have := (chosenTransport hq (attachStep hc j o)).isStronglyCocartesian_arrowAt B
  obtain ⟨e, he, -⟩ := Functor.exists_iso_of_isStronglyCocartesian
    (π := indexFunctor (sheafFamily.proj ω a)) (f := attachStep hc j o) i
      ((chosenTransport hq (attachStep hc j o)).arrowAt B)
  exact (isFibreModel_fibreHo (p := sheafFamily.proj ω a) _).nonempty_iso e he

end

/-- Isomorphic pullbacks of sheaves along one map are isomorphic along another. -/
theorem nonempty_sheafPullback_iso_of_comp_eq {k : Type u} [Field k] [CharZero k]
    {D U V V' E E' : Prestack k}
    {I : D ⟶ U} {t : U ⟶ V} {t' : U ⟶ V'} {J : E ⟶ V} {J' : E' ⟶ V'} {T : D ⟶ E} {T' : D ⟶ E'}
    (h : I ≫ t = T ≫ J) (h' : I ≫ t' = T' ≫ J') {x x'}
    (g : (Prestack.sheafPullback t).obj x ≅ (Prestack.sheafPullback t').obj x') :
    Nonempty ((Prestack.sheafPullback T).obj ((Prestack.sheafPullback J).obj x) ≅
      (Prestack.sheafPullback T').obj ((Prestack.sheafPullback J').obj x')) := by
  have e {V E} {t : U ⟶ V} {J : E ⟶ V} {T : D ⟶ E} (h : I ≫ t = T ≫ J) :
      Prestack.sheafPullback t ⋙ Prestack.sheafPullback I =
        Prestack.sheafPullback J ⋙ Prestack.sheafPullback T := by
    rw [← Prestack.sheafPullback_comp, ← Prestack.sheafPullback_comp, h]
  exact ⟨((eqToIso (e h)).app x).symm ≪≫ (Prestack.sheafPullback I).mapIso g ≪≫
    (eqToIso (e h')).app x'⟩

open Tori (AcyclicOver)

/-- Sheaves on a prestack isomorphic to a de Rham prestack have no homology over a set of points
exactly when their crystals vanish there. -/
theorem acyclicOver_inv_iff {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
    {U : Prestack k} (e : W.deRham ≅ U) {O : Set W.obj} {A : Prestack.qcohHo.obj (op U)} :
    AcyclicOver e.inv O A ↔
      ((Prestack.sheafPullback e.hom).obj A).as.as ∈ Kashiwara.zeroCrystals W O := by
  rw [OneLabel.mem_zeroCrystals_iff]
  constructor
  · intro h
    have h' := acyclicOver_pullback h e.hom
    rw [e.hom_inv_id] at h'
    exact h'
  · intro h
    have h' := acyclicOver_pullback (t := 𝟙 W.deRham) h e.inv
    rw [Category.comp_id] at h'
    have e' : (Prestack.sheafPullback e.inv).obj ((Prestack.sheafPullback e.hom).obj A) = A :=
      Functor.congr_obj ((Prestack.sheafPullback_comp e.inv e.hom).symm.trans
        ((congrArg Prestack.sheafPullback e.inv_hom_id).trans (Prestack.sheafPullback_id _))) A
    exact e' ▸ h'

/-- The points over a set of points are those with image in it. -/
theorem mem_deRhamSet_iff_of_comp_eq {k : Type u} [Field k] {V W : ClassicalPrestack k}
    {U U' : Prestack k} {T : V.toBasedCategory ⥤ᵇ W.toBasedCategory} {t : U ⟶ U'}
    {e : U' ⟶ W.deRham} {I : U ⟶ V.deRham} (h : t ≫ e = I ≫ deRhamMap T) {O : Set W.obj}
    (y : U.points _⦋0⦌) :
    (Prestack.Hom.points e).app _ ((Prestack.Hom.points t).app _ y) ∈ Kashiwara.deRhamSet W O ↔
      (Prestack.Hom.points I).app _ y ∈ Kashiwara.deRhamSet V (T.obj ⁻¹' O) := by
  have h₁ : (Prestack.Hom.points t ≫ Prestack.Hom.points e) ≫ ClassicalPrestack.deRhamPoints W =
      (Prestack.Hom.points I ≫ ClassicalPrestack.deRhamPoints V) ≫ ClassicalPrestack.pointsMap T :=
    (congrArg (fun f => Prestack.Hom.points f ≫ ClassicalPrestack.deRhamPoints W) h).trans
      (deRhamMap_chains T (Prestack.Hom.points I))
  exact Iff.of_eq (congrArg (nerveEquiv · ∈ O)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) y))

namespace OperationFibre

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ FactorisationOperation.{u + 1} × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : FactorisationOperation.{u + 1} × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : leftFibrations (lift ω a)) [CharZero k] [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {Y Z : FactorisationOperad.{u + 1}}
  {f : Y ⟶ Z} {r : Fin Z.index.card} {b : Fin Y.index.card}

include hq in
/-- **The crystal at the end of a universal arrow with one input**: its pullback to the objects over
the operation is that of the crystal at the input. -/
theorem nonempty_transportPullback_iso
    (hb : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some r ↔ i = b)
    (hout : ∀ r, Prestack.IsPointwiseEquivalence
      (deRhamMap (operationTransport p hlift hfac (toOutputIdentity r f)))) {B N}
    {φ : (fibreHo (sheafFamily.proj ω a) Y).obj B ⟶ (fibreHo (sheafFamily.proj ω a) Z).obj N}
    (hφ : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f φ) :
    Nonempty ((crystalPullback (operationTransport p hlift hfac (toOutputIdentity r f))).obj
        (hoObj ((colourCrystal hlift hfac hc hW Z r).app _ N.as.as)) ≅
      (crystalPullback (operationTransport p hlift hfac (toInputIdentity ((hb b).2 rfl)))).obj
        (hoObj ((colourCrystal hlift hfac hc hW Y b).app _ B.as.as))) := by
  choose M hM hMi using exists_outputMaps hlift hfac hc hW f
  have hM' (r) : Prestack.IsPointwiseEquivalence (M r).toOutput := by
    rw [hM]
    exact (Prestack.isPointwiseEquivalence_of_isIso (operationFibreIso hlift hfac hc hW _).inv).comp
      ((hout r).comp (Prestack.isPointwiseEquivalence_of_isIso
        (operationFibreIso hlift hfac hc hW _).hom))
  obtain ⟨i, hi⟩ := ((M r).mem_range b).1 ((hb b).2 rfl)
  subst hi
  have h := pullbackClass_colourClass_of_isStronglyCocartesian hq M hM'
    (x := B.as.as) (y := N.as.as) hφ r
  have h := h.trans (Fintype.prod_eq_single i fun j hj =>
    absurd ((M r).strictMono.injective ((hb _).1 (((M r).mem_range _).2 ⟨j, rfl⟩))) hj)
  obtain ⟨g⟩ := Prestack.sheafClass_eq_iff.1 (((Prestack.pullbackClass_sheafClass _ _).symm.trans
    h).trans (Prestack.pullbackClass_sheafClass _ _))
  let I : (operationFibre p hlift hfac ⟨Y, Z, f, r⟩).deRham ⟶ outputPrestack hW f r :=
    (operationFibreIso hlift hfac hc hW ⟨Y, Z, f, r⟩).hom
  have h₁ : I ≫ (M r).toOutput =
      deRhamMap (operationTransport p hlift hfac (toOutputIdentity r f)) ≫
        (operationFibreIso hlift hfac hc hW _).hom := by
    rw [hM]
    exact operationFibreIso_pointTransport hlift hfac hc hW _
  have h₂ : I ≫ (M r).toInput i =
      deRhamMap (operationTransport p hlift hfac (toInputIdentity ((hb ((M r).input i)).2 rfl))) ≫
        (operationFibreIso hlift hfac hc hW _).hom := by
    rw [hMi]
    exact operationFibreIso_pointTransport hlift hfac hc hW _
  exact nonempty_sheafPullback_iso_of_comp_eq (x := hoObj ((colourSheaf hW Z r).app _ N.as.as))
    (x' := hoObj ((colourSheaf hW Y ((M r).input i)).app _ B.as.as)) h₁ h₂ g

/-- **Transport of crystals keeps vanishing**: if the crystal at an input vanishes at the inputs of
all objects over the operation with output in the complement of a cut-out locus, the crystal at the
output vanishes there. -/
theorem mem_zeroCrystals_sheafTransport
    (hb : InfinityCat.positionMap FactorisationOperad.toFinPtd f b = some r)
    (hA : ∀ r, Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (operationTransport p hlift hfac (toOutputIdentity r f))))
    {S O : Set (operationFibre p hlift hfac (colourIdentity Z r)).obj} (h : CutOut _ S O)
    {O' : Set (operationFibre p hlift hfac (colourIdentity Y b)).obj}
    (hO : ∀ y, (operationTransport p hlift hfac (toOutputIdentity r f)).obj y ∈ O →
      (operationTransport p hlift hfac (toInputIdentity hb)).obj y ∈ O')
    {B : StableHomotopy (isStableCategory_fibreQCat ω a Y)}
    (hB : (colourCrystal hlift hfac hc hW Y b).app _ B.as.as ∈ Kashiwara.zeroCrystals _ O') :
    (colourCrystal hlift hfac hc hW Z r).app _ ((sheafTransport hq f).obj B).as.as ∈
      Kashiwara.zeroCrystals _ O := by
  choose M hM hMi using exists_outputMaps hlift hfac hc hW f
  have hM' (r) : Prestack.IsUniversallyLeftAdjointable (M r).toOutput := by
    have := quasicategory_dgAlgebra k
    have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    rw [hM]
    exact (hA r).of_square
      (Prestack.isPointwiseEquivalence_of_isIso (operationFibreIso hlift hfac hc hW _).inv)
      (Prestack.isPointwiseEquivalence_of_isIso (operationFibreIso hlift hfac hc hW _).inv)
      (pointTransport_operationFibreIso hlift hfac hc hW _).symm
  obtain ⟨i, hi⟩ := ((M r).mem_range b).1 hb
  subst hi
  have h₁ := (acyclicOver_inv_iff (operationFibreIso hlift hfac hc hW _)
    (A := hoObj ((colourSheaf hW Y ((M r).input i)).app _ B.as.as))).2 hB
  refine (acyclicOver_inv_iff (operationFibreIso hlift hfac hc hW (colourIdentity Z r))
    (A := hoObj ((colourSheaf hW Z r).app _ ((sheafTransport hq f).obj B).as.as))).1 ?_
  refine acyclicOver_sheafTransport hW hq M hM' h r i _ _ (fun y hy => ?_) h₁
  have h₂ := (mem_deRhamSet_iff_of_comp_eq
    (hM r ▸ pointTransport_operationFibreIso hlift hfac hc hW _) y).1 hy
  exact (mem_deRhamSet_iff_of_comp_eq
    (hMi r i ▸ pointTransport_operationFibreIso hlift hfac hc hW _) y).2 (hO _ h₂)

end OperationFibre

end SatakeTheory
