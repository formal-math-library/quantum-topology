import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ColourCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportFormula
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CurvePoints

/-!
# Transport of crystals on chains

Sheaves on the local Hecke spaces over a tuple of colours are families of crystals on the chains
with roots over its colours.  Transport along an operator pulls the crystals at the inputs of an
output back to the chains over the operation there, takes their tensor product and applies the left
adjoint of pullback from the chains over the output.

## Main results

* `SatakeTheory.LocalHecke.areNaturallyEquivalent_colourSheaf_colourCrystal`: the sheaf at a colour is
  the crystal there.
* `SatakeTheory.LocalHecke.exists_crystalTransport`: the formula for transport.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)

namespace SatakeTheory

/-- **Pullback keeps tensor products of sheaves.** -/
theorem _root_.InfinityCat.IsPointwiseTensorOf.pullback {k : Type u} [Field k] [CharZero k]
    {U V : Prestack k} (g : U ⟶ V) {K : SSet.{u + 1}} {n : ℕ}
    {a : Fin n → (K ⟶ (Prestack.QCoh V : SSet.{u + 1}))} {x pr}
    {b : K ⟶ (Prestack.QCoh V : SSet.{u + 1})} {t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj V) a x pr b t) :
    IsPointwiseTensorOf (Prestack.qcohProj U) (fun i => a i ≫ Prestack.underlyingPullback g)
      (x ≫ Prestack.pullback g) (fun i => pr i ≫ Prestack.pullback g)
      (b ≫ Prestack.underlyingPullback g) (t ≫ Prestack.pullback g) :=
  have := quasicategory_dgAlgebra k
  h.map (Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) g)
    (fun i => (Category.assoc _ _ _).trans (congrArg (a i ≫ ·) (Subcomplex.lift_ι _ _)))
    ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (Subcomplex.lift_ι _ _)))

/-- Pullback along an isomorphism is left adjoint to pullback along its inverse. -/
def isoPullbackAdjunction {k : Type u} [Field k] [CharZero k] {U V : Prestack k}
    (e : U ≅ V) : Prestack.sheafPullback e.hom ⊣ Prestack.sheafPullback e.inv :=
  (Cat.equivOfIso (Prestack.qcohHo.mapIso e.op)).toAdjunction

namespace LocalHecke

section Maps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

omit [CharZero k] in
/-- Transport of points on chains. -/
theorem chainsIso_pointTransport {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    (chainsIso hL ρ).hom ≫ pointTransport hL o =
      deRhamMap (localTransport hL o) ≫ (chainsIso hL σ).hom := by
  simp [pointTransport]

omit [CharZero k] in
/-- Transport of chains on points. -/
theorem pointTransport_chainsIso {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    pointTransport hL o ≫ (chainsIso hL σ).inv =
      (chainsIso hL ρ).inv ≫ deRhamMap (localTransport hL o) := by
  simp [pointTransport]

/-- Pullback of crystals along transport of chains as pullback of sheaves on the points. -/
theorem underlyingPullback_pointTransport {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    Prestack.underlyingPullback (pointTransport hL o) ≫
        Prestack.underlyingPullback (chainsIso hL ρ).hom =
      Prestack.underlyingPullback (chainsIso hL σ).hom ≫ dmodPullback (localTransport hL o) := by
  rw [← Prestack.underlyingPullback_comp, chainsIso_pointTransport,
    Prestack.underlyingPullback_comp]
  rfl

/-- Pullback of crystals along transport of chains, on homotopy categories. -/
theorem sheafPullback_pointTransport {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    (Prestack.sheafPullback (chainsIso hL σ).inv ⋙ Prestack.sheafPullback (pointTransport hL o)) ⋙
        Prestack.sheafPullback (chainsIso hL ρ).hom =
      Prestack.sheafPullback (deRhamMap (localTransport hL o)) := by
  rw [← Prestack.sheafPullback_comp, ← Prestack.sheafPullback_comp, pointTransport_chainsIso,
    Iso.hom_inv_id_assoc]

omit [CharZero k] in
/-- The maps from the points over an output given by transport of chains. -/
theorem exists_outputMaps_transport {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (c : Fin Z.index.card) : ∃ M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1})
      (leftFibrations_localPoints hL) f c, M.toOutput = pointTransport hL (toOutputIdentity c f) ∧
        ∀ i, M.toInput i = pointTransport hL (toInputIdentity ((M.mem_range _).2 ⟨i, rfl⟩)) := by
  classical
  let s : Finset (Fin (FactorisationOperad.toFinPtd.obj Y).card) := Finset.univ.filter fun i =>
    InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c
  have hs : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c ↔
      i ∈ Set.range (s.orderEmbOfFin rfl) := fun i => by
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  exact ⟨⟨s.card, s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono, hs,
    fun i => pointTransport hL (toInputIdentity ((hs _).2 ⟨i, rfl⟩)),
    fun i => isOperationMap_pointTransport hL (toInputIdentity ((hs _).2 ⟨i, rfl⟩)),
    pointTransport hL (toOutputIdentity c f),
    isOperationMap_pointTransport hL (toOutputIdentity c f)⟩, rfl, fun i => rfl⟩

end Maps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]

/-- The sheaf at a colour is the crystal there. -/
theorem areNaturallyEquivalent_colourSheaf_colourCrystal (Y : FactorisationOperad.{u + 1})
    (r : Fin Y.index.card) :
    AreNaturallyEquivalent (colourSheaf (leftFibrations_localPoints hL) Y r ≫
      Prestack.underlyingPullback (chainsIso hL (colourIdentity Y r)).hom)
        (colourCrystal hL hH Y r) := by
  have := (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham).quasicategory
  let M := colourSheaf (leftFibrations_localPoints hL) Y r ≫
      Prestack.underlyingPullback (chainsIso hL (colourIdentity Y r)).hom
  have e : Prestack.underlyingPullback (chainsIso hL (colourIdentity Y r)).hom ≫
      Prestack.underlyingPullback (chainsIso hL (colourIdentity Y r)).inv = 𝟙 _ := by
    rw [← Prestack.underlyingPullback_comp, Iso.inv_hom_id, Prestack.underlyingPullback_id]
  have h : fromFibre Y ≫ valueAt _ _ _ (ComposableArrows.mk₀ Y) r = M ≫ crystalSections hL Y r :=
    (congrArg (fromFibre Y ≫ ·) (positionSheaf_ofPositionSheaf (σ₀ := ComposableArrows.mk₀ Y)
      (leftFibrations_localPoints hL) r).symm).trans <|
    (congrArg (fun v => colourSheaf (leftFibrations_localPoints hL) Y r ≫ v ≫
      ofPositionSheaf (σ₀ := ComposableArrows.mk₀ Y) (leftFibrations_localPoints hL) r)
        e.symm).trans <|
    congrArg (M ≫ ·) (underlyingPullback_localPointsMap_ofPositionSheaf hL)
  have h₁ := areNaturallyEquivalent_toFibre_colourCrystal hL hH Y h
  have h₂ := (fromFibre_toFibre (ω := automorphicPoints.toOperation k H X)
    (a := automorphicPoints.toAlgebras k H X) Y).comp_right (colourCrystal hL hH Y r)
  exact h₁.symm.trans h₂

omit [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))] in
include hH in
/-- Pullback of crystals from the chains over the output of an operation has a left adjoint after
all base changes. -/
theorem isUniversallyLeftAdjointable_toOutputIdentity {Y Z : FactorisationOperad.{u + 1}}
    (f : Y ⟶ Z) (c : Fin Z.index.card) : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (localTransport hL (toOutputIdentity c f))) := by
  have key : ∀ (ρ : FactorisationOperation.{u + 1}) (g : ρ.tgt ⟶ ρ.tgt) (_ : g = 𝟙 ρ.tgt)
      (o : ρ ⟶ ⟨ρ.tgt, ρ.tgt, g, ρ.root⟩), o.pre = ρ.hom → o.post = 𝟙 ρ.tgt →
      Prestack.IsUniversallyLeftAdjointable (deRhamMap (localTransport hL o)) := by
    intro ρ g hg o e₁ e₂
    subst hg
    obtain rfl : o = Hecke.toOutputPart ρ := Operation.Hom.ext e₁ e₂
    exact Hecke.isUniversallyLeftAdjointable_toOutputPart hH
      (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ρ
  exact key ⟨Y, Z, f, c⟩ _ rfl _ rfl rfl

/-- The crystal at a colour, on homotopy categories. -/
@[reducible] def colourCrystalHo (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham) :=
  StableHomotopy.map _ _ (colourCrystal hL hH Y r)

/-- Pullback of crystals along transport of chains, on homotopy categories. -/
@[reducible] def transportPullbackHo {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    StableHomotopy (Prestack.isStableCategory_qcoh (localFibre hL σ).deRham) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (localFibre hL ρ).deRham) :=
  StableHomotopy.map _ _ (dmodPullback (localTransport hL o))

/-- **Transport of crystals along an operator**: the crystal at an output is the tensor product of
the pullbacks of the crystals at the inputs to the chains over the operation, followed by the left
adjoint of pullback from the chains over the output. -/
theorem exists_crystalTransport (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) (c : Fin Z.index.card) :
    ∃ (n : ℕ) (i : Fin n → Fin Y.index.card)
      (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔
        a ∈ Set.range i) (x : _) (pr : _) (b : _) (t : _), StrictMono i ∧
      IsPointwiseTensorOf (Prestack.qcohProj (localFibre hL ⟨Y, Z, f, c⟩).deRham)
        (fun j => colourCrystal hL hH Y (i j) ≫
          dmodPullback (localTransport hL (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))) x pr b t ∧
      ∃ (L : _ ⥤ _) (_ : L ⊣ transportPullbackHo hL (toOutputIdentity c f)),
        Nonempty (sheafTransport hq f ⋙ colourCrystalHo hL hH Z c ≅
          StableHomotopy.map _ (Prestack.isStableCategory_qcoh _) b ⋙ L) := by
  have hS := isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  have hQ := fun U : Prestack k => Prestack.isStableCategory_qcoh U
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := fun U : Prestack k =>
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) U
  have hV := leftFibrations_localPoints hL
  choose M hM hMi using exists_outputMaps_transport hL f
  let ρ : FactorisationOperation.{u + 1} := ⟨Y, Z, f, c⟩
  have hA : ∀ c, Prestack.IsUniversallyLeftAdjointable (M c).toOutput := fun c => by
    rw [hM]
    exact (isUniversallyLeftAdjointable_toOutputIdentity hL hH f c).of_square
      (Prestack.isPointwiseEquivalence_of_isIso (chainsIso hL _).inv)
      (Prestack.isPointwiseEquivalence_of_isIso (chainsIso hL _).inv)
      (pointTransport_chainsIso hL _).symm
  obtain ⟨x₀, pr₀, b₀, t₀, h₀, L₀, adj, ⟨φ⟩⟩ := exists_sheafTransport_adjunction hV hq M hA c
  have h₁ := h₀.pullback (chainsIso hL ρ).hom
  obtain ⟨x, pr, b, t, ht⟩ := exists_isPointwiseTensorOf
    (Prestack.qcohProj (localFibre hL ρ).deRham) fun j => colourCrystal hL hH Y ((M c).input j) ≫
      dmodPullback (localTransport hL (toInputIdentity (((M c).mem_range _).2 ⟨j, rfl⟩)))
  have e₁ : AreNaturallyEquivalent (b₀ ≫ Prestack.underlyingPullback (chainsIso hL ρ).hom) b := by
    refine h₁.areNaturallyEquivalent ht fun i => ?_
    let o : ρ ⟶ colourIdentity Y ((M c).input i) :=
      toInputIdentity (((M c).mem_range _).2 ⟨i, rfl⟩)
    have e : Prestack.underlyingPullback ((M c).toInput i) ≫
        Prestack.underlyingPullback (chainsIso hL ρ).hom =
        Prestack.underlyingPullback (chainsIso hL (colourIdentity Y ((M c).input i))).hom ≫
          dmodPullback (localTransport hL o) :=
      (congrArg (fun m => Prestack.underlyingPullback m ≫
        Prestack.underlyingPullback (chainsIso hL ρ).hom) (hMi c i)).trans
          (underlyingPullback_pointTransport hL o)
    have h := (areNaturallyEquivalent_colourSheaf_colourCrystal hL hH Y
      ((M c).input i)).comp_right (dmodPullback (localTransport hL o))
    exact (congrArg (AreNaturallyEquivalent · _) ((Category.assoc _ _ _).trans ((congrArg
      (colourSheaf hV Y ((M c).input i) ≫ ·) e.symm).trans (Category.assoc _ _ _).symm))).mp h
  refine ⟨_, (M c).input, (M c).mem_range, x, pr, b, t, (M c).strictMono, ht,
    Prestack.sheafPullback (chainsIso hL ρ).inv ⋙ L₀ ⋙
      Prestack.sheafPullback (chainsIso hL (colourIdentity Z c)).hom, ?_, ?_⟩
  · refine ((isoPullbackAdjunction (chainsIso hL ρ).symm).comp (adj.comp
      (isoPullbackAdjunction (chainsIso hL (colourIdentity Z c))))).ofNatIsoRight (eqToIso ?_)
    rw [hM]
    exact sheafPullback_pointTransport hL _
  · obtain ⟨i₁⟩ := StableHomotopy.nonempty_iso (hC := hS Z) (hD := hQ _)
      (areNaturallyEquivalent_colourSheaf_colourCrystal hL hH Z c)
    obtain ⟨i₂⟩ := StableHomotopy.nonempty_iso (hC := hS Y) (hD := hQ _) e₁
    have h₁ := StableHomotopy.map_comp (hC := hS Z) (hD := hQ _) (hE := hQ _) (colourSheaf hV Z c)
      (Prestack.underlyingPullback (chainsIso hL (colourIdentity Z c)).hom)
    have h₂ := StableHomotopy.map_comp (hC := hS Y) (hD := hQ _) (hE := hQ _) b₀
      (Prestack.underlyingPullback (chainsIso hL ρ).hom)
    have h₃ : Prestack.sheafPullback (chainsIso hL ρ).hom ⋙
        Prestack.sheafPullback (chainsIso hL ρ).inv = 𝟭 _ := by
      rw [← Prestack.sheafPullback_comp, Iso.inv_hom_id, Prestack.sheafPullback_id]
    let j : StableHomotopy.map (hS Y) (hQ _) b ⋙ Prestack.sheafPullback (chainsIso hL ρ).inv ≅
        (hoFunctor.map b₀).toFunctor :=
      Functor.isoWhiskerRight (i₂.symm ≪≫ eqToIso h₂) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (eqToIso h₃) ≪≫ Functor.rightUnitor _
    exact ⟨Functor.isoWhiskerLeft _ (i₁.symm ≪≫ eqToIso h₁) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (φ ≪≫ Functor.isoWhiskerRight j.symm _) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.associator _ _ _⟩

end LocalHecke

end SatakeTheory

end
