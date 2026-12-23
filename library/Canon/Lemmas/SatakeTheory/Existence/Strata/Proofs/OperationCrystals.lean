import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport

/-!
# Transport of crystals on objects over operations

Let points over operations be the points of objects of a category cofibred in groupoids over
operations and algebras, over reduced algebras.  Sheaves on them over a tuple of colours are then
families of crystals on the objects over its colours.  Transport along an operator pulls the
crystals at the inputs of an output back to the objects over the operation there, takes their tensor
product and applies the left adjoint of pullback from the objects over the output.

## Main definitions and results

* `SatakeTheory.OperationFibre.pointTransport`: transport of points.
* `SatakeTheory.OperationFibre.colourCrystal`: the crystal at a colour.
* `SatakeTheory.OperationFibre.exists_crystalTransport`: the formula for transport.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands Limits
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open SatakeTheory.LocalHecke (toInputIdentity toOutputIdentity)

namespace SatakeTheory.OperationFibre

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
  (hW : leftFibrations (lift ω a)) {ρ σ : FactorisationOperation.{u + 1}}

/-- Transport of points along a map of operations. -/
def pointTransport (o : ρ ⟶ σ) : operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW σ :=
  (operationFibreIso hlift hfac hc hW ρ).inv ≫ deRhamMap (operationTransport p hlift hfac o) ≫
    (operationFibreIso hlift hfac hc hW σ).hom

/-- The maps from the points over an output given by transport. -/
theorem exists_outputMaps {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (r : Fin Z.index.card) : ∃ M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hW f r,
      M.toOutput = pointTransport hlift hfac hc hW (toOutputIdentity r f) ∧
        ∀ i, M.toInput i = pointTransport hlift hfac hc hW
          (toInputIdentity ((M.mem_range _).2 ⟨i, rfl⟩)) := by
  classical
  let s : Finset (Fin (FactorisationOperad.toFinPtd.obj Y).card) := Finset.univ.filter fun i =>
    InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some r
  have hs : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some r ↔
      i ∈ Set.range (s.orderEmbOfFin rfl) := fun i => by
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  exact ⟨⟨s.card, s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono, hs,
    fun i => pointTransport hlift hfac hc hW (toInputIdentity ((hs _).2 ⟨i, rfl⟩)),
    fun i => exists_operationPrestackMap_transport hlift hfac hc hW
      (toInputIdentity ((hs _).2 ⟨i, rfl⟩)),
    pointTransport hlift hfac hc hW (toOutputIdentity r f),
    exists_operationPrestackMap_transport hlift hfac hc hW (toOutputIdentity r f)⟩, rfl,
      fun i => rfl⟩

/-- Transport of objects on points. -/
theorem operationFibreIso_pointTransport (o : ρ ⟶ σ) :
    (operationFibreIso hlift hfac hc hW ρ).hom ≫ pointTransport hlift hfac hc hW o =
      deRhamMap (operationTransport p hlift hfac o) ≫
        (operationFibreIso hlift hfac hc hW σ).hom := by
  simp [pointTransport]

/-- Transport of points on objects. -/
theorem pointTransport_operationFibreIso (o : ρ ⟶ σ) :
    pointTransport hlift hfac hc hW o ≫ (operationFibreIso hlift hfac hc hW σ).inv =
      (operationFibreIso hlift hfac hc hW ρ).inv ≫
        deRhamMap (operationTransport p hlift hfac o) := by
  simp [pointTransport]

variable [CharZero k]

/-- Pullback of crystals along transport of objects as pullback of sheaves on the points. -/
theorem underlyingPullback_pointTransport (o : ρ ⟶ σ) :
    Prestack.underlyingPullback (pointTransport hlift hfac hc hW o) ≫
        Prestack.underlyingPullback (operationFibreIso hlift hfac hc hW ρ).hom =
      Prestack.underlyingPullback (operationFibreIso hlift hfac hc hW σ).hom ≫
        dmodPullback (operationTransport p hlift hfac o) := by
  rw [← Prestack.underlyingPullback_comp, operationFibreIso_pointTransport,
    Prestack.underlyingPullback_comp]
  rfl

/-- Pullback of crystals along transport of objects, on homotopy categories. -/
theorem sheafPullback_pointTransport (o : ρ ⟶ σ) :
    (Prestack.sheafPullback (operationFibreIso hlift hfac hc hW σ).inv ⋙
        Prestack.sheafPullback (pointTransport hlift hfac hc hW o)) ⋙
        Prestack.sheafPullback (operationFibreIso hlift hfac hc hW ρ).hom =
      Prestack.sheafPullback (deRhamMap (operationTransport p hlift hfac o)) := by
  rw [← Prestack.sheafPullback_comp, ← Prestack.sheafPullback_comp,
    pointTransport_operationFibreIso, Iso.hom_inv_id_assoc]

variable [InnerFibration (sheafFamily.proj ω a)]

/-- **The crystal at a colour** of a family of sheaves over a tuple. -/
def colourCrystal (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      Prestack.QCoh (operationFibre p hlift hfac (LocalHecke.colourIdentity Y r)).deRham :=
  colourSheaf hW Y r ≫ Prestack.underlyingPullback (operationFibreIso hlift hfac hc hW _).hom

/-- The crystal at a colour, on homotopy categories. -/
@[reducible] def colourCrystalHo (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    StableHomotopy (isStableCategory_fibreQCat ω a Y) ⥤ StableHomotopy
      (Prestack.isStableCategory_qcoh
        (operationFibre p hlift hfac (LocalHecke.colourIdentity Y r)).deRham) :=
  StableHomotopy.map _ _ (colourCrystal hlift hfac hc hW Y r)

variable (p) in
/-- Pullback of crystals along transport of objects, on homotopy categories. -/
@[reducible] def transportPullbackHo (o : ρ ⟶ σ) :
    StableHomotopy (Prestack.isStableCategory_qcoh (operationFibre p hlift hfac σ).deRham) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (operationFibre p hlift hfac ρ).deRham) :=
  StableHomotopy.map _ _ (dmodPullback (operationTransport p hlift hfac o))

/-- **Transport of crystals along an operator**: the crystal at an output is the tensor product of
the pullbacks of the crystals at the inputs to the objects over the operation, followed by the left
adjoint of pullback from the objects over the output. -/
theorem exists_crystalTransport (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
    {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (hA : ∀ r, Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (operationTransport p hlift hfac (toOutputIdentity r f))))
    (r : Fin Z.index.card) :
    ∃ (n : ℕ) (i : Fin n → Fin Y.index.card)
      (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r ↔
        a ∈ Set.range i) (x : _) (pr : _) (b : _) (t : _), StrictMono i ∧
      IsPointwiseTensorOf (Prestack.qcohProj (operationFibre p hlift hfac ⟨Y, Z, f, r⟩).deRham)
        (fun j => colourCrystal hlift hfac hc hW Y (i j) ≫ dmodPullback
          (operationTransport p hlift hfac (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))) x pr b t ∧
      ∃ (L : _ ⥤ _) (_ : L ⊣ transportPullbackHo p hlift hfac (toOutputIdentity r f)),
        Nonempty (sheafTransport hq f ⋙ colourCrystalHo hlift hfac hc hW Z r ≅
          StableHomotopy.map _ (Prestack.isStableCategory_qcoh _) b ⋙ L) := by
  have hS := isStableCategory_fibreQCat ω a
  have hQ := fun U : Prestack k => Prestack.isStableCategory_qcoh U
  let ρ : FactorisationOperation.{u + 1} := ⟨Y, Z, f, r⟩
  let e := fun ρ => operationFibreIso hlift hfac hc hW ρ
  choose M hM hMi using exists_outputMaps hlift hfac hc hW f
  have hA' : ∀ r, Prestack.IsUniversallyLeftAdjointable (M r).toOutput := fun r => by
    have := quasicategory_dgAlgebra k
    have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    rw [hM]
    exact (hA r).of_square (Prestack.isPointwiseEquivalence_of_isIso (e _).inv)
      (Prestack.isPointwiseEquivalence_of_isIso (e _).inv)
      (pointTransport_operationFibreIso hlift hfac hc hW _).symm
  obtain ⟨x, pr, b, t, h₀, L, adj, ⟨φ⟩⟩ := exists_sheafTransport_adjunction hW hq M hA' r
  have h₁ := h₀.pullback (e ρ).hom
  refine ⟨_, (M r).input, (M r).mem_range, x ≫ Prestack.pullback (e ρ).hom,
    fun i => pr i ≫ Prestack.pullback (e ρ).hom, b ≫ Prestack.underlyingPullback (e ρ).hom,
    t ≫ Prestack.pullback (e ρ).hom, (M r).strictMono, ?_, Prestack.sheafPullback (e ρ).inv ⋙ L ⋙
      Prestack.sheafPullback (e (LocalHecke.colourIdentity Z r)).hom, ?_, ?_⟩
  · refine (congrArg (IsPointwiseTensorOf _ · _ _ _ _) (funext fun i => ?_)).mp h₁
    refine (Category.assoc _ _ _).trans ((congrArg (colourSheaf hW Y ((M r).input i) ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)
    rw [hMi]
    exact underlyingPullback_pointTransport hlift hfac hc hW _
  · refine ((isoPullbackAdjunction (e ρ).symm).comp (adj.comp
      (isoPullbackAdjunction (e (LocalHecke.colourIdentity Z r))))).ofNatIsoRight (eqToIso ?_)
    rw [hM]
    exact sheafPullback_pointTransport hlift hfac hc hW _
  · have h₁ := StableHomotopy.map_comp (hC := hS Z) (hD := hQ _) (hE := hQ _) (colourSheaf hW Z r)
      (Prestack.underlyingPullback (e (LocalHecke.colourIdentity Z r)).hom)
    have h₂ := StableHomotopy.map_comp (hC := hS Y) (hD := hQ _) (hE := hQ _) b
      (Prestack.underlyingPullback (e ρ).hom)
    have h₃ : Prestack.sheafPullback (e ρ).hom ⋙ Prestack.sheafPullback (e ρ).inv = 𝟭 _ := by
      rw [← Prestack.sheafPullback_comp, Iso.inv_hom_id, Prestack.sheafPullback_id]
    let j : StableHomotopy.map (hS Y) (hQ _) (b ≫ Prestack.underlyingPullback (e ρ).hom) ⋙
        Prestack.sheafPullback (e ρ).inv ≅ (hoFunctor.map b).toFunctor :=
      Functor.isoWhiskerRight (eqToIso h₂) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (eqToIso h₃) ≪≫ Functor.rightUnitor _
    exact ⟨Functor.isoWhiskerLeft _ (eqToIso h₁) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (φ ≪≫ Functor.isoWhiskerRight j.symm _) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.associator _ _ _⟩

end SatakeTheory.OperationFibre

end
