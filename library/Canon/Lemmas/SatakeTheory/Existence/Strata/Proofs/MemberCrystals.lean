import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.MemberFunctors
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.OperationCrystals

/-!
# Crystals at the members of a tuple

Sheaves on objects over operations, over a tuple of colours, are families of crystals on the objects
over its colours.  The crystal at one colour may be varied.  Transport along an operator with one
input pulls the crystal at this input back.

## Main results

* `SatakeTheory.OperationFibre.isEquivalence_colourCrystalHo`,
  `SatakeTheory.OperationFibre.exists_varyingCrystal`: the crystal at one colour.
* `SatakeTheory.OperationFibre.exists_crystalTransport_of`: the formula for transport, with the inputs
  in their order.
* `SatakeTheory.OperationFibre.nonempty_transport_iso_of_one`,
  `SatakeTheory.OperationFibre.nonempty_colourCrystal_iso_of_arrows`,
  `SatakeTheory.OperationFibre.isEquivalence_transport_of_one`,
  `SatakeTheory.OperationFibre.nonempty_transport_iso_of_colourCrystal`: operators with one input.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands Limits
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open SatakeTheory.LocalHecke (toInputIdentity toOutputIdentity colourIdentity)

namespace SatakeTheory

section One

variable {K E : SSet.{u}} {q : E ⟶ NFin.{u}}

/-- **The pointwise tensor product of one functor** is the functor. -/
theorem IsPointwiseTensorOf.areNaturallyEquivalent_of_one
    {a : Fin 1 → (K ⟶ (underlying q : SSet.{u}))} {x : K ⟶ E} {r : Fin 1 → (K ⊗ Δ[1] ⟶ E)}
    {b : K ⟶ (underlying q : SSet.{u})} {t : K ⊗ Δ[1] ⟶ E} (h : IsPointwiseTensorOf q a x r b t)
    (hq : IsCoCartesianFibration q) : AreNaturallyEquivalent b (a 0) := by
  obtain ⟨y, rfl, hy⟩ := exists_isTransport_of_isTupleOf h.1
  have hb : IsTransport q (NFin.fold.{u} 1) y b t := ⟨h.2.2, h.2.1.ι₀_eq, h.2.1.ι₁_eq⟩
  have e : NFin.fold.{u} 1 = NFin.rho 1 0 :=
    congrArg nerve.edgeMk (funext fun j => (if_pos (Subsingleton.elim j 0)).symm)
  exact (e ▸ hb).areNaturallyEquivalent hq (hy 0)

end One

namespace OperationFibre

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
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
  (hW : leftFibrations (lift ω a)) [InnerFibration (sheafFamily.proj ω a)]
  {Y Z : FactorisationOperad.{u + 1}} {r : Fin Z.index.card}

/-- **Sheaves over one colour** are the crystals there. -/
theorem isEquivalence_colourCrystalHo (hr : ∀ r', r' = r) :
    (colourCrystalHo hlift hfac hc hW Z r).IsEquivalence := by
  let e := operationFibreIso hlift hfac hc hW (colourIdentity Z r)
  have h₁ := isEquivalence_colourSheafHo (ω := ω) (a := a) (hV := hW) hr
  have hQ := fun U : Prestack k => Prestack.isStableCategory_qcoh U
  have h₂ : (StableHomotopy.map (hQ _) (hQ _) (Prestack.underlyingPullback e.hom)).IsEquivalence :=
    (Cat.equivOfIso (Prestack.qcohHo.mapIso e.op)).isEquivalence_functor
  exact (congrArg Functor.IsEquivalence (StableHomotopy.map_comp _ _)).mpr
    (@Functor.isEquivalence_trans _ _ _ _ _ _ (colourSheafHo hW Z r) _ h₁ h₂)

/-- The crystal at one colour of an object over a tuple may be varied. -/
theorem exists_varyingCrystal (i : Fin Y.index.card)
    (A : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) :
    ∃ Φ : (Prestack.QCoh (operationFibre p hlift hfac (colourIdentity Y i)).deRham :
        SSet.{u + 1}) ⟶ fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y),
      AreNaturallyEquivalent (Φ ≫ colourCrystal hlift hfac hc hW Y i) (𝟙 _) ∧ ∀ j ≠ i,
        AreNaturallyEquivalent (Φ ≫ colourCrystal hlift hfac hc hW Y j)
          (SSet.const ((colourCrystal hlift hfac hc hW Y j).app _ A)) := by
  obtain ⟨Φ, h, h'⟩ := exists_varyingSheaf hW i A
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  let e (j) := operationFibreIso hlift hfac hc hW (colourIdentity Y j)
  have h₀ {j} {G : (Prestack.QCoh (colourPrestack hW Y i) : SSet.{u + 1}) ⟶
      Prestack.QCoh (colourPrestack hW Y j)}
      (hG : AreNaturallyEquivalent (Φ ≫ colourSheaf hW Y j) G) :
      AreNaturallyEquivalent ((Prestack.underlyingPullback (e i).inv ≫ Φ) ≫
          colourCrystal hlift hfac hc hW Y j)
        ((Prestack.underlyingPullback (e i).inv ≫ G) ≫ Prestack.underlyingPullback (e j).hom) :=
    (congrArg (AreNaturallyEquivalent · _) ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _))).mp ((hG.comp_left (Prestack.underlyingPullback (e i).inv)).comp_right
        (Prestack.underlyingPullback (e j).hom))
  refine ⟨Prestack.underlyingPullback (e i).inv ≫ Φ, ?_, fun j hj => ?_⟩
  · refine (congrArg (AreNaturallyEquivalent _) ?_).mp (h₀ h)
    refine (congrArg (· ≫ _) (Category.comp_id _)).trans
      ((Prestack.underlyingPullback_comp _ _).symm.trans ?_)
    rw [Iso.hom_inv_id, Prestack.underlyingPullback_id]
  · refine (congrArg (AreNaturallyEquivalent _) ?_).mp (h₀ (h' j hj))
    exact (congrArg (· ≫ _) (SSet.comp_const _ _)).trans (SSet.const_comp _ _)

variable (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {f : Y ⟶ Z}
  (hA : ∀ r, Prestack.IsUniversallyLeftAdjointable
    (deRhamMap (operationTransport p hlift hfac (toOutputIdentity r f))))

include hA

/-- The formula for transport, with the inputs of an output in their order. -/
theorem exists_crystalTransport_of {n : ℕ} {i : Fin n → Fin Y.index.card} (hi : StrictMono i)
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r ↔
      a ∈ Set.range i) :
    ∃ (x : _) (pr : _) (b : _) (t : _),
      IsPointwiseTensorOf (Prestack.qcohProj (operationFibre p hlift hfac ⟨Y, Z, f, r⟩).deRham)
        (fun j => colourCrystal hlift hfac hc hW Y (i j) ≫ dmodPullback
          (operationTransport p hlift hfac (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))) x pr b t ∧
      ∃ (L : _ ⥤ _) (_ : L ⊣ transportPullbackHo p hlift hfac (toOutputIdentity r f)),
        Nonempty (sheafTransport hq f ⋙ colourCrystalHo hlift hfac hc hW Z r ≅
          StableHomotopy.map _ (Prestack.isStableCategory_qcoh _) b ⋙ L) := by
  obtain ⟨m, i', h', x, pr, b, t, hi', key⟩ := exists_crystalTransport hlift hfac hc hW hq f hA r
  have e : Set.range i' = Set.range i := Set.ext fun a => (h' a).symm.trans (h a)
  obtain rfl : m = n := by
    have := congrArg Set.ncard e
    rwa [Set.ncard_range_of_injective hi'.injective, Set.ncard_range_of_injective hi.injective,
      Nat.card_fin, Nat.card_fin] at this
  obtain rfl : i' = i := (hi'.range_inj hi).1 e
  exact ⟨x, pr, b, t, key⟩

/-- **Transport along an operator with one input** is pullback of the crystal at this input. -/
theorem nonempty_transport_iso_of_one {i : Fin Y.index.card}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r ↔ a = i)
    [(transportPullbackHo p hlift hfac (toOutputIdentity r f)).IsEquivalence] :
    Nonempty ((sheafTransport hq f ⋙ colourCrystalHo hlift hfac hc hW Z r) ⋙
        transportPullbackHo p hlift hfac (toOutputIdentity r f) ≅
      colourCrystalHo hlift hfac hc hW Y i ⋙
        transportPullbackHo p hlift hfac (toInputIdentity ((h i).2 rfl))) := by
  obtain ⟨x, pr, b, t, hb, L, adj, ⟨φ⟩⟩ := exists_crystalTransport_of hlift hfac hc hW hq hA
    (i := fun _ : Fin 1 => i) (Subsingleton.strictMono _)
    fun a => (h a).trans ⟨fun e => ⟨0, e.symm⟩, fun ⟨_, e⟩ => e.symm⟩
  have := quasicategory_dgAlgebra k
  have := adj.isEquivalence_left_of_isEquivalence_right
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat ω a Y)
    (hD := Prestack.isStableCategory_qcoh _) (IsPointwiseTensorOf.areNaturallyEquivalent_of_one hb
      (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
        _).isCoCartesianFibration)
  exact ⟨Functor.isoWhiskerRight φ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (asIso adj.unit).symm ≪≫ Functor.rightUnitor _ ≪≫ e ≪≫
      eqToIso (StableHomotopy.map_comp _ _)⟩

include hq in
/-- **The crystal at the single input of an operator** is seen on a universal arrow over it. -/
theorem nonempty_colourCrystal_iso_of_arrows {i : Fin Y.index.card}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r ↔ a = i)
    [(transportPullbackHo p hlift hfac (toOutputIdentity r f)).IsEquivalence]
    [(transportPullbackHo p hlift hfac (toInputIdentity ((h i).2 rfl))).IsEquivalence]
    {A A' : StableHomotopy (isStableCategory_fibreQCat ω a Y)} {B}
    {α : (fibreHo (sheafFamily.proj ω a) Y).obj A ⟶ B}
    {α' : (fibreHo (sheafFamily.proj ω a) Y).obj A' ⟶ B}
    (hα : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f α)
    (hα' : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f α') :
    Nonempty ((colourCrystalHo hlift hfac hc hW Y i).obj A ≅
      (colourCrystalHo hlift hfac hc hW Y i).obj A') := by
  have := (chosenTransport hq f).isStronglyCocartesian_arrowAt A
  have := (chosenTransport hq f).isStronglyCocartesian_arrowAt A'
  obtain ⟨j, hj, -⟩ := Functor.exists_iso_of_isStronglyCocartesian (f := f)
    (π := indexFunctor (sheafFamily.proj ω a)) ((chosenTransport hq f).arrowAt A) α
  obtain ⟨j', hj', -⟩ := Functor.exists_iso_of_isStronglyCocartesian (f := f)
    (π := indexFunctor (sheafFamily.proj ω a)) α' ((chosenTransport hq f).arrowAt A')
  obtain ⟨m⟩ := (isFibreModel_fibreHo (p := sheafFamily.proj ω a) Z).nonempty_iso (j ≪≫ j')
    (isHomLift_comp hj hj' (Category.comp_id _).symm)
  obtain ⟨e⟩ := nonempty_transport_iso_of_one hlift hfac hc hW hq hA h
  exact ⟨(transportPullbackHo p hlift hfac (toInputIdentity ((h i).2 rfl))).preimageIso
    ((e.app A).symm ≪≫ (transportPullbackHo p hlift hfac (toOutputIdentity r f)).mapIso
      ((colourCrystalHo hlift hfac hc hW Z r).mapIso m) ≪≫ e.app A')⟩

variable (hr : ∀ r', r' = r) {i : Fin Y.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r ↔ a = i)
  [(transportPullbackHo p hlift hfac (toOutputIdentity r f)).IsEquivalence]

include hr

/-- Transport along an operator with one input as an equivalence with the crystals there. -/
theorem exists_equivalence_transport_of_one :
    ∃ R : StableHomotopy (isStableCategory_fibreQCat ω a Z) ⥤ StableHomotopy
        (Prestack.isStableCategory_qcoh (operationFibre p hlift hfac ⟨Y, Z, f, r⟩).deRham),
      R.IsEquivalence ∧ ∀ {K : SSet.{u + 1}} (hK : IsStableCategory K)
        (Φ : K ⟶ fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y)),
        Nonempty ((StableHomotopy.map hK (isStableCategory_fibreQCat ω a Y) Φ ⋙
            sheafTransport hq f) ⋙ R ≅ StableHomotopy.map hK (Prestack.isStableCategory_qcoh _)
          (Φ ≫ colourCrystal hlift hfac hc hW Y i) ⋙
            transportPullbackHo p hlift hfac (toInputIdentity ((h i).2 rfl))) := by
  have := isEquivalence_colourCrystalHo hlift hfac hc hW hr
  obtain ⟨j⟩ := nonempty_transport_iso_of_one hlift hfac hc hW hq hA h
  exact ⟨colourCrystalHo hlift hfac hc hW Z r ⋙
    transportPullbackHo p hlift hfac (toOutputIdentity r f), inferInstance, fun hK Φ =>
    ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (StableHomotopy.map hK
      (isStableCategory_fibreQCat ω a Y) Φ) ((Functor.associator _ _ _).symm ≪≫ j) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso
          (StableHomotopy.map_comp _ _).symm) (transportPullbackHo p hlift hfac
            (toInputIdentity ((h i).2 rfl)))⟩⟩

/-- **Transport along an operator with one input** of a sheaf with a varying crystal there. -/
theorem isEquivalence_transport_of_one
    [(transportPullbackHo p hlift hfac (toInputIdentity ((h i).2 rfl))).IsEquivalence]
    {Φ : (Prestack.QCoh (operationFibre p hlift hfac (colourIdentity Y i)).deRham :
      SSet.{u + 1}) ⟶ fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y)}
    (hΦ : AreNaturallyEquivalent (Φ ≫ colourCrystal hlift hfac hc hW Y i) (𝟙 _)) :
    (StableHomotopy.map (Prestack.isStableCategory_qcoh _) (isStableCategory_fibreQCat ω a Y) Φ ⋙
      sheafTransport hq f).IsEquivalence := by
  obtain ⟨R, hR, e⟩ := exists_equivalence_transport_of_one hlift hfac hc hW hq hA hr h
  obtain ⟨e⟩ := e (Prestack.isStableCategory_qcoh _) Φ
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := Prestack.isStableCategory_qcoh _)
    (hD := Prestack.isStableCategory_qcoh _) hΦ
  have e' := e ≪≫ Functor.isoWhiskerRight (i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_id _))) (transportPullbackHo p hlift hfac (toInputIdentity ((h _).2 rfl)))
  have : ((StableHomotopy.map (Prestack.isStableCategory_qcoh _) (isStableCategory_fibreQCat ω a Y)
      Φ ⋙ sheafTransport hq f) ⋙ R).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ e'.symm (Functor.isEquivalence_trans (𝟭 _) _)
  exact Functor.isEquivalence_of_comp_right _ R

include h

/-- Transport along an operator with one input depends on the crystal there. -/
theorem nonempty_transport_iso_of_colourCrystal {K : SSet.{u + 1}} (hK : IsStableCategory K)
    {Φ Ψ : K ⟶ fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y)}
    (hΦ : AreNaturallyEquivalent (Φ ≫ colourCrystal hlift hfac hc hW Y i)
      (Ψ ≫ colourCrystal hlift hfac hc hW Y i)) :
    Nonempty (StableHomotopy.map hK (isStableCategory_fibreQCat ω a Y) Φ ⋙ sheafTransport hq f ≅
      StableHomotopy.map hK (isStableCategory_fibreQCat ω a Y) Ψ ⋙ sheafTransport hq f) := by
  obtain ⟨R, hR, e⟩ := exists_equivalence_transport_of_one hlift hfac hc hW hq hA hr h
  obtain ⟨e₁⟩ := e hK Φ
  obtain ⟨e₂⟩ := e hK Ψ
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hK) (hD := Prestack.isStableCategory_qcoh _) hΦ
  exact ⟨Functor.fullyFaithfulCancelRight R (e₁ ≪≫ Functor.isoWhiskerRight i _ ≪≫ e₂.symm)⟩

end OperationFibre

end SatakeTheory

end
