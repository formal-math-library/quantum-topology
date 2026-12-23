import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SplitSpreads
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CollidingValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# Maps of Hecke colours that split where labels collide

A map of half-twisted sheaves over a Hecke colour gives a map of crystals on the chains over it.  At
chains whose labels collide along a map and are apart else, the map of crystals splits if the image
of the map of sheaves, under the operation that identifies these labels, does so.

## Main results

* `MainEquivalence.HasSplitImage.isSplitEpi_map`: arrows with a split image have a split transport.
* `MainEquivalence.isSplitEpi_map_colourCrystal`: the map of crystals over an operation with one
  input.
* `MainEquivalence.exists_hom_crystals`: the map of crystals at chains whose labels collide.
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral AlgebraicGeometry ClassicalLanglands SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.LocalHecke SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open DerivedGeometry.Prestack hiding deRhamMap dmodPullback
open HopfAlgebra (IsReductive)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

section Categories

variable {𝒮 𝒳 A B : Type*} [Category* 𝒮] [Category* 𝒳] [Category* A] [Category* B] {P : 𝒳 ⥤ 𝒮}
  {R S : 𝒮}

/-- A section of an arrow over an identity lies over the identity. -/
theorem isHomLift_section {x y : 𝒳} {ψ : x ⟶ y} [P.IsHomLift (𝟙 S) ψ] {s : y ⟶ x}
    (hs : s ≫ ψ = 𝟙 y) : P.IsHomLift (𝟙 S) s := by
  refine IsHomLift.of_fac' _ _ _ (IsHomLift.codomain_eq P (𝟙 S) ψ)
    (IsHomLift.domain_eq P (𝟙 S) ψ) ?_
  have h := (P.map_comp s ψ).symm.trans ((congrArg P.map hs).trans (P.map_id y))
  rw [IsHomLift.fac' P (𝟙 S) ψ] at h
  simpa using (IsIso.eq_comp_inv _).2 h

variable {g : R ⟶ S} {ιA : A ⥤ 𝒳} {ιB : B ⥤ 𝒳}

/-- **An arrow with a split image** has a split transport. -/
theorem HasSplitImage.isSplitEpi_map (hB : P.IsFibreModel S ιB) {T : A ⥤ B} (τ : ιA ⟶ T ⋙ ιB)
    (hτ : ∀ a, P.IsStronglyCocartesian g (τ.app a)) {a b : A} {m : a ⟶ b}
    (h : HasSplitImage P g (ιA.map m)) : IsSplitEpi (T.map m) := by
  obtain ⟨x', y', θ, θ', ψ, hθ, hθ', hψ, ⟨⟨σ, hσ⟩⟩, e⟩ := h
  have ha := hτ a
  have hb := hτ b
  have hm := hB.isHomLift (T.map m)
  have hσ' := isHomLift_section (P := P) (S := S) hσ
  let α : x' ⟶ ιB.obj (T.obj a) := Functor.IsCocartesian.map P g θ (τ.app a)
  let γ : y' ≅ ιB.obj (T.obj b) := Functor.IsCocartesian.codomainUniqueUpToIso P g θ' (τ.app b)
  have hγ : P.IsHomLift (𝟙 S) γ.hom := Functor.IsCocartesian.map_isHomLift P g θ' (τ.app b)
  have hγ' : P.IsHomLift (𝟙 S) γ.inv := Functor.IsCocartesian.map_isHomLift P g (τ.app b) θ'
  have key : α ≫ ιB.map (T.map m) = ψ ≫ γ.hom := Functor.IsCocartesian.ext P g θ _ _ (by
    rw [Functor.IsCocartesian.fac_assoc, ← Category.assoc, e, Category.assoc]
    exact (τ.naturality m).symm.trans
      (congrArg _ (Functor.IsCocartesian.fac P g θ' (τ.app b)).symm))
  obtain ⟨s, hs⟩ := hB.exists_map_eq (γ.inv ≫ σ ≫ α) inferInstance
  exact ⟨⟨s, hB.map_injective (by
    rw [ιB.map_comp, hs, Category.assoc, Category.assoc, key, reassoc_of% hσ, γ.inv_hom_id,
      ιB.map_id])⟩⟩

end Categories

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  [InnerFibration (automorphicFamily.proj k H X)]

variable (k H X) in
/-- The half-twisted sheaves over a tuple among all sheaves. -/
abbrev twistedFibreMap (Y : FactorisationOperad.{u + 1}) :
    (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) :=
  have h : (automorphicFamily k H X).ι ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) = automorphicFamily.proj k H X := rfl
  InfinityCat.fibreMap (automorphicFamily k H X).ι h (nerveEquiv.symm Y)

/-- **The map of crystals of a map of half-twisted sheaves**, on the chains over an operation with
one input, splits if the image of the map under the operation does. -/
theorem isSplitEpi_map_colourCrystal {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W}
    {r : Fin Y.index.card} {s : Fin W.index.card} (hs : ∀ s', s = s')
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some s ↔ i = r)
    {x y : ((truncation 2).obj
      (fibreQCat (automorphicFamily.proj k H X) Y).obj).HomotopyCategory} {φ : x ⟶ y}
    (h : HasSplitImage (twistedIndex k H X) f ((fibreHo (automorphicFamily.proj k H X) Y).map φ)) :
    IsSplitEpi ((mapHo (twistedFibreMap k H X Y ≫ colourCrystal hL hH Y r ≫
      dmodPullback (localTransport hL (toInputIdentity ((hf r).2 rfl))))).map φ) := by
  have hQ := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hQ (isPushforwardClosed_isHalfTwisted hH)
  have := hQ.1
  have := quasicategory_fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Y)
  have hQ' := fun Y => quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  let G := (chosenTransport hA f).functor.hom
  let K := twistedFibreMap k H X W ≫ colourCrystal hL hH W s ≫
    dmodPullback (localTransport hL (toOutputIdentity s f))
  have e : AreNaturallyEquivalent (twistedFibreMap k H X Y ≫ colourCrystal hL hH Y r ≫
      dmodPullback (localTransport hL (toInputIdentity ((hf r).2 rfl)))) (G ≫ K) := by
    have hF := carries_chosenTransport hQ f
    have hG := (carries_chosenTransport hA f).map
      (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (S := (automorphicFamily k H X).ι) rfl
      fun e he => isCoCartesianEdge_of_fullSubfamily hQ (isPushforwardClosed_isHalfTwisted hH) he
    have e := ((hF.precomp (twistedFibreMap k H X Y)).unique hQ hG).comp_right
      (colourCrystal hL hH W s ≫ dmodPullback (localTransport hL (toOutputIdentity s f)))
    exact ((areNaturallyEquivalent_colourCrystal hL hH hs hf hF).comp_left
      (twistedFibreMap k H X Y)).symm.trans e
  have hφ : IsSplitEpi ((mapHo G).map φ) :=
    h.isSplitEpi_map (isFibreModel_fibreHo W) (T := mapHo G)
      { app := (chosenTransport hA f).arrowAt
        naturality := fun _ _ m => (chosenTransport hA f).map_comp_arrowAt m }
      fun A => (chosenTransport hA f).isStronglyCocartesian_arrowAt A
  obtain ⟨i⟩ := e.nonempty_iso_hoFunctor
  exact isSplitEpi_map_of_iso (i ≪≫ eqToIso (mapHo_comp G K)).symm
    (inferInstanceAs (IsSplitEpi ((mapHo _).map ((mapHo G).map φ))))

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X))] {n : ℕ} {x y : TwistedHo k H X} {φ : x ⟶ y}

include hH in
/-- **Maps of Hecke colours as maps of crystals** on the chains.  Where the labels collide along `q`
and are apart else, the map of crystals splits if the map of colours does so along `q`. -/
theorem exists_hom_crystals
    (hx : (twistedIndex k H X).obj x = FactorisationOperad.single (heckeColour.{u} n))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} n))
    (hφ : (twistedIndex k H X).IsHomLift (𝟙 (FactorisationOperad.single (heckeColour.{u} n))) φ) :
    ∃ (M N : qcohHo.obj (op (localFibre hL (identity (heckeColour.{u} n))).deRham)) (m : M ⟶ N),
      sheafClass M.as.as = pullbackClass (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n))) ∧
      sheafClass N.as.as = pullbackClass (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hy (alone (heckeColour.{u} n))) ∧
      ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q),
        HasSplitImage (twistedIndex k H X) (identifyLabels q hq ≫ separateLabels r) φ →
          ∀ {b : (localFibre hL (identity (heckeColour.{u} n))).obj} {R : CommAlgCat.{u} k}
            {p : ULift.{u} (Fin (r + 1)) → (testScheme R ⟶ X)} (_ : AreApart p)
            {f : R ⟶ (localFibre hL (identity (heckeColour.{u} n))).p.obj b}
            (_ : ∀ i : Fin (n + 1), LocalHecke.labelPoint hL i b = testHom f ≫ p ⟨q i⟩),
              IsSplitEpi ((sheafPullback (deRhamMap (pointsTo b))).map m) := by
  have hF := isFibreModel_fibreHo (p := automorphicFamily.proj k H X)
    (FactorisationOperad.single (heckeColour.{u} n))
  obtain ⟨x, rfl⟩ := hF.exists_obj_eq x hx
  obtain ⟨y, rfl⟩ := hF.exists_obj_eq y hy
  obtain ⟨φ, rfl⟩ := hF.exists_map_eq φ hφ
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective y
  let I := twistedFibreMap k H X (FactorisationOperad.single (heckeColour.{u} n))
  let C := colourCrystal hL hH (FactorisationOperad.single (heckeColour.{u} n)) (0 : Fin 1)
  refine ⟨_, _, (mapHo (I ≫ C)).map φ,
    sheafClass_colourCrystal_eq hL hH (M := v.1) (x := I.app _ v) rfl hx (0 : Fin 1),
    sheafClass_colourCrystal_eq hL hH (M := w.1) (x := I.app _ w) rfl hy (0 : Fin 1),
    fun {r q} hq h {b R p} hp {f} hf => ?_⟩
  let Z := localFibre hL (identity (heckeColour.{u} n))
  let T := localTransport hL (identifyStep hq)
  -- the chain comes from one over the operation that identifies labels
  obtain ⟨c, l, hl⟩ := exists_hom_identifyStep hL hH (hq := hq) hp hf
  have hc : (localFibre hL (identifyApart hq)).p.obj c = Z.p.obj b :=
    (T.w_obj c).symm.trans (IsHomLift.domain_eq Z.p (𝟙 (Z.p.obj b)) l)
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G := T) (G' := .id _) (f := eqToHom hc)
    (m := l) (IsHomLift.of_fac' Z.p (eqToHom hc) l (T.w_obj c) rfl
      ((IsHomLift.fac' Z.p (𝟙 (Z.p.obj b)) l).trans (by simp)))
  obtain ⟨i⟩ := nonempty_sheafPullback_iso α
  -- there the map splits
  have hs := isSplitEpi_map_colourCrystal hL hH (f := identifyLabels q hq ≫ separateLabels r)
    (r := (0 : Fin 1)) (s := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (fun a => ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => positionMap_identifyApart hq a⟩) h
  have hs' : IsSplitEpi ((sheafPullback (deRhamMap T)).map ((mapHo (I ≫ C)).map φ)) :=
    isSplitEpi_map_of_iso (eqToIso (mapHo_comp (I ≫ C) (dmodPullback T))) hs
  refine isSplitEpi_map_of_iso i (isSplitEpi_map_of_iso (eqToIso ((congrArg sheafPullback
    (deRhamMap_comp (pointsAlong c (eqToHom hc)) T)).trans (sheafPullback_comp ..)).symm) ?_)
  exact inferInstanceAs (IsSplitEpi ((sheafPullback _).map ((sheafPullback (deRhamMap T)).map _)))

end MainEquivalence

end
