import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistedPullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewLabelledCrystals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.OrbitAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TwistedValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# Values of colours of characters on the Satake family of a torus

If the colours of characters act on the transforms of sheaves on local systems as the products with
the characters, the orbit of the transform of the structure sheaf sends representations that are
products of a family of characters with crystals to the transforms of their restrictions.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.Tori.exists_transformModules`: the transforms are the modules of the Satake family.
* `SatakeTheory.Tori.areNaturallyEquivalent_orbit_character`: the values of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

variable {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {D : ∀ s, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L}
  {κ : SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham)}
  (hW : IsPerfectArtinStack (localSystems X BG))
  (hD : ∀ s, IsTupleTransform (ULift.{u} (Fin s)) hq t κ (D s))

include hS hL hA hW hD in
/-- **The transforms are the modules of the Satake family**, and transport along maps of labels is
pullback of sheaves. -/
theorem exists_transformModules (hDe : ∀ s, IsEquivalence (D s)) :
    ∃ E : ∀ s, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
        fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject s)),
      (∀ s, E s ≫ forgetSource hχ S _ = D s ≫ crystalsToFibre hG s) ∧ (∀ s, IsEquivalence (E s)) ∧
        ∀ {s r} (f : HeckeActionOperad.moduleObject.{u + 1} s ⟶ HeckeActionOperad.moduleObject r),
          Carries (satakeFamily.proj hχ S) f (E s) (underlyingPullback (tupleChange X BG
            fun i : ULift.{u} (Fin s) => ULift.up (f.label i.down)) ≫ E r) := by
  choose e he he' using fun s => exists_isEquivalence_comp_eq
    (f := forgetSource hχ S (HeckeActionOperad.moduleObject.{u + 1} s))
    (isIso_fibreMap_of_card_eq_zero hS.choose rfl) (isEquivalence_crystalsToFibre (hχ := hχ) hG s)
  have hE (s) : (D s ≫ e s) ≫ forgetSource hχ S _ = D s ≫ crystalsToFibre hG s :=
    (Category.assoc _ _ _).trans (congrArg (D s ≫ ·) (he' s))
  exact ⟨fun s => D s ≫ e s, hE, fun s => (hDe s).comp (he s),
    fun {s r} f => carries_of_forgetSource hS hG hL hA rfl
      ((congrArg₂ (Carries _ f) (hE s) ((Category.assoc _ _ _).trans
        (congrArg (underlyingPullback _ ≫ ·) (hE r)))).mpr (carries_transform hA hW hD f))⟩

variable {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  (h₁ : ActsAtPoints (hχ := hχ) hS hG ψ D)
  {E : ∀ s, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
    fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject s))}
  (hE : ∀ s, E s ≫ forgetSource hχ S _ = D s ≫ crystalsToFibre hG s)

include hL hA hW hD h₁ hE in
/-- **The values of colours of characters** on the transform of the structure sheaf are the
transforms of restrictions to the tuple. -/
theorem areNaturallyEquivalent_orbit_character (hI : IsIdentityOnTuples S)
    {M₀ : (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌}
    (hM₀ : sheafClass M₀ = 1)
    {y : (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
    (hy : ((E 0).app _ M₀).1 = (pullback.fst _ (nerveMap PlainOperator.toHecke.{u + 1})).app _ y.1)
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) y) {s m : ℕ} {l : Fin s → Fin (m + 1)}
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = E (m + 1) ≫ (fibre _ _).ι)
    {T} (hT : (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m))).IsTensorProduct T)
    {c : Labels.{u} m → Λ} {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = characterClass X ψ (Labels.{u} m) (.ofAdd c)) :
    AreNaturallyEquivalent
      ((twistedPullback hq (spreadProj X BG (Labels.{u} m)) T O).hom ≫ V ≫
        fibreMap Y.orbit Y.orbit_comp _)
      ((twistedPullback hq (spreadProj X BG (Labels.{u} m)) T O).hom ≫
        underlyingPullback (restrictToTuple X BG (Labels.{u} m)) ≫ M) := by
  let P := (twistedPullback hq (spreadProj X BG (Labels.{u} m)) T O).hom
  let τ := stdSimplex.isTerminalObj₀.from (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})
  -- the colour acts as the restriction
  obtain ⟨m₁, hm₁⟩ := exists_carries hA (relabelModule _ Fin.elim0)
    (SSet.const M₀ ≫ D 0 ≫ crystalsToFibre hG 0 : Δ[0] ⟶ _)
  have h₂ := (isAction_character (hS := hS) hL hA hW hD h₁ hO hM₀ hm₁).precomp τ
  rw [← Category.assoc τ, ← Category.assoc τ, SSet.comp_const] at h₂
  have hc {A B C F J : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ F) (x : A _⦋0⦌) :
      (SSet.const x : J ⟶ A) ≫ f ≫ g ≫ h = SSet.const (g.app _ (f.app _ x)) ≫ h := by
    rw [← Category.assoc, SSet.const_comp, ← Category.assoc, SSet.const_comp]
  have h₃ := isAction_twisted hS hI hG hL hA hW (hD (m + 1)) hT (hm₁.precomp τ)
    ((congrArg (IsAction χ hχ id _ _) (hc _ _ _ _)).mp h₂) (𝟙 _)
  have hP : lift (𝟙 _ ≫ underlyingPullback (spreadProj X BG (Labels.{u} m))) (SSet.const O) ≫ T =
      P :=
    (congrArg (· ≫ T) ((comp_lift _ _ _).trans (congrArg₂ lift ((Category.comp_id _).trans
      (Category.id_comp _).symm) (SSet.comp_const _ _)))).symm.trans (Category.assoc _ _ _)
  rw [hP] at h₃
  -- the orbit is an action
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
    (s := nerveEquiv.symm (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1}))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have hMe : M ≫ e.hom = E (m + 1) := (cancel_mono (fibre _ _).ι).1 (by
    rw [Category.assoc, he]
    exact hM)
  have h₄ := isAction_orbit hS hG hL hA Y hy (v := P ≫ V) (c := P ≫ fromSpreadSheaves X BG m)
    ((Category.assoc _ _ _).trans ((congrArg (P ≫ ·) hV).trans (Category.assoc _ _ _).symm))
    (a := (P ≫ V ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ e.hom)
    (by simp only [Category.assoc, he, InfinityCat.fibreMap, Subcomplex.lift_ι_assoc])
    (M := τ ≫ m₁) ?_
  · refine areNaturallyEquivalent_of_comp_isIso e.isIso_hom (areNaturallyEquivalent_of_comp_isIso
      (isIso_fibreMap_of_card_eq_zero hS.choose rfl) ?_)
    have h := h₄.unique hG hL hA
      ((congrArg (IsAction χ hχ id · _ _) (Category.assoc _ _ _)).mpr h₃)
    refine (congrArg (AreNaturallyEquivalent _) ?_).mp h
    have h₅ : D (m + 1) ≫ crystalsToFibre hG (m + 1) = M ≫ e.hom ≫ forgetSource hχ S _ :=
      (hE (m + 1)).symm.trans ((congrArg (· ≫ forgetSource hχ S _) hMe.symm).trans
        (Category.assoc _ _ _))
    simp only [Category.assoc]
    exact congrArg (fun f => P ≫ underlyingPullback (restrictToTuple X BG (Labels.{u} m)) ≫ f) h₅
  · refine (congrArg (Carries _ _ · _) ?_).mp (hm₁.precomp τ)
    refine (Category.assoc τ (SSet.const M₀) _).symm.trans ?_
    rw [SSet.comp_const, ← hE]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _))

end SatakeTheory.Tori

end
