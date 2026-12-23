import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.UnitColour
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SatakeFibre
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.MovedColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ScalarEdges
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.SourceColimits

/-!
# Scalars of the sources of a Satake map as colours

The scalars of the sources of a Satake map become colours on the curve, given by constant sheaves,
if this holds for the automorphic family.

## Main results

* `SatakeTheory.Tori.exists_scalarMap_satakeFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- Transports of objects without scalars are those of objects of the family. -/
theorem isTransportOf_plain {A N : SSet.{u}} {q : A ⟶ nerve HeckeActionOperad.{u}}
    {x : N ⟶ plainPart q} {c : A ⟶ A}
    {hc : c ≫ q = (q ≫ nerveMap scalarsAsColours) ≫ nerveMap PlainOperator.toHecke}
    (h : IsTransportOf q (Functor.whiskerRight addLabel PlainOperator.toHecke) (x ≫ plainProj q)
      (x ≫ pullback.fst _ _) ((x ≫ pullback.fst _ _) ≫ c)) :
    IsTransportOf (plainProj q) addLabel (x ≫ plainProj q) x
      (x ≫ pullback.fst _ _ ≫ pullback.lift c _ hc) := by
  refine .of_isPullback (IsPullback.of_hasPullback q (nerveMap PlainOperator.toHecke)) ?_
    (Category.comp_id _).symm ?_
  · rwa [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.condition_assoc, Category.assoc]
    rfl

namespace Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hSt : IsIdentityOnTuples S)
  {m : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    (globalAutomorphicFamily χ hχ : SSet.{u + 1})}
  (hm : MovesScalars m)

include hH hS hm in
/-- The moved objects have the colimits of the sources. -/
theorem preservesSmallColimits_of_moved (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌)
    (h : (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫ m) ≫
      globalAutomorphicFamily.proj χ hχ = satakeFamily.proj hχ S ≫ nerveMap asColours) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap asColours)
      (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫ m) h s) :=
  Eq.mpr (congrArg _ ((cancel_mono (fibre (globalAutomorphicFamily.proj χ hχ) _).ι).1
    ((Subcomplex.lift_ι _ _).trans ((Category.assoc _ _ _).symm.trans
      ((Subcomplex.lift_ι _ _ =≫ m).symm.trans ((Category.assoc _ _ _).trans
        ((_ ≫= Subcomplex.lift_ι _ _).symm.trans (Category.assoc _ _ _).symm)))))))
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_satakeFamily hH hS s).2
      (hm.preservesSmallColimits s))

include hH hS in
/-- A map of the sources to those without scalars preserves colimits if its objects and its colours
do. -/
theorem preservesSmallColimits_toPlain {c : satakeFamily hχ S ⟶ satakeFamily hχ S}
    (hc : c ≫ satakeFamily.proj hχ S =
      (satakeFamily.proj hχ S ≫ nerveMap scalarsAsColours) ≫ nerveMap PlainOperator.toHecke)
    {j : nerve HeckeActionOperad.{u + 1} ⟶ nerve HeckeActionOperad.{u + 1}}
    (hj : j = nerveMap scalarsAsColours ≫ nerveMap PlainOperator.toHecke)
    (hf : (c ≫ pullback.fst _ S) ≫ globalAutomorphicFamily.proj χ hχ = satakeFamily.proj hχ S ≫ j)
    (hg : (c ≫ pullback.snd _ S) ≫ representationFamily.proj X BG =
      satakeFamily.proj hχ S ≫ j ≫ nerveMap algebraPart)
    {s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌}
    (h₁ : SSet.PreservesSmallColimits.{u} (fibreMapOver j (c ≫ pullback.fst _ S) hf s))
    (h₂ : SSet.PreservesSmallColimits.{u}
      (fibreMapOver (j ≫ nerveMap algebraPart) (c ≫ pullback.snd _ S) hg s)) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap scalarsAsColours)
      (pullback.lift c _ hc : satakeFamily hχ S ⟶ plainPart (satakeFamily.proj hχ S))
        (pullback.lift_snd _ _ _) s) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := (isCoCartesianFibration_satakeFamily hχ hS (hG L χ hχ) hL hA).1
  subst hj
  rw [Category.assoc] at hc
  have h := preservesSmallColimits_to_satakeFamily hH hS hc hf hg h₁ h₂
  exact preservesSmallColimits_of_baseChange (IsPullback.of_hasPullback _ _) _
    ((pullback.lift_fst c _ _ =≫ _).trans hc) (preservesSmallColimits_congr
      (pullback.lift_fst c _ _) rfl _ h)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include hS in
/-- Over an operator without colours the sources are equivalent if their objects are. -/
theorem areNaturallyEquivalentOver_of_card_eq_zero {Y : HeckeActionOperad.{u + 1}}
    (hY : (FactorisationOperad.toFinPtd.obj (algebraPart.obj Y)).card = 0)
    [InnerFibration (globalAutomorphicFamily.proj χ hχ)] [InnerFibration (satakeFamily.proj hχ S)]
    {K : SSet.{u + 1}} {e e' : K ⟶ satakeFamily hχ S}
    (he : e ≫ satakeFamily.proj hχ S = SSet.const (nerveEquiv.symm Y))
    (he' : e' ≫ satakeFamily.proj hχ S = SSet.const (nerveEquiv.symm Y))
    (h : AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ hχ) (e ≫ pullback.fst _ S)
      (e' ≫ pullback.fst _ S)) :
    AreNaturallyEquivalentOver (satakeFamily.proj hχ S) e e' := by
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) hS.choose hY
  let v : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  let θ := InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
    (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl v
  have hθ : θ ≫ (fibre _ v).ι = (fibre _ v).ι ≫ pullback.fst _ S := Subcomplex.lift_ι _ _
  have key : ∀ {z : K ⟶ satakeFamily hχ S}, z ≫ satakeFamily.proj hχ S = SSet.const v →
      ∃ z' : K ⟶ fibre (satakeFamily.proj hχ S) v, z' ≫ (fibre _ v).ι = z := fun hz =>
    ⟨Subcomplex.lift _ (range_le_fibre _ v _ hz), Subcomplex.lift_ι _ _⟩
  obtain ⟨a, rfl⟩ := key he
  obtain ⟨a', rfl⟩ := key he'
  obtain ⟨T, h₀, h₁, hT, hi⟩ := h.exists_invertibleTransformation
  have h₂ : AreNaturallyEquivalent (a ≫ θ) (a' ≫ θ) := by
    refine areNaturallyEquivalent_fibre T ?_ ?_ ?_ hi
    · rw [h₀, Category.assoc, Category.assoc, hθ]
    · rw [h₁, Category.assoc, Category.assoc, hθ]
    · exact hT.trans ((_ ≫= (Category.assoc _ _ _).trans he).trans (SSet.comp_const _ _))
  have h₃ := CatTransfer.areNaturallyEquivalentOver_of_const (q := satakeFamily.proj hχ S) h₂
    (inv θ ≫ (fibre _ v).ι) v
    ((Category.assoc _ _ _).trans ((_ ≫= fibre_ι_comp _ _).trans (SSet.comp_const _ _)))
  rwa [Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc] at h₃

include hH hS hm in
/-- **Crystals on the bundles are transported to the new label**. -/
theorem isTransportOf_moved {c : satakeFamily hχ S ⟶ satakeFamily hχ S}
    (hc : AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S ≫ m)
      (c ≫ pullback.fst _ S))
    {y : (halfTwisted L : SSet.{u + 1}) ⟶ satakeFamily hχ S}
    (hy : y ≫ pullback.fst _ S = bunObjects χ hχ) :
    IsTransportOf (satakeFamily.proj hχ S) (Functor.whiskerRight addLabel PlainOperator.toHecke)
      (SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0))) y (y ≫ c) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hF := isCoCartesianFibration_satakeFamily hχ hS (hG L χ hχ) hL hA
  have := hA.1
  have := hF.1
  have h₁ := hm.isTransportOf_addLabel
  have hym : y ≫ pullback.fst _ S ≫ m = bunObjects χ hχ ≫ m := by
    rw [← hy, Category.assoc]
  obtain ⟨e, he⟩ := exists_isTransportOf hF
    (Functor.whiskerRight addLabel.{u + 1} PlainOperator.toHecke) y
    (SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)))
    ((Category.assoc _ _ _).symm.trans ((hy =≫ _).trans h₁.start_comp_eq))
  have hv : (SSet.const (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0)) :
      (halfTwisted L : SSet.{u + 1}) ⟶ _) ≫ nerveMap ((PlainOperator.toHecke ⋙ scalarsAsColours) ⋙
        PlainOperator.toHecke) = SSet.const (nerveEquiv.symm (PlainOperator.toHecke.obj
          (scalarsAsColours.obj (PlainOperator.toHecke.obj (PlainOperator.moduleObject 0))))) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  refine he.congr_right hF (areNaturallyEquivalentOver_of_card_eq_zero hS rfl
    (he.comp_eq.trans hv) ?_ ?_)
  · refine Eq.trans ?_ (h₁.comp_eq.trans hv)
    rw [Category.assoc, ← hym, Category.assoc]
    exact y ≫= ((Category.assoc _ _ _).symm.trans
      (CatTransfer.comp_eq_of_areNaturallyEquivalentOver hc))
  · have h₂ := he.comp_over (g := pullback.fst _ S) rfl
      (ModuleFibre.isCoCartesianEdge_fst_satakeFamily hS (hG L χ hχ) hL hA)
    rw [Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_trans hA (h₂.equivalent hA h₁
      (hy ▸ CatTransfer.areNaturallyEquivalentOver_rfl _))
        (hym ▸ CatTransfer.areNaturallyEquivalentOver_comp_left y hc)

include hH hS hSt hm in
/-- **Scalars of the sources of a Satake map as colours** on the curve. -/
theorem exists_scalarMap_satakeFamily (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {τ : withScalarColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
    (hτ : IsTransportOf (representationFamily.proj X BG) forgetBase.{u + 1} (pullback.snd _ _)
      (pullback.fst _ _) τ)
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) :
    ∃ (α : satakeFamily hχ S ⟶ plainPart (satakeFamily.proj hχ S))
      (h : α ≫ plainProj (satakeFamily.proj hχ S) =
        satakeFamily.proj hχ S ≫ nerveMap scalarsAsColours)
      (u : satakeFamily hχ S ⟶ withScalarColours (representationFamily.proj X BG)),
      (∀ e, IsCoCartesianEdge (satakeFamily.proj hχ S) e →
        IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) (α.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap scalarsAsColours) α h s)) ∧
      IsTransportOf (plainProj (satakeFamily.proj hχ S)) addLabel
        ((i ≫ (fibre _ _).ι) ≫ plainProj (satakeFamily.proj hχ S)) (i ≫ (fibre _ _).ι)
        ((i ≫ (fibre _ _).ι) ≫ pullback.fst _ _ ≫ α) ∧
      u ≫ pullback.fst _ _ = α ≫ pullback.fst _ _ ≫ pullback.snd _ S ∧
      u ≫ pullback.snd _ _ = satakeFamily.proj hχ S ∧
      AreNaturallyEquivalentOver (scalarFamily.proj k) (u ≫ scalarsAtPoint x₀ BG)
        (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG) (u ≫ τ) (pullback.snd _ S) := by
  let q := satakeFamily.proj hχ S
  let f := pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S
  let g := pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S
  have hg : g ≫ representationFamily.proj X BG = q ≫ nerveMap algebraPart :=
    satakeFamily_colours_proj hχ hS
  have hs : (f ≫ globalAutomorphicFamily.keepScalars χ hχ) ≫ scalarFamily.proj k =
    q ≫ nerveMap scalarPart := rfl
  obtain ⟨v, h₀, h₁⟩ := exists_withConstants (X := X) (W := BG) hg hs
  have hv : v ≫ representationFamily.proj X BG = q ≫ nerveMap coloursWithBase := h₀.start_comp_eq
  obtain ⟨b, hab, hb⟩ := exists_map_of_moved hH hS hSt hm hv h₀ h₁
  have hap : (f ≫ m) ≫ globalAutomorphicFamily.proj χ hχ = q ≫ nerveMap asColours :=
    (Category.assoc _ _ _).trans ((f ≫= hm.proj).trans (Category.assoc _ _ _).symm)
  have hbp := (CatTransfer.comp_eq_of_areNaturallyEquivalentOver hab).trans hap
  let c : satakeFamily hχ S ⟶ satakeFamily hχ S := pullback.lift b v hb
  have hcf : c ≫ f = b := pullback.lift_fst _ _ _
  have hcg : c ≫ g = v := pullback.lift_snd _ _ _
  have hc : c ≫ q = (q ≫ nerveMap scalarsAsColours) ≫ nerveMap PlainOperator.toHecke :=
    (Category.assoc _ _ _).symm.trans ((hcf =≫ _).trans hbp)
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  have hR := isCoCartesianFibration_representationFamily X BG
  have := hR.1
  have : InnerFibration q := (isCoCartesianFibration_satakeFamily hχ hS (hG L χ hχ) hL hA).1
  refine ⟨pullback.lift c (q ≫ nerveMap scalarsAsColours) hc, pullback.lift_snd _ _ _,
    pullback.lift v q hv, fun e he => ?_, fun s => ?_, ?_, ?_, pullback.lift_snd _ _ _, ?_, ?_⟩
  · have hf := ModuleFibre.isCoCartesianEdge_fst_satakeFamily hS (hG L χ hχ) hL hA e he
    have h₃ := (CatTransfer.isCoCartesianEdge_app_iff hA hab e).1 (hm.isCoCartesianEdge _ hf)
    have h₄ := isCoCartesianEdge_withConstants hv h₀ h₁
      (isCoCartesianEdge_satakeFamily_colours hχ hS (hG L χ hχ) hL hA e he)
      (isCoCartesianEdge_keepScalars hH χ hχ hf)
    have hce : IsCoCartesianEdge q (c.app _ e) :=
      isCoCartesianEdge_satakeFamily hχ hS (hG L χ hχ) hL hA _
        (Eq.mpr (congrArg (IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hcf (op ⦋1⦌)) e)) h₃)
        (Eq.mpr (congrArg (IsCoCartesianEdge (representationFamily.proj X BG))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hcg (op ⦋1⦌)) e)) h₄)
    exact .of_isPullback (IsPullback.of_hasPullback _ _) (Eq.mpr (congrArg (IsCoCartesianEdge q)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst c _ hc) (op ⦋1⦌)) e)) hce)
  · obtain ⟨hsg, hsf⟩ := preservesSmallColimits_satakeFamily hH hS (hχ := hχ) s
    have hbs := preservesSmallColimits_of_equivalent hbp hab
      (preservesSmallColimits_of_moved hH hS hm s hap)
    have hfs : SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap scalarPart)
        (f ≫ globalAutomorphicFamily.keepScalars χ hχ) hs s) :=
      Eq.mpr (congrArg _ ((cancel_mono (fibre (scalarFamily.proj k) _).ι).1
        ((Subcomplex.lift_ι _ _).trans ((Category.assoc _ _ _).symm.trans
          ((Subcomplex.lift_ι _ _ =≫ _).symm.trans ((Category.assoc _ _ _).trans
            ((_ ≫= Subcomplex.lift_ι _ _).symm.trans (Category.assoc _ _ _).symm)))))))
        (PresentableObj.preservesSmallColimits_comp hsf
          (preservesSmallColimits_keepScalars hH χ hχ s))
    have hvs := preservesSmallColimits_withConstants hv h₀ h₁ hs s hsg hfs
    exact preservesSmallColimits_toPlain hH hS hc rfl ((hcf =≫ _).trans hbp)
      ((hcg =≫ _).trans hv) (preservesSmallColimits_congr hcf rfl _ hbs)
      (preservesSmallColimits_congr hcg rfl _ hvs)
  · let x := i ≫ (fibre (plainProj (satakeFamily.proj hχ S)) _).ι
    have hx : x ≫ plainProj q = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)) :=
      (Category.assoc _ _ _).trans ((_ ≫= fibre_ι_comp _ _).trans (SSet.comp_const _ _))
    have h₂ := isTransportOf_moved hH hS hm (c := c) (hcf.symm ▸ hab)
      (y := x ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hi))
    exact isTransportOf_plain (hx ▸ h₂)
  · rw [pullback.lift_fst, pullback.lift_fst_assoc]
    exact hcg.symm
  · exact equivalent_scalarsAtPoint x₀ hs (pullback.lift_snd _ _ _)
      ((pullback.lift_fst v q hv).symm ▸ h₁)
  · have h := hτ.comp_left (pullback.lift v q hv)
    rw [pullback.lift_fst, pullback.lift_snd] at h
    exact h.equivalent hR h₀ (CatTransfer.areNaturallyEquivalentOver_rfl _)

end Tori

end SatakeTheory
