import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.MainEquivalence.Hecke.DiscChains
import Canon.Lemmas.MainEquivalence.Hecke.PolynomialRoots
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDiscs

/-!
# The colour of a chain depends on its disc alone

A colour acts at labels, which may collide, in two chains on the curve over a polynomial ring with
coefficients in an algebraically closed field.  If the first and the last bundles of the chains are
isomorphic on the disc around the labels, compatibly with the modifications, so are the colours.

## Main definitions

* `SatakeTheory.MainEquivalence.labelsOnDisc`: the bundles of a chain on the disc around the labels.

## Main results

* `SatakeTheory.MainEquivalence.exists_labelsChainColour_hom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke SSet
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {n s : ℕ} (e : Fin (n + 1) → Fin s)

/-- The first and the last bundle of a chain over the action of a colour on the disc around the
labels, with the modification off the labels. -/
def labelsOnDisc : (labelsActionFibre L e).toBasedCategory ⥤ᵇ
    (localHeckeStack X (hopfGroup k H) (Fin (n + 1))).toBasedCategory :=
  (forgetCurveRoots L _).comp ((toHecke (start_le_offNode (actionLabels e))
    (isStep_colourAction e).finish_le_offNode subset_rfl).comp heckeRestriction)

variable {L e}

/-- **Chains that agree near their labels have the same discs.** -/
theorem exists_crossChain_of_labelsOnDisc {x y : (labelsActionFibre L e).obj}
    (m : (labelsOnDisc L e).obj x ⟶ (labelsOnDisc L e).obj y)
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (hB : B.operation = labelsColour.{u} n s)
    (f : CrossChain y.1.chain B) (hf : HEq f.operation (toColourPart.{u} e)) :
    ∃ g : CrossChain x.1.chain B, HEq g.operation (toColourPart.{u} e) ∧
      g.map = LocalHeckePoint.Hom.map m ≫ f.map := by
  have hh : (FactorisationOperation.colour B.chain.operation).isHecke = true := by
    rw [B.operation_eq, hB]
    rfl
  let x₀ := (forgetCurveRoots L _).obj x
  let y₀ := (forgetCurveRoots L _).obj y
  obtain ⟨φ, hφ, hl, -, hφl⟩ := exists_discLabels (e := e) hB
  obtain ⟨o, ho⟩ : ∃ o : CrossMap x₀.1.operation B.operation, HEq o (toColourPart.{u} e) := by
    rw [hB, operation_eq x₀]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨hx₀, hx₁, hx₂⟩ := lift_labelsNodes hB x₀ ho hh
  obtain ⟨hy₀, hy₁, hy₂⟩ := lift_labelsNodes hB y₀ hf hh
  have h₀₁ := labelsCut_eq_or_eq (B.operation_eq.trans
    (congrArg ColourOperation.toFactorisation.obj hB)) hh
  have h₀ := start_le_offNode (actionLabels.{u} e)
  have h₁ := (isStep_colourAction.{u} e).finish_le_offNode
  obtain ⟨g, hg, hg'⟩ := exists_crossChain_of_restriction (hd := cutAt_le_nodeAt x₀ h₀)
    (hc := cutAt_le_nodeAt x₀ h₁) (hl := nodeAt_punctured_subset x₀ subset_rfl)
    (hd' := cutAt_le_nodeAt y₀ h₀) (hc' := cutAt_le_nodeAt y₀ h₁)
    (hl' := nodeAt_punctured_subset y₀ subset_rfl) m hh h₀₁ hφ hl (hφl x₀ ho) f (hφl y₀ hf) hx₀ hx₁
    hx₂ hy₀ hy₁ hy₂
  exact ⟨g, (heq_of_eq hg).trans ho, hg'⟩

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

omit [IsAlgClosed k] in
/-- A map from a chain on the curve over an action to one over its colour is a map to the disc of
the colour. -/
theorem exists_crossChain_of_isMapOver {c₀ c₁ : HeckeChain χ hχ} {m : c₀ ⟶ c₁}
    (hm : IsMapOver (HeckeChain.toBase χ hχ) (toColourPart.{u} e) m)
    {A : RootedGlobalChain.{u, u + 1} L} (h₀ : c₀ = .left A) :
    ∃ B : RootedColourChain.{u, u + 1} k H X, (colourChainInclusion χ hχ).obj B = c₁ ∧
      B.operation = labelsColour.{u} n s ∧ ∃ f : CrossChain A.chain B.colourChain,
        HEq f.operation (toColourPart.{u} e) ∧ ∃ h, f.map = eqToHom h := by
  subst h₀
  obtain ⟨h, h', h'', hm⟩ := hm
  obtain ⟨B, rfl⟩ := LanglandsSpectral.exists_colourChain_eq χ hχ c₁ (by
    rw [h']
    exact ⟨_, rfl⟩)
  exact ⟨B, rfl, colourOperation_whole_injective h', (m : RootedCrossChain χ A B).chain,
    (heq_of_eq (congrArg Prod.fst hm)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)), h'', congrArg Prod.snd hm⟩

variable (e) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **The colour of a chain depends on its disc alone**: if the bundles of two chains are isomorphic
on the disc around the labels of a colour, so are the colours, over polynomial rings in one variable
with coefficients in algebraically closed fields. -/
theorem exists_labelsChainColour_hom {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {R : CommAlgCat.{u} k} (r : R ≅ CommAlgCat.of k (MvPolynomial (Fin 1) K))
    {x y : (labelsActionFibre L e).obj}
    (m : (labelsOnDisc L e).obj x ⟶ (labelsOnDisc L e).obj y)
    (hm : (localHeckeStack X (hopfGroup k H) (Fin (n + 1))).p.IsHomLift (𝟙 R) m) :
    ∃ m' : (labelsChainColour hG e).obj x ⟶ (labelsChainColour hG e).obj y,
      (labelsFibre hG n s).p.IsHomLift (𝟙 R) m' := by
  let I := chainInclusion hG (mapOperation (colourAction.{u + 1} n e))
  have ht := fun x : (labelsActionFibre L e).obj => isMapOver_transportHom
    (exists_isHomLift_of_leftFibrations hG) (toColourPart.{u} e) (I.obj x)
  obtain ⟨B, hB, hB', f, hf, h, hf'⟩ := exists_crossChain_of_isMapOver (ht y) (A := y.1) rfl
  obtain ⟨g, hg, hg'⟩ := exists_crossChain_of_labelsOnDisc m hB' f hf
  let p := (localHeckeStack X (hopfGroup k H) (Fin (n + 1))).p
  have hx : x.1.chain.algebra = R := IsHomLift.domain_eq p (𝟙 R) m
  have hy : y.1.chain.algebra = R := IsHomLift.codomain_eq p (𝟙 R) m
  have hm' : LocalHeckePoint.Hom.map m = eqToHom (hx.trans hy.symm) :=
    (IsHomLift.fac' p (𝟙 R) m).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (eqToHom_trans _ _))
  obtain ⟨Z, rfl⟩ := exists_rootedCrossChain_of_mvPolynomial hχ g
    (Grassmannian.not_isSplit_identity
      (B.operation_eq.trans (congrArg ColourOperation.toFactorisation.obj hB')))
    (CommAlgCat.algEquivOfIso (eqToIso hx ≪≫ r)).toRingEquiv
    (CommAlgCat.algEquivOfIso (eqToIso (h.symm.trans hy) ≪≫ r)).toRingEquiv
  have hZ : IsMapOver (HeckeChain.toBase χ hχ) (toColourPart.{u} e)
      (show (I.obj x).1 ⟶ (colourChainInclusion χ hχ).obj B from Z) := by
    refine ⟨(I.obj x).2, congrArg (fun τ : ColourOperation.{u + 1} => τ.whole) hB',
      (hx.trans hy.symm).trans h, Prod.ext ?_ ?_⟩
    · exact eq_of_heq (hg.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)
    · refine hg'.trans ?_
      rw [hm', hf']
      exact eqToHom_trans _ _
  obtain ⟨l, hl⟩ : ∃ l : (I.obj x).1 ⟶ ((labelsChainColour hG e).obj y).1,
      IsMapOver (HeckeChain.toBase χ hχ) (toColourPart.{u} e) l := hB ▸ ⟨Z, hZ⟩
  obtain ⟨w, ⟨hw, -⟩, -⟩ := (ht x).existsUnique_factor (existsUnique_factor_of_leftFibrations hG)
    (g := 𝟙 _) (hl.congr (Category.comp_id _).symm)
  have hv : ∀ {x : (labelsActionFibre L e).obj}, x.1.chain.algebra = R →
      (labelsFibre hG n s).p.obj ((labelsChainColour hG e).obj x) = R := fun {x} hx =>
    ((labelsChainColour hG e).w_obj x).trans hx
  obtain ⟨φ, -⟩ := exists_fiberHom (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (a := ⟨_, hv hx⟩) (b := ⟨_, hv hy⟩) hw
  exact ⟨φ.1, φ.2⟩

end SatakeTheory.MainEquivalence

end
