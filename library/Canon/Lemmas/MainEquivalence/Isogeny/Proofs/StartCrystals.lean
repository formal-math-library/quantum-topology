import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.LeafCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianCrystals

/-!
# The crystals at the inputs of an edge

An edge of sheaves on the local Hecke spaces has a crystal at each input of an output.  It has the
class of the crystal of the start of the edge at the colour of this input.

## Main results

* `MainEquivalence.partPoint_of_map_eq`: sections on restricted chains.
* `MainEquivalence.sheafClass_inputLeafCrystal`: the crystals at the inputs.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.HeckeAction SatakeTheory AlgebraicGeometry
open LanglandsTheory.Sections (positionPart positionOperation)
open DerivedGeometry.Prestack (sheafClass pullbackClass)

noncomputable section

namespace MainEquivalence

section Parts

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {A B E : SSet.{u + 1}}
  {ω : A ⟶ nerve (Operation π)} {β : A ⟶ B} {q : E ⟶ B ⊗ NFin.{u + 1}} {n m : ℕ}
  {K : SSet.{u + 1}}

/-- The points over a part of a restricted chain. -/
theorem partPoint_restrict {σ : ComposableArrows O n} {θ : Fin (m + 1) →o Fin (n + 1)}
    {x : SubOperation π (σ.whiskerLeft θ.monotone.functor)} (f : K ⟶ partSpace ω x)
    (f' : K ⟶ partSpace ω ((SubOperation.restrict σ θ).obj x))
    (hf : f' ≫ pullback.snd _ _ = f ≫ pullback.snd _ _) :
    f' ≫ partPoint _ = f ≫ partPoint x ≫ partPoints.restrict ω σ θ := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, partPoint, partPoints.restrict, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rfl
  · simp only [Category.assoc, partPoint, partPoints.restrict, pullback.lift_snd]
    exact hf

/-- A section at the points over a part of a chain is that of its restriction there. -/
theorem partPoint_of_map_eq {θ : ⦋m⦌ ⟶ ⦋n⦌} {e : (correspondenceFamily ω β q) _⦋n⦌}
    {e' : (correspondenceFamily ω β q) _⦋m⦌} (h : (correspondenceFamily ω β q).map θ.op e = e')
    {x : SubOperation π e'.1} {x' : SubOperation π e.1} (h₁ : x'.first = θ x.first)
    (h₂ : x'.level = θ x.level) (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root)
    (f : K ⟶ partSpace ω x) (f' : K ⟶ partSpace ω x')
    (hf : f' ≫ pullback.snd _ _ = f ≫ pullback.snd _ _) :
    f' ≫ partPoint x' ≫ e.2.1 = f ≫ partPoint x ≫ e'.2.1 := by
  subst h
  obtain rfl := eq_restrict_obj (θ := θ.toOrderHom) x x' h₁ h₂ h₃ hr
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.2.1)
    (partPoint_restrict f f' hf))).trans ((Category.assoc _ _ _).trans
      (congrArg (f ≫ ·) (Category.assoc _ _ _)))

end Parts

section General

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {Y Z : O} {f : Y ⟶ Z}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₁ f) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₁ f) s)
  {s₀ : partPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ Y) ⟶ moduleFamily k}
  (hs₀ : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y) s₀)
  (r : Fin (π.obj Z).card)
  (i : Fin (startPart (π := π) (σ := ComposableArrows.mk₁ f) r).leaves.card)

/-- **The crystal at an input is that of the start.** -/
theorem sheafClass_leafCrystal
    (h : (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k)).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩ =
        ⟨ComposableArrows.mk₀ Y, s₀, hs₀⟩) :
    sheafClass (leafCrystal hlift hfac hc hW hs r i) =
      pullbackClass (operationFibreIso hlift hfac hc hW (positionOperation (ComposableArrows.mk₀ Y)
        ((startPart (π := π) (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin rfl i))).hom
          (sheafClass ((positionSheaf hW (ComposableArrows.mk₀ Y) _).app _
            (valueVertex (σ₀ := ComposableArrows.mk₀ Y) hs₀ (mkTriple 0 0 0)))) := by
  refine Eq.trans ?_ (sheafClass_fibreSheaf_positionPart (hlift := hlift) (hfac := hfac) hc hW hs₀ _
    (card_leaves_eq_one _ rfl))
  refine congrArg sheafClass (sheaf_ext ((sectionMap_pulledSheaf _ _ _ _ _).trans
    (Eq.trans ?_ (sectionMap_pulledSheaf _ _ _ _ _).symm)))
  exact partPoint_of_map_eq (θ := SimplexCategory.δ 1) h rfl rfl rfl HEq.rfl _ _ rfl

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {s : partPoints (LanglandsSpectral.localOperations k H X) (ComposableArrows.mk₁ f) ⟶
    moduleFamily k} (hs : IsCorrespondenceSection (LanglandsSpectral.localOperations k H X)
      (localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₁ f) s) (r : Fin Z.index.card)

/-- **The crystal at an input of an edge** is that of its start at this colour. -/
theorem sheafClass_inputLeafCrystal {x : (fibre (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hx : (localHeckeSheaves k H X).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩ = x.1) (i) :
    sheafClass (LocalHecke.inputLeafCrystal hL hs r i) =
      sheafClass ((LocalHecke.colourCrystal hL hH Y ((startPart (π := FactorisationOperad.toFinPtd)
        (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin rfl i)).app _ x) := by
  obtain ⟨s₀, hs₀, rfl⟩ := exists_sectionSimplex_eq x
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  let a : Fin Y.index.card := (startPart (π := FactorisationOperad.toFinPtd)
    (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin rfl i
  have e₁ := sheafClass_leafCrystal (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) hs hs₀ r i hx
  have e₂ := sheafClass_colourSheaf_section (leftFibrations_localPoints hL) a hs₀
  have e₃ := sheafClass_app_eq (LocalHecke.areNaturallyEquivalent_colourSheaf_colourCrystal hL hH Y
    a) (sectionSimplex hs₀)
  refine e₁.trans (Eq.trans ?_ ((Prestack.pullbackClass_sheafClass _ _).trans e₃))
  exact congrArg _ e₂

end MainEquivalence

end
