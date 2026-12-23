import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ColourDiscs
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.MemberVanishing
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport

/-!
# Crystals that vanish at the inputs of a Hecke action

An edge of sheaves on the global Hecke spaces has a crystal at each input of an output.  At a colour
it vanishes where the crystal of this colour on discs does.  The tensor product of the crystals at
the inputs vanishes where one of them does.

## Main results

* `MainEquivalence.vanishesAt_of_leafCrystal`: tensor products.
* `MainEquivalence.vanishesAt_leafCrystal`: colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.Operators ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.HeckeAction SatakeTheory
open DerivedGeometry.Prestack (sheafClass pullbackClass)
open LanglandsTheory.Hecke (leafHom leafPart partFibre)
open LanglandsTheory.Sections (positionPart positionOperation)
open LanglandsStatement.HeckeActionOperad (algebraEmbedding toFinPtd)

noncomputable section

namespace MainEquivalence

section Products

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
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  (r : Fin (π.obj (σ.obj 1)).card) (i : Fin (startPart (π := π) r).leaves.card)
  {Z : ClassicalPrestack k}
  (Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac (startPart (π := π) r)).toBasedCategory)

/-- **The tensor product vanishes at a point** where a member does. -/
theorem vanishesAt_of_leafCrystal {M : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {v : (sectionsFunctor (moduleFamilyProj k) _ (partMapOf_base hc hW _ Ψ)).obj
      (valueObj hs (startPart r)) ⟶ ((toSheafColours _).obj (hoObj M)).1}
    (hv : IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v)
    (hv' : (sectionsIndex (moduleFamilyProj k) _).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom r) ≫ eqToHom (toFinPtd_endPart r)) v) {x : Z.obj}
    (hx : VanishesAt (sheafClass (leafCrystal hlift hfac hc hW hs r i))
      ((operationTransport p hlift hfac ((SubOperation.toOperation σ).map (leafHom r i))).obj
        (Ψ.obj x))) : VanishesAt (sheafClass M) x := by
  obtain ⟨d, hd, ⟨g⟩, h⟩ := hx
  obtain ⟨y, f, e, j, -⟩ := exists_hom_obj (T := Ψ.comp (operationTransport p hlift hfac
    ((SubOperation.toOperation σ).map (leafHom r i)))) g
  refine ⟨y, (e.trans (BasedFunctor.w_obj _ y)) ▸ hd, ⟨f⟩, fun N hN => ?_⟩
  obtain ⟨l⟩ := Prestack.sheafClass_eq_iff.1 hN
  refine ((OneLabel.mem_zeroCrystals_iff (M := hoObj M)).1 ?_).of_iso l.symm
  exact mem_zeroCrystals_of_leafCrystal hlift hfac hc hW hs r i Ψ (M := hoObj M) hv hv'
    (fun g ⟨m⟩ => ⟨m ≫ g⟩) (B := {z | Nonempty (d ⟶ z)})
    (fun z ⟨m⟩ => ⟨j ≫ (Ψ.comp (operationTransport p hlift hfac
      ((SubOperation.toOperation σ).map (leafHom r i)))).map m⟩)
    ((OneLabel.mem_zeroCrystals_iff (M := hoObj _)).2 (h _ rfl))

end Products

section Colours

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Every chain of Hecke actions over an operation of colours is one on discs. -/
theorem exists_colourChains_obj_eq {κ : ColourOperation.{u + 1}}
    (D : (operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) κ.whole).obj) :
    ∃ D' : (LocalHecke.localFibre hL (ColourOperation.toFactorisation.obj κ)).obj,
      (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) κ).obj D' = D := by
  obtain ⟨A | B | s, hx⟩ := D
  · exact ((isEmpty_colour_to_module κ A.chain.operation).false (eqToHom hx.symm)).elim
  · obtain ⟨τ, P, hP⟩ := B
    obtain rfl : τ = κ := Hecke.colourOperation_eq_of_whole hx
    exact ⟨⟨P, hP⟩, rfl⟩
  · exact ((isEmpty_colour_to_scalar κ s.1).false (eqToHom hx.symm)).elim

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **The crystal at an input of a colour vanishes** where that of the colour on discs does. -/
theorem vanishesAt_leafCrystal {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z}
    {s : partPoints (globalOperations χ hχ) (ComposableArrows.mk₁ f) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₁ f) s) (r : Fin (toFinPtd.obj Z).card)
    (i : Fin (startPart (π := toFinPtd) (σ := ComposableArrows.mk₁ f) r).leaves.card)
    {a : Fin Y.points.index.card} (ha : (startPart (π := toFinPtd)
      (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin rfl i = algebraEmbedding.toFun Y a)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y.points) : SSet.{u + 1}) _⦋0⦌}
    (hx : (globalHeckeSheaves.keepColours χ hχ).app _
      ((globalHeckeSheaves χ hχ).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩) = x.1)
    {D : (partFibre (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (leafPart (π := toFinPtd)
        (ρ := ComposableArrows.mk₁ f) r i)).obj}
    (hD : ∀ D' : (LocalHecke.localFibre hL (LocalHecke.colourIdentity Y.points a)).obj,
      D.1 = ((Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) ⟨Y, Y, 𝟙 Y, a⟩).obj D').1 → VanishesAt
          (sheafClass ((LocalHecke.colourCrystal hL hH Y.points a).app _ x)) D') :
    VanishesAt (sheafClass (leafCrystal (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints χ hχ hG) hs (π := toFinPtd) (σ := ComposableArrows.mk₁ f)
        r i)) D := by
  have key₀ : ∀ z : (globalHeckeSheaves χ hχ : SSet.{u + 1}) _⦋0⦌, z.1 = ComposableArrows.mk₀ Y →
      ∃ s₀ hs₀, z = ⟨ComposableArrows.mk₀ Y, s₀, hs₀⟩ := by
    rintro ⟨_, s₀, hs₀⟩ rfl
    exact ⟨s₀, hs₀, rfl⟩
  obtain ⟨s₀, hs₀, e₀⟩ := key₀ ((globalHeckeSheaves χ hχ).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩)
    (ComposableArrows.ext₀ rfl)
  rw [e₀] at hx
  obtain ⟨s', hs', rfl⟩ := exists_sectionSimplex_eq x
  rw [sheafClass_leafCrystal (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints χ hχ hG) hs hs₀ r i e₀]
  have key : ∀ (b : Fin (toFinPtd.obj Y).card) (_ : b = algebraEmbedding.toFun Y a)
      (D : (operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
          (positionOperation (π := toFinPtd) (ComposableArrows.mk₀ Y) b)).obj)
      (_ : ∀ D' : (LocalHecke.localFibre hL (LocalHecke.colourIdentity Y.points a)).obj,
        D.1 = ((Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
          (existsUnique_factor_of_leftFibrations hL) ⟨Y, Y, 𝟙 Y, a⟩).obj D').1 → VanishesAt
            (sheafClass ((LocalHecke.colourCrystal hL hH Y.points a).app _
              (sectionSimplex hs'))) D'),
      VanishesAt (pullbackClass (operationFibreIso (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
        (leftFibrations_globalPoints χ hχ hG) (positionOperation (ComposableArrows.mk₀ Y) b)).hom
          (sheafClass ((positionSheaf (leftFibrations_globalPoints χ hχ hG)
            (ComposableArrows.mk₀ Y) b).app _
            (LanglandsSpectral.valueVertex (σ₀ := ComposableArrows.mk₀ Y) hs₀
              (mkTriple 0 0 0))))) D := by
    rintro _ rfl D hD
    obtain ⟨D', rfl⟩ := exists_colourChains_obj_eq hχ hG hL (κ := ⟨Y, Y, 𝟙 Y, a⟩) D
    have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y.points)
    have h₁ := pullbackClass_chainsOnDiscs hχ hG (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) (leftFibrations_localPoints hL) hs₀ hs' hx a
    have h₂ := sheafClass_fibreSheaf_positionPart
      (hlift := exists_isHomLift_of_leftFibrations hG)
      (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints χ hχ hG) hs₀ (algebraEmbedding.toFun Y a)
        (Hecke.card_leaves_eq_one _ rfl)
    have h₃ := sheafClass_fibreSheaf_positionPart
      (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) hs' a (Hecke.card_leaves_eq_one _ rfl)
    have h₄ := sheafClass_colourSheaf_section (leftFibrations_localPoints hL) a hs'
    have h₅ := sheafClass_app_eq
      (LocalHecke.areNaturallyEquivalent_colourSheaf_colourCrystal hL hH Y.points a)
      (sectionSimplex hs')
    have h₆ := h₁.trans (h₃.trans ((congrArg (pullbackClass _) h₄).trans
      ((Prestack.pullbackClass_sheafClass _ _).trans h₅)))
    have h₇ := (congrArg (pullbackClass _) h₂).symm.trans h₆
    exact (vanishesAt_pullbackClass_iff _).1
      ((congrArg (fun s => VanishesAt s D') h₇).mpr (hD D' rfl))
  exact key _ ha D hD

end Colours

end MainEquivalence

end
