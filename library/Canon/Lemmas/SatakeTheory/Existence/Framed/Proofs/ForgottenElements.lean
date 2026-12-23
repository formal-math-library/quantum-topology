import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementCrystals
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedFibre
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianCrystals

/-!
# Crystals on chains with elements that come from chains

A sheaf on the local Hecke spaces pulls back to the points with an element of a functor.  Its
crystals on the chains with an element are the pullbacks of its crystals on the chains.  For frames
of the first bundle the restriction to the Grassmannian is therefore seen on the framed chains.

## Main results

* `SatakeTheory.operationFibreIso_hom_operationPrestackMap`: points over an operation are natural.
* `SatakeTheory.areNaturallyEquivalent_fibreMap_elementCrystal`: the crystals.
* `SatakeTheory.nonempty_grassmannianToFramed_iso`: the restriction to the Grassmannian.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke ClassicalLanglands LanglandsStatement SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)

noncomputable section

namespace SatakeTheory

section Points

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {p' : C' ⥤ Operation π × CommAlgCat.{u} k}
  {G : C' ⥤ C} (hG : G ⋙ p = p' ⋙ (𝟭 _).prod (𝟭 _))
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : Operation π × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : SSet.leftFibrations (lift ω a))
  (hM : SSet.leftFibrations (lift ω' a')) {c : W ⟶ nerve C} {c' : M ⟶ nerve C'}
  (hc : IsPullback c (lift ω a) (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
    (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
      (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hc' : IsPullback c' (lift ω' a') (lift (smallNerveMap (p' ⋙ CategoryTheory.Prod.fst _ _))
    (nerveMap (p' ⋙ CategoryTheory.Prod.snd _ _)))
      (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hg : g ≫ c = c' ≫ nerveMap G)

include hg in
/-- **The points over an operation are natural** in the space. -/
theorem operationFibreIso_hom_operationPrestackMap (ρ : Operation π) :
    (operationFibreIso hlift' hfac' hc' hM ρ).hom ≫ operationPrestackMap hω ha hW hM ρ =
      deRhamMap (LanglandsTheory.Hecke.fibreFunctor G (𝟭 _) hG hlift' hfac' hlift hfac ρ) ≫
        (operationFibreIso hlift hfac hc hW ρ).hom := by
  have h₁ := operationFibreIso_hom_chains hlift' hfac' hc' hM ρ
  have h₂ := operationFibreIso_hom_chains hlift hfac hc hW ρ
  let F := LanglandsTheory.Hecke.fibreFunctor G (𝟭 _) hG hlift' hfac' hlift hfac ρ
  let e := operationFibreIso hlift hfac hc hW ρ
  let e' := operationFibreIso hlift' hfac' hc' hM ρ
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (points_hom_ext hc ?_ ?_ ?_)))
  · have h₃ : operationPointsMap hω ρ ≫ pullback.snd _ _ ≫ c =
        (pullback.snd _ _ ≫ c') ≫ nerveMap G :=
      (operationPointsMap_snd_assoc hω ρ c).trans
        ((congrArg (pullback.snd _ _ ≫ ·) hg).trans (Category.assoc _ _ _).symm)
    exact (congrArg (Prestack.Hom.points e'.hom ≫ ·) h₃).trans
      ((congrArg (· ≫ nerveMap G) h₁).trans
        (congrArg (Prestack.Hom.points (deRhamMap F) ≫ ·) h₂).symm)
  · have h : ∀ {Z : SSet.{u + 1}} (m : Z ⟶ operationPoints ω ρ), (m ≫ pullback.snd _ _) ≫ ω =
        SSet.const (nerveEquiv.symm ρ) := fun m =>
      (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) pullback.condition.symm).trans
        ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))
    exact (h _).trans (h _).symm
  · exact (Prestack.Hom.points_proj (e'.hom ≫ operationPrestackMap hω ha hW hM ρ)).trans
      (Prestack.Hom.points_proj (deRhamMap F ≫ e.hom)).symm

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **The crystals of pullbacks to the points with an element** are pullbacks. -/
theorem areNaturallyEquivalent_fibreMap_elementCrystal
    (F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1))
    [InnerFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F))]
    (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    AreNaturallyEquivalent
      (fibreMap (sheafFamily.pullback (nerveElements (automorphicPoints.toChains k H X) F).hom
        rfl rfl) (sheafFamily.pullback_proj _ _ _) (nerveEquiv.symm Y) ≫ elementCrystal hL F Y r)
      (colourCrystal hL hH Y r ≫ dmodPullback (elementForget hL F (colourIdentity Y r))) := by
  let ρ := colourIdentity Y r
  let g := (nerveElements (automorphicPoints.toChains k H X) F).hom
  have hV := leftFibrations_localPoints hL
  have hM := leftFibrations_elementPoints hL F
  have := (Prestack.isStableCategory_qcoh (elementFibre hL F ρ).deRham).quasicategory
  have h₁ := (areNaturallyEquivalent_fibreMap_colourSheaf hV hM (g := g) rfl rfl Y r).comp_right
    (Prestack.underlyingPullback (elementIso hL F ρ).hom)
  have h₂ := (areNaturallyEquivalent_colourSheaf_colourCrystal hL hH Y r).comp_right
    (dmodPullback (elementForget hL F ρ))
  have e : Prestack.underlyingPullback (operationPrestackMap (g := g) rfl rfl hV hM ρ) ≫
      Prestack.underlyingPullback (elementIso hL F ρ).hom =
        Prestack.underlyingPullback (chainsIso hL ρ).hom ≫ dmodPullback (elementForget hL F ρ) :=
    (Prestack.underlyingPullback_comp _ _).symm.trans ((congrArg Prestack.underlyingPullback
      (operationFibreIso_hom_operationPrestackMap (G := CategoryOfElements.π F) rfl _
        (existsUnique_factor_of_leftFibrations hL) _
        (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F)) rfl rfl hV hM
        (isPullback_localChains k H X) (isPullback_elementChains F) pullback.condition ρ)).trans
          (Prestack.underlyingPullback_comp _ _))
  have h₃ := ((Category.assoc _ _ _).trans (congrArg (colourSheaf hV Y r ≫ ·) e)).trans
    (Category.assoc _ _ _).symm
  exact (h₃ ▸ h₁).trans h₂

include hH in
/-- **The restriction to the Grassmannian is seen on the framed chains.** -/
theorem nonempty_grassmannianToFramed_iso [InnerFibration (sheafFamily.proj
      (elementOperation (startFrames k H X)) (elementAlgebras (startFrames k H X)))] {n : ℕ}
    (x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} n))) : SSet.{u + 1}) _⦋0⦌)
    (hx : x.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))) :
    Nonempty ((hoPullback (grassmannianToFramed hL)).obj (hoObj ((elementCrystal hL
        (startFrames k H X) (FactorisationOperad.single (heckeColour.{u} n)) (0 : Fin 1)).app _
          ((fibreMap (sheafFamily.pullback (framedSpace k H X).hom rfl rfl)
            (sheafFamily.pullback_proj _ _ _) (nerveEquiv.symm _)).app _ x))) ≅
      hoObj (grassmannianRestriction x.1 hx)) := by
  obtain ⟨i⟩ := nonempty_grassmannianRestriction_iso hL hH x hx
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} n)))
  have := (Prestack.isStableCategory_qcoh (framedFibre hL (colourIdentity
    (FactorisationOperad.single (heckeColour.{u} n)) (0 : Fin 1))).deRham).quasicategory
  obtain ⟨j⟩ := (areNaturallyEquivalent_fibreMap_elementCrystal hL hH (startFrames k H X)
    (FactorisationOperad.single (heckeColour.{u} n)) (0 : Fin 1)).nonempty_iso_hoFunctor
  have e := CategoryTheory.Functor.congr_obj (hoPullback_comp (grassmannianToFramed hL)
    (elementForget hL (startFrames k H X) (FactorisationOperation.identity (heckeColour.{u} n))))
      (hoObj ((colourCrystal hL hH (FactorisationOperad.single (heckeColour.{u} n))
        (0 : Fin 1)).app _ x))
  exact ⟨(hoPullback (grassmannianToFramed hL)).mapIso (j.app (hoObj x)) ≪≫ eqToIso e ≪≫ i.symm⟩

end SatakeTheory

end
