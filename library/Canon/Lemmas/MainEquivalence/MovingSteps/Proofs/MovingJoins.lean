import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.RunLineTransport
import Canon.Lemmas.MainEquivalence.MovingSteps.Proofs.LabelledChains
import Canon.Lemmas.MainEquivalence.MovingSteps.Proofs.MovingPoints

/-!
# Two steps that meet, joined in both orders

Two colours with one label each are joined at different labels, in both orders.  There are chains
over both joins with one output, where the relative determinant of the first colour has a trivial
class in one order and one that is not trivial in the other.  They come from two steps at a fixed
and a moving point of a curve.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions and results

* `SatakeTheory.MainEquivalence.localTransportComp`: transports of chains compose.
* `SatakeTheory.MainEquivalence.exists_movingJoins`: the chains over both joins.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad HopfAlgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack SSet
open LanglandsTheory.Hecke (forgetObj pairTransformation transportCompIso map_transportCompIso_hom)
open LanglandsTheory (exists_isHomLift_of_leftFibrations existsUnique_factor_of_leftFibrations)
open SatakeTheory.LocalHecke (localFibre localTransport)
open SatakeTheory.SpacedSteps

namespace SatakeTheory.MainEquivalence

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Transports of chains compose. -/
def localTransportComp {ρ σ τ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ) (g : σ ⟶ τ) :
    (localTransport hL f).comp (localTransport hL g) ≅ localTransport hL (f ≫ g) :=
  BasedNatIso.mkNatIso (transportCompIso _ (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) f g) fun a => IsHomLift.of_fac' _ _ _
      (BasedFunctor.w_obj ((localTransport hL f).comp (localTransport hL g)) a)
      (BasedFunctor.w_obj (localTransport hL (f ≫ g)) a)
      ((map_transportCompIso_hom _ (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) f g a).trans (by simp))

/-- Chains with one image along composites of operations. -/
theorem nonempty_localTransport_comp {ρ₀ ρ₁ σ₀ σ₁ υ : FactorisationOperation.{u + 1}}
    {f₀ : ρ₀ ⟶ σ₀} {f₁ : ρ₁ ⟶ σ₁} {g₀ : σ₀ ⟶ υ} {g₁ : σ₁ ⟶ υ} {h₀ : ρ₀ ⟶ υ} {h₁ : ρ₁ ⟶ υ}
    (e₀ : f₀ ≫ g₀ = h₀) (e₁ : f₁ ≫ g₁ = h₁) {Z : ClassicalPrestack k}
    {F₀ : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ₀).toBasedCategory}
    {F₁ : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ₁).toBasedCategory}
    (t : F₀.comp (localTransport hL h₀) ⟶ F₁.comp (localTransport hL h₁)) :
    Nonempty ((F₀.comp (localTransport hL f₀)).comp (localTransport hL g₀) ⟶
      (F₁.comp (localTransport hL f₁)).comp (localTransport hL g₁)) := by
  subst e₀ e₁
  exact ⟨BasedCategory.whiskerLeft F₀ (localTransportComp hL f₀ g₀).hom ≫ t ≫
    BasedCategory.whiskerLeft F₁ (localTransportComp hL f₁ g₁).inv⟩

end

attribute [local instance] DivisionRing.toRatAlgebra RK1.preadditive_hoSheaves
  RK1.hasShift_hoSheaves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  (T : BorelTorus k H Λ) (l : Λ →+ ℤ)
  (hl : ∃ χ, FDComod.weightSpace T.torus (adjointComodule k H) χ ≠ ⊥ ∧ l χ ≠ 0)
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
  {c : unitSheaf (linePrestack k).deRham ⟶
    (LanglandsSpectral.hoPullback (toPoint (linePrestack k).deRham)).obj L}
  (hc : c ≠ 0)

include hl i hc in
/-- **The joins of a fixed and a moving step** over one output. -/
theorem exists_joinedPoints :
    ∃ (Z : ClassicalPrestack k)
      (F : ∀ i, Z.toBasedCategory ⥤ᵇ (localFibre hL (partAt (join i) (0 : Fin 1))).toBasedCategory)
      (_ : (F 0).comp (localTransport hL (joinToTwo 0)) ⟶
        (F 1).comp (localTransport hL (joinToTwo 1))),
      ((rootedRunLine hL hH (firstStep 0)).pullback (F 0)).lineClass c = 0 ∧
        ((rootedRunLine hL hH (firstStep 1)).pullback (F 1)).lineClass c ≠ 0 ∧
        ∀ z : Z.obj, ∃ (K R : CommAlgCat.{u} k) (_ : IsDomain R) (_ : Algebra.Smooth k R)
          (p : ChartedPoint K X) (τ : Fin 2 → (K ⟶ R)) (hτ : IsPair p.value τ) (y : Z.obj)
          (_ : y ⟶ z), ∀ i, ((F i).obj y).1.chain = (joinAt hτ i).chain p T l := by
  obtain ⟨P⟩ := nonempty_pointCharts X
  obtain ⟨G, Z, F, h₀, h₁, hF⟩ := P.exists_points T l hH hL hl i hc
  have hp {Y Z W V : ClassicalPrestack k} (M : StackLine V)
      (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (F : Z.toBasedCategory ⥤ᵇ W.toBasedCategory)
      (F' : W.toBasedCategory ⥤ᵇ V.toBasedCategory) :
      ((M.pullback F').pullback (G.comp F)).lineClass c =
        (M.pullback (G.comp (F.comp F'))).lineClass c :=
    StackLine.lineClass_eq_of_iso c (StackLine.pullbackCompIso M (G.comp F) F')
  refine ⟨Z, fun i => match i with
    | 0 => F.comp (fiberProductFst _ _)
    | 1 => F.comp (fiberProductSnd _ _),
    BasedCategory.whiskerLeft F (pairTransformation _ _), ?_, ?_, fun z => ?_⟩
  · exact (hp (chainRunLine hH (firstStep 0)) F (fiberProductFst _ _) (localForget hL _)).trans h₀
  · exact fun e => h₁ ((hp (chainRunLine hH (firstStep 1)) F (fiberProductSnd _ _)
      (localForget hL _)).symm.trans e)
  · have key (j : Fin 2) {x : (joinPairs hL).obj} (h : x = JoinedGenerators.point hH hL (G j)) :
        ((fiberProductFst _ _).obj x).1.chain =
          (joinAt (P.isPair_places j) 0).chain (P.chart j) T l ∧
        ((fiberProductSnd _ _).obj x).1.chain =
          (joinAt (P.isPair_places j) 1).chain (P.chart j) T l := by
      subst h
      exact ⟨rfl, rfl⟩
    obtain ⟨y, f, h⟩ := hF z
    obtain ⟨j, h⟩ : ∃ j, F.obj y = JoinedGenerators.point hH hL (G j) := h.elim (⟨0, ·⟩) (⟨1, ·⟩)
    exact ⟨P.ring j, P.ring j, (P.isChart j).isDomain, (P.isChart j).smooth, P.chart j, P.places j,
      P.isPair_places j, y, f, fun i => match i with
        | 0 => (key j h).1
        | 1 => (key j h).2⟩

include hl i hc in
/-- **Two steps that meet, joined in both orders**: over one output the first of them has a trivial
line in one order and one that is not trivial in the other. -/
theorem exists_movingJoins :
    ∃ (Z : ClassicalPrestack k)
      (F : ∀ o, Z.toBasedCategory ⥤ᵇ (localFibre hL (labelledJoin o)).toBasedCategory)
      (_ : (F (Equiv.refl _)).comp (localTransport hL (joinOutput _)) ⟶
        (F (Equiv.swap 0 1)).comp (localTransport hL (joinOutput _))),
      ((firstLine hL hH _).pullback (F (Equiv.refl _))).lineClass c = 0 ∧
        ((firstLine hL hH _).pullback (F (Equiv.swap 0 1))).lineClass c ≠ 0 ∧
        ∀ z : Z.obj, ∃ (K R : CommAlgCat.{u} k) (_ : IsDomain R) (_ : Algebra.Smooth k R)
          (p : ChartedPoint K X) (τ : Fin 2 → (K ⟶ R)) (hτ : IsPair p.value τ)
          (y : Z.obj) (_ : y ⟶ z), ∀ o, Nonempty
            (forgetObj ((F o).obj y) ≅ ⟨(labelledJoinAt hτ o).chain p T l, rfl⟩) := by
  obtain ⟨Z, F, h, h₀, h₁, hF⟩ := exists_joinedPoints hL hH T l hl i hc
  choose f hf hD hC using exists_joinToLabelled (Λ := Λ) hL
  have e (o : Equiv.Perm (Fin 2)) : ((firstLine hL hH o).pullback ((F (o 0)).comp
      (localTransport hL (f o)))).lineClass c =
        ((rootedRunLine hL hH (firstStep (o 0))).pullback (F (o 0))).lineClass c :=
    (StackLine.lineClass_eq_of_iso c (StackLine.pullbackCompIso (firstLine hL hH o) (F (o 0))
      (localTransport hL (f o)))).symm.trans
        ((StackLine.lineClass_pullback c (F (o 0)) _).trans ((congrArg _
          (lineClass_rootedRunLine hL hH c (hD o))).trans
            (StackLine.lineClass_pullback c (F (o 0)) _).symm))
  obtain ⟨t⟩ := nonempty_localTransport_comp hL (hf (Equiv.refl _)) (hf (Equiv.swap 0 1)) h
  exact ⟨Z, fun o => (F (o 0)).comp (localTransport hL (f o)), t, (e (Equiv.refl _)).trans h₀,
    (e (Equiv.swap 0 1)).trans_ne h₁, fun z =>
      have ⟨K, R, hR, hR', p, τ, hτ, y, m, hy⟩ := hF z
      ⟨K, R, hR, hR', p, τ, hτ, y, m, fun o => hC o hτ T l _ (hy (o 0))⟩⟩

end SatakeTheory.MainEquivalence

end
