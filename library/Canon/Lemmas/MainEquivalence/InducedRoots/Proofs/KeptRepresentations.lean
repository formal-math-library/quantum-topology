import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnReadings
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AloneReadings
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedSquares
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationReadings

/-!
# Readings of representations alone at colours that are kept

A strongly cocartesian arrow of representations keeps some of its colours.  There its readings are
isomorphisms, since the chains over the operation are those over its end.

## Main results

* `SatakeTheory.MainEquivalence.isIso_read_alone`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.HeckeSteps (IsKeptColour)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (z : RepresentationsAlone hχ S)

include hH

/-- **Readings at colours that are kept are isomorphisms.** -/
theorem isIso_read_alone {ρ : HeckeOperation.{u}}
    {A B : BaseChange PlainOperator.colours (indexFunctor (representationFamily.proj X BG))}
    (a : A ⟶ B) (ha : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (PlainOperator.colours.map a.base) a.total)
    {i : Fin A.base.points.index.card} {j : Fin B.base.points.index.card}
    (hj : IsKeptColour a.base j) (v : ρ ⟶ Operation.identity A.base.operator (Fin.castAdd _ i))
    (w : ρ ⟶ Operation.identity B.base.operator (Fin.castAdd _ j))
    (f : RootTuple.single v ⟶ RootTuple.single w)
    (e : (BaseChange.toBase PlainOperator.colours (indexFunctor (representationFamily.proj X BG)) ⋙
      PlainOperator.toHecke).IsHomLift ((RootTuple.operator ρ).map f) a) :
    IsIso (((z.readings (satakeReadings hS hG hL hA hlift hfac hF)).read ρ).map (⟨f, a, e⟩ :
      (⟨RootTuple.single v, A, rfl⟩ : BaseChange _ _) ⟶ ⟨RootTuple.single w, B, rfl⟩)) := by
  have hV := keepsLifts_satakeValues hχ hS hG hL hA
  have ho {x U} (hx : (indexFunctor (plainProj (satakeFamily.proj hχ S)) ⋙
      PlainOperator.toHecke).obj x = U) : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj
        ((satakeValues hχ S).obj x) = U := by
    have := hV.isHomLift_of_comp (IsHomLift.id hx)
    exact IsHomLift.domain_eq _ (𝟙 U) ((satakeValues hχ S).map (𝟙 x))
  refine z.isIso_read (satakeReadings hS hG hL hA hlift hfac hF)
    (isColouring_satakeFamily hχ hS hG hL hA) (fun {S' T g j} hj {x y φ} hφ hx hy e => ?_)
    (fun {ρ T j} w {x y φ} hφ hx hy e => isIso_read_satakeReadings hS hG hL hA hF
      (Y := RootTuple.single w) (fun s => ⟨j, (PartTuple.position_mem_ofSet s).symm⟩) hφ hx hy e)
    a ha hj v w f e
  let σ : HeckeOperation.{u} := operationAt (PlainOperator.toHecke.map g) (Fin.castAdd _ j)
  have hk : HeckeSteps.IsKeptPosition (PlainOperator.toHecke.map g) σ.root :=
    (HeckeSteps.isKeptPosition_castAdd (Y := T.operator) g j).2 hj
  have h := (readsUniversally_ownReadings hG hA hH (ρ := σ)
    (hV.isStronglyCocartesian hφ)).isStronglyCocartesian (isEquivalence_pullImaged _
      (objectsCorrespond_of_reductive hH χ hχ hG (PlainOperator.toHecke.map g) σ.root
        (fun d hd => Option.some_injective _ ((congrFun (positionMap_id _ _) d).symm.trans hd) ▸ hk)
        (toOutput σ.hom σ.root) rfl rfl)) (ho hx) (ho hy) (hV.isHomLift_of_comp e)
  obtain ⟨a₀, ha₀, -⟩ := id hj
  have := RootTuple.isIso_part_operation (σ := σ) (i := Fin.castAdd _ a₀) fun l =>
    (HeckeActionOperad.positionsMap_eq_castAdd (PlainOperator.toHecke.map g) l j).trans
      ⟨fun ⟨a', h₁, h₂⟩ => h₁.symm.trans (congrArg _ ((ha₀ a').1 h₂)),
        fun h => ⟨a₀, h.symm, (ha₀ a₀).2 rfl⟩⟩
  have h' := @Functor.IsStronglyCocartesian.isIso_of_base_isIso _ _ _ _ _ _ _ _ _ _ _ h this
  exact (NatIso.isIso_map_iff (eqToIso (homotopyReading_imagedMap (hlift := hlift) (hfac := hfac)
    (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hF σ hA
    (globalAutomorphicFamily χ hχ).ι rfl)) _).1 (@Functor.map_isIso _ _ _ _ _ _ (mapHo _) _ h')

end SatakeTheory.MainEquivalence
