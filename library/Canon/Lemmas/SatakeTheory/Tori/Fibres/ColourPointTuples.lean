import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ChainTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColourTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.PointTuples

/-!
# The tuples of points of chains on discs at a colour with one cluster

At a colour with one cluster of labels the tuples of the dg points of the automorphic spaces are
those of their chains on discs, read in the family of tuples over the operations of colours.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.keptPointsAt_tuplePoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration
open LanglandsSpectral (operationPoints)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {n : ℕ} {b : Bool}

/-- The labels of an operation over a colour with one cluster. -/
abbrev oneColourLabel {ρ : FactorisationOperation.{u + 1}} (hρ : ρ = oneOperation n b) :
    FactorisationOperation.Label ρ ≃ ULift.{u} (Fin (n + 1)) :=
  (finCongr (congrArg (fun ρ => (FactorisationOperation.colour ρ).size + 1) hρ)).trans
    Equiv.ulift.symm

/-- A tuple over such an operation that is given by a tuple of points of the curve. -/
theorem exists_points_eq {ρ : FactorisationOperation.{u + 1}} (hρ : ρ = oneOperation n b)
    {R : CommAlgCat.{u} k} {x : OperationTuple X (ρ, R)}
    {t : (tupleFunctor X (ULift.{u} (Fin (n + 1)))).Elements}
    (h : (oneColourTupleFunctor X n b).obj t = ⟨(ρ, R), ⟨x⟩⟩) :
    ∃ y : ULift.{u} (Fin (n + 1)) → (testScheme R ⟶ X), t = ⟨R, ⟨y⟩⟩ ∧
      ∀ i, x.1 i = y (oneColourLabel hρ i) := by
  subst hρ
  obtain ⟨R', ⟨y⟩⟩ := t
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain rfl : R' = R := congrArg Prod.snd h₁
  exact ⟨y, rfl, fun i => congrArg (fun z => z.down.1 i) (eq_of_heq h₂).symm⟩

variable [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {κ : ColourOperation.{u + 1}}
  (hκ : κ.kept = oneOperation n b) (hρ : ∀ i j, (outputSlot κ.whole').SameCluster i j)

/-- The labels of an operation with such a colour as output. -/
abbrev oneColourLabels : Fin (outputSlot κ.whole').labels ≃ ULift.{u} (Fin (n + 1)) :=
  κ.labelEquiv.trans (oneColourLabel hκ)

/-- The tuple of a chain on discs over such an operation. -/
theorem obj_chainTupleFunctor_of_colour (B : RootedColourChain.{u, u + 1} k H X)
    (hB : B.operation = κ) {t : (tupleFunctor X (ULift.{u} (Fin (n + 1)))).Elements}
    (h : (oneColourTupleFunctor X n b).obj t =
      (ChainPoint.toTuples X (hopfGroup k H)).obj B.point.chain) :
    (chainTupleFunctor χ hχ).obj (.right (.inl B)) =
      (labelledTupleFunctor X hρ (oneColourLabels hκ)).obj t := by
  obtain ⟨τ, ⟨c, r⟩, e⟩ := B
  obtain ⟨op, R, x, hx, s, r₀, r₁, r₂⟩ := c
  obtain rfl : τ = κ := hB
  dsimp only at e
  subst e
  obtain ⟨y, rfl, hy⟩ := exists_points_eq (ρ := τ.kept) hκ (x := ⟨x, hx⟩) h
  exact congrArg (Sigma.mk _) (congrArg ULift.up (Subtype.ext (funext fun i => hy _)))

/-- The tuples of the chains on discs. -/
theorem keptColour_tupleChains :
    globalAutomorphicPoints.keptColour χ hχ ≫ automorphicTuples χ hχ ≫ tupleChains X =
      keptColourChains k H X ≫ nerveMap ((CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) ⋙
        chainTupleFunctor χ hχ) := by
  rw [tupleChains, automorphicTuples_chains]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (chainTupleFunctor χ hχ))
    (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))

/-- The tuple of a chain on discs over a colour with one cluster is the one of its point. -/
theorem keptColour_tupleChains_app {x : (pullback (nerveMap
      (ColourOperation.toFactorisation.{u + 1})) (automorphicPoints.toOperation k H X)) _⦋0⦌}
    (hx : (pullback.fst _ _ : _ ⟶ nerve ColourOperation.{u + 1}).app _ x = nerveEquiv.symm κ)
    {y : (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).points _⦋0⦌}
    (hy : (oneColourTuples X n b).app _ y = (automorphicPoints.toTuples k H X).app _
      ((pullback.snd _ _ : _ ⟶ (automorphicPoints k H X).left).app _ x)) :
    (globalAutomorphicPoints.keptColour χ hχ ≫ automorphicTuples χ hχ ≫ tupleChains X).app _ x =
      (labelledTuples X hρ (oneColourLabels hκ) ≫ tupleChains X).app _ y := by
  rw [keptColour_tupleChains, tupleChains, labelledTuples_chains]
  let p := pullback.snd (reducedChains (k := k))
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))
  have h₁ : oneColourTuples X n b ≫ p =
      pullback.snd _ _ ≫ nerveMap (oneColourTupleFunctor X n b) := pullback.lift_snd _ _ _
  have h₂ : automorphicPoints.toTuples k H X ≫ p = automorphicPoints.toChains k H X ≫
      nerveMap (RootedChainPoint.toChain k H X ⋙ ChainPoint.toTuples X (hopfGroup k H)) :=
    pullback.lift_snd _ _ _
  refine ComposableArrows.ext₀ (obj_chainTupleFunctor_of_colour hκ hρ
    (((keptColourChains k H X).app _ x : ComposableArrows _ 0).obj 0)
    (congrArg (fun z : ComposableArrows _ 0 => z.obj 0) hx) ?_)
  exact congrArg (fun z : ComposableArrows _ 0 => z.obj 0)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) y).symm.trans
      ((congrArg (p.app _) hy).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌))
        ((pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
          (automorphicPoints.toOperation k H X)).app _ x))))

/-- **At a colour with one cluster the tuples of the automorphic spaces are those of the chains on
discs.** -/
theorem keptPointsAt_tuplePoint
    {q : operationPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) κ.kept ⟶
      Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1))))}
    (hq : (q ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫ oneColourTuples X n b =
      (pullback.snd _ _ ≫ pullback.fst _ _) ≫ automorphicPoints.toTuples k H X)
    (hq' : q ≫ Prestack.dgPoints.algebra _ = pullback.snd _ _ ≫ pullback.snd _ _) :
    keptPointsAt HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) κ ≫
      tuplePoint (automorphicDgTuples_operations χ hχ) (automorphicDgTuples_toAlgebras χ hχ) hρ
        (oneColourLabels hκ) = q := by
  let l : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) ⟶
      pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hl : (toKeptPoints _ κ ≫ l) ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm κ) :=
    (Category.assoc _ _ _).trans ((congrArg (toKeptPoints _ κ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (SSet.comp_const _ _)))
  have hl' : (toKeptPoints _ κ ≫ l) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (toKeptPoints _ κ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd_assoc _ _ _ _))
  have hK : keptPointsAt HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) κ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      (toKeptPoints _ κ ≫ l) ≫ globalAutomorphicPoints.keptColour χ hχ :=
    (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (toKeptPoints _ κ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _).symm))
  have h := congrArg (· ≫ automorphicTuples χ hχ ≫ tupleChains X) hK
  simp only [Category.assoc] at h
  refine comp_tuplePoint_eq _ _ hρ _ ((keptPointsAt_base _ _ _ (pullback.lift_snd _ _ _) κ).trans
    hq'.symm) fun v => ?_
  rw [Category.assoc, Category.assoc, Category.assoc, h, ← Category.assoc (toKeptPoints _ κ),
    NatTrans.comp_app_apply, Category.assoc (_ ≫ _), NatTrans.comp_app_apply (_ ≫ _)]
  exact keptColour_tupleChains_app hκ hρ (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) v)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hq _) v).trans
      (congrArg ((automorphicPoints.toTuples k H X).app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hl' _) v).symm))

end SatakeTheory

end
