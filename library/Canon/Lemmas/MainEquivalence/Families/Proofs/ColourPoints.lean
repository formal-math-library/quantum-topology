import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptChains
import Canon.Lemmas.MainEquivalence.Families.ColourPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleReading
import Canon.Lemmas.MainEquivalence.Families.TrivialModifications
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalReading
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Bundles with points at the operations between colours

A bundle with a root and `n + 1` points of the curve has points of the automorphic spaces over all
operations between operators without Hecke colours.  At the operations with a colour as output these
are the trivial chains on discs of the tuple of points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BaseSlots.colourPoints`: the trivial chains of the tuples.
* `SatakeTheory.MainEquivalence.BaseSlots.isKeptPoints_points`: the comparison.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (Slot algebraEmbedding algebraPart)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem whisker_tensorHom {C : Type*} [Category* C] [MonoidalCategory C]
    {S₀ S₁ S₂ T₀ T₁ T₂ T₃ : C} (f : S₀ ⟶ S₁) (g : T₀ ⟶ T₁) (a : S₁ ⟶ S₂) (b : T₁ ⟶ T₂)
    (c : T₂ ⟶ T₃) {e d} (he : f ≫ a = e) (hd : g ≫ b ≫ c = d) :
    (f ▷ _ ≫ _ ◁ g ≫ (a ⊗ₘ b)) ≫ _ ◁ c = e ⊗ₘ d := by
  subst he hd
  simp [MonoidalCategory.tensorHom_def, MonoidalCategory.whisker_exchange_assoc]

private theorem parameterChains_comp {k : Type u} [CommRing k] {P : ClassicalPrestack k}
    {I C C' : Type (u + 1)} [Category.{0} I] [Category.{u} C] [Category.{u} C']
    (Φ : I × P.obj ⥤ C) (F : C ⥤ C') :
    parameterChains (Φ ⋙ F) = parameterChains Φ ≫ nerveMap F := rfl

private theorem whiskerRight_parameterChains {k : Type u} [CommRing k] {P : ClassicalPrestack k}
    {I J C : Type (u + 1)} [Category.{0} I] [Category.{0} J] [Category.{u} C]
    (Γ : J ⥤ I) (Φ : I × P.obj ⥤ C) :
    nerveMap Γ ▷ _ ≫ parameterChains Φ = parameterChains (Γ.prod (𝟭 _) ⋙ Φ) := rfl

namespace BaseSlots

/-- The colours of an operator without Hecke colours. -/
@[reducible] def colours (ι : Type) : BaseSlots.{u} ι ⥤ CommonLabels.{u + 1} ι :=
  ObjectProperty.ι _ ⋙ CommonSlots.colours

/-- The operations between the colours of operators without Hecke colours. -/
@[reducible] def ColourOperations (ι : Type) : Type (u + 1) :=
  InfinityCat.Operation ((forget.{u} ι ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)

variable {ι : Type}

/-- They are operations of Hecke actions with a colour as output. -/
@[reducible] def colourOperations : ColourOperations.{u} ι ⥤ ColourOperation.{u + 1} :=
  keptOperation algebraEmbedding.{u + 1} (forget ι) ⋙ comapOperation algebraEmbedding (forget ι)

/-- They are operations between operators without Hecke colours. -/
@[reducible] def wholeOperations : ColourOperations.{u} ι ⥤ Operations.{u} ι :=
  keptOperation algebraEmbedding.{u + 1} (forget ι) ⋙
    KeptOperation.toWhole (algebraEmbedding.comap (forget ι))

/-- They are operations between colours with labels. -/
@[reducible] def labelledOperations : ColourOperations.{u} ι ⥤
    InfinityCat.Operation (CommonLabels.forget.{u + 1} ι ⋙ FactorisationOperad.toFinPtd) :=
  InfinityCat.Operation.along (colours ι) (CommonLabels.forget ι ⋙ FactorisationOperad.toFinPtd)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H)))

section Tuples

variable (n : ℕ)

/-- The tuples of bundles with points. -/
@[reducible]
def pointsOfBundle : (rootedTuples L (n + 1)).obj ⥤ (tupleFunctor X (Labels.{u} n)).Elements :=
  (ClassicalPrestack.fiberProductSnd _ _).toFunctor ⋙ liftedElements _

theorem dgPointsMap_tuplePart :
    Prestack.dgPointsMap (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)) ≫
      Prestack.dgPoints.point _ ≫ pullback.snd _ _ =
        dgChain (rootedTuples L (n + 1)) ≫ nerveMap (pointsOfBundle L n) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _)
    (Prestack.dgPointsMap_point _)).trans ((Category.assoc _ _ _).trans ?_))
  have h : Prestack.Hom.points (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)) ≫
      pullback.snd _ _ = _ := congrArg (Prestack.Hom.points (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.fiberProductSnd _ _)) ≫ ·) (stackTuples_chains X (Labels.{u} n))
  exact (congrArg (Prestack.dgPoints.point _ ≫ ·) h).trans rfl

end Tuples

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H) (n : ℕ)

/-- The trivial chains of the tuple of a bundle with points, at the operations between colours. -/
def tuplePoints : nerve (InfinityCat.Operation (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙
      FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints (rootedTuples L (n + 1)).deRham : SSet.{u + 1}) ⟶
      dgPointsOver (automorphicPoints.toAlgebras k H X) :=
  _ ◁ Prestack.dgPointsMap (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)) ≫
    crystalPoints X n ≫ dgPointsOverMap (trivialModifications X hH)
      (trivialModifications_toAlgebras X hH)

theorem tuplePoints_toOperation :
    tuplePoints L hH n ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
      fst _ _ ≫ nerveMap (InfinityCat.Operation.along _ FactorisationOperad.toFinPtd) := by
  have h : dgPointsOverMap (trivialModifications X hH) (trivialModifications_toAlgebras X hH) ≫
      pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
        pullback.fst _ _ ≫ operationTuples.toOperation X :=
    (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (trivialModifications_toOperation X hH)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h).trans (crystalPoints_toOperation X n)))).trans ?_)
  exact whiskerLeft_fst_assoc _ _ _

theorem tuplePoints_algebra : tuplePoints L hH n ≫ pullback.snd _ _ =
    snd _ _ ≫ Prestack.dgPoints.algebra (rootedTuples L (n + 1)).deRham := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (crystalPoints_algebra X n)))).trans ?_)
  exact (whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
    (Prestack.dgPointsMap_algebra _))

/-- **The trivial chains of the tuple** at the operations between operators without Hecke
colours. -/
@[reducible] def colourPoints : nerve (ColourOperations.{u} (Fin (n + 1))) ⊗
    (Prestack.dgPoints (rootedTuples L (n + 1)).deRham : SSet.{u + 1}) ⟶
      dgPointsOver (automorphicPoints.toAlgebras k H X) :=
  nerveMap labelledOperations ▷ _ ≫ tuplePoints L hH n

theorem colourPoints_toOperation :
    colourPoints L hH n ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
      fst _ _ ≫ nerveMap (InfinityCat.Operation.along (forget.{u} (Fin (n + 1)) ⋙ algebraPart)
        FactorisationOperad.toFinPtd) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuplePoints_toOperation L hH n)).trans
    (whiskerRight_fst_assoc _ _ _))

theorem colourPoints_algebra : colourPoints L hH n ≫ pullback.snd _ _ =
    snd _ _ ≫ Prestack.dgPoints.algebra (rootedTuples L (n + 1)).deRham :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuplePoints_algebra L hH n)).trans
    (whiskerRight_snd_assoc _ _ _))

/-- The tuple of a bundle with points at the labels of an operation. -/
@[reducible] def tuplesAt : ColourOperations.{u} (Fin (n + 1)) × (rootedTuples L (n + 1)).obj ⥤
    (operationTupleFunctor X).Elements :=
  (labelledOperations ⋙ CommonLabels.toOperation n).prod (pointsOfBundle L n) ⋙
    LabelledOperation.tupleAt n X

/-- Their chains. -/
theorem colourPoints_chains :
    colourPoints L hH n ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X =
      parameterChains (tuplesAt L n ⋙ trivialChains X hH) := by
  have h₁ : dgPointsOverMap (trivialModifications X hH) (trivialModifications_toAlgebras X hH) ≫
      pullback.fst _ _ ≫ automorphicPoints.toChains k H X =
        pullback.fst _ _ ≫ pullback.snd _ _ ≫ nerveMap (trivialChains X hH) :=
    (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))
  have h₂ : crystalPoints X n ≫ pullback.fst _ _ ≫ pullback.snd reducedChains
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) =
        (nerveMap (CommonLabels.toOperation n) ⊗ₘ Prestack.dgPoints.point _) ≫
          LabelledOperation.tupleChains n X :=
    (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (LabelledOperation.tuples_chains n X)))
  have h₃ : (nerveMap (labelledOperations.{u} (ι := Fin (n + 1))) ▷ _ ≫
      _ ◁ Prestack.dgPointsMap (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)) ≫
        (nerveMap (CommonLabels.toOperation n) ⊗ₘ Prestack.dgPoints.point _)) ≫
          nerve (LabelledOperation.{u} n) ◁ pullback.snd _ _ =
      nerveMap (labelledOperations ⋙ CommonLabels.toOperation n) ⊗ₘ
        (dgChain (rootedTuples L (n + 1)) ≫ nerveMap (pointsOfBundle L n)) :=
    whisker_tensorHom _ _ _ _ _ rfl (dgPointsMap_tuplePart L n)
  have key : ∀ {S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ : SSet.{u + 1}} (a : S₀ ⟶ S₁) (b : S₁ ⟶ S₂) (c : S₂ ⟶ S₃)
      (s : S₃ ⟶ S₄) (q : S₄ ⟶ S₅) (r : S₅ ⟶ S₆) (t : S₆ ⟶ S₇),
      a ≫ b ≫ c ≫ (s ≫ q ≫ r) ≫ t = ((a ≫ b ≫ c) ≫ s) ≫ q ≫ r ≫ t := by
    intros
    simp only [Category.assoc]
  let q : nerve (LabelledOperation.{u} n) ⊗ nerve (tupleFunctor X (Labels.{u} n)).Elements ⟶
    nerve (LabelledOperation.{u} n × (tupleFunctor X (Labels.{u} n)).Elements) :=
      { app _ := ↾fun x => x.1.prod' x.2 }
  refine Eq.trans ?_ ((key _ _ _ _ q _ _).trans ((congrArg (· ≫ q ≫
    nerveMap (LabelledOperation.tupleAt n X) ≫ nerveMap (trivialChains X hH)) h₃).trans
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)))))
  exact ((congrArg (crystalPoints X n ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ nerveMap (trivialChains X hH)) h₂).trans
      (Category.assoc _ _ _))

/-- **The trivial chain on discs** of a bundle with points, at an operation between colours. -/
def discChains : ColourOperations.{u} (Fin (n + 1)) × (rootedTuples L (n + 1)).obj ⥤
    RootedColourChain.{u, u + 1} k H X where
  obj z := ⟨colourOperations.obj z.1, (trivialChains X hH).obj ((tuplesAt L n).obj z), rfl⟩
  map f := ⟨colourOperations.map f.1, (trivialChains X hH).map ((tuplesAt L n).map f),
    (Category.id_comp _).trans (Category.comp_id _)⟩
  map_id z := RootedColourChain.Hom.ext' (colourOperations.map_id _)
    ((tuplesAt L n ⋙ trivialChains X hH).map_id z)
  map_comp f g := RootedColourChain.Hom.ext' (colourOperations.map_comp _ _)
    ((tuplesAt L n ⋙ trivialChains X hH).map_comp f g)

variable {L} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

section Objects

/-- The chain of a part whose output is a base colour. -/
theorem chain_eq_right {S T : HeckeActionOperad.{u + 1}} {f : S ⟶ T} {P : SquareRootPoint L}
    (y : ∀ s : Slot T, Fin s.labels → (testScheme P.point.algebra ⟶ X)) {s : Slot T} {a}
    (e : s = .colour a) (h : IsIdlePart f s) (h' : IsIdlePart f (.colour a)) :
    IdlePart.chain hH χ hχ ⟨S, T, f, s, h, P, y s⟩ = Collage.right (Sum.inl
      (IdlePart.colourPart hH ⟨S, T, f, a⟩ (R := P.point.algebra)
        ⟨y (.colour a), fun i j hij => (hij (h'.2 i j)).elim⟩)) := by
  subst e
  rfl

theorem colourPart_eq {τ : ColourOperation.{u + 1}} {R R' : CommAlgCat.{u} k} (e : R' = R)
    (x : OperationTuple X (ColourOperation.toFactorisation.obj τ, R')) (h) :
    IdlePart.colourPart hH τ (R := R) ⟨fun i => testHom (eqToHom e) ≫ x.1 i, h⟩ =
      IdlePart.colourPart hH τ x := by
  subst e
  refine congrArg (IdlePart.colourPart hH τ) (Subtype.ext (funext fun i => ?_))
  exact (congrArg (· ≫ x.1 i) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)

end Objects

/-- The chains of bundles with points at operations between colours are on discs. -/
theorem chains_obj (z : ColourOperations.{u} (Fin (n + 1)) × (rootedTuples L (n + 1)).obj) :
    (chains hH χ hχ (n + 1)).obj (wholeOperations.obj z.1, z.2) =
      (colourChainInclusion χ hχ).obj ((discChains L hH n).obj z) := by
  have e : output (wholeOperations.obj z.1) = .colour z.1.root :=
    slot_slotPosition (.colour z.1.root)
  have h : IsIdlePart ((forget _).map z.1.hom) (.colour z.1.root) :=
    e ▸ isIdlePart (wholeOperations.obj z.1)
  refine (chain_eq_right hH χ hχ (fun s a => testHom (eqToHom z.2.base_eq) ≫
    z.2.snd.2 ⟨z.1.tgt.obj.mark s a⟩) e (isIdlePart (wholeOperations.obj z.1)) h).trans
      (congrArg (colourChainInclusion χ hχ).obj (Eq.trans ?_ (colourPart_eq hH
        (τ := colourOperations.obj z.1) z.2.base_eq ((tuplesAt L n).obj z).2.down
          fun i j hij => (hij (h.2 i j)).elim)))
  exact congrArg (IdlePart.colourPart hH (colourOperations.obj z.1))
    (Subtype.ext (funext fun i => rfl))

/-- **The chains at operations between colours.** -/
theorem chains_eq : wholeOperations.prod (𝟭 _) ⋙ chains hH χ hχ (n + 1) =
    discChains L hH n ⋙ colourChainInclusion χ hχ := by
  have key : ∀ {F G : ColourOperations.{u} (Fin (n + 1)) × (rootedTuples L (n + 1)).obj ⥤
      HeckeChain χ hχ} (_ : ∀ z, F.obj z = G.obj z)
      (_ : F ⋙ HeckeChain.toBase χ hχ = G ⋙ HeckeChain.toBase χ hχ)
      (_ : ∀ {z z'} {f g : F.obj z ⟶ F.obj z'}, (HeckeChain.toBase χ hχ).map f =
        (HeckeChain.toBase χ hχ).map g → f = g), F = G := fun ho hp hF =>
    CategoryTheory.Functor.ext ho fun z z' f => hF (by
      have h := CategoryTheory.Functor.congr_hom hp f
      simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
      exact h)
  refine key (chains_obj hH n χ hχ) ?_ fun {z z'} _ _ h => ?_
  · exact (congrArg (wholeOperations.prod (𝟭 _) ⋙ ·) (chains_comp hH χ hχ (n + 1))).trans
      (congrArg (wholeOperations ⋙ InfinityCat.Operation.along (forget _)
        HeckeActionOperad.toFinPtd).prod (ClassicalPrestack.fiberProductSnd
          (squareRootGerbe L).toFinal (pointsStack X (ULift.{u} (Fin (n + 1)))).toFinal).w.symm)
  · exact IdlePart.hom_ext hH χ hχ (congrArg (fun s => goesTo s (.module : Slot _))
      (slot_slotPosition (.colour z'.1.root))) h

/-- **The points at the operations with a colour as output** are the trivial chains of the
tuples. -/
theorem isKeptPoints_points : IsKeptPoints (κ := algebraEmbedding.{u + 1})
    (α := keptColourDgPoints χ hχ) (a := points hH χ hχ (n + 1))
      (colourPoints_toOperation L hH n) := by
  let w : nerve (ColourOperations.{u} (Fin (n + 1))) ⊗
      (Prestack.dgPoints (rootedTuples L (n + 1)).deRham : SSet.{u + 1}) ⟶ keptLocalPoints k H X :=
    pullback.lift (fst _ _ ≫ nerveMap colourOperations) (colourPoints L hH n) (by
      rw [colourPoints_toOperation, Category.assoc]
      exact congrArg (fst _ _ ≫ nerveMap ·) (keptOperation_toKept algebraEmbedding.{u + 1}
        (forget.{u} (Fin (n + 1)))))
  let v := nerveMap (wholeOperations.{u} (ι := Fin (n + 1))) ▷
    (Prestack.dgPoints (rootedTuples L (n + 1)).deRham : SSet.{u + 1}) ≫ points hH χ hχ (n + 1)
  have hw₁ : w ≫ keptLocalPoints.operation = fst _ _ ≫ nerveMap colourOperations :=
    pullback.lift_fst _ _ _
  have hw₂ : w ≫ keptLocalPoints.point = colourPoints L hH n := pullback.lift_snd _ _ _
  have hd : (w ≫ keptColourDgPoints χ hχ) ≫ pullback.snd _ _ = v ≫ pullback.snd _ _ := by
    refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) hw₂).trans
        ((colourPoints_algebra L hH n).trans ?_))))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_algebra _
      (chains_comp hH χ hχ (n + 1)))).trans (whiskerRight_snd_assoc _ _ _))).symm
  have ho : (w ≫ keptColourDgPoints χ hχ) ≫ globalOperations χ hχ = v ≫ globalOperations χ hχ := by
    have h : v ≫ globalOperations χ hχ = fst _ _ ≫ nerveMap wholeOperations ≫ nerveMap
        (InfinityCat.Operation.along (forget (Fin (n + 1))) HeckeActionOperad.toFinPtd) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_operation _
        (chains_comp hH χ hχ (n + 1)))).trans (whiskerRight_fst_assoc _ _ _))
    exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·)
      (keptColourDgPoints_operations χ hχ)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hw₁).trans ((Category.assoc _ _ _).trans h.symm))))
  have hc : (w ≫ keptColourDgPoints χ hχ) ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toChains χ hχ = v ≫ pullback.fst _ _ ≫
        globalAutomorphicPoints.toChains χ hχ := by
    have h : v ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ =
        parameterChains (discChains L hH n) ≫ nerveMap (colourChainInclusion χ hχ) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_chains _
        (chains_comp hH χ hχ (n + 1)))).trans ((whiskerRight_parameterChains _ _).trans
          ((congrArg parameterChains (chains_eq hH n χ hχ)).trans (parameterChains_comp _ _))))
    have key : ∀ {d : ℕ} {τ : ComposableArrows ColourOperation.{u + 1} d}
        {a : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) d}
        {G : ComposableArrows (RootedColourChain.{u, u + 1} k H X) d}
        (_ : τ = G ⋙ RootedColourChain.toOperation k H X)
        (_ : a = G ⋙ RootedColourChain.toPoint k H X) (h),
          RootedColourChain.ofChains τ a h = G := by
      rintro _ _ _ _ rfl rfl h
      rfl
    refine Eq.trans (SSet.hom_ext fun ⟨⟨d⟩⟩ => ConcreteCategory.hom_ext _ _ fun z => ?_) h.symm
    refine (toChains_keptColourDgPoints χ hχ (w.app _ z)).trans
      (congrArg (· ⋙ colourChainInclusion χ hχ) (key ?_ ?_
        (keptColourChains_compat k H X _ (keptPointsOverColours.app _ (w.app _ z)))))
    · exact (keptColourChains_toOperation (w.app _ z)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hw₁ _) z)
    · exact (keptColourChains_toPoint (w.app _ z)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((congrArg (· ≫ pullback.fst _ _ ≫
          automorphicPoints.toChains k H X) hw₂).trans (colourPoints_chains L hH n)) _) z)
  change w ≫ keptColourDgPoints χ hχ = v
  refine pullback.hom_ext ((isPullback_globalChains χ hχ).hom_ext ((Category.assoc _ _ _).trans
    (hc.trans (Category.assoc _ _ _).symm)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) hd
  · simpa only [Category.assoc, lift_fst] using ho
  · simp only [Category.assoc, lift_snd, pullback.condition]
    simpa only [Category.assoc] using congrArg (· ≫ toAnimated k) hd

end BaseSlots

end SatakeTheory.MainEquivalence
