import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.MainEquivalence.Families.ChainPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleParts
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdlePoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleReadings
import Canon.Lemmas.MainEquivalence.SlotReadings.CommonSlots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# Half-twisted sheaves, read on bundles with points

Let an operator of Hecke actions have no Hecke colours, and let its labels be among `n` labels.  A
bundle with a root and `n` points of the curve has chains over all operations between such
operators: those without modifications.  So the sheaves on the automorphic spaces of these operators
are read as tuples of crystals on bundles with points, naturally in the labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BaseSlots`: these operators.
* `SatakeTheory.MainEquivalence.BaseSlots.points`: the points of the automorphic spaces.
* `SatakeTheory.MainEquivalence.bundleReading`: the reading.
* `SatakeTheory.MainEquivalence.relabelSheaves_bundleReading`: it is natural in the labels.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
open SatakeTheory.ModuleFibre
open Simplicial
open LanglandsStatement.HeckeActionOperad (slotMap slotLabel slotMap_of_positionsMap)

namespace SatakeTheory.MainEquivalence

/-- Operators of Hecke actions without Hecke colours, with labels in `ι`. -/
@[reducible] def BaseSlots (ι : Type) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun x : CommonSlots.{u + 1} ι =>
    ∀ a, (x.operator.points.colour a).isHecke = false

namespace BaseSlots

variable {ι κ : Type}

variable (ι) in
/-- The labels are forgotten. -/
@[reducible] def forget : BaseSlots.{u} ι ⥤ HeckeActionOperad.{u + 1} :=
  ObjectProperty.ι _ ⋙ CommonSlots.forget ι

/-- The functor of a map of labels. -/
@[reducible] def relabel (φ : ι → κ) : BaseSlots.{u} ι ⥤ BaseSlots.{u} κ :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommonSlots.relabel φ) fun x => x.property

/-- The operations between operators with labels in `ι`. -/
@[reducible] def Operations (ι : Type) : Type (u + 1) :=
  InfinityCat.Operation (forget.{u} ι ⋙ HeckeActionOperad.toFinPtd)

/-- The output of an operation. -/
@[reducible] def output (ρ : Operations.{u} ι) : HeckeActionOperad.Slot ρ.tgt.obj.operator :=
  ρ.tgt.obj.operator.slot ρ.root

theorem isIdlePart (ρ : Operations.{u} ι) :
    IsIdlePart ((forget ι).map ρ.hom) (output ρ) := by
  rcases output ρ with a | i | _
  · exact ⟨ρ.tgt.property a, ρ.tgt.obj.cluster (.colour a)⟩
  · trivial
  · exact Set.eq_empty_of_forall_notMem fun a ha =>
      Bool.false_ne_true ((ρ.src.property a).symm.trans ha.2)

variable {ρ ρ' : Operations.{u} ι}

/-- A map of operations, with the kinds of the outputs. -/
@[simps]
def operationMap (o : ρ ⟶ ρ') : slotOperation ((forget ι).map ρ.hom) (output ρ) ⟶
    slotOperation ((forget ι).map ρ'.hom) (output ρ') where
  pre := (forget ι).map o.pre
  post := (forget ι).map o.post
  fac := ((InfinityCat.Operation.along (forget ι) HeckeActionOperad.toFinPtd).map o).fac
  map_root := (congrArg (InfinityCat.positionMap HeckeActionOperad.toFinPtd ((forget ι).map o.post))
    (slotPosition_slot ρ'.root)).trans (o.map_root.trans (congrArg some
      (slotPosition_slot ρ.root).symm))

theorem mark_outputLabel (o : ρ ⟶ ρ') (i) :
    ρ.tgt.obj.mark (output ρ) (outputLabel (operationMap o) i) = ρ'.tgt.obj.mark (output ρ') i :=
  o.post.hom.2 _ _ _ i

section Tuples

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (L : StackLine (bunStack X (hopfGroup k H)))
  (n : ℕ)

/-- **The parts of the operations** of bundles with roots and `n` points. -/
def parts : Operations.{u} (Fin n) × (rootedTuples L n).obj ⥤ IdlePart L where
  obj z := ⟨_, _, (forget _).map z.1.hom, output z.1, isIdlePart z.1, z.2.fst, fun a =>
    testHom (eqToHom z.2.base_eq) ≫ z.2.snd.2 ⟨z.1.tgt.obj.mark (output z.1) a⟩⟩
  map {z z'} f := ⟨operationMap f.1, f.2.fst, fun a => by
    have h₁ : eqToHom z.2.base_eq ≫ f.2.fst.point.map = f.2.snd.val ≫ eqToHom z'.2.base_eq :=
      map_fst_eq f.2
    have h₂ (b) : z'.2.snd.2 b = testHom f.2.snd.val ≫ z.2.snd.2 b := (congrFun f.2.snd.2 _).symm
    refine (congrArg (_ ≫ ·) ((h₂ _).trans (congrArg (fun b => testHom f.2.snd.val ≫ z.2.snd.2 ⟨b⟩)
      (mark_outputLabel f.1 a).symm))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact (PuncturedDiscData.testHom_comp _ _).symm.trans
      ((congrArg testHom h₁.symm).trans (PuncturedDiscData.testHom_comp _ _))⟩
  map_id z := IdlePart.Hom.ext rfl rfl
  map_comp f g := IdlePart.Hom.ext rfl rfl

end Tuples

section Chains

/-- A map over a map of operations is over the same one with other names for the outputs. -/
theorem isHomLift_of_root_eq {A C : Type*} [Category* A] [Category* C]
    {p : C ⥤ HeckeOperation.{u} × A} {Y T Y' T' : HeckeActionOperad.{u + 1}} {f : Y ⟶ T}
    {f' : Y' ⟶ T'} {r s} (hr : r = s) {r' s'} (hr' : r' = s')
    {o : (⟨Y, T, f, r⟩ : HeckeOperation.{u}) ⟶ ⟨Y', T', f', r'⟩}
    {o' : (⟨Y, T, f, s⟩ : HeckeOperation.{u}) ⟶ ⟨Y', T', f', s'⟩} (h₁ : o.pre = o'.pre)
    (h₂ : o.post = o'.post) {R S : A} {φ : R ⟶ S} {a b : C} {m : a ⟶ b}
    (h : p.IsHomLift (Prod.mkHom o φ) m) : p.IsHomLift (Prod.mkHom o' φ) m := by
  subst hr hr'
  obtain rfl : o = o' := InfinityCat.Operation.Hom.ext h₁ h₂
  exact h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- **The chains over the operations** of bundles with roots and `n` points. -/
@[reducible] def chains : Operations.{u} (Fin n) × (rootedTuples L n).obj ⥤ HeckeChain χ hχ :=
  parts L n ⋙ IdlePart.chains hH χ hχ

theorem isHomLift_chains_map {z z' : Operations.{u} (Fin n) × (rootedTuples L n).obj}
    (f : z ⟶ z') : (HeckeChain.toBase χ hχ).IsHomLift (((InfinityCat.Operation.along
      (forget (Fin n)) HeckeActionOperad.toFinPtd).prod (rootedTuples L n).p).map f)
        ((chains hH χ hχ n).map f) :=
  isHomLift_of_root_eq (slotPosition_slot z.1.root) (slotPosition_slot z'.1.root) rfl rfl
    (IdlePart.isHomLift_chains_map hH χ hχ ((parts L n).map f))

/-- They lie over the operations and the algebras. -/
theorem chains_comp : chains hH χ hχ n ⋙ HeckeChain.toBase χ hχ = (InfinityCat.Operation.along
    (forget (Fin n)) HeckeActionOperad.toFinPtd).prod (rootedTuples L n).p := by
  have h (z : Operations.{u} (Fin n) × (rootedTuples L n).obj) :=
    isHomLift_chains_map hH χ hχ n (𝟙 z)
  refine CategoryTheory.Functor.ext (fun z => ?_) fun z z' f => ?_
  · have := h z
    exact IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (((InfinityCat.Operation.along
      (forget (Fin n)) HeckeActionOperad.toFinPtd).prod (rootedTuples L n).p).map (𝟙 z))
        ((chains hH χ hχ n).map (𝟙 z))
  · have := isHomLift_chains_map hH χ hχ n f
    exact IsHomLift.fac' (HeckeChain.toBase χ hχ) (((InfinityCat.Operation.along (forget (Fin n))
      HeckeActionOperad.toFinPtd).prod (rootedTuples L n).p).map f) ((chains hH χ hχ n).map f)

/-- **The points of the automorphic spaces.** -/
@[reducible] def points := chainPoints (isPullback_globalChains χ hχ) (chains_comp hH χ hχ n)

variable {m n}

/-- Operations with labels, at other labels. -/
@[reducible]
def relabelOperations (q : Fin m → Fin n) : Operations.{u} (Fin m) ⥤ Operations.{u} (Fin n) :=
  InfinityCat.Operation.along (relabel q) (forget (Fin n) ⋙ HeckeActionOperad.toFinPtd)

/-- **The points are natural in the labels.** -/
theorem relabel_points (q : Fin m → Fin n) :
    nerveMap (relabelOperations q) ▷ _ ≫ points hH χ hχ n =
      _ ◁ relabelPoints L q ≫ points hH χ hχ m := by
  have h := map_chainPoints (isPullback_globalChains χ hχ) (chains_comp hH χ hχ n)
    (relabelOperations q) (BasedFunctor.id _)
      (congrArg ((relabelOperations q).prod (𝟭 (rootedTuples L n).obj) ⋙ ·) (chains_comp hH χ hχ n))
        rfl rfl
  have h' := map_chainPoints (isPullback_globalChains χ hχ) (chains_comp hH χ hχ m) (𝟭 _)
    (ModuleFibre.relabel L fun i => ULift.up (q i.down))
      (congrArg ((relabelOperations q).prod (𝟭 (rootedTuples L n).obj) ⋙ ·) (chains_comp hH χ hχ n))
        rfl rfl
  exact h.trans h'.symm

end Chains

end BaseSlots

section Reading

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- **Sheaves on automorphic spaces, read on bundles with points.** -/
def bundleReading :
    pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) (globalProjection χ hχ) ⟶
      constantFamily (Prestack.dgPoints.algebra (rootedTuples L n).deRham) (moduleFamilyProj k) :=
  familyReading (moduleFamilyProj k) (BaseSlots.points hH χ hχ n)
    (chainPoints_operation _ (BaseSlots.chains_comp hH χ hχ n))
      (chainPoints_algebra _ (BaseSlots.chains_comp hH χ hχ n))

/-- Sheaves over operators with labels, at other labels. -/
@[reducible] def relabelSheaves {m n : ℕ} (q : Fin m → Fin n) :
    pullback (nerveMap (BaseSlots.forget.{u} (Fin m))) (globalProjection χ hχ) ⟶
      pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) (globalProjection χ hχ) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (BaseSlots.relabel q)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

variable {n}

/-- **The readings are natural in the labels.** -/
theorem relabelSheaves_bundleReading {m : ℕ} (q : Fin m → Fin n) :
    relabelSheaves χ hχ q ≫ bundleReading hH χ hχ n =
      bundleReading hH χ hχ m ≫ constantFamily.pullback _ (moduleFamilyProj k) (relabelPoints L q)
        (relabelPoints_algebra L q) :=
  familyReading_square _ _ (BaseSlots.relabel q) _ _ _ _ (BaseSlots.relabel_points hH χ hχ q)

/-- **Arrows to modules with universal values** are read as coCartesian arrows. -/
theorem isCoCartesianEdge_bundleReading (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {e : (pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) (globalProjection χ hχ)) _⦋1⦌}
    (he : IsUniversalGlobalEdge χ hχ ((pullback.snd _ (globalProjection χ hχ)).app _ e))
    {c d : BaseSlots.{u} (Fin n)} {f : c ⟶ d}
    (hf : (pullback.fst (nerveMap (BaseSlots.forget.{u} (Fin n))) (globalProjection χ hχ)).app _ e =
      ComposableArrows.mk₁ f)
    (hd : ∀ r, r = ModuleOperation.modulePosition d.obj.operator) :
    IsCoCartesianEdge (constantFamily.proj _ (moduleFamilyProj k))
      ((bundleReading hH χ hχ n).app _ e) :=
  isCoCartesianEdge_span_of_isIdle hG _ (Prestack.leftFibrations_dgPointsAlgebra _) _ _ _ he hf
    (Set.eq_empty_of_forall_notMem fun a ha => Bool.false_ne_true ((c.property a).symm.trans ha.2))
      hd

end Reading

end SatakeTheory.MainEquivalence
