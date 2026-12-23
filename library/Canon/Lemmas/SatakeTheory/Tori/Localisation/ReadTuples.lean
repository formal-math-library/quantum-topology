import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedRan
import Canon.Lemmas.SatakeTheory.Tori.Fibres.LabelledTuples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OutputReading

/-!
# Tuples over operations read in functors of points

Let a functor of points on algebras receive the tuples over the operations of a category, naturally
in the operations and the algebras.  Then a family of tuples over these operations has a family of
points of the de Rham prestack of the functor.  For example, when the outputs have marked labels
that restriction keeps, a tuple has the tuple of its marks, and when restriction keeps all labels,
also its set of entries with these marks.

## Main definitions

* `SatakeTheory.readDeRham`: the points of the de Rham prestack.
* `SatakeTheory.OutputMarks`: marked labels of the outputs of operations.
* `SatakeTheory.markedTuple`, `SatakeTheory.markedSubset`: the tuple of marks, and the set of entries
  with the marks.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  CartesianMonoidalCategory LanglandsStatement
open LanglandsTheory.SpectralFibration (tupleChains)
open LanglandsSpectral (tupleMarks lowerElements)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : Type (u + 1)}
  [Category.{0} C] {T : C ⥤ HeckeOperation.{u}} {F F' : CommAlgCat.{u} k ⥤ Type u}
  {K M : SSet.{u + 1}}

variable (C) in
/-- A functor of points on algebras, over a category. -/
abbrev pointsOver (F : CommAlgCat.{u} k ⥤ Type u) : C × CommAlgCat.{u} k ⥤ Type (u + 1) :=
  CategoryTheory.Prod.snd _ _ ⋙ F ⋙ uliftFunctor.{u + 1}

variable (α : operationOver k T ⋙ heckeTupleFunctor X ⟶ pointsOver C F)

/-- The points of tuples, as elements. -/
def readElements : (operationOver k T ⋙ heckeTupleFunctor X).Elements ⥤ F.Elements where
  obj a := ⟨a.1.2, (α.app a.1 a.2).down⟩
  map {a b} f := ⟨f.1.2, (congrArg ULift.down (NatTrans.naturality_apply α f.1 a.2)).symm.trans
    (congrArg (fun x => (α.app b.1 x).down) f.2)⟩

variable {c : K ⟶ nerve C} {q : K ⟶ (heckeTuples X).left}
  (h : c ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _)

/-- The elements lie over the reduced rings of the tuples. -/
theorem readElements_π : (OutputReading.elements h ≫ nerveMap (readElements α)) ≫
      (ClassicalPrestack.ofFunctor F).pointsProjection =
    (q ≫ heckeTuples.toAlgebras X) ≫ animatedAlgebras.reducedPiZero k := by
  have h₁ : nerveMap (readElements α) ≫ (ClassicalPrestack.ofFunctor F).pointsProjection =
      nerveMap (CategoryOfElements.π (operationOver k T ⋙ heckeTupleFunctor X)) ≫
        nerveMap (CategoryTheory.Prod.snd C (CommAlgCat.{u} k)) := rfl
  have h₂ : reducedChainsOver k ≫ nerveMap (CategoryTheory.Prod.snd C (CommAlgCat.{u} k)) =
      snd _ _ ≫ animatedAlgebras.reducedPiZero k :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  refine (Category.assoc _ _ _).trans ((congrArg (OutputReading.elements h ≫ ·) h₁).trans ?_)
  rw [← Category.assoc, OutputReading.elements_π, Category.assoc, h₂, lift_snd_assoc]

/-- **The points of the de Rham prestack** that a family of tuples has. -/
def readDeRham : K ⟶ ((functorDeRham k).obj F).points :=
  (isPullback_fibreProduct _ _).lift (OutputReading.elements h ≫ nerveMap (readElements α))
    (q ≫ heckeTuples.toAlgebras X) (readElements_π α h)

/-- Their algebras are those of the tuples. -/
theorem readDeRham_proj : readDeRham α h ≫ ((functorDeRham k).obj F).proj =
    q ≫ heckeTuples.toAlgebras X :=
  IsPullback.lift_snd _ _ _ _

/-- The elements over reduced rings of the points of a de Rham prestack. -/
abbrev deRhamElements (F : CommAlgCat.{u} k ⥤ Type u) :
    ((functorDeRham k).obj F).points ⟶ nerve F.Elements :=
  (DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _

/-- The elements of the points. -/
theorem readDeRham_elements : readDeRham α h ≫ deRhamElements F =
    OutputReading.elements h ≫ nerveMap (readElements α) :=
  IsPullback.lift_fst _ _ _ _

/-- Families of points of a de Rham prestack of a functor are determined by their elements at
vertices. -/
theorem deRham_hom_ext {f g : K ⟶ ((functorDeRham k).obj F).points}
    (h : f ≫ ((functorDeRham k).obj F).proj = g ≫ ((functorDeRham k).obj F).proj)
    (hv : ∀ v : K _⦋0⦌, nerveEquiv ((f ≫ deRhamElements F).app _ v) =
      nerveEquiv ((g ≫ deRhamElements F).app _ v)) : f = g :=
  (Prestack.isDiscreteLeftFibration_functorDeRham F).hom_ext h fun v => Subtype.ext (Prod.ext
    (nerveEquiv.injective (hv v)) (by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v))

/-- The points are natural in the family. -/
theorem comp_readDeRham (d : M ⟶ K)
    (h' : (d ≫ c) ≫ nerveMap T = (d ≫ q) ≫ (heckeTuples X).hom ≫ fst _ _) :
    d ≫ readDeRham α h = readDeRham α h' := by
  have e : d ≫ OutputReading.elements h = OutputReading.elements h' := by
    refine (isPullback_nerveMap_elements_precomp (operationOver k T)
      (heckeTupleFunctor X)).hom_ext ?_ ?_
    · rw [OutputReading.elements_precomp, Category.assoc, OutputReading.elements_precomp,
        Category.assoc]
    · rw [OutputReading.elements_π, Category.assoc, OutputReading.elements_π, comp_lift_assoc,
        Category.assoc]
  refine (isPullback_fibreProduct _ _).hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (readDeRham_elements α h)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (readElements α)) e).trans
        (readDeRham_elements α h').symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (readDeRham_proj α h)).trans
      ((Category.assoc _ _ _).symm.trans (readDeRham_proj α h').symm))

/-- The elements are natural in the functor of points. -/
theorem deRhamElements_map (β : F ⟶ F') :
    Prestack.Hom.points ((functorDeRham k).map β) ≫ deRhamElements F' =
      deRhamElements F ≫ nerveMap (CategoryOfElements.map β) :=
  rfl

/-- The points are natural in the functor of points. -/
theorem readDeRham_map (β : F ⟶ F') :
    readDeRham α h ≫ Prestack.Hom.points ((functorDeRham k).map β) =
      readDeRham (α ≫ Functor.whiskerLeft _ (Functor.whiskerRight β uliftFunctor.{u + 1})) h := by
  refine deRham_hom_ext ?_ fun v => ?_
  · rw [Category.assoc, Prestack.Hom.points_proj, readDeRham_proj, readDeRham_proj]
  · rw [Category.assoc, deRhamElements_map, ← Category.assoc, readDeRham_elements,
      readDeRham_elements]
    rfl

/-- Marked labels of the outputs of operations, which restriction keeps. -/
structure OutputMarks (T : C ⥤ HeckeOperation.{u}) (ι : Type u) where
  /-- The marked labels. -/
  mark (c : C) : ι → Fin (outputSlot (T.obj c)).labels
  outputSlotLabel_mark {c c' : C} (f : c ⟶ c') (i : ι) :
    outputSlotLabel (T.map f) (mark c' i) = mark c i

/-- The outputs of operations have labels, and restriction keeps all of them. -/
structure KeepsAllLabels (T : C ⥤ HeckeOperation.{u}) : Prop where
  /-- There are labels. -/
  nonempty (c : C) : Nonempty (Fin (outputSlot (T.obj c)).labels)
  /-- All labels are kept. -/
  surjective {c c' : C} (f : c ⟶ c') : Function.Surjective (outputSlotLabel (T.map f))

variable (X) {ι : Type u} (m : OutputMarks T ι)

/-- The marks of a tuple. -/
def readMarks : operationOver k T ⋙ heckeTupleFunctor X ⟶
    pointsOver C (marks (Prestack.algebraPoints X) ι) where
  app p := ↾fun x => ⟨fun i => x.down.1 (m.mark p.1 i)⟩
  naturality p p' f := by
    ext x
    refine congrArg ULift.up (funext fun i => ?_)
    exact congrArg (fun l => (algSpec (CommRingCat.of k)).map f.2.op ≫ x.down.1 l)
      (m.outputSlotLabel_mark f.1 i)

/-- The set of entries of a tuple with its marks. -/
def readSubsets (hT : KeepsAllLabels T) : operationOver k T ⋙ heckeTupleFunctor X ⟶
    pointsOver C (subsetsWithMarks (Prestack.algebraPoints X) ι).toFunctor where
  app p := ↾fun x => ⟨⟨(⟨Set.range x.down.1, Set.finite_range _,
    @Set.range_nonempty _ _ (hT.nonempty p.1) _⟩, fun i => x.down.1 (m.mark p.1 i)), by
      rintro _ ⟨i, rfl⟩
      exact Set.mem_range_self _⟩⟩
  naturality p p' f := by
    ext x
    refine congrArg ULift.up (Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun i => ?_)))
    · exact ((hT.surjective f.1).range_comp
        (fun l => (algSpec (CommRingCat.of k)).map f.2.op ≫ x.down.1 l)).trans (Set.range_comp _ _)
    · exact congrArg (fun l => (algSpec (CommRingCat.of k)).map f.2.op ≫ x.down.1 l)
        (m.outputSlotLabel_mark f.1 i)

variable {X}

/-- **The tuple of marks** of a family of tuples. -/
def markedTuple : K ⟶ (tuplesDeRham X ι).points :=
  readDeRham (readMarks X m) h ≫ Prestack.Hom.points (tuplesMarks X ι).inv

/-- Its algebras are those of the tuples. -/
theorem markedTuple_proj :
    markedTuple h m ≫ (tuplesDeRham X ι).proj = q ≫ heckeTuples.toAlgebras X := by
  rw [markedTuple, Category.assoc, Prestack.Hom.points_proj, readDeRham_proj]

/-- It is natural in the family. -/
theorem comp_markedTuple (d : M ⟶ K)
    (h' : (d ≫ c) ≫ nerveMap T = (d ≫ q) ≫ (heckeTuples X).hom ≫ fst _ _) :
    d ≫ markedTuple h m = markedTuple h' m := by
  rw [markedTuple, ← Category.assoc, comp_readDeRham _ h d h', markedTuple]

variable (hT : KeepsAllLabels T)

/-- **The set of entries with the marks** of a family of tuples. -/
def markedSubset : K ⟶ (markedRan X ι).points :=
  readDeRham (readSubsets X m hT) h

/-- Its algebras are those of the tuples. -/
theorem markedSubset_proj :
    markedSubset h m hT ≫ (markedRan X ι).proj = q ≫ heckeTuples.toAlgebras X :=
  readDeRham_proj _ _

/-- It is natural in the family. -/
theorem comp_markedSubset (d : M ⟶ K)
    (h' : (d ≫ c) ≫ nerveMap T = (d ≫ q) ≫ (heckeTuples X).hom ≫ fst _ _) :
    d ≫ markedSubset h m hT = markedSubset h' m hT :=
  comp_readDeRham _ h d h'

/-- The marks are the marks of the tuples. -/
theorem markedSubset_tuple :
    markedSubset h m hT ≫ Prestack.Hom.points (markedRan.tuple X ι) = markedTuple h m := by
  refine (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Prestack.Hom.points (tuplesMarks X ι).inv) ?_)
  exact readDeRham_map _ _ _

section Value

variable {κ : Type u} {c₀ : C} (hρ : ∀ i j, (outputSlot (T.obj c₀)).SameCluster i j)
  (e : Fin (outputSlot (T.obj c₀)).labels → κ) {τ : K ⟶ (tuplesDeRham X κ).points}

variable (X κ) in
/-- The elements of tuples of points of the curve. -/
theorem tuplesMarks_elements : Prestack.Hom.points (tuplesMarks X κ).hom ≫ deRhamElements _ =
    pullback.snd _ _ ≫ nerveMap (lowerElements (tupleMarks X κ).hom) :=
  IsPullback.lift_fst _ _ _ _

/-- **Tuples of points of the curve, read over one operation**, have the points given by them. -/
theorem readDeRham_labelledTuples (hc : c = SSet.const (nerveEquiv.symm c₀))
    (hq : q = τ ≫ labelledTuples X hρ e) (β : marks (Prestack.algebraPoints X) κ ⟶ F)
    (hβ : ∀ R x, β.app R x =
      (α.app (c₀, R) ⟨⟨fun i => x (e i), fun i j h => (h (hρ i j)).elim⟩⟩).down) :
    readDeRham α h =
      τ ≫ Prestack.Hom.points ((tuplesMarks X κ).hom ≫ (functorDeRham k).map β) := by
  refine deRham_hom_ext ?_ fun v => ?_
  · rw [readDeRham_proj, Category.assoc, Prestack.Hom.points_proj, hq, Category.assoc,
      labelledTuples_toAlgebras]
  obtain ⟨y, hy⟩ : ∃ y, nerveEquiv ((τ ≫ pullback.snd _ _).app _ v) = y := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, nerveEquiv ((OutputReading.elements h).app _ v) = a := ⟨_, rfl⟩
  have h₁ : a.1.1 = c₀ :=
    (congrArg (fun a => a.1.1) ha).symm.trans ((congrArg
      (fun f : K ⟶ nerve (C × CommAlgCat.{u} k) => (nerveEquiv (f.app _ v)).1)
        (OutputReading.elements_π h)).trans
          (congrArg (fun f : K ⟶ nerve C => nerveEquiv (f.app _ v)) hc))
  have e₂ : OutputReading.elements h ≫
      nerveMap (Functor.Elements.precomp (operationOver k T) (heckeTupleFunctor X)) =
        (τ ≫ pullback.snd _ _) ≫ nerveMap (labelledTupleFunctor X hρ e) := by
    rw [OutputReading.elements_precomp, hq, Category.assoc, labelledTuples_chains]
    exact (Category.assoc _ _ _).symm
  have h₂ : (Functor.Elements.precomp (operationOver k T) (heckeTupleFunctor X)).obj a =
      (labelledTupleFunctor X hρ e).obj y := by
    rw [← ha, ← hy]
    exact congrArg (fun f : K ⟶ nerve (heckeTupleFunctor X).Elements => nerveEquiv (f.app _ v)) e₂
  have key : (readElements α).obj a = ⟨y.1, β.app _ y.2.down⟩ := by
    obtain ⟨⟨c', R⟩, x⟩ := a
    obtain ⟨S, ⟨z⟩⟩ := y
    obtain rfl : c' = c₀ := h₁
    obtain rfl : R = S := congrArg (fun e : (heckeTupleFunctor X).Elements => e.1.2) h₂
    exact congrArg (Sigma.mk R) ((congrArg (fun x => (α.app (c', R) x).down)
      (eq_of_heq (Sigma.mk.inj h₂).2)).trans (hβ R z).symm)
  refine (congrArg (fun f : K ⟶ nerve F.Elements => nerveEquiv (f.app _ v))
    (readDeRham_elements α h)).trans ((congrArg (readElements α).obj ha).trans (key.trans ?_))
  subst hy
  have e₃ : Prestack.Hom.points ((tuplesMarks X κ).hom ≫ (functorDeRham k).map β) ≫
      deRhamElements F = pullback.snd _ _ ≫ nerveMap (lowerElements
        (tupleMarks X κ).hom ⋙ CategoryOfElements.map β) :=
    congrArg (· ≫ nerveMap (CategoryOfElements.map β)) (tuplesMarks_elements X κ)
  exact (congrArg (fun f : K ⟶ nerve F.Elements => nerveEquiv (f.app _ v))
    (congrArg (τ ≫ ·) e₃)).symm

variable (X) in
/-- Diagonals of tuples, as marks. -/
theorem tuplesDiagonal_tuplesMarks (u : ι → κ) :
    tuplesDiagonal X u ≫ (tuplesMarks X ι).hom = (tuplesMarks X κ).hom ≫
      (functorDeRham k).map { app _ := ↾fun x => x ∘ u } :=
  ObjectProperty.hom_ext _ (LanglandsSpectral.elementsToDeRham_naturality (tupleMarks X κ).hom
    (tupleMarks X ι).hom (tupleDiagonal X u) _ rfl)

/-- **The marks of tuples of points of the curve** over one operation. -/
theorem markedTuple_labelledTuples (hc : c = SSet.const (nerveEquiv.symm c₀))
    (hq : q = τ ≫ labelledTuples X hρ e) :
    markedTuple h m = τ ≫ Prestack.Hom.points (tuplesDiagonal X (e ∘ m.mark c₀)) := by
  refine (congrArg (· ≫ Prestack.Hom.points (tuplesMarks X ι).inv)
    (readDeRham_labelledTuples _ h hρ e hc hq { app _ := ↾fun x => x ∘ e ∘ m.mark c₀ }
      fun _ _ => rfl)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (τ ≫ ·) ?_)
  exact congrArg Prestack.Hom.points
    ((Iso.comp_inv_eq _).2 (tuplesDiagonal_tuplesMarks X (e ∘ m.mark c₀)).symm)

/-- **The set of entries with marks of tuples of points of the curve** over one operation. -/
theorem markedSubset_labelledTuples [Finite κ] [Nonempty κ] (he : Function.Surjective e)
    (hc : c = SSet.const (nerveEquiv.symm c₀)) (hq : q = τ ≫ labelledTuples X hρ e) :
    markedSubset h m hT = τ ≫ Prestack.Hom.points (tupleMarked X (e ∘ m.mark c₀)) :=
  readDeRham_labelledTuples _ h hρ e hc hq (marksRange X (e ∘ m.mark c₀)) fun _ x =>
    Subtype.ext (Prod.ext (Subtype.ext (he.range_comp x).symm) rfl)

end Value

end SatakeTheory

end
