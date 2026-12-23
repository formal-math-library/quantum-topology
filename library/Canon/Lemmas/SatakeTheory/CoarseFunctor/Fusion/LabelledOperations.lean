import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections

/-!
# Operations with labels

Let the labels of the output of an operation of the factorisation operad form one cluster and be
mapped to the labels of a power of the curve.  A point of the power then gives a tuple at the
operation, naturally in the operation and in the labels.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.LabelledOperation`: the operations with labels.
* `SatakeTheory.CoarseFunctor.LabelledOperation.tuples`: the tuples, with
  `LabelledOperation.tuples_relabel` and `LabelledOperation.tuples_whole`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
open LanglandsTheory.RanTuples

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- An operation whose output has one cluster, with a map of its labels to `n + 1` labels. -/
structure LabelledOperation (n : ℕ) : Type (u + 1) where
  /-- The operation. -/
  operation : FactorisationOperation.{u + 1}
  /-- The labels of its output, in the given ones. -/
  label : FactorisationOperation.Label operation → Fin (n + 1)
  cluster : ∀ i j, (FactorisationOperation.colour operation).cluster i j

namespace LabelledOperation

/-- Maps of operations that keep the labels. -/
instance (n : ℕ) : Category (LabelledOperation.{u} n) where
  Hom a b := {f : a.operation ⟶ b.operation //
    ∀ i, a.label (FactorisationOperation.labelMap f i) = b.label i}
  id a := ⟨𝟙 _, fun _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => (congrArg _ (FactorisationOperad.Hom.comp_label g.1.post f.1.post
    g.1.map_root f.1.map_root i)).trans ((f.2 _).trans (g.2 i))⟩

/-- The operation. -/
@[simps]
def forget (n : ℕ) : LabelledOperation.{u} n ⥤ FactorisationOperation.{u + 1} where
  obj a := a.operation
  map f := f.1

variable {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1))

/-- Labels followed by a map of labels. -/
@[simps]
def relabel : LabelledOperation.{u} m ⥤ LabelledOperation n where
  obj a := ⟨a.operation, φ ∘ a.label, a.cluster⟩
  map f := ⟨f.1, fun i => congrArg φ (f.2 i)⟩

/-- The identity operation of a colour, with its own labels. -/
abbrev whole (n : ℕ) : LabelledOperation.{u} n :=
  ⟨wholeOperation n, id, fun _ _ => trivial⟩

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n)

/-- The points of a tuple at the labels of an operation. -/
def tupleAt : LabelledOperation.{u} n × (tupleFunctor X (Labels.{u} n)).Elements ⥤
    (operationTupleFunctor X).Elements where
  obj p := ⟨(p.1.operation, p.2.1), ⟨⟨fun i => p.2.2.down ⟨p.1.label i⟩,
    fun i j h => (h (p.1.cluster i j)).elim⟩⟩⟩
  map {p p'} f := ⟨(f.1.1, f.2.1), congrArg ULift.up (Subtype.ext (funext fun i =>
    (congrArg (fun j => (algSpec (CommRingCat.of k)).map f.2.1.op ≫ p.2.2.down ⟨j⟩)
      (f.1.2 i)).trans (congrFun (congrArg ULift.down f.2.2) _)))⟩

/-- The chains of the tuples at the labels. -/
abbrev tupleChains : nerve (LabelledOperation.{u} n) ⊗ (tuplesDeRham X (Labels.{u} n)).points ⟶
    nerve (operationTupleFunctor X).Elements :=
  nerve (LabelledOperation n) ◁ pullback.snd _ _ ≫
    { app _ := ↾fun x => x.1.prod' x.2 } ≫ nerveMap (tupleAt n X)

/-- **The tuples at the labels** of chains of operations. -/
def tuples : nerve (LabelledOperation.{u} n) ⊗ (tuplesDeRham X (Labels.{u} n)).points ⟶
    (operationTuples X).left :=
  pullback.lift (nerveMap (forget n) ⊗ₘ (tuplesDeRham X (Labels n)).proj) (tupleChains n X)
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun c => Functor.prod' (z.1 ⋙ forget n) c) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := animatedAlgebras.reducedPiZero k)
          (g := nerveMap (CategoryOfElements.π (tupleFunctor X (Labels n))))) d) z.2)))

/-- They keep the operations and the algebras. -/
theorem tuples_hom : tuples n X ≫ (operationTuples X).hom =
    nerveMap (forget n) ⊗ₘ (tuplesDeRham X (Labels n)).proj :=
  pullback.lift_fst _ _ _

/-- Their chains. -/
theorem tuples_chains : tuples n X ≫ pullback.snd reducedChains
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) = tupleChains n X :=
  pullback.lift_snd _ _ _

/-- **They are natural in the labels.** -/
theorem tuples_relabel : nerveMap (relabel φ) ▷ _ ≫ tuples n X =
    nerve (LabelledOperation m) ◁ Prestack.Hom.points
      (tuplesDiagonal X fun i : Labels m => ULift.up (φ i.down)) ≫ tuples m X := by
  let δ := tuplesDiagonal X fun i : Labels m => ULift.up (φ i.down)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuples_hom n X)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tuples_hom m X))).symm))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
      rfl
    · simp
  · have h : Prestack.Hom.points δ ≫ pullback.snd _ _ = _ := elementsOverMap_snd _ _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuples_chains n X)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tuples_chains m X))).symm))
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((whiskerLeft_comp _ _ _).symm.trans (congrArg (_ ◁ ·) h)))).symm
    rfl

/-- **At the identity operation of a colour** they are the tuples of the power. -/
theorem tuples_whole : lift (SSet.const (nerveEquiv.symm (whole n))) (𝟙 _) ≫ tuples n X =
    powerSection X n := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuples_hom n X)).trans (Eq.trans ?_
      (isPullback_powerSection X n).w.symm))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
      rfl
    · simp
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuples_chains n X)).trans (Eq.trans ?_
      (pullback.lift_snd _ _ _).symm))
    rfl

end LabelledOperation

end SatakeTheory.CoarseFunctor
