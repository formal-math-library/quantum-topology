import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourTuples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointsWithoutSupport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RationalPoint
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarsAtPoint

/-!
# Scalars of sheaves restricted to a rational point

When the scalars of an operator are treated as base colours, the sheaves on these colours,
restricted to a rational point, are the scalars again.

## Main results

* `SatakeTheory.atRationalPoint_keepScalars`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (tupleChains)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {K : SSet.{u + 1}} {n : ℕ}

/-- All points of a tuple are the rational point. -/
def AtPoint (a : (heckeTupleFunctor X).Elements) : Prop :=
  ∀ i, a.2.down.1 i = pointOver x₀ a.1.2

variable {x₀} in
/-- Such a tuple is determined by its operation. -/
theorem AtPoint.ext {a a' : (heckeTupleFunctor X).Elements} (h : AtPoint x₀ a) (h' : AtPoint x₀ a')
    (e : a.1 = a'.1) : a = a' := by
  obtain ⟨p, ⟨x⟩⟩ := a
  obtain ⟨p', ⟨x'⟩⟩ := a'
  obtain rfl : p = p' := e
  obtain rfl : x = x' := Subtype.ext (funext fun i => (h i).trans (h' i).symm)
  rfl

variable {x₀} in
/-- A tuple with the points of one at the rational point is at the rational point. -/
theorem HasTuple.atPoint {a : (heckeTupleFunctor X).Elements}
    {b : (operationTupleFunctor X).Elements} (h : HasTuple a b)
    (hb : ∀ j, b.2.down.1 j = pointOver x₀ b.1.2) : AtPoint x₀ a := by
  obtain ⟨⟨ρ, R⟩, ⟨x⟩⟩ := a
  obtain ⟨⟨ρ', R'⟩, ⟨x'⟩⟩ := b
  obtain rfl : R = R' := h.algebra
  exact fun i => eq_of_heq ((h.point i (Fin.cast h.labels i) rfl).trans (heq_of_eq (hb _)))

section Part

variable {W : Prestack k} {τ : ComposableArrows HeckeActionOperad.{u + 1} n}
  {f g : K ⟶ partPoints (dgPointsToOperation X W) τ}
  (h₁ : f ≫ pullback.fst _ _ = g ≫ pullback.fst _ _)
  (h₂ : f ≫ pullback.snd _ _ ≫ pullback.snd _ _ = g ≫ pullback.snd _ _ ≫ pullback.snd _ _)

include h₁ h₂

/-- Points over the same parts with the same dg algebras have tuples over the same operations and
algebras. -/
lemma partPoints_tuples_hom :
    ((f ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom) ≫
        (heckeTuples X).hom =
      ((g ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom) ≫
        (heckeTuples X).hom := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have h : ∀ f : K ⟶ partPoints (dgPointsToOperation X W) τ, (((f ≫ pullback.snd _ _ ≫
        pullback.fst _ _) ≫ (localSystemPoints X W).hom) ≫ (heckeTuples X).hom) ≫ fst _ _ =
        f ≫ pullback.fst _ _ ≫ nerveMap (SubOperation.toOperation τ) := fun f => by
      rw [pullback.condition]
      simp only [Category.assoc]
      rfl
    rw [h, h, reassoc_of% h₁]
  · have h : ∀ f : K ⟶ partPoints (dgPointsToOperation X W) τ, (((f ≫ pullback.snd _ _ ≫
        pullback.fst _ _) ≫ (localSystemPoints X W).hom) ≫ (heckeTuples X).hom) ≫ snd _ _ =
        (f ≫ pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k := fun f => by
      simp only [Category.assoc]
      exact congrArg (fun t => f ≫ pullback.snd _ _ ≫ t) pullback.condition
    rw [h, h, h₂]

/-- Points over the same parts at the rational point, where no point of the curve counts, are
equal. -/
theorem partPoints_ext_of_atPoint
    (hf : ∀ v : K _⦋0⦌, AtPoint x₀ (nerveEquiv ((((f ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
      (localSystemPoints X W).hom) ≫ tupleChains X).app _ v)))
    (hg : ∀ v : K _⦋0⦌, AtPoint x₀ (nerveEquiv ((((g ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
      (localSystemPoints X W).hom) ≫ tupleChains X).app _ v)))
    (hs : ∀ v : K _⦋0⦌, SeesNothing (nerveEquiv ((((f ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
      (localSystemPoints X W).hom) ≫ tupleChains X).app _ v))) : f = g := by
  have h := tuples_ext_of_fst (partPoints_tuples_hom h₁ h₂) fun v => (hf v).ext (hg v)
  refine pullback.hom_ext h₁ (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc]
    exact (points_ext_of_seesNothing h.symm hs).symm
  · rw [Category.assoc, Category.assoc, h₂]

end Part

namespace ScalarReading

variable {Y : HeckeActionOperad.{u + 1}} {s : Slot Y} {i : Fin Y.scalars.card}

/-- A scalar is read in a base colour. -/
lemma slot_scalar (h : s = .scalar i) : (scalarReading.obj Y).slot s =
    .colour (Fin.natAdd Y.points.index.card i) := by
  subst h
  rfl

/-- Its label stands for the rational point. -/
lemma label_scalar (h : s = .scalar i) (l) : (scalarReading.obj Y).label s l = none := by
  subst h
  rfl

end ScalarReading

section Scalars

variable [CharZero k] (W : Prestack k) (σ : ComposableArrows HeckeActionOperad.{u + 1} n)

/-- The points over the scalars of a chain, among those over the chain whose scalars are base
colours: each scalar is a point over the chain, which is read in the other. -/
abbrev scalarsRead : partPoints (dgScalarsToOperation k) (σ ⋙ scalarPart) ⟶
    partPoints (dgPointsToOperation X W) ((σ ⋙ scalarReading) ⋙ RationalReading.source) :=
  partPoints.keep scalarEmbedding (spectralFamily.scalarColourPoints X W)
      (spectralFamily.scalarColourPoints_toOperation X W) σ ≫
    partPoints.span RationalReading.positions (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W)
      (σ ⋙ scalarReading)

/-- The same points: each scalar is a base colour at the rational point. -/
abbrev scalarsAsBase : partPoints (dgScalarsToOperation k) (σ ⋙ scalarPart) ⟶
    partPoints (dgPointsToOperation X W) ((σ ⋙ scalarReading) ⋙ RationalReading.source) :=
  partPoints.span BaseReading.positions (baseDGPoints x₀ W) (baseDGPoints_toOperation x₀ W)
      (σ ⋙ scalarBases) ≫
    partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
      (spectralFamily.colourPoints_toOperation X W)
      ((σ ⋙ scalarReading) ⋙ RationalReading.source)

/-- Both ways a scalar is the same position. -/
lemma keep_span_scalars :
    SubOperation.keep scalarEmbedding σ ⋙
        SubOperation.span RationalReading.positions (σ ⋙ scalarReading) =
      SubOperation.span BaseReading.positions (σ ⋙ scalarBases) ⋙
        SubOperation.keep algebraEmbedding ((σ ⋙ scalarReading) ⋙ RationalReading.source) := by
  refine CategoryTheory.Functor.ext (fun x => congrArg
    (SubOperation.mk x.first x.level x.last x.first_le x.le_last) ?_)
    fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  exact congrArg slotPosition
    (ScalarReading.slot_scalar ((slot_natAdd _).trans (Fin.lastCases_castSucc _)))

lemma scalarsRead_fst : scalarsRead x₀ W σ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap (SubOperation.keep scalarEmbedding σ ⋙
      SubOperation.span RationalReading.positions (σ ⋙ scalarReading)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (partPoints.span_fst _ _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (partPoints.keep_fst _ _ _ _)).trans
    (Category.assoc _ _ _))

lemma scalarsAsBase_fst : scalarsAsBase x₀ W σ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap (SubOperation.span BaseReading.positions (σ ⋙ scalarBases) ⋙
      SubOperation.keep algebraEmbedding ((σ ⋙ scalarReading) ⋙ RationalReading.source)) := by
  have h₁ : partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
        (spectralFamily.colourPoints_toOperation X W)
        ((σ ⋙ scalarReading) ⋙ RationalReading.source) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap (SubOperation.keep algebraEmbedding
        ((σ ⋙ scalarReading) ⋙ RationalReading.source)) := partPoints.keep_fst _ _ _ _
  have h₂ : partPoints.span BaseReading.positions (baseDGPoints x₀ W)
      (baseDGPoints_toOperation x₀ W) (σ ⋙ scalarBases) ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ nerveMap (SubOperation.span BaseReading.positions (σ ⋙ scalarBases)) :=
    partPoints.span_fst _ _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg (partPoints.span BaseReading.positions
    (baseDGPoints x₀ W) (baseDGPoints_toOperation x₀ W) (σ ⋙ scalarBases) ≫ ·) h₁).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))

/-- The points over the chain that is read. -/
abbrev scalarsToRead : partPoints (dgScalarsToOperation k) (σ ⋙ scalarPart) ⟶
    pullback (nerveMap ReadOperation.part.{u}) (dgPointsToOperation X W) :=
  partPoints.keep scalarEmbedding (spectralFamily.scalarColourPoints X W)
      (spectralFamily.scalarColourPoints_toOperation X W) σ ≫
    partPoints.toKept RationalReading.positions (σ ⋙ scalarReading)

lemma scalarsRead_snd : scalarsRead x₀ W σ ≫ pullback.snd _ _ =
    scalarsToRead W σ ≫ readDGPoints x₀ W :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (partPoints.span_snd _ _ _ _)).trans
    (Category.assoc _ _ _).symm)

/-- The operations with a scalar of a chain as output. -/
abbrev scalarOperations : SubOperation (𝟭 FinPtd.{u + 1}) (σ ⋙ scalarPart) ⥤ ReadOperation.{u} :=
  SubOperation.keep scalarEmbedding σ ⋙
    SubOperation.toKeptOperation RationalReading.positions (σ ⋙ scalarReading)

variable (X) in
/-- The operations of these points. -/
lemma scalarsToRead_fst :
    scalarsToRead W σ ≫ pullback.fst (nerveMap ReadOperation.part) (dgPointsToOperation X W) =
      pullback.fst _ _ ≫ nerveMap (scalarOperations σ) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (partPoints.keep_fst _ _ _ _)).trans
    (Category.assoc _ _ _))

/-- The output of such an operation is a scalar. -/
lemma outputSlot_scalarPart (z : SubOperation (𝟭 FinPtd.{u + 1}) (σ ⋙ scalarPart)) :
    outputSlot (ReadOperation.part.obj ((scalarOperations σ).obj z)) = .scalar z.root :=
  (slot_natAdd _).trans (Fin.lastCases_castSucc _)

/-- The tuples over the base colours at the rational point. -/
lemma scalarsRead_app (v : (partPoints (dgScalarsToOperation k) (σ ⋙ scalarPart)) _⦋0⦌) :
    AtPoint x₀ (nerveEquiv ((((scalarsRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
        (localSystemPoints X W).hom) ≫ tupleChains X).app _ v)) ∧
      SeesNothing (nerveEquiv ((((scalarsRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
        (localSystemPoints X W).hom) ≫ tupleChains X).app _ v)) := by
  obtain ⟨R, x, -, hx⟩ := exists_readDGPoints_app x₀ W (scalarsToRead W σ) v
  have hs : scalarsRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      scalarsToRead W σ ≫ readDGPoints x₀ W ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
      (scalarsRead_snd x₀ W σ)).trans (Category.assoc _ _ _))
  rw [hs, hx]
  have key : ∀ (κ : ReadOperation.{u}) (z : SubOperation (𝟭 FinPtd.{u + 1}) (σ ⋙ scalarPart))
      (_ : κ = (scalarOperations σ).obj z)
      (x : HeckeTuple X ((operationOver k ReadOperation.part).obj (κ, R))),
      AtPoint x₀ ⟨_, ⟨ReadOperation.reading.tuple x₀ (κ, R) x⟩⟩ ∧
        SeesNothing (X := X) ⟨_, ⟨ReadOperation.reading.tuple x₀ (κ, R) x⟩⟩ := by
    rintro _ z rfl x
    refine ⟨fun i => ?_, ?_⟩
    · exact congrArg (fun o => o.elim (pointOver x₀ R) x.1)
        (ScalarReading.label_scalar (outputSlot_scalarPart σ z) _)
    · have e := (ReadOperation.outputSlot_whole ((scalarOperations σ).obj z)).trans
        (ScalarReading.slot_scalar (outputSlot_scalarPart σ z))
      refine ⟨fun h => (nomatch e.symm.trans h), ?_⟩
      rintro ⟨a, ha, hk⟩
      obtain rfl := Slot.colour.inj (e.symm.trans ha)
      exact nomatch (WithBase.isHecke_right _).symm.trans hk
  exact key _ (nerveEquiv ((pullback.fst _ _ : _ ⟶ nerve (SubOperation _ _)).app _ v))
    (congrArg (fun f => nerveEquiv (f.app _ v)) (scalarsToRead_fst X W σ)) x

lemma atPoint_scalarsAsBase (v : (partPoints (dgScalarsToOperation k) (σ ⋙ scalarPart)) _⦋0⦌) :
    AtPoint x₀ (nerveEquiv ((((scalarsAsBase x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
      (localSystemPoints X W).hom) ≫ tupleChains X).app _ v)) := by
  let τ := (σ ⋙ scalarReading) ⋙ RationalReading.source
  let l : pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W) ⟶
      pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
        (representationPoints.toOperation X W) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  let s := partPoints.span BaseReading.positions (baseDGPoints x₀ W) (baseDGPoints_toOperation x₀ W)
    (σ ⋙ scalarBases)
  let z := (s ≫ partPoints.toKept algebraEmbedding τ) ≫ l
  let b : partPoints (dgScalarsToOperation k) (σ ⋙ scalarPart) ⟶
      nerve BaseOperation.{u} ⊗ animatedAlgebras k :=
    partPoints.toKept BaseReading.positions (σ ⋙ scalarBases) ≫
    lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _)
  have hz : scalarsAsBase x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      z ≫ representationPointsToLocalSystemPoints X W := by
    have h₁ : partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
        (spectralFamily.colourPoints_toOperation X W) τ ≫ pullback.snd _ _ =
        partPoints.toKept algebraEmbedding τ ≫ spectralFamily.colourPoints X W :=
      partPoints.keep_snd _ _ _ _
    have h₂ : spectralFamily.colourPoints X W ≫ pullback.fst _ _ =
      l ≫ representationPointsToLocalSystemPoints X W := pullback.lift_fst _ _ _
    refine (Category.assoc s _ _).trans (Eq.trans ?_ (Category.assoc (s ≫ _) l _).symm)
    refine Eq.trans ?_ (Category.assoc s _ _).symm
    refine congrArg (s ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) h₁).trans ((Category.assoc _ _ _).trans ?_)))
    exact congrArg (partPoints.toKept algebraEmbedding τ ≫ ·) h₂
  have hz' : z ≫ pullback.snd _ _ = b ≫ basePoints x₀ W := by
    have h₁ : l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.fst _ _ := pullback.lift_snd _ _ _
    have h₂ : partPoints.toKept algebraEmbedding
        (ω' := pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
          representationPoints.toOperation X W) τ ≫ pullback.snd _ _ = pullback.snd _ _ :=
      pullback.lift_snd _ _ _
    have h₃ : s ≫ pullback.snd _ _ =
        partPoints.toKept BaseReading.positions (σ ⋙ scalarBases) ≫ baseDGPoints x₀ W :=
      partPoints.span_snd _ _ _ _
    have h₄ : baseDGPoints x₀ W ≫ pullback.fst _ _ = lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _) ≫ basePoints x₀ W := pullback.lift_fst _ _ _
    refine (Category.assoc (s ≫ _) l _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc s _ _).trans ((congrArg (s ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.fst _ _) h₂))).trans ?_)
    refine (Category.assoc s _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) h₃).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans (Category.assoc _ _ _).symm)
  rw [hz]
  have h : ((z ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
      LanglandsSpectral.tupleChains X =
        (b ≫ reducedChainsOver k) ≫ nerveMap (baseTupleFunctor x₀) := by
    refine (Category.assoc _ _ _).trans ((congrArg (· ≫ _) hz').trans ?_)
    refine (Category.assoc b _ _).trans (Eq.trans (congrArg (b ≫ ·) ?_) (Category.assoc b _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (basePoints_hom x₀ W)).trans ?_)
    exact pullback.lift_snd _ _ _
  have key : ∀ (t : partPoints (dgScalarsToOperation k) (σ ⋙ scalarPart) ⟶
      nerve (operationTupleFunctor X).Elements)
      (_ : t = (b ≫ reducedChainsOver k) ≫ nerveMap (baseTupleFunctor x₀)) (j),
      (nerveEquiv (t.app _ v)).2.down.1 j = pointOver x₀ _ := by
    rintro _ rfl j
    rfl
  exact (hasTuple_representationPoints z v).atPoint fun j => key _ h j

lemma scalarsRead_base : scalarsRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ := by
  have h₁ := congrArg (· ≫ fst _ _) (partPoints.keep_base scalarEmbedding
    (spectralFamily.scalarColourPoints X W) (spectralFamily.scalarColourPoints_toOperation X W)
    (pullback.lift_snd _ _ _) σ)
  have h₂ := congrArg (· ≫ fst _ _) (partPoints.span_base RationalReading.positions
    (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W) (readDGPoints_snd x₀ W) (σ ⋙ scalarReading))
  simp only [partPoints.base, Category.assoc, lift_fst] at h₁ h₂
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans h₁)

lemma scalarsAsBase_base : scalarsAsBase x₀ W σ ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ := by
  have h₁ := congrArg (· ≫ fst _ _) (partPoints.span_base BaseReading.positions (baseDGPoints x₀ W)
    (baseDGPoints_toOperation x₀ W) (pullback.lift_snd _ _ _) (σ ⋙ scalarBases))
  have h₂ := congrArg (· ≫ fst _ _) (partPoints.keep_base algebraEmbedding
    (spectralFamily.colourPoints X W) (spectralFamily.colourPoints_toOperation X W)
    (pullback.lift_snd _ _ _) ((σ ⋙ scalarReading) ⋙ RationalReading.source))
  simp only [partPoints.base, Category.assoc, lift_fst] at h₁ h₂
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans h₁)

/-- **A scalar, as a base colour at the rational point, is a scalar.** -/
theorem scalarsRead_eq : scalarsRead x₀ W σ = scalarsAsBase x₀ W σ := by
  refine partPoints_ext_of_atPoint x₀ ?_ ?_ (fun v => (scalarsRead_app x₀ W σ v).1)
    (atPoint_scalarsAsBase x₀ W σ) fun v => (scalarsRead_app x₀ W σ v).2
  · rw [scalarsRead_fst, scalarsAsBase_fst, keep_span_scalars]
    rfl
  · rw [scalarsRead_base, scalarsAsBase_base]

end Scalars

variable [CharZero k] {W : Prestack k} {B' B₁ : SSet.{u + 1}} {a' : B' ⟶ spectralFamily X W}
  {qB : B' ⟶ nerve PlainOperator.{u + 1}} {b' : B₁ ⟶ B'} {q₁ : B₁ ⟶ nerve HeckeActionOperad.{u + 1}}
  (hB : a' ≫ spectralFamily.proj X W = qB ≫ nerveMap PlainOperator.toHecke)
  (h₁ : b' ≫ qB = q₁ ≫ nerveMap scalarsAsColours)
  {c : B₁ ⟶ pullback (representationFamily.proj X W) (nerveMap coloursWithBase.{u + 1})}

/-- **The scalars of sheaves restricted to a rational point** are the sheaves on the base colours
that stand for them, restricted to it. -/
theorem atRationalPoint_keepScalars
    (hc : c ≫ pullback.fst _ _ = b' ≫ a' ≫ spectralFamily.keepColours X W)
    (hc' : c ≫ pullback.snd _ _ = q₁) :
    atRationalPoint x₀ hB h₁ ≫ spectralFamily.keepScalars X W = c ≫ scalarsAtPoint x₀ W := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows HeckeActionOperad.{u + 1} d.unop.len := q₁.app d y
  have key : ∀ (x : (spectralFamily X W).obj d) (τ : ComposableArrows HeckeActionOperad _)
      (_ : (spectralFamily.proj X W).app d x = τ), ∃ s, x = ⟨τ, s⟩ := by
    rintro ⟨_, s⟩ _ rfl
    exact ⟨s, rfl⟩
  obtain ⟨s, hs⟩ := key ((b' ≫ a').app d y) ((σ ⋙ scalarReading) ⋙ RationalReading.source)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_proj_eq_readings hB h₁) d) y)
  have hr : toReadings hB h₁ ≫ pullback.fst _ _ = q₁ ≫ nerveMap scalarReading :=
    pullback.lift_fst _ _ _
  have hr' : toReadings hB h₁ ≫ pullback.snd _ _ = b' ≫ a' := pullback.lift_snd _ _ _
  have e₁ := correspondenceFamily.span_app RationalReading.positions (moduleFamilyProj k)
    (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W) (readDGPoints_snd x₀ W)
    ((toReadings hB h₁).app d y) (σ ⋙ scalarReading)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hr d) y) s
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hr' d) y).trans hs)
  have hp : (c ≫ toScalarBases X W) ≫ pullback.fst _ _ = q₁ ≫ nerveMap scalarBases := by
    rw [toScalarBases, Category.assoc, pullback.lift_fst, ← Category.assoc, hc']
  have hp' : (c ≫ toScalarBases X W) ≫ pullback.snd _ _ =
      (b' ≫ a') ≫ spectralFamily.keepColours X W := by
    rw [toScalarBases, Category.assoc, pullback.lift_snd, hc, Category.assoc]
  have e₂ := correspondenceFamily.span_app BaseReading.positions (moduleFamilyProj k)
    (baseDGPoints x₀ W) (baseDGPoints_toOperation x₀ W) (pullback.lift_snd _ _ _)
    ((c ≫ toScalarBases X W).app d y) (σ ⋙ scalarBases)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp d) y) _
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hp' d) y).trans
      (congrArg ((spectralFamily.keepColours X W).app d) hs))
  refine (congrArg ((spectralFamily.keepScalars X W).app d) e₁).trans (Eq.trans ?_ e₂.symm)
  exact congrArg (Sigma.mk _) (Subtype.ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s.1) (scalarsRead_eq x₀ W σ)).trans (Category.assoc _ _ _))))

end SatakeTheory
