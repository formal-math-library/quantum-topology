import Canon.Lemmas.SatakeTheory.Tori.Scalars.KeepScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadColours

/-!
# Colours of sheaves restricted to a rational point

The colours of an operator are among those of the operator whose scalars are base colours.  Sheaves
on the spectral spaces of the second, restricted to a rational point at the new label of the module,
give the same sheaves on the colours.

## Main results

* `SatakeTheory.atRationalPoint_keepColours`: the colours of the restriction are read in the new
  operator.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (tupleChains)

noncomputable section

namespace SatakeTheory

/-- A colour is read with its labels in the operator whose scalars are base colours. -/
lemma ScalarReading.label_colour {Y : HeckeActionOperad.{u + 1}} {s : Slot Y}
    {a : Fin Y.points.index.card} (h : s = .colour a) :
    ∃ e : ((scalarReading.obj Y).slot s).labels = s.labels,
      ∀ l, (scalarReading.obj Y).label s l = some (Fin.cast e l) := by
  subst h
  exact ⟨congrArg (fun c => c.size + 1) (WithBase.colour_left a), fun _ => rfl⟩

lemma ScalarReading.slot_colour {Y : HeckeActionOperad.{u + 1}} {s : Slot Y}
    {a : Fin Y.points.index.card} (h : s = .colour a) :
    (scalarReading.obj Y).slot s = .colour (Fin.castAdd Y.scalars.card a) := by
  subst h
  rfl

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) {n : ℕ}
  (σ : ComposableArrows HeckeActionOperad.{u + 1} n)

/-- The operations with a colour of a chain as output. -/
abbrev outputColours :
    SubOperation FactorisationOperad.toFinPtd (σ ⋙ algebraPart) ⥤ ReadOperation.{u} :=
  SubOperation.keep algebraEmbedding σ ⋙
    SubOperation.toKeptOperation RationalReading.positions (σ ⋙ scalarReading)

/-- The colour is read with its labels. -/
lemma label_outputColours (z : SubOperation FactorisationOperad.toFinPtd (σ ⋙ algebraPart))
    {κ : ReadOperation.{u}} (h : κ = (outputColours σ).obj z) :
    ∃ e : (outputSlot (ReadOperation.whole.obj κ)).labels =
        (outputSlot (ReadOperation.part.obj κ)).labels,
      ∀ i, ReadOperation.reading.label κ i = some (Fin.cast e i) := by
  subst h
  obtain ⟨e, he⟩ := ScalarReading.label_colour (Y := σ.obj z.last)
    (s := outputSlot (ReadOperation.part.obj ((outputColours σ).obj z))) (slot_castAdd _)
  exact ⟨(congrArg Slot.labels (ReadOperation.outputSlot_whole _)).trans e, fun _ => he _⟩

/-- Both ways a colour is the same position. -/
lemma keep_span_colours :
    SubOperation.keep algebraEmbedding σ ⋙
        SubOperation.span RationalReading.positions (σ ⋙ scalarReading) =
      SubOperation.span ColourReading.positions (σ ⋙ keptColours) := by
  refine CategoryTheory.Functor.ext (fun x => congrArg
    (SubOperation.mk x.first x.level x.last x.first_le x.le_last) ?_)
    fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  exact congrArg slotPosition (ScalarReading.slot_colour (slot_castAdd _))

/-- The points over the colours of a chain, among those over the chain whose scalars are base
colours: each colour is a point over the chain, which is read in the other. -/
abbrev coloursRead : partPoints (dgColoursToOperation X W) (σ ⋙ algebraPart) ⟶
    partPoints (dgPointsToOperation X W) ((σ ⋙ scalarReading) ⋙ RationalReading.source) :=
  partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
      (spectralFamily.colourPoints_toOperation X W) σ ≫
    partPoints.span RationalReading.positions (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W)
      (σ ⋙ scalarReading)

/-- The same points, read in the colours of the other chain. -/
abbrev coloursReadAlone : partPoints (dgColoursToOperation X W) (σ ⋙ algebraPart) ⟶
    partPoints (dgPointsToOperation X W) ((σ ⋙ scalarReading) ⋙ RationalReading.source) :=
  partPoints.span ColourReading.positions (readColourPoints x₀ W)
    (readColourPoints_toOperation x₀ W) (σ ⋙ keptColours)

lemma coloursRead_fst : coloursRead x₀ W σ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap (SubOperation.keep algebraEmbedding σ ⋙
      SubOperation.span RationalReading.positions (σ ⋙ scalarReading)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (partPoints.span_fst _ _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (partPoints.keep_fst _ _ _ _)).trans
    (Category.assoc _ _ _))

lemma coloursReadAlone_fst : coloursReadAlone x₀ W σ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap (SubOperation.span ColourReading.positions (σ ⋙ keptColours)) :=
  partPoints.span_fst _ _ _ _

lemma coloursRead_base : coloursRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
    coloursReadAlone x₀ W σ ≫ pullback.snd _ _ ≫ pullback.snd _ _ := by
  have h₁ := congrArg (· ≫ fst _ _) (partPoints.keep_base algebraEmbedding
    (spectralFamily.colourPoints X W) (spectralFamily.colourPoints_toOperation X W)
    (pullback.lift_snd _ _ _) σ)
  have h₂ := congrArg (· ≫ fst _ _) (partPoints.span_base RationalReading.positions
    (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W) (readDGPoints_snd x₀ W) (σ ⋙ scalarReading))
  have h₃ := congrArg (· ≫ fst _ _) (partPoints.span_base ColourReading.positions
    (readColourPoints x₀ W) (readColourPoints_toOperation x₀ W) (readColourPoints_snd x₀ W)
    (σ ⋙ keptColours))
  simp only [partPoints.base, Category.assoc, lift_fst] at h₁ h₂ h₃
  exact (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) h₂).trans h₁).trans h₃.symm)

variable (X) in
/-- The points over the chain that is read. -/
abbrev coloursToRead : partPoints (dgColoursToOperation X W) (σ ⋙ algebraPart) ⟶
    pullback (nerveMap ReadOperation.part.{u}) (dgPointsToOperation X W) :=
  partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
      (spectralFamily.colourPoints_toOperation X W) σ ≫
    partPoints.toKept RationalReading.positions (σ ⋙ scalarReading)

variable (X) in
/-- The operations of these points. -/
lemma coloursToRead_fst :
    coloursToRead X W σ ≫ pullback.fst (nerveMap ReadOperation.part) (dgPointsToOperation X W) =
      pullback.fst _ _ ≫ nerveMap (outputColours σ) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (partPoints.keep_fst _ _ _ _)).trans
    (Category.assoc _ _ _))

variable (X) in
/-- Points over the colours of a chain, as points over the kept operations. -/
abbrev toKeptColours : partPoints (dgColoursToOperation X W) (σ ⋙ algebraPart) ⟶
    pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W) :=
  partPoints.toKept algebraEmbedding σ ≫ pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.fst _ _) (pullback.condition.trans (Category.assoc _ _ _).symm)

lemma toKeptColours_snd : toKeptColours X W σ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.fst _ _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))

lemma toKeptColours_points : toKeptColours X W σ ≫ representationPointsToLocalSystemPoints X W =
    coloursToRead X W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ := by
  have h₁ : coloursToRead X W σ ≫ pullback.snd _ _ =
      partPoints.toKept algebraEmbedding σ ≫ spectralFamily.colourPoints X W :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (partPoints.keep_snd _ _ _ _))
  have h₂ : spectralFamily.colourPoints X W ≫ pullback.fst _ _ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
        (pullback.condition.trans (Category.assoc _ _ _).symm) ≫
          representationPointsToLocalSystemPoints X W := pullback.lift_fst _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) h₁).trans
    (Category.assoc _ _ _))).symm

lemma coloursToRead_part :
    (coloursToRead X W σ ≫ pullback.fst _ _) ≫ nerveMap ReadOperation.part =
      (coloursToRead X W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
        localSystemPoints.toOperation X W := by
  rw [Category.assoc, pullback.condition]
  simp only [Category.assoc]

lemma coloursRead_points : coloursRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
    ReadOperation.reading.points x₀ (coloursToRead_part W σ) := by
  have h₁ : coloursRead x₀ W σ ≫ pullback.snd _ _ = coloursToRead X W σ ≫ readDGPoints x₀ W :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (partPoints.span_snd _ _ _ _)).trans
      (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact ReadOperation.reading.comp_points x₀ _ _ _

/-- Each colour is moved to the operations of the other chain. -/
lemma isMove_coloursRead :
    IsMove (toKeptColours X W σ ≫ representationPointsToLocalSystemPoints X W)
      (coloursRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _) := by
  rw [toKeptColours_points, coloursRead_points]
  exact ReadOperation.reading.isMove_points x₀ _

/-- It keeps its points. -/
lemma hasTuple_coloursRead
    (t : (partPoints (dgColoursToOperation X W) (σ ⋙ algebraPart)) _⦋0⦌) :
    HasTuple (nerveEquiv ((((coloursRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫
        (localSystemPoints X W).hom) ≫ tupleChains X).app _ t))
      (nerveEquiv ((((toKeptColours X W σ ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
        LanglandsSpectral.tupleChains X).app _ t)) := by
  obtain ⟨R, x, hx, hx'⟩ := ReadOperation.reading.exists_tuples_app x₀
    (q := (coloursToRead X W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom)
    ((coloursToRead_part W σ).trans (Category.assoc _ _ _).symm) t
  have h := hasTuple_representationPoints (toKeptColours X W σ) t
  rw [toKeptColours_points, hx] at h
  rw [coloursRead_points, OutputReading.points_hom, hx']
  obtain ⟨hl, hr⟩ := label_outputColours σ (nerveEquiv ((pullback.fst _ _ :
    partPoints (dgColoursToOperation X W) (σ ⋙ algebraPart) ⟶ _).app _ t))
    (congrArg (fun f => nerveEquiv (f.app _ t)) (coloursToRead_fst X W σ))
  exact h.read x₀ _ hl hr

/-- The points over operations in which colours are read are moved. -/
lemma isMove_readColourPoints {K : SSet.{u + 1}}
    (P : K ⟶ pullback (nerveMap (KeptOperation.toKept ColourReading.positions.{u + 1}))
      (dgColoursToOperation X W)) :
    IsMove ((P ≫ alonePoints X W) ≫ representationPointsToLocalSystemPoints X W)
      (P ≫ readColourPoints x₀ W ≫ pullback.fst _ _) := by
  rw [readColourPoints, pullback.lift_fst, Category.assoc]
  exact (ColourReading.reading.isMove_points x₀ (alonePoints_toOperation W)).comp P

/-- **A colour, read in the operator whose scalars are base colours, is the same colour.** -/
theorem coloursRead_eq : coloursRead x₀ W σ = coloursReadAlone x₀ W σ := by
  have hf : coloursRead x₀ W σ ≫ pullback.fst _ _ = coloursReadAlone x₀ W σ ≫ pullback.fst _ _ := by
    rw [coloursRead_fst, coloursReadAlone_fst, keep_span_colours]
    rfl
  have hb := coloursRead_base x₀ W σ
  have hs : coloursReadAlone x₀ W σ ≫ pullback.snd _ _ =
      partPoints.toKept ColourReading.positions (σ ⋙ keptColours) ≫ readColourPoints x₀ W :=
    partPoints.span_snd _ _ _ _
  have hs' : coloursReadAlone x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      partPoints.toKept ColourReading.positions (σ ⋙ keptColours) ≫ readColourPoints x₀ W ≫
        pullback.fst _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (Category.assoc _ _ _))
  have hz : toKeptColours X W σ ≫ pullback.snd _ _ = (partPoints.toKept ColourReading.positions
      (σ ⋙ keptColours) ≫ alonePoints X W) ≫ pullback.snd _ _ :=
    (toKeptColours_snd W σ).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))))
  have h : coloursRead x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      coloursReadAlone x₀ W σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ := by
    refine eq_of_isMove_representationPoints hz (isMove_coloursRead x₀ W σ)
      (hs' ▸ isMove_readColourPoints x₀ W _)
      (tuples_ext_of_fst (partPoints_tuples_hom hf hb) fun t e => ?_)
    refine (hasTuple_coloursRead x₀ W σ t).unique ?_ (congrArg Prod.fst e)
    rw [hs', hz]
    exact hasTuple_readColourPoints x₀ W _ t
  refine pullback.hom_ext hf (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, h]
  · rw [Category.assoc, Category.assoc, hb]

variable {W} {B' B₁ : SSet.{u + 1}} {a' : B' ⟶ spectralFamily X W}
  {qB : B' ⟶ nerve PlainOperator.{u + 1}} {b' : B₁ ⟶ B'} {q₁ : B₁ ⟶ nerve HeckeActionOperad.{u + 1}}
  (hB : a' ≫ spectralFamily.proj X W = qB ≫ nerveMap PlainOperator.toHecke)
  (h₁ : b' ≫ qB = q₁ ≫ nerveMap scalarsAsColours)

/-- **The colours of sheaves restricted to a rational point** are read in the operator whose scalars
are base colours. -/
theorem atRationalPoint_keepColours :
    atRationalPoint x₀ hB h₁ ≫ spectralFamily.keepColours X W =
      pullback.lift (q₁ ≫ nerveMap keptColours) (b' ≫ a')
        (comp_proj_eq_readings hB h₁).symm ≫ readColours x₀ W := by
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
  let t : B₁ ⟶ pullback (nerveMap ColourReading.source.{u + 1}) (spectralFamily.proj X W) :=
    pullback.lift (q₁ ≫ nerveMap keptColours) (b' ≫ a') (comp_proj_eq_readings hB h₁).symm
  have ht : t ≫ pullback.fst _ _ = q₁ ≫ nerveMap keptColours := pullback.lift_fst _ _ _
  have ht' : t ≫ pullback.snd _ _ = b' ≫ a' := pullback.lift_snd _ _ _
  have e₂ := correspondenceFamily.span_app ColourReading.positions (moduleFamilyProj k)
    (readColourPoints x₀ W) (readColourPoints_toOperation x₀ W) (readColourPoints_snd x₀ W)
    (t.app d y) (σ ⋙ keptColours)
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht d) y) s
    ((ConcreteCategory.congr_hom (NatTrans.congr_app ht' d) y).trans hs)
  refine (congrArg ((spectralFamily.keepColours X W).app d) e₁).trans (Eq.trans ?_ e₂.symm)
  exact congrArg (Sigma.mk _) (Subtype.ext ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s.1) (coloursRead_eq x₀ W σ))))

end SatakeTheory
