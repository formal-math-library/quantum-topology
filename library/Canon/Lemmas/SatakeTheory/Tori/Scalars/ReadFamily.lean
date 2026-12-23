import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OutputReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RationalReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanEdges

/-!
# Sheaves on spectral spaces restricted to a rational point

Let a tuple of colours of Hecke actions be read in another one, with further labels at a rational
point of the curve.  The sheaves on the spectral spaces of the second restrict to those of the
first, which is a map of families over the readings.

## Main definitions and results

* `SatakeTheory.ReadOperation`: the operations with an output that is read.
* `SatakeTheory.readSheaves`: the map of families.
* `SatakeTheory.isCoCartesianEdge_readSheaves`: it keeps coCartesian edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet
open LanglandsTheory.SpectralFibration (SeesGraphs tupleChains)

noncomputable section

namespace SatakeTheory

/-- An operation with an output that is read. -/
abbrev ReadOperation : Type (u + 1) :=
  KeptOperation RationalReading.positions.{u}

namespace ReadOperation

/-- The operation of the part. -/
abbrev part : ReadOperation.{u} ⥤ HeckeOperation.{u} :=
  KeptOperation.toKept _

/-- The operation of the whole. -/
abbrev whole : ReadOperation.{u} ⥤ HeckeOperation.{u} :=
  KeptOperation.toWhole _ ⋙ Operation.along RationalReading.source HeckeActionOperad.toFinPtd

variable {κ κ' : ReadOperation.{u}}

theorem outputSlot_whole (κ : ReadOperation.{u}) :
    outputSlot (whole.obj κ) = κ.tgt.slot (outputSlot (part.obj κ)) :=
  κ.tgt.slot_position κ.root

/-- The labels of the output in the whole, among those in the part. -/
def label (κ : ReadOperation.{u}) (i : Fin (outputSlot (whole.obj κ)).labels) :
    Option (Fin (outputSlot (part.obj κ)).labels) :=
  κ.tgt.label _ (Fin.cast (congrArg Slot.labels κ.outputSlot_whole) i)

theorem label_outputSlotLabel (f : κ ⟶ κ') (i : Fin (outputSlot (whole.obj κ')).labels) :
    κ.label (outputSlotLabel (whole.map f) i) =
      (κ'.label i).map (outputSlotLabel (part.map f)) := by
  have key : ∀ {D D' : RationalReading.{u}} (g : D ⟶ D') {s : Slot D.part} {t : Slot D'.part}
      {s' : Slot D.whole} {t' : Slot D'.whole} (hs : s' = D.slot s) (ht : t' = D'.slot t)
      (h : slotMap g.part s = some t) (h' : slotMap g.whole s' = some t') (i : Fin s'.labels),
      D'.label t (Fin.cast (congrArg Slot.labels ht) (slotLabel g.whole s' t' h' i)) =
        (D.label s (Fin.cast (congrArg Slot.labels hs) i)).map (slotLabel g.part s t h) := by
    rintro D D' g s t _ _ rfl rfl h h' i
    exact g.slotLabel_eq h h' i
  exact key f.post κ'.outputSlot_whole κ.outputSlot_whole (slotMap_outputSlot (part.map f))
    (slotMap_outputSlot (whole.map f)) i

theorem exists_label {i j : Fin (outputSlot (whole.obj κ)).labels}
    (h : ¬ (outputSlot (whole.obj κ)).SameCluster i j) : ∃ i' j', κ.label i = some i' ∧
      κ.label j = some j' ∧ ¬ (outputSlot (part.obj κ)).SameCluster i' j' := by
  have key : ∀ {D : RationalReading.{u}} {s : Slot D.part} {s' : Slot D.whole} (hs : s' = D.slot s)
      {i j : Fin s'.labels}, ¬ s'.SameCluster i j →
      ∃ i' j', D.label s (Fin.cast (congrArg Slot.labels hs) i) = some i' ∧
        D.label s (Fin.cast (congrArg Slot.labels hs) j) = some j' ∧ ¬ s.SameCluster i' j' := by
    rintro D s _ rfl i j h
    exact D.cluster h
  exact key κ.outputSlot_whole h

/-- The outputs of the parts are read in those of the wholes. -/
def reading : OutputReading part.{u} whole where
  label := label
  label_outputSlotLabel := label_outputSlotLabel
  cluster := exists_label
  module {κ} h := κ.tgt.module (κ.outputSlot_whole.symm.trans h)
  graphs {κ} h :=
    have h' := κ.tgt.graphs (κ.outputSlot_whole ▸ h)
    Or.inr ⟨h'.1, fun _ => h'.2 _⟩

end ReadOperation

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

variable (X) in
/-- The operations of the spectral points with a dg algebra. -/
abbrev dgPointsToOperation :
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶ nerve HeckeOperation.{u} :=
  pullback.fst _ _ ≫ localSystemPoints.toOperation X W

/-- The spectral points over the operations of the wholes, with their dg algebras. -/
def readDGPoints :
    pullback (nerveMap ReadOperation.part.{u}) (dgPointsToOperation X W) ⟶
      pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift
    (ReadOperation.reading.points x₀ (c := pullback.fst _ _)
      (w := pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm))
    (pullback.snd _ _ ≫ pullback.snd _ _)
    ((ReadOperation.reading.points_toAlgebras x₀ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)))

/-- They lie over the operations of the wholes. -/
theorem readDGPoints_toOperation : readDGPoints x₀ W ≫ dgPointsToOperation X W =
    pullback.fst _ _ ≫ nerveMap ReadOperation.whole :=
  (pullback.lift_fst_assoc _ _ _ _).trans (ReadOperation.reading.points_toOperation x₀ _)

/-- They keep the dg algebras. -/
theorem readDGPoints_snd : readDGPoints x₀ W ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The tuples of these points at a vertex. -/
theorem exists_readDGPoints_app {K : SSet.{u + 1}}
    (d : K ⟶ pullback (nerveMap ReadOperation.part.{u}) (dgPointsToOperation X W)) (v : K _⦋0⦌) :
    ∃ (R : CommAlgCat.{u} k) (x : HeckeTuple X ((operationOver k ReadOperation.part).obj
        (nerveEquiv ((d ≫ pullback.fst _ _).app _ v), R))),
      nerveEquiv ((((d ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom) ≫
        tupleChains X).app _ v) = ⟨_, ⟨x⟩⟩ ∧
      nerveEquiv ((((d ≫ readDGPoints x₀ W ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom) ≫
        tupleChains X).app _ v) = ⟨_, ⟨ReadOperation.reading.tuple x₀ _ x⟩⟩ := by
  have h : (d ≫ pullback.fst _ _) ≫ nerveMap ReadOperation.part =
      (d ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ localSystemPoints.toOperation X W := by
    rw [Category.assoc, pullback.condition]
    simp only [Category.assoc]
  have e : (d ≫ readDGPoints x₀ W ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom =
      ReadOperation.reading.tuples x₀ (h.trans (Category.assoc _ _ _).symm) := by
    rw [← ReadOperation.reading.points_hom x₀ h, ← ReadOperation.reading.comp_points x₀
      (pullback.condition.trans (Category.assoc _ _ _).symm) d h]
    exact congrArg (fun t => (d ≫ t) ≫ _) (pullback.lift_fst _ _ _)
  rw [e]
  exact ReadOperation.reading.exists_tuples_app x₀ _ v

/-- **Sheaves on the spectral spaces of a tuple of colours restrict to those of a tuple that is read
in it**: the further labels are put at the rational point. -/
def readSheaves : pullback (nerveMap RationalReading.source.{u}) (spectralFamily.proj X W) ⟶
    spectralFamily X W :=
  correspondenceFamily.span RationalReading.positions (moduleFamilyProj k) (readDGPoints x₀ W)
    (readDGPoints_toOperation x₀ W) (readDGPoints_snd x₀ W)

/-- They lie over the tuples that are read. -/
theorem readSheaves_proj : readSheaves x₀ W ≫ spectralFamily.proj X W =
    pullback.fst _ _ ≫ nerveMap RationalReading.target :=
  rfl

variable {W}

/-- **The restriction keeps coCartesian edges.** -/
theorem isCoCartesianEdge_readSheaves [Algebra ℚ k]
    {e : (pullback (nerveMap RationalReading.source.{u}) (spectralFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge
      (pullback.fst (nerveMap RationalReading.source.{u}) (spectralFamily.proj X W)) e) :
    IsCoCartesianEdge (spectralFamily.proj X W) ((readSheaves x₀ W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hL := LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W
  have hO := LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W
  exact isCoCartesianEdge_span RationalReading.positions hL hO hL hO hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) (readDGPoints x₀ W)
    (readDGPoints_toOperation x₀ W) (readDGPoints_snd x₀ W) he

end SatakeTheory
