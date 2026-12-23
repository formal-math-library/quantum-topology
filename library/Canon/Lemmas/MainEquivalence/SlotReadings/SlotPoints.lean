import Canon.Lemmas.MainEquivalence.SlotReadings.CommonSlots
import Canon.Lemmas.MainEquivalence.SlotReadings.SystemPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OutputReading

/-!
# Local systems at operations with labels

A local system with `n` points of a curve has spectral points over all operations between operators
of Hecke actions with `n` common labels: the local system with the points at the labels of the
module, and its restriction to the neighbourhood of the points at those of a colour.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CommonSlots.points`: these points.
* `SatakeTheory.MainEquivalence.CommonSlots.relabel_points`: they are natural in the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad SSet
  Simplicial LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (tupleChains)

noncomputable section

namespace SatakeTheory.MainEquivalence.CommonSlots

/-- The operations between operators with `n` labels. -/
abbrev Operations (n : ℕ) : Type (u + 1) :=
  InfinityCat.Operation (forget.{u + 1} (Fin n) ⋙ HeckeActionOperad.toFinPtd)

/-- Their outputs are read in the module with `n` labels. -/
def outputReading (n : ℕ) :
    OutputReading ((Functor.const (Operations.{u} n)).obj (labelIdentity.{u} n))
      (InfinityCat.Operation.along (forget (Fin n)) HeckeActionOperad.toFinPtd) where
  label ρ i := some (Fin.cast (labels_labelIdentity n).symm
    (ρ.tgt.mark (ρ.tgt.operator.slot ρ.root) i))
  label_outputSlotLabel {ρ ρ'} f i := by
    refine congrArg some (Eq.trans ?_ (slotLabel_id _ _ _).symm)
    exact congrArg (Fin.cast _) (f.post.2 _ _ (slotMap_of_positionsMap f.post.1 f.map_root) i)
  cluster {ρ i j} h := (h (ρ.tgt.cluster _ i j)).elim
  module _ := outputSlot_labelIdentity n
  graphs _ := .inl (outputSlot_labelIdentity n)

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) (n : ℕ)

/-- Its operation is the identity of the module. -/
theorem toLabelPoints_operation :
    fst (nerve (Operations.{u} n)) (Prestack.dgPoints (localSystemsWithTuples X W _)).toSSet ≫
        nerveMap ((Functor.const _).obj (labelIdentity.{u} n)) =
      (snd _ _ ≫ toLabelPoints X W n ≫ labelPoints.toPoints X W n) ≫
        localSystemPoints.toOperation X W := by
  refine (congrArg (fst _ _ ≫ ·) (nerveMap_const _)).trans ((SSet.comp_const _ _).trans ?_)
  refine (SSet.comp_const (snd _ _ ≫ toLabelPoints X W n) _).symm.trans ?_
  refine (congrArg (_ ≫ ·) (labelPoints.toPoints_operations X W n)).symm.trans ?_
  simp only [Category.assoc]
  rfl

/-- **Local systems with `n` points at operations with `n` labels.** -/
def points : nerve (Operations.{u} n) ⊗
    (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift ((outputReading n).points x₀ (toLabelPoints_operation W n))
    (snd _ _ ≫ Prestack.dgPoints.algebra _) (by
      refine ((outputReading n).points_toAlgebras x₀ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun f => (snd _ _ ≫ f) ≫ toAnimated k)
        (toLabelPoints_algebra W n))
      exact (congrArg (fun f => snd _ _ ≫ toLabelPoints X W n ≫ f)
        (labelPoints.toPoints_toAlgebras X W n)))

/-- Their operations are the given ones. -/
theorem points_toOperation :
    points x₀ W n ≫ pullback.fst _ _ ≫ localSystemPoints.toOperation X W =
      fst _ _ ≫ nerveMap (InfinityCat.Operation.along _ HeckeActionOperad.toFinPtd) :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((outputReading n).points_toOperation x₀ _)

/-- They keep the dg algebras. -/
theorem points_algebra :
    points x₀ W n ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra _ :=
  pullback.lift_snd _ _ _

/-- The points of the curve of a local system with `n` points. -/
def systemElements : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
    SSet.{u + 1}) ⟶ nerve (tupleFunctor X (ULift.{u} (Fin n))).Elements :=
  systemTuples X W n ≫ pullback.snd _ _

/-- The tuple of a local system with `n` points at an operation with `n` labels. -/
theorem exists_points_app (v : (nerve (Operations.{u} n) ⊗
      (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n)))).toSSet) _⦋0⦌)
    {e} (he : nerveEquiv ((systemElements W n).app _ v.2) = e) :
    ∃ h, nerveEquiv (((points x₀ W n ≫ pullback.fst _ _ ≫ (localSystemPoints X W).hom) ≫
      tupleChains X).app _ v) = ⟨((InfinityCat.Operation.along (forget (Fin n))
        HeckeActionOperad.toFinPtd).obj (nerveEquiv v.1), e.1), ⟨⟨fun i => e.2.down
          ⟨(nerveEquiv v.1).tgt.mark ((nerveEquiv v.1).tgt.operator.slot (nerveEquiv v.1).root) i⟩,
            h⟩⟩⟩ := by
  have hq : (snd (nerve (Operations.{u} n)) (Prestack.dgPoints (localSystemsWithTuples X W
      (ULift.{u} (Fin n)))).toSSet ≫ toLabelPoints X W n ≫ labelPoints.toPoints X W n) ≫
        (localSystemPoints X W).hom = snd _ _ ≫ systemTuples X W n ≫ labelTuples X n := by
    rw [toLabelPoints_toPoints, Category.assoc, toPoints_hom]
  have hq' : ((snd (nerve (Operations.{u} n)) (Prestack.dgPoints (localSystemsWithTuples X W
      (ULift.{u} (Fin n)))).toSSet ≫ toLabelPoints X W n ≫ labelPoints.toPoints X W n) ≫
        (localSystemPoints X W).hom) ≫ tupleChains X =
          (snd _ _ ≫ systemElements W n) ≫ nerveMap (labelTupleFunctor X n) := by
    rw [hq]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (labelTuples_chains X n)).trans (Category.assoc _ _ _).symm))).trans
        (Category.assoc _ _ _).symm)
  have ht : (points x₀ W n ≫ pullback.fst _ _ ≫ (localSystemPoints X W).hom) =
      (outputReading n).tuples x₀ _ :=
    (pullback.lift_fst_assoc _ _ _ _).trans
      ((outputReading n).points_hom x₀ (toLabelPoints_operation W n))
  obtain ⟨R, x, h₁, h₂⟩ := (outputReading n).exists_tuples_app x₀
    ((toLabelPoints_operation W n).trans (Category.assoc _ _ _).symm) v
  rw [hq'] at h₁
  rw [ht, h₂]
  replace h₁ : (labelTupleFunctor X n).obj e = _ :=
    (congrArg (labelTupleFunctor X n).obj he).symm.trans h₁
  obtain ⟨R', ⟨y⟩⟩ := e
  obtain rfl : R' = R := congrArg (fun c : (heckeTupleFunctor X).Elements => c.1.2) h₁
  have hx := congrArg (fun z => (ULift.down z).1) (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2)
  have hv : ((outputReading n).tuple x₀ _ x).1 = fun i => y ⟨(nerveEquiv v.1).tgt.mark
      ((nerveEquiv v.1).tgt.operator.slot (nerveEquiv v.1).root) i⟩ :=
    funext fun i => congrFun hx.symm _
  have key : ∀ (p : HeckeOperationWithAlgebra k) (t : HeckeTuple X p) (f), t.1 = f →
      ∃ h, (⟨p, ⟨t⟩⟩ : (heckeTupleFunctor X).Elements) = ⟨p, ⟨⟨f, h⟩⟩⟩ := by
    rintro p t _ rfl
    exact ⟨t.2, rfl⟩
  exact key _ _ _ hv

variable {n} {m : ℕ} (φ : Fin m → Fin n)

variable (X) in
/-- Local systems with `n` points as ones with `m` points, along a map of labels. -/
abbrev relabelSystems : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
    SSet.{u + 1}) ⟶ Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin m))) :=
  Prestack.dgPointsMap (tupleChange X W fun i => ULift.up (φ i.down))

theorem isMove_points : IsMove (snd (nerve (Operations.{u} n)) _ ≫ startPoints X W n ≫
    labelPoints.toPoints X W 0) (points x₀ W n ≫ pullback.fst _ _) := by
  have h := (isMove_toPoints X W n).comp (snd (nerve (Operations.{u} n)) _)
  rw [← toLabelPoints_toPoints] at h
  have h' := h.trans ((outputReading n).isMove_points x₀ (toLabelPoints_operation W n))
  rwa [points, pullback.lift_fst]

variable {W} in
theorem systemElements_relabel (y : (Prestack.dgPoints (localSystemsWithTuples X W
    (ULift.{u} (Fin n)))).toSSet _⦋0⦌) :
    nerveEquiv ((systemElements W m).app _ ((relabelSystems X W φ).app _ y)) =
      (NatTrans.mapElements (tupleDiagonal X fun i => ULift.up (φ i.down))).obj
        (nerveEquiv ((systemElements W n).app _ y)) := by
  have h : relabelSystems X W φ ≫ systemElements W m = systemElements W n ≫
      nerveMap (NatTrans.mapElements (tupleDiagonal X fun i => ULift.up (φ i.down))) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (dgPointsMap_systemTuples X W n _)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (elementsOverMap_snd _ _)
  exact congrArg (fun f : _ ⟶ nerve (tupleFunctor X (ULift.{u} (Fin m))).Elements =>
    nerveEquiv (f.app _ y)) h

/-- Operations with `m` labels as ones with `n` labels. -/
abbrev relabelOperations : nerve (Operations.{u} m) ⟶ nerve (Operations.{u} n) :=
  nerveMap (InfinityCat.Operation.along (relabel φ) (forget (Fin n) ⋙ HeckeActionOperad.toFinPtd))

/-- **The points over the operations are natural in the labels.** -/
theorem relabel_points : relabelOperations φ ▷ _ ≫ points x₀ W n =
    _ ◁ relabelSystems X W φ ≫ points x₀ W m := by
  refine pullback.hom_ext ?_ ?_
  · have h₁ := (isMove_points (n := n) x₀ W).comp (relabelOperations φ ▷ _)
    have h₂ := (isMove_points (n := m) x₀ W).comp
      (nerve (Operations.{u} m) ◁ relabelSystems X W φ)
    have e : (nerve (Operations.{u} m) ◁ relabelSystems X W φ) ≫ snd _ _ ≫ startPoints X W m ≫
        labelPoints.toPoints X W 0 = relabelOperations φ ▷ _ ≫ snd _ _ ≫ startPoints X W n ≫
          labelPoints.toPoints X W 0 := by
      rw [whiskerLeft_snd_assoc, whiskerRight_snd_assoc, ← dgPointsMap_startPoints X W n
        (fun i => ULift.up (φ i.down)), Category.assoc]
    rw [e] at h₂
    refine (Category.assoc _ _ _).trans ((h₁.unique h₂ ?_).trans (Category.assoc _ _ _).symm)
    refine tuples_ext_of_fst ?_ fun v _ => ?_
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have hn := points_toOperation x₀ W n
        have hm := points_toOperation x₀ W m
        simp only [Category.assoc] at hn hm ⊢
        refine (congrArg (_ ≫ ·) hn).trans (Eq.trans ?_ (congrArg (_ ≫ ·) hm).symm)
        rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc]
        rfl
      · have h (l : ℕ) : points x₀ W l ≫ pullback.fst _ _ ≫ localSystemPoints.toAlgebras X W =
            snd _ _ ≫ Prestack.dgPoints.algebra _ ≫ toAnimated k := by
          rw [pullback.condition, ← Category.assoc, points_algebra, Category.assoc]
        simp only [Category.assoc]
        refine (congrArg (_ ≫ ·) (h n)).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (h m)).symm)
        rw [whiskerRight_snd_assoc, whiskerLeft_snd_assoc, ← Category.assoc (relabelSystems X W φ),
          Prestack.dgPointsMap_algebra]
    · obtain ⟨hn, en⟩ := exists_points_app x₀ W n ((relabelOperations φ ▷ _).app _ v) rfl
      obtain ⟨hm, em⟩ := exists_points_app x₀ W m
        ((nerve (Operations.{u} m) ◁ relabelSystems X W φ).app _ v) (systemElements_relabel φ v.2)
      refine en.trans (Eq.trans ?_ em.symm)
      exact tuple_element_ext rfl fun i i' hi => by
        obtain rfl := Fin.ext hi
        rfl
  · rw [Category.assoc, points_algebra, Category.assoc, points_algebra, whiskerRight_snd_assoc,
      whiskerLeft_snd_assoc, Prestack.dgPointsMap_algebra]

end Points

end SatakeTheory.MainEquivalence.CommonSlots

end
