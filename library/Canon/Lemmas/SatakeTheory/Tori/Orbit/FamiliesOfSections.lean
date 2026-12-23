import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyObjects
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FibreSections

/-!
# Sections over an object as families

The sections over a vertex of the family of sections along `π` are all families of objects over the
fibre of `π`.

## Main definitions and results

* `SatakeTheory.SectionFamily.values`: the values of the sections over a vertex.
* `SatakeTheory.SectionFamily.isFamilyObject_values`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

namespace SatakeTheory

namespace SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {R C K : SSet.{u}}
  {r : R ⟶ C} {m : nerve D ⟶ C} {s : (nerve O) _⦋0⦌}

/-- The values of the sections over a vertex. -/
noncomputable def values (r : R ⟶ C) (m : nerve D ⟶ C)
    (j : K ⟶ (fibre (nerveMap π) s : SSet.{u})) :
    K ⊗ (fibre (proj (nerveMap π) (pullback.snd r m)) s : SSet.{u}) ⟶ R :=
  (β_ _ _).hom ≫ _ ◁ j ≫ fibreEval (nerveMap π) (pullback.snd r m) s ≫ pullback.fst _ _

/-- **The sections over a vertex** consist of all families of objects over its fibre. -/
theorem isFamilyObject_values [π.IsFibered] [Quasicategory C] (hr : IsCoCartesianFibration r)
    (j : K ⟶ (fibre (nerveMap π) s : SSet.{u})) [IsIso j] :
    IsFamilyObject r (j ≫ (fibre (nerveMap π) s).ι ≫ m) (values r m j) := by
  refine .of_edges ?_ (fun {L} H hH => ?_) (fun {L f g} h => ?_) fun e he => ?_
  · have h := fibreEval_comp (t := nerveMap π) (p := pullback.snd r m) (s := s)
    rw [values, Category.assoc, Category.assoc, Category.assoc, pullback.condition, reassoc_of% h]
    simp
  · let T : (matchedPairs (SSet.const s : L ⟶ nerve O) (nerveMap π) : SSet.{u}) ⟶
        fibre (nerveMap π) s :=
      Subcomplex.lift ((matchedPairs _ _).ι ≫ snd _ _) (range_le_fibre _ _ _ (SSet.hom_ext fun _ =>
        ConcreteCategory.hom_ext _ _ fun z => z.2.symm))
    let G : (matchedPairs (SSet.const s : L ⟶ nerve O) (nerveMap π) : SSet.{u}) ⟶ pullback r m :=
      pullback.lift (CartesianMonoidalCategory.lift (T ≫ inv j)
        ((matchedPairs _ _).ι ≫ fst _ _) ≫ H) ((matchedPairs _ _).ι ≫ snd _ _) (by
          rw [Category.assoc, hH, lift_fst_assoc, Category.assoc, IsIso.inv_hom_id_assoc]
          rfl)
    have hG : G ≫ pullback.snd r m = (matchedPairs _ _).ι ≫ snd _ _ := pullback.lift_snd _ _ _
    have hG' : G ≫ pullback.fst r m = CartesianMonoidalCategory.lift (T ≫ inv j)
      ((matchedPairs _ _).ι ≫ fst _ _) ≫ H := pullback.lift_fst _ _ _
    refine ⟨Subcomplex.lift (SectionFamily.lift G hG) (range_le_fibre _ _ _ rfl),
      SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨k, z⟩ => ?_⟩
    have hk : (nerveMap π).app n (j.app n k).1 = (SSet.const s : L ⟶ nerve O).app n z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (nerveMap π) s) n) (j.app n k)
    refine (congrArg ((pullback.fst r m).app n)
      (eval_lift G hG z (j.app n k).1 hk hk.symm)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG' n)
      ⟨(z, (j.app n k).1), hk.symm⟩).trans ?_
    exact congrArg (fun y => H.app n (y, z))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id j) n) k)
  · refine hom_ext_fibreEval (pullback.hom_ext ?_ ?_)
    · rw [values, BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, cancel_epi, cancel_epi] at h
      rwa [Category.assoc, Category.assoc]
    · rw [Category.assoc, Category.assoc, fibreEval_comp, whiskerRight_snd_assoc,
        whiskerRight_snd_assoc]
  · have hp : IsCoCartesianFibration (pullback.snd r m) :=
      .of_isPullback (IsPullback.of_hasPullback r m) hr
    have := hp.1
    have := hr.1
    have := quasicategory_of_innerFibration r
    refine isInvertibleEdge_of_fibreValue hp e fun a => CoreKan.isInvertibleEdge_of_invStruct
      (IsCoCartesianEdge.invStruct_fibre _ (.of_isPullback (IsPullback.of_hasPullback r m) ?_)).some
    have h := isCoCartesianEdge_of_isInvertibleEdge (p := r) ‹_› _
      ((isInvertibleEdge_iff_edge _).1 (he ((inv j).app _ a)))
    refine cast (congrArg (fun y => IsCoCartesianEdge r ((pullback.fst r m).app _
      ((fibreEval (nerveMap π) (pullback.snd r m) s).app _ (e.edge, y)))) ?_) h
    exact (σ_naturality_apply j 0 _).trans ((congrArg _ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.inv_hom_id j) (op ⦋0⦌)) a)).trans
        (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (fibre (nerveMap π) s : SSet.{u}).map θ.op a)
          (Subsingleton.elim _ _)))

end SectionFamily

end SatakeTheory
