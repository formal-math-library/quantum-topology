import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.InfinityCat.CoproductOperad

/-!
# Families of manifolds as families of objects

Let the markings of the simplices of `O` be those of their chains of pointed finite sets.  Then a
simplex of `O` has the family of its members, a simplex of `C^⨿`, and a simplex of `O` with lifts of
its members from `C` to `E` is a simplex of `O` with a lift of this family to `E^⨿`.  So
`BManifold.alongMembers` is a pullback.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Section 2.

## Main definitions and results

* `BManifold.memberFamily`, `BManifold.liftFamily`: the family of the members, and that of their
  lifts.
* `BManifold.isPullback_liftFamily`: the pullback.
-/

open CategoryTheory Limits Opposite Simplicial SSet SSet.coproductOperad

noncomputable section

namespace BManifold

variable {O M C E : SSet.{1}} {π : M ⟶ O} {μ : M ⟶ Marks.{1}} {b : O ⟶ finPointedNerve.{1}}
  (sq : IsPullback μ π markedNerveProj b) (mem : M ⟶ C) (f : E ⟶ C)
  {n k l : SimplexCategoryᵒᵖ}

include sq in
/-- The markings of a simplex are those of its chain of pointed finite sets. -/
theorem existsUnique_mark (o : O.obj k) (x : Marks.{1}.obj k)
    (h : markedNerveProj.app k x = b.app k o) : ∃! m, μ.app k m = x ∧ π.app k m = o := by
  obtain ⟨m, hm⟩ := Types.exists_of_isPullback (sq.app k) x o h
  exact ⟨m, hm, fun m' hm' => Types.ext_of_isPullback (sq.app k) (hm'.1.trans hm.1.symm)
    (hm'.2.trans hm.2.symm)⟩

/-- The marked simplex of a marking. -/
def markOf (o : O.obj n) (θ : n ⟶ k) (x : Marks.{1}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{1}.map θ (b.app n o)) : M.obj k :=
  (existsUnique_mark sq (O.map θ o) x (h.trans (NatTrans.naturality_apply b θ o).symm)).choose

theorem mark_markOf (o : O.obj n) (θ : n ⟶ k) (x : Marks.{1}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{1}.map θ (b.app n o)) :
    μ.app k (markOf sq o θ x h) = x :=
  (existsUnique_mark sq (O.map θ o) x
    (h.trans (NatTrans.naturality_apply b θ o).symm)).choose_spec.1.1

theorem markOf_over (o : O.obj n) (θ : n ⟶ k) (x : Marks.{1}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{1}.map θ (b.app n o)) :
    π.app k (markOf sq o θ x h) = O.map θ o :=
  (existsUnique_mark sq (O.map θ o) x
    (h.trans (NatTrans.naturality_apply b θ o).symm)).choose_spec.1.2

theorem markOf_eq {o : O.obj n} {θ : n ⟶ k} {x : Marks.{1}.obj k}
    (h : markedNerveProj.app k x = finPointedNerve.{1}.map θ (b.app n o)) {m : M.obj k}
    (hm : μ.app k m = x) (hm' : π.app k m = O.map θ o) : markOf sq o θ x h = m :=
  ((existsUnique_mark sq (O.map θ o) x
    (h.trans (NatTrans.naturality_apply b θ o).symm)).choose_spec.2 m ⟨hm, hm'⟩).symm

theorem map_markOf (o : O.obj n) (θ : n ⟶ k) (η : k ⟶ l) (x : Marks.{1}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{1}.map θ (b.app n o))
    (h' : markedNerveProj.app l (Marks.{1}.map η x) =
      finPointedNerve.{1}.map (θ ≫ η) (b.app n o)) :
    M.map η (markOf sq o θ x h) = markOf sq o (θ ≫ η) (Marks.{1}.map η x) h' :=
  (markOf_eq sq h' ((NatTrans.naturality_apply μ η _).trans (congrArg _ (mark_markOf sq o θ x h)))
    ((NatTrans.naturality_apply π η _).trans ((congrArg _ (markOf_over sq o θ x h)).trans
      (Functor.map_comp_apply O θ η o).symm))).symm

/-- The family of the members of a simplex of families. -/
def membersAt (o : O.obj n) : (coproductOperad C).obj n :=
  ofValues (b.app n o) (fun _ θ x h => mem.app _ (markOf sq o θ x h))
    fun _ _ θ η x h h' => (NatTrans.naturality_apply mem η _).symm.trans
      (congrArg _ (map_markOf sq o θ η x h h'))

/-- Its members. -/
theorem value_membersAt (o : O.obj n) (θ : n ⟶ k) (x : Marks.{1}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{1}.map θ (b.app n o)) :
    value (membersAt sq mem o) θ x h = mem.app k (markOf sq o θ x h) :=
  value_ofValues _ _ _ θ x h

theorem map_membersAt (η : n ⟶ k) (o : O.obj n) :
    membersAt sq mem (O.map η o) = (coproductOperad C).map η (membersAt sq mem o) := by
  refine ext ?_ fun l θ x e e' => ?_
  · exact NatTrans.naturality_apply b η o
  · refine (value_membersAt sq mem (O.map η o) θ x e).trans (Eq.trans (congrArg (mem.app l)
      (markOf_eq sq _ (mark_markOf sq o (η ≫ θ) x ?_) ((markOf_over sq o (η ≫ θ) x _).trans
        (Functor.map_comp_apply O η θ o)))) (value_membersAt sq mem o (η ≫ θ) x _).symm)
    exact e'

/-- **The family of the members** of a simplex of families. -/
def memberFamily : O ⟶ coproductOperad C where
  app _ := ↾fun o => membersAt sq mem o
  naturality _ _ η := ConcreteCategory.hom_ext _ _ fun o => map_membersAt sq mem η o

include sq in
/-- The marking of a marked simplex is one of the chain of pointed finite sets. -/
theorem markedNerveProj_mark {o : O.obj n} {θ : n ⟶ k} {m : M.obj k}
    (h : π.app k m = O.map θ o) :
    markedNerveProj.app k (μ.app k m) = finPointedNerve.{1}.map θ (b.app n o) :=
  (ConcreteCategory.congr_hom (congr_app sq.w k) m).trans
    ((congrArg (b.app k) h).trans (NatTrans.naturality_apply b θ o))

section

variable {mem f}

/-- Equal marked members have equal lifts. -/
theorem lift_congr_mark (v : Members π mem f n) (θ : n ⟶ k) {m m' : M.obj k} (hm : m = m')
    (h : π.app k m = O.map θ v.base) (h' : π.app k m' = O.map θ v.base) :
    v.lift θ m h = v.lift θ m' h' := by
  subst hm; rfl

/-- The family of the lifts of the members. -/
def liftsAt (v : Members π mem f n) : (coproductOperad E).obj n :=
  ofValues (b.app n v.base)
    (fun _ θ x h => v.lift θ (markOf sq v.base θ x h) (markOf_over sq v.base θ x h))
    fun _ _ θ η x h h' => (v.natural θ η _ _ ((NatTrans.naturality_apply π η _).trans
      ((congrArg _ (markOf_over sq v.base θ x h)).trans
        (Functor.map_comp_apply O θ η v.base).symm))).symm.trans
          (lift_congr_mark v _ (map_markOf sq v.base θ η x h h') _ _)

/-- Its members. -/
theorem value_liftsAt (v : Members π mem f n) (θ : n ⟶ k) (x : Marks.{1}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{1}.map θ (b.app n v.base)) :
    value (liftsAt sq v) θ x h =
      v.lift θ (markOf sq v.base θ x h) (markOf_over sq v.base θ x h) :=
  value_ofValues _ _ _ θ x h

theorem map_liftsAt (η : n ⟶ k) (v : Members π mem f n) :
    liftsAt sq (v.restrict η) = (coproductOperad E).map η (liftsAt sq v) := by
  refine ext ?_ fun l θ x e e' => ?_
  · exact NatTrans.naturality_apply b η v.base
  · have h := markOf_over sq v.base (η ≫ θ) x e'
    refine (value_liftsAt sq (v.restrict η) θ x e).trans (Eq.trans ?_
      (value_liftsAt sq v (η ≫ θ) x e').symm)
    exact lift_congr_mark v (η ≫ θ) (markOf_eq sq _ (mark_markOf sq v.base (η ≫ θ) x e')
      (h.trans (Functor.map_comp_apply O η θ v.base))) _ h

end

/-- **The family of the lifts** of the members. -/
def liftFamily : alongMembers π mem f ⟶ coproductOperad E where
  app _ := ↾fun v => liftsAt sq v
  naturality _ _ η := ConcreteCategory.hom_ext _ _ fun v => map_liftsAt sq η v

/-- **The families of lifts are a pullback.** -/
theorem isPullback_liftFamily : IsPullback (liftFamily sq mem f) (alongMembers.toBase π mem f)
    (coproductOperad.map f) (memberFamily sq mem) := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun v w hvw => ?_, fun w o hw => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun v => ?_
    refine ext (v := (coproductOperad.map f).app n (liftsAt sq v)) (w := membersAt sq mem v.base)
      rfl fun k θ x e e' => ?_
    exact (value_map_app f (liftsAt sq v) θ x e).trans ((congrArg (f.app k)
      (value_liftsAt sq v θ x e)).trans ((v.over θ _ _).trans
        (value_membersAt sq mem v.base θ x e').symm))
  · obtain ⟨h, hb⟩ := hvw
    have key (v : Members π mem f n) {k} (θ : n ⟶ k) (m : M.obj k)
        (e : π.app k m = O.map θ v.base) : v.lift θ m e =
          value (liftsAt sq v) θ (μ.app k m) (markedNerveProj_mark sq e) :=
      (lift_congr_mark v θ (markOf_eq sq _ rfl e).symm _ _).trans (value_liftsAt sq v θ _ _).symm
    exact Members.ext' hb fun k θ m e e' => (key v θ m e).trans
      ((value_congr h θ _ _ _).trans (key w θ m e').symm)
  · have hb : base w = b.app n o := congrArg (fun a : (coproductOperad C).obj n => base a) hw
    refine ⟨⟨o, fun k θ m h => value w θ (μ.app k m) ((markedNerveProj_mark sq h).trans
      (congrArg _ hb.symm)), fun k l θ η m h h' => ?_, fun k θ m h => ?_⟩, ?_, rfl⟩
    · have e := NatTrans.naturality_apply μ η m
      refine (value_congr_mark w (θ ≫ η) e _ ?_).trans (map_value w θ η (μ.app k m) _ ?_).symm
      all_goals exact e ▸ (markedNerveProj_mark sq h').trans (congrArg _ hb.symm)
    · refine (value_map_app f w θ (μ.app k m) _).symm.trans ((value_congr hw θ _ _
        (markedNerveProj_mark sq h)).trans ((value_membersAt sq mem o θ _ _).trans ?_))
      exact congrArg (mem.app k) (markOf_eq sq _ rfl h)
    · refine ext hb.symm fun k θ x e e' => (value_liftsAt sq _ θ x e).trans ?_
      exact value_congr_mark w θ (mark_markOf sq o θ x e)
        ((markedNerveProj_mark sq (markOf_over sq o θ x e)).trans (congrArg _ hb.symm)) e'

end BManifold

end
