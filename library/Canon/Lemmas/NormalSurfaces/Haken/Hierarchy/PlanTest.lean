/-
The search for a hierarchy: tests of certified plans and what they print.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CutPoints
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoTest
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents
import Canon.Manifold3.Hierarchy

/-!
# Certified plans

A plan for a list of tetrahedra is a list of steps, each with coordinates in the present list, the
next list, and a certificate that the next list is homeomorphic to the list cut along the
coordinates; at its end every component comes with a certificate of being one tetrahedron.  A test
of the coordinates is a parameter.  The records of the steps are the coordinates, tetrahedron by
tetrahedron.

## Main definitions and results

* `NormalSurfaces.Haken.recordList`, with `discWeight_recordList`.
* `NormalSurfaces.Haken.isTetraListTest`, with `isTetrahedronList_of_test`.
* `NormalSurfaces.Haken.planTest`, with `planTest_cons` and `computable_planTest`.
* `NormalSurfaces.Haken.planRecords`, with `computable_planRecords`.
-/

open NormalSurface Manifold3 Primrec

namespace NormalSurfaces.Haken

/-- A certificate of a homeomorphism of two listed spaces. -/
abbrev HomeoCert : Type :=
  List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ × List ℕ) × List (List ℕ × List ℕ)

/-- A step of a plan: coordinates, the next list and its certificate. -/
abbrev PlanStep : Type := List ℕ × (ℕ × List (List ℕ)) × HomeoCert

/-- The coordinates of the discs, tetrahedron by tetrahedron. -/
def recordList (d : ℕ × List (List ℕ)) (l : List ℕ) : List (List ℕ × ℕ × ℕ) :=
  (List.range (tetraList d).length).flatMap fun t =>
    (List.range 7).map fun k => ((tetraList d).getD t [], k, coordAt l t k)

/-- A record with every label one less. -/
def predLabels (w : List (List ℕ × ℕ × ℕ)) : List (List ℕ × ℕ × ℕ) :=
  w.map fun e => (e.1.map Nat.pred, e.2)

/-- The weight of a type as a sum over all entries. -/
theorem discWeight_eq_sum (w : List (List ℕ × ℕ × ℕ)) (s : Finset ℕ) (k : ℕ) :
    Manifold3.discWeight w s k =
      (w.map fun e => if e.1.toFinset = s ∧ e.2.1 = k then e.2.2 else 0).sum := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [Manifold3.discWeight, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> simp_all

/-- Sorted entries are determined by their labels. -/
theorem eq_of_toFinset_eq_of_mem_tetraList {d : ℕ × List (List ℕ)} {a b : List ℕ}
    (ha : a ∈ tetraList d) (hb : b ∈ tetraList d) (h : a.toFinset = b.toFinset) : a = b := by
  obtain ⟨k, -, rfl⟩ := mem_tetraList.1 ha
  obtain ⟨k', -, rfl⟩ := mem_tetraList.1 hb
  exact ((List.perm_ext_iff_of_nodup (nodup_sortLabels _ _) (nodup_sortLabels _ _)).2 fun v => by
    rw [← List.mem_toFinset, h, List.mem_toFinset]).eq_of_pairwise'
      (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _)

/-- **The record gives every type its coordinate.** -/
theorem discWeight_recordList (d : ℕ × List (List ℕ)) (l : List ℕ) {t k : ℕ}
    (ht : t < (tetraList d).length) (hk : k < 7) :
    Manifold3.discWeight (recordList d l) ((tetraList d).getD t []).toFinset k = coordAt l t k := by
  classical
  rw [discWeight_eq_sum, recordList, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, List.map_map]
  have hsum : ∀ (n : ℕ) (f : ℕ → ℕ),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := fun n f => rfl
  simp only [Function.comp_def, List.map_map, hsum]
  have hinj : ∀ u < (tetraList d).length,
      ((tetraList d).getD u []).toFinset = ((tetraList d).getD t []).toFinset → u = t := by
    intro u hu h
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ ht] at h
    exact (nodup_tetraList d).getElem_inj_iff.1
      (eq_of_toFinset_eq_of_mem_tetraList (List.getElem_mem _) (List.getElem_mem _) h)
  rw [Finset.sum_eq_single t, Finset.sum_eq_single k, if_pos ⟨rfl, rfl⟩]
  · exact fun j _ hj => if_neg fun h => hj h.2
  · exact fun h => absurd (Finset.mem_range.2 hk) h
  · exact fun u hu hne => Finset.sum_eq_zero fun j _ =>
      if_neg fun h => hne (hinj u (Finset.mem_range.1 hu) h.1)
  · exact fun h => absurd (Finset.mem_range.2 ht) h

/-- Whether a list is one of tetrahedra. -/
def isTetraListTest (d : ℕ × List (List ℕ)) : Bool :=
  d.2.all fun l => decide (l.length = 4) &&
    ((List.range 4).all fun i => decide (l.idxOf (l.getD i 0) = i)) &&
      l.all fun v => decide (1 ≤ v) && decide (v ≤ d.1)

/-- The test says that the list is one of tetrahedra. -/
theorem isTetrahedronList_of_test {d : ℕ × List (List ℕ)} (h : isTetraListTest d = true) :
    IsTetrahedronList d := by
  simp only [isTetraListTest, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  intro l hl
  obtain ⟨⟨h4, hidx⟩, hle⟩ := h l hl
  refine ⟨h4, List.nodup_iff_injective_getElem.2 fun p q e => Fin.ext ?_, hle⟩
  have hp := hidx p (h4 ▸ p.isLt)
  have hq := hidx q (h4 ▸ q.isLt)
  rw [List.getD_eq_getElem _ _ p.isLt] at hp
  rw [List.getD_eq_getElem _ _ q.isLt] at hq
  rw [← hp, ← hq]
  exact congrArg (l.idxOf ·) e

/-- A list of tetrahedra passes the test. -/
theorem isTetraListTest_of_isTetrahedronList {d : ℕ × List (List ℕ)} (h : IsTetrahedronList d) :
    isTetraListTest d = true := by
  simp only [isTetraListTest, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_range]
  refine fun l hl => ⟨⟨(h l hl).1, fun i hi => ?_⟩, (h l hl).2.2⟩
  have hi' : i < l.length := (h l hl).1.symm ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact (h l hl).2.1.idxOf_getElem i hi'

/-- The check of one step in its list. -/
def stepCheck (test : ℕ × List (List ℕ) → List ℕ → Bool)
    (cut : ℕ × List (List ℕ) → List ℕ → ℕ × List (List ℕ))
    (p : (ℕ × List (List ℕ)) × PlanStep) : Bool :=
  test p.1 p.2.1 && isTetraListTest p.2.2.1 && homeoTest (cut p.1 p.2.1) p.2.2.1 p.2.2.2

/-- Every component has a certificate of being one tetrahedron. -/
def endTest (d : ℕ × List (List ℕ)) (es : List HomeoCert) : Bool :=
  (componentsList d).all fun e => es.any fun cert => homeoTest e (4, [[1, 2, 3, 4]]) cert

/-- The steps of a plan, each with its list. -/
def stepList (d : ℕ × List (List ℕ)) (s : List PlanStep) :
    List ((ℕ × List (List ℕ)) × PlanStep) :=
  (List.range s.length).map fun i =>
    ((d :: s.map fun a => a.2.1).getD i (0, []), s.getD i ([], (0, []), ([], [], [], [], [])))

/-- A first step before the others. -/
theorem stepList_cons (d : ℕ × List (List ℕ)) (a : PlanStep) (s : List PlanStep) :
    stepList d (a :: s) = (d, a) :: stepList a.2.1 s := by
  simp [stepList, List.range_succ_eq_map, Function.comp_def]

/-- The test of a plan for a list. -/
def planTest (test : ℕ × List (List ℕ) → List ℕ → Bool)
    (cut : ℕ × List (List ℕ) → List ℕ → ℕ × List (List ℕ)) (d : ℕ × List (List ℕ))
    (s : List PlanStep) (es : List HomeoCert) : Bool :=
  (stepList d s).all (stepCheck test cut) &&
    endTest ((d :: s.map fun a => a.2.1).getD s.length (0, [])) es

/-- The records of the steps of a plan. -/
def planRecords (d : ℕ × List (List ℕ)) (s : List PlanStep) : List (List (List ℕ × ℕ × ℕ)) :=
  (stepList d s).map fun p => recordList p.1 p.2.1

/-- The inclusions of the steps of a plan, from the points of the cut lists. -/
def planMaps (pts : ℕ × List (List ℕ) → List ℕ → List (List ℕ)) (d : ℕ × List (List ℕ))
    (s : List PlanStep) : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) :=
  (stepList d s).map fun p =>
    (p.2.2.2.2.1, composePoints p.1.1 (pts p.1 p.2.1) p.2.2.2.1, p.2.2.2.2.2.1)

variable {test : ℕ × List (List ℕ) → List ℕ → Bool}
  {cut : ℕ × List (List ℕ) → List ℕ → ℕ × List (List ℕ)}

/-- The empty plan needs certificates of the components only. -/
theorem planTest_nil (d : ℕ × List (List ℕ)) (es : List HomeoCert) :
    planTest test cut d [] es = endTest d es := by
  simp [planTest, stepList]

/-- A plan is a step followed by a plan for the next list. -/
theorem planTest_cons (d : ℕ × List (List ℕ)) (a : PlanStep) (s : List PlanStep)
    (es : List HomeoCert) :
    planTest test cut d (a :: s) es =
      (stepCheck test cut (d, a) && planTest test cut a.2.1 s es) := by
  simp only [planTest, stepList_cons, List.map_cons, List.all_cons, List.length_cons,
    List.getD_cons_succ, Bool.and_assoc]

/-- The records of a step followed by a plan. -/
theorem planRecords_cons (d : ℕ × List (List ℕ)) (a : PlanStep) (s : List PlanStep) :
    planRecords d (a :: s) = recordList d a.1 :: planRecords a.2.1 s := by
  simp [planRecords, stepList_cons]

/-- The inclusions of a step followed by a plan. -/
theorem planMaps_cons (pts : ℕ × List (List ℕ) → List ℕ → List (List ℕ)) (d : ℕ × List (List ℕ))
    (a : PlanStep) (s : List PlanStep) : planMaps pts d (a :: s) =
      (a.2.2.2.1, composePoints d.1 (pts d a.1) a.2.2.1, a.2.2.2.2.1) :: planMaps pts a.2.1 s := by
  simp [planMaps, stepList_cons]

section Computability

variable {α : Type*} [Primcodable α]

/-- The record is primitive recursive. -/
theorem primrec_recordList : Primrec₂ recordList :=
  (list_flatMap (list_range.comp (list_length.comp (primrec_tetraList.comp fst)))
    (list_map (const (List.range 7))
      (Primrec.pair ((list_getD []).comp (primrec_tetraList.comp (fst.comp (fst.comp fst)))
          (snd.comp fst))
        (Primrec.pair snd
          (primrec_coordAt (snd.comp (fst.comp fst)) (snd.comp fst) snd))).to₂).to₂).to₂

/-- Lowering the labels of a record is primitive recursive. -/
theorem primrec_predLabels : Primrec predLabels :=
  list_map Primrec.id
    (Primrec.pair (list_map (fst.comp snd) (Primrec.pred.comp snd).to₂) (snd.comp snd)).to₂

/-- The test of lists of tetrahedra is primitive recursive. -/
theorem primrec_isTetraListTest : Primrec isTetraListTest :=
  primrec_list_all snd (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (list_length.comp snd) (const 4)).decide
    (primrec_list_all (const (List.range 4)) (Primrec.eq.comp
      (list_idxOf.comp ((list_getD 0).comp (snd.comp fst) snd) (snd.comp fst)) snd).decide.to₂))
    (primrec_list_all snd (Primrec.and.comp (nat_le.comp (const 1) snd).decide
      (nat_le.comp snd (fst.comp (fst.comp fst))).decide).to₂)).to₂

/-- The steps with their lists are primitive recursive. -/
theorem primrec_stepList : Primrec₂ stepList :=
  (list_map (list_range.comp (list_length.comp snd))
    (Primrec.pair ((list_getD (0, [])).comp (list_cons.comp (fst.comp fst)
        (list_map (snd.comp fst) (fst.comp (snd.comp snd)).to₂)) snd)
      ((list_getD ([], (0, []), ([], [], [], [], []))).comp (snd.comp fst) snd)).to₂).to₂

/-- The records of a plan are computable. -/
theorem computable_planRecords : Computable₂ planRecords :=
  (list_map primrec_stepList
    (primrec_recordList.comp (fst.comp snd) (fst.comp (snd.comp snd))).to₂).to_comp.to₂

/-- The inclusions of a plan are computable. -/
theorem computable_planMaps {pts : ℕ × List (List ℕ) → List ℕ → List (List ℕ)}
    (hpts : Primrec₂ pts) : Computable₂ (planMaps pts) :=
  (list_map primrec_stepList
    (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
      (Primrec.pair (primrec_composePoints (fst.comp (fst.comp snd))
          (hpts.comp (fst.comp snd) (fst.comp (snd.comp snd)))
          (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
        (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))))).to₂).to_comp.to₂

/-- A conjunction of computable tests is computable. -/
private theorem computable_and {f g : α → Bool} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

/-- A computable function of three arguments applied to computable ones. -/
private theorem computable_apply_three {X Y Z : Type} [Primcodable X] [Primcodable Y]
    [Primcodable Z] {F : X → Y → Z → Bool}
    (hF : Primrec fun q : (X × Y) × Z => F q.1.1 q.1.2 q.2) {a : α → X} {b : α → Y} {c : α → Z}
    (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun q => F (a q) (b q) (c q) :=
  hF.to_comp.comp ((ha.pair hb).pair hc)

/-- The check of a step is computable. -/
theorem computable_stepCheck (htest : Computable₂ test) (hcut : Computable₂ cut) :
    Computable (stepCheck test cut) := by
  have h1 : Computable fun p : (ℕ × List (List ℕ)) × PlanStep => test p.1 p.2.1 :=
    htest.comp Computable.fst (fst.comp snd).to_comp
  have h2 : Computable fun p : (ℕ × List (List ℕ)) × PlanStep => isTetraListTest p.2.2.1 :=
    (primrec_isTetraListTest.comp (fst.comp (snd.comp snd))).to_comp
  have h3 : Computable fun p : (ℕ × List (List ℕ)) × PlanStep => cut p.1 p.2.1 :=
    hcut.comp Computable.fst (fst.comp snd).to_comp
  exact computable_and (computable_and h1 h2) (computable_apply_three primrec_homeoTest h3
    (fst.comp (snd.comp snd)).to_comp (snd.comp (snd.comp snd)).to_comp)

/-- The check of the last list is computable. -/
theorem computable_endTest : Computable₂ endTest := by
  have hh : Computable₂ fun (e : ℕ × List (List ℕ)) (cert : HomeoCert) =>
      homeoTest e (4, [[1, 2, 3, 4]]) cert :=
    (computable_apply_three primrec_homeoTest Computable.fst (Computable.const _)
      Computable.snd).to₂
  have h2 : Computable fun x : ((ℕ × List (List ℕ)) × List HomeoCert) × (ℕ × List (List ℕ)) =>
      x.1.2.any fun cert => homeoTest x.2 (4, [[1, 2, 3, 4]]) cert :=
    Conjugacy.computable_any (Computable.snd.comp Computable.fst)
      (hh.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
  exact (Conjugacy.computable_all (computable_componentsList.comp Computable.fst) h2.to₂).to₂

/-- **The test of plans is computable.** -/
theorem computable_planTest (htest : Computable₂ test) (hcut : Computable₂ cut) :
    Computable fun q : (ℕ × List (List ℕ)) × List PlanStep × List HomeoCert =>
      planTest test cut q.1 q.2.1 q.2.2 := by
  have hlast : Primrec fun q : (ℕ × List (List ℕ)) × List PlanStep × List HomeoCert =>
      (q.1 :: q.2.1.map fun a => a.2.1).getD q.2.1.length (0, []) :=
    (list_getD (0, [])).comp (list_cons.comp fst
      (list_map (fst.comp snd) (fst.comp (snd.comp snd)).to₂)) (list_length.comp (fst.comp snd))
  exact Primrec.and.to_comp.comp
    (Conjugacy.computable_all (primrec_stepList.comp fst (fst.comp snd)).to_comp
      ((computable_stepCheck htest hcut).comp Computable.snd).to₂)
    (computable_endTest.comp hlast.to_comp (snd.comp snd).to_comp)

end Computability

end NormalSurfaces.Haken
