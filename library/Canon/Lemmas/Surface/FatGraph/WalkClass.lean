/-
The fundamental group of the space of a fat graph by closed edge paths.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Surface.FatGraph.WalkPath
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Finiteness

/-!
# Classes of closed edge paths

Closed edge paths at a vertex give all classes of loops there.  A product of classes is the class
of the concatenation in the opposite order, as in Mathlib's fundamental group.

* `Surface.FatGraph.IsWalk.toClass`: the class of a closed edge path.
* `Surface.FatGraph.IsWalk.exists_conj_of_isConj`: conjugate classes come from conjugate paths.
* `Surface.FatGraph.exists_toClass_list_prod`: products of classes of short paths.
* `Surface.FatGraph.IsWalk.transport_map_toClass`: classes under maps of graphs.
* `Surface.FatGraph.exists_finset_toClass`: a finite generating set with a bound on lengths.
-/

noncomputable section

open unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map fromPath)

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {u v w : G.Dart} {l m : List G.Dart}

/-- The class of a closed edge path. -/
def IsWalk.toClass (h : G.IsWalk u l u) : FundamentalGroup G.Space (Space.mk u 0) :=
  fromPath (Path.Homotopic.Quotient.mk h.toPath)

theorem IsWalk.toClass_congr (h : G.IsWalk u l u) (h' : G.IsWalk u m u) (he : G.PathEquiv l m) :
    h.toClass = h'.toClass :=
  congrArg fromPath (Quotient.sound (h.homotopic_toPath h' he))

theorem IsWalk.pathEquiv_of_toClass_eq (h : G.IsWalk u l u) (h' : G.IsWalk u m u)
    (he : h.toClass = h'.toClass) : G.PathEquiv l m :=
  h.pathEquiv_of_homotopic h' (Quotient.exact he)

theorem IsWalk.toClass_nil (h : G.IsWalk u [] u) : h.toClass = 1 :=
  congrArg fromPath (Quotient.sound (homotopic_of_forall fun t => by simp [h.toPath_nil]))

theorem IsWalk.toClass_append (h : G.IsWalk u l u) (h' : G.IsWalk u m u) :
    (h.append h').toClass = h'.toClass * h.toClass :=
  congrArg fromPath (Quotient.sound (h.homotopic_toPath_append h'))

theorem IsWalk.toClass_revWalk (h : G.IsWalk u l u) : h.revWalk.toClass = h.toClass⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← h.toClass_append h.revWalk, (h.append h.revWalk).toClass_congr (isWalk_refl u)
    (pathEquiv_self_revWalk l), IsWalk.toClass_nil]

/-- Every class is the class of a closed edge path. -/
theorem exists_toClass_eq (a : FundamentalGroup G.Space (Space.mk u 0)) :
    ∃ (l : List G.Dart) (h : G.IsWalk u l u), h.toClass = a := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  obtain ⟨l, h, hl⟩ := exists_walk_homotopic p
  exact ⟨l, h, (congrArg fromPath ((Quotient.sound hl.symm).trans hp) : _ = a)⟩

/-- Conjugate classes come from conjugate edge paths. -/
theorem IsWalk.exists_conj_of_isConj (h : G.IsWalk u l u) (h' : G.IsWalk u m u)
    (hc : IsConj h.toClass h'.toClass) :
    ∃ z, G.IsWalk u z u ∧ G.PathEquiv m (z ++ l ++ G.revWalk z) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  obtain ⟨z, hz, rfl⟩ := exists_toClass_eq c
  refine ⟨_, hz.revWalk, ?_⟩
  refine h'.pathEquiv_of_toClass_eq ((hz.revWalk.append h).append hz.revWalk.revWalk) ?_
  rw [← hc, (hz.revWalk.append h).toClass_append hz.revWalk.revWalk, hz.revWalk.toClass_append h,
    hz.revWalk.toClass_revWalk, hz.toClass_revWalk, inv_inv, mul_assoc]

/-- A product of classes of short edge paths is the class of a short edge path. -/
theorem exists_toClass_list_prod {L : ℕ} (ls : List (FundamentalGroup G.Space (Space.mk u 0)))
    (hls : ∀ a ∈ ls, ∃ (l : List G.Dart) (h : G.IsWalk u l u), h.toClass = a ∧ l.length ≤ L) :
    ∃ (l : List G.Dart) (h : G.IsWalk u l u),
      h.toClass = ls.prod ∧ l.length ≤ L * ls.length := by
  induction ls with
  | nil => exact ⟨[], isWalk_refl u, IsWalk.toClass_nil _, by simp⟩
  | cons a ls ih =>
    obtain ⟨l, h, hl, hlen⟩ := hls a List.mem_cons_self
    obtain ⟨m, h', hm, hlen'⟩ := ih fun b hb => hls b (List.mem_cons_of_mem _ hb)
    refine ⟨m ++ l, h'.append h, by rw [h'.toClass_append h, hl, hm, List.prod_cons], ?_⟩
    rw [List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- The action of a map of graphs on classes, moved back along an edge path. -/
theorem IsWalk.transport_map_toClass {g : WalkMap G G} {F : C(G.Space, G.Space)}
    (hF : g.IsSpaceMap F) (h : G.IsWalk u l u) (hq : G.IsWalk (g.base u) m u) :
    fundamentalGroupMulEquivOfPath (hq.toPath.cast (hF.map_vertex u) rfl)
        (map F (Space.mk u 0) h.toClass) =
      (hq.revWalk.append ((g.isWalk_wordImage h).append hq)).toClass := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  refine Quotient.sound (?_ : ((hq.toPath.cast (hF.map_vertex u) rfl).symm.trans
    ((h.toPath.map F.continuous).trans (hq.toPath.cast (hF.map_vertex u) rfl))).Homotopic _)
  refine Path.Homotopic.trans ?_
    (hq.revWalk.homotopic_toPath_append ((g.isWalk_wordImage h).append hq)).symm
  refine Path.Homotopic.trans ((Path.Homotopic.refl _).hcomp
    ((h.homotopic_map_toPath hF).hcomp (Path.Homotopic.refl _))) ?_
  refine Path.Homotopic.trans (homotopic_of_forall fun t => ?_)
    ((Path.Homotopic.refl _).hcomp ((g.isWalk_wordImage h).homotopic_toPath_append hq).symm)
  rw [hq.toPath_revWalk]
  simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Function.comp_apply]

/-- In a connected graph the classes of closed edge paths are products of as many elements of a
fixed finite set as they have darts, and one more. -/
theorem exists_finset_toClass (hconn : ∀ d, ∃ l, G.IsWalk u l d) :
    ∃ E : Finset (FundamentalGroup G.Space (Space.mk u 0)),
      Subgroup.closure (E : Set (FundamentalGroup G.Space (Space.mk u 0))) = ⊤ ∧
        ∀ (l : List G.Dart) (h : G.IsWalk u l u), ∃ ls : List _, (∀ a ∈ ls, a ∈ E) ∧
          ls.prod = h.toClass ∧ ls.length ≤ l.length + 1 := by
  classical
  have hconn' : ∀ d, ∃ l, G.IsWalk u l d ∧ (d = u → l = []) := fun d => by
    by_cases hd : d = u
    · exact ⟨[], hd ▸ isWalk_refl u, fun _ => rfl⟩
    · obtain ⟨l, hl⟩ := hconn d
      exact ⟨l, hl, fun h => absurd h hd⟩
  choose P hP hP0 using hconn'
  -- the loop of a dart `p.2` seen from a dart `p.1` of its tail, and of a dart at the base point
  let step : G.Dart × G.Dart → FundamentalGroup G.Space (Space.mk u 0) := fun p =>
    if hp : G.SameVertex p.1 p.2 then
      (((hP p.1).congr_end hp).append ((isWalk_singleton p.2).append (hP _).revWalk)).toClass
    else 1
  let last : G.Dart → FundamentalGroup G.Space (Space.mk u 0) := fun d =>
    if hd : G.SameVertex d u then ((hP d).congr_end hd).toClass else 1
  set E := Finset.univ.image step ∪ Finset.univ.image last
  have key : ∀ (l : List G.Dart) (v : G.Dart) (h : G.IsWalk v l u),
      ∃ ls : List _, (∀ a ∈ ls, a ∈ E) ∧ ls.prod = ((hP v).append h).toClass ∧
        ls.length ≤ l.length + 1 := by
    intro l
    induction l with
    | nil =>
      intro v h
      refine ⟨[last v], fun a ha => ?_, ?_, le_rfl⟩
      · rw [List.mem_singleton.1 ha]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      · rw [List.prod_singleton]
        have hd : G.SameVertex v u := h
        simp only [last, dif_pos hd]
        exact IsWalk.toClass_congr _ _ (PathEquiv.of_eq (List.append_nil _).symm)
    | cons a l ih =>
      intro v h
      obtain ⟨ls, hls, hprod, hlen⟩ := ih (G.τ a) h.2
      refine ⟨ls ++ [step (v, a)], fun b hb => ?_, ?_,
        by simpa using hlen⟩
      · rcases List.mem_append.1 hb with hb | hb
        · exact hls b hb
        · rw [List.mem_singleton.1 hb]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · have hv : G.SameVertex (v, a).1 (v, a).2 := h.1
        rw [List.prod_append, List.prod_singleton, hprod]
        simp only [step, dif_pos hv]
        rw [← IsWalk.toClass_append]
        refine IsWalk.toClass_congr _ _ ?_
        simp only [List.append_assoc, List.singleton_append]
        refine (PathEquiv.refl _).append ((PathEquiv.refl [a]).append ?_)
        have e := (pathEquiv_revWalk_self (P (G.τ a))).append (PathEquiv.refl l)
        simp only [List.append_assoc, List.nil_append] at e
        exact e
  have hbound : ∀ (l : List G.Dart) (h : G.IsWalk u l u), ∃ ls : List _, (∀ a ∈ ls, a ∈ E) ∧
      ls.prod = h.toClass ∧ ls.length ≤ l.length + 1 := fun l h => by
    obtain ⟨ls, hls, hprod, hlen⟩ := key l u h
    exact ⟨ls, hls, hprod.trans (IsWalk.toClass_congr _ _
      (PathEquiv.of_eq (by rw [hP0 u rfl]; rfl))), hlen⟩
  refine ⟨E, eq_top_iff.2 fun a _ => ?_, hbound⟩
  obtain ⟨l, h, rfl⟩ := exists_toClass_eq a
  obtain ⟨ls, hls, hprod, -⟩ := hbound l h
  rw [← hprod]
  exact list_prod_mem fun b hb => Subgroup.subset_closure (hls b hb)

end FatGraph

end Surface

end
