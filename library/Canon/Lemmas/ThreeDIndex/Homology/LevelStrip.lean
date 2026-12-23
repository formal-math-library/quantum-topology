/-
Two systems of curves with one height: the balance of the differences of their turnings.
-/
import Canon.Lemmas.ThreeDIndex.Homology.LevelLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval

/-!
# The strip between two level lifts

Let two systems of curves on a flat dart surface have turnings that differ by `u` at the vertices
and by `κ` in the triangles, and let no component of either have the flux of a combination of
vertex links.  In a large cyclic cover their lifts at two distant levels bound a strip, whose
vertices and centres are counted by the regions, and so `2 ∑ u + ∑ κ = 0`.
-/

noncomputable section

open Finset

namespace TuraevViro.DartSurface

open LevelSelect

variable {D Δ V : Type*} {K : DartSurface D Δ V} [Fintype D] [Fintype Δ] [DecidableEq D]
  [DecidableEq Δ] [Fintype V] [DecidableEq V]

/-- Every component has a flux that no combination of vertex links has. -/
def Curves.IsEssential (A : K.Curves) : Prop :=
  ∀ c i, i < (A.arcs c).length → ∀ ε,
    (fun s => (componentFlux A (c, i) ε s : ℚ)) ∉ Submodule.span ℚ (Set.range K.linkFlux)

/-- A list of weights, padded with zeros, has the sum of the list. -/
theorem sum_range_getD (L : List (Bool × ℤ)) : ∀ n, L.length ≤ n →
    ∑ k ∈ range n, (L.getD k (true, 0)).2 = (L.map Prod.snd).sum := by
  induction L with
  | nil => intro n _; simp
  | cons a L ih =>
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by simp at hn; omega)
    rw [sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih n (by simpa using hn)]

variable {N : ℕ} [NeZero N] {A B : K.Curves} {o : Δ → ℤ} {m : ZMod N} {U : (A.cover N).Curves}

variable (A N) in
/-- The sum over the copies and the intervals of a side. -/
def sideSum (U : (A.cover N).Curves) : (U.counts.Interval → ℚ) →ₗ[ℚ] (D → ℚ) where
  toFun f s := ∑ n : ZMod N, ∑ k : Fin (U.counts.sideLen (s, n) + 1), f ⟨(s, n), k⟩
  map_add' f g := funext fun s => by simp [sum_add_distrib]
  map_smul' c f := funext fun s => by simp [mul_sum]

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] in
/-- The link of a lifted vertex maps to the link of the vertex. -/
theorem sideSum_linkCycle (v : V × ZMod N) :
    sideSum N A U (U.counts.linkCycle v) = K.linkFlux v.1 := by
  classical
  funext s
  obtain ⟨v, h⟩ := v
  simp only [sideSum, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [ArcCounts.linkCycle, sum_sub_distrib, linkFlux]
  have hz : ∀ (n : ZMod N) (r : ℚ),
      ∑ k : Fin (U.counts.sideLen (s, n) + 1), (if (k : ℕ) = 0 then r else 0) = r := fun n r => by
    rw [sum_eq_single 0 (fun k _ hk => by
      rw [if_neg (fun h : (k : ℕ) = 0 => hk (Fin.ext h))]) (fun h => absurd (mem_univ _) h)]
    simp
  have hl : ∀ (n : ZMod N) (r : ℚ), ∑ k : Fin (U.counts.sideLen (s, n) + 1),
      (if (k : ℕ) = U.counts.sideLen (s, n) then r else 0) = r := fun n r => by
    rw [sum_eq_single (Fin.last _) (fun k _ hk => by
      rw [if_neg (fun h : (k : ℕ) = U.counts.sideLen (s, n) => hk (Fin.ext h))])
      (fun h => absurd (mem_univ _) h)]
    simp
  simp only [ite_and]
  have hsum : ∀ c, ∑ n : ZMod N,
      (if (A.cover N).vert (c, n) = (v, h) then (1 : ℚ) else 0) =
        if K.vert c = v then 1 else 0 := fun c => by
    have : ∀ n : ZMod N, (A.cover N).vert (c, n) = (v, h) ↔
        n = h - (A.turn c : ℤ) ∧ K.vert c = v := fun n => by
      show (K.vert c, n + (A.turn c : ℤ)) = (v, h) ↔ _
      rw [Prod.mk.injEq, eq_sub_iff_add_eq, and_comm]
    simp only [this, ite_and, sum_ite_eq', mem_univ, if_true]
  exact congrArg₂ (· - ·) ((sum_congr rfl fun n _ => hz n _).trans (hsum (K.next s)))
    ((sum_congr rfl fun n _ => hl n _).trans (hsum (K.next (K.next s))))

variable (o m) in
/-- The weights of a component at the lifted positions. -/
def liftWeight (a : D × ℕ) (ε : Bool) (x : D × ZMod N) (q : ℕ) : ℤ :=
  ((lift (K := K) Prod.fst o m (weightedArcs B a ε) x).getD q (true, 0)).2

/-- The lifted crossings of a weighted side. -/
def liftedSide (o : Δ → ℤ) (m : ZMod N) (B : K.Curves) (a : D × ℕ) (ε : Bool) (x : D × ZMod N) :
    List (Bool × ℤ) :=
  select Prod.fst m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2))
    (K.sideList negItem (weightedArcs B a ε) x.1)

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] [DecidableEq V]
  [NeZero N] in
/-- Corner heights do not see weights. -/
theorem cornerHeight_weightedArcs (a : D × ℕ) (ε : Bool) (x : D × ZMod N) :
    cornerHeight (K := K) Prod.fst o (weightedArcs B a ε) x =
      cornerHeight (K := K) id o B.arcs x := by
  simp [cornerHeight, descent_weightedArcs, Curves.turn]

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] [DecidableEq V]
  [NeZero N] in
/-- A weighted side forgets to the side. -/
theorem map_sideList_weightedArcs (a : D × ℕ) (ε : Bool) (s : D) :
    (K.sideList negItem (weightedArcs B a ε) s).map Prod.fst = K.sideList not B.arcs s := by
  simp [sideList, List.map_append, List.map_reverse, ← map_weightedArcs B a ε, negItem,
    Function.comp_def]

variable (hU : IsEmbedded A B o m U) (ho : IsShift A id o B.arcs)

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] [DecidableEq V]
  [NeZero N] in
include hU in
/-- The value of the lifted weights at a crossing of a side. -/
theorem sideValue_liftWeight (a : D × ℕ) (ε : Bool) (x : D × ZMod N) (k : ℕ) :
    U.counts.sideValue (liftWeight (K := K) (B := B) o m a ε) x k =
      ((liftedSide o m B a ε x).getD k (true, 0)).2 := by
  have hL : liftedSide o m B a ε x =
      lift (K := K) Prod.fst o m (weightedArcs B a ε) (K.next x.1, x.2) ++
        (lift (K := K) Prod.fst o m (weightedArcs B a ε)
          (K.next (K.next x.1), x.2)).reverse.map negItem := by
    have := sideList_lift A Prod.fst negItem (fun _ => rfl) o m (weightedArcs B a ε) x
    rw [cornerHeight_weightedArcs] at this
    exact this.symm
  rw [hL]
  set P := lift (K := K) Prod.fst o m (weightedArcs B a ε) (K.next x.1, x.2) with hP
  set Q := lift (K := K) Prod.fst o m (weightedArcs B a ε) (K.next (K.next x.1), x.2) with hQ
  have hlen : ∀ z, (lift (K := K) Prod.fst o m (weightedArcs B a ε) z).length =
      (lift (K := K) id o m B.arcs z).length := fun z => by
    rw [← map_lift_weightedArcs a ε z, List.length_map]
  simp only [ArcCounts.sideValue]
  change (if k < U.counts.len ((A.cover N).next x) then (P.getD k (true, 0)).2
    else if k < U.counts.sideLen x then -(Q.getD (U.counts.sideLen x - 1 - k) (true, 0)).2
    else 0) = _
  by_cases h : P = [] ∧ Q = []
  · simp [h.1, h.2]
  have hne : select id m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2))
      (K.sideList not B.arcs x.1) ≠ [] := by
    rw [← sideList_lift A id not (fun _ => rfl)]
    intro he
    have he' := congrArg List.length he
    simp only [sideList, List.length_append, List.length_map, List.length_reverse,
      List.length_nil, Nat.add_eq_zero_iff] at he'
    exact h ⟨List.eq_nil_of_length_eq_zero ((hlen _).trans he'.1),
      List.eq_nil_of_length_eq_zero ((hlen _).trans he'.2)⟩
  obtain ⟨e1, e2, -⟩ := sideLen_eq_of_ne_nil hU hne
  have l1 : U.counts.len ((A.cover N).next x) = P.length := by
    rw [hP, hlen]; exact congrArg List.length e1
  have l2 : U.counts.len ((A.cover N).next ((A.cover N).next x)) = Q.length := by
    rw [hQ, hlen]; exact congrArg List.length e2
  simp only [ArcCounts.sideLen, l1, l2]
  by_cases h1 : k < P.length
  · rw [if_pos h1, List.getD_append _ _ _ _ h1]
  rw [if_neg h1, List.getD_append_right _ _ _ _ (not_lt.1 h1)]
  by_cases h2 : k < P.length + Q.length
  · rw [if_pos h2, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_reverse, negItem]
    congr 3
    omega
  · rw [if_neg h2, List.getD_eq_default _ _ (by simp; omega)]

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] [DecidableEq V]
  [NeZero N] in
include hU in
/-- Lifted crossings are crossings of the curves in the cover. -/
theorem length_liftedSide_le (a : D × ℕ) (ε : Bool) (x : D × ZMod N) :
    (liftedSide o m B a ε x).length ≤ U.counts.sideLen x ∧
      (liftedSide o m B a ε x ≠ [] → (liftedSide o m B a ε x).length = U.counts.sideLen x) := by
  have hlen : (liftedSide o m B a ε x).length =
      (select id m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2))
        (K.sideList not B.arcs x.1)).length := by
    rw [liftedSide, ← map_sideList_weightedArcs a ε, select_map Prod.fst id Prod.fst fun _ => rfl,
      List.length_map]
  by_cases h : select id m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2))
      (K.sideList not B.arcs x.1) = []
  · rw [h] at hlen
    rw [List.length_nil] at hlen
    exact ⟨by omega, fun hne => absurd (List.eq_nil_of_length_eq_zero hlen) hne⟩
  · obtain ⟨-, -, e3⟩ := sideLen_eq_of_ne_nil hU h
    exact ⟨by omega, fun _ => by omega⟩

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] [DecidableEq V]
  [NeZero N] in
include hU ho in
/-- Lifted weights fit. -/
theorem isFitting_liftWeight (a : D × ℕ) (ε : Bool) :
    U.counts.IsFitting (liftWeight (K := K) (B := B) o m a ε) := by
  intro x k hk
  rw [sideValue_liftWeight hU, sideValue_liftWeight hU]
  have hglue : liftedSide o m B a ε ((A.cover N).glue x) =
      (liftedSide o m B a ε x).reverse.map negItem := by
    have := sideList_lift_glue A Prod.fst negItem (fun _ => rfl) m (o := o)
      (L := weightedArcs B a ε)
      (fun s => by simpa [descent_weightedArcs, Curves.turn] using ho s)
      (weightedArcs_glue B a ε) x
    rw [sideList_lift A Prod.fst negItem (fun _ => rfl),
      sideList_lift A Prod.fst negItem (fun _ => rfl), cornerHeight_weightedArcs,
      cornerHeight_weightedArcs] at this
    exact this
  rw [hglue]
  by_cases h : liftedSide o m B a ε x = []
  · simp [h]
  have hl := (length_liftedSide_le hU a ε x).2 h
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
  simp only [List.getElem_map, List.getElem_reverse, negItem]
  congr 3
  omega

omit [Fintype Δ] [DecidableEq Δ] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
include hU in
/-- The cycle beside lifted weights maps to the flux of the component. -/
theorem sideSum_besideCycle (a : D × ℕ) (ε : Bool) :
    sideSum N A U (U.counts.besideCycle (liftWeight (K := K) (B := B) o m a ε)) =
      fun s => (componentFlux B a ε s : ℚ) := by
  funext s
  simp only [sideSum, LinearMap.coe_mk, AddHom.coe_mk]
  have hside : ∀ n : ZMod N, ∑ k : Fin (U.counts.sideLen (s, n) + 1),
      U.counts.besideCycle (liftWeight (K := K) (B := B) o m a ε) ⟨(s, n), k⟩ =
        (((liftedSide o m B a ε (s, n)).map Prod.snd).sum : ℤ) := fun n => by
    simp only [ArcCounts.besideCycle, sum_sub_distrib]
    set g := U.counts.sideValue (liftWeight (K := K) (B := B) o m a ε) (s, n) with hg
    set S := U.counts.sideLen (s, n)
    rw [Fin.sum_univ_eq_sum_range (fun k => ((max (g k) 0 : ℤ) : ℚ)),
      Fin.sum_univ_eq_sum_range
        (fun k => (((if k = 0 then 0 else max (-g (k - 1)) 0) : ℤ) : ℚ)),
      sum_range_succ, sum_range_succ']
    have hlast : g S = 0 := by
      rw [hg, sideValue_liftWeight hU, List.getD_eq_default _ _ (length_liftedSide_le hU a ε _).1]
    have hmax : ∀ z : ℤ, max z 0 - max (-z) 0 = z := fun z => by omega
    simp only [hlast, if_neg (Nat.succ_ne_zero _), if_true, Nat.add_sub_cancel, max_self,
      Int.cast_zero, add_zero, ← sum_sub_distrib, ← Int.cast_sub, hmax]
    rw [← Int.cast_sum]
    refine congrArg Int.cast ?_
    rw [← sum_range_getD _ S (length_liftedSide_le hU a ε _).1]
    exact sum_congr rfl fun k _ => sideValue_liftWeight hU a ε (s, n) k
  simp only [hside, ← Int.cast_sum]
  refine congrArg Int.cast ?_
  simp only [liftedSide, componentFlux, cornerHeight]
  simp only [add_assoc]
  exact sum_select Prod.fst Prod.snd m _ _

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] in
include hU ho in
/-- An interval beside a lifted crossing has fitting values as wanted for the count of regions. -/
theorem exists_witness (hB : B.IsEssential) (x : U.counts.Interval)
    (hx : select id m (cornerHeight (K := K) id o B.arcs (K.next x.1.1, x.1.2))
      (K.sideList not B.arcs x.1.1) ≠ []) :
    ∃ e, U.counts.IsFitting e ∧
      (∀ s k, k < U.counts.sideLen s → 0 < U.counts.sideValue e s k →
        Relation.EqvGen U.counts.Adj (U.counts.node x) (U.counts.pieceAt s k)) ∧
      (∀ s k, k < U.counts.sideLen s → U.counts.sideValue e s k < 0 →
        Relation.EqvGen U.counts.Adj (U.counts.node x) (U.counts.pieceAt s (k + 1))) ∧
      sideSum N A U (U.counts.besideCycle e) ∉ Submodule.span ℚ (Set.range K.linkFlux) := by
  obtain ⟨y, k, hk⟩ := x
  simp only at hx
  obtain ⟨-, -, e3⟩ := sideLen_eq_of_ne_nil hU hx
  have hpos : 0 < U.counts.sideLen y := by
    rw [e3]; exact List.length_pos_iff.2 hx
  set q := if k < U.counts.sideLen y then k else k - 1 with hq
  obtain ⟨j, hj, hc, hjq⟩ := exists_selectPos_eq id (q := q) (l := K.sideList not B.arcs y.1)
    (m := m) (h := cornerHeight (K := K) id o B.arcs (K.next y.1, y.2))
    (by rw [← e3, hq]; split_ifs <;> omega)
  set b := (K.sideList not B.arcs y.1)[j] with hb
  set ε := if q = k then b else !b with hε
  have hnode : U.counts.node ⟨y, ⟨k, hk⟩⟩ = arcSide A B o m U ε (crossingArc B y.1 j) := by
    rw [← pieceAt_eq_arcSide hU ε hj hc, hjq]
    show U.counts.pieceAt y k = _
    congr 1
    rw [← hb, hε]
    have : q = k ∨ q + 1 = k := by rw [hq]; split_ifs <;> omega
    rcases this with h | h
    · simp [h]
    · rw [if_neg (by omega : ¬q = k), if_neg (by cases b <;> simp)]
      omega
  set a := crossingArc B y.1 j with ha
  have ha' : a.2 < (B.arcs a.1).length := by
    rw [B.length_sideList] at hj
    simp only [ArcCounts.sideLen, Curves.counts] at hj
    simp only [ha, crossingArc]
    split_ifs with h
    · exact h
    · simp only [ArcCounts.sideLen, Curves.counts]; omega
  have key : ∀ (s : D × ZMod N) (k : ℕ), k < U.counts.sideLen s →
      U.counts.sideValue (liftWeight (K := K) (B := B) o m a ε) s k ≠ 0 →
        Relation.EqvGen U.counts.Adj (U.counts.node ⟨y, ⟨_, hk⟩⟩) (U.counts.pieceAt s
          (k + if 0 < U.counts.sideValue (liftWeight (K := K) (B := B) o m a ε) s k then 0
            else 1)) := by
    intro s k _ hne
    have hkl : k < (liftedSide o m B a ε s).length := by
      by_contra h
      rw [sideValue_liftWeight hU, List.getD_eq_default _ _ (not_lt.1 h)] at hne
      exact hne rfl
    obtain ⟨i, hi, hci, hik⟩ := exists_selectPos_eq Prod.fst hkl
    have hsel := getElem?_selectPos Prod.fst hi hci
    rw [hik] at hsel
    have hval : U.counts.sideValue (liftWeight (K := K) (B := B) o m a ε) s k =
        ((K.sideList negItem (weightedArcs B a ε) s.1)[i]).2 := by
      rw [sideValue_liftWeight hU, List.getD_eq_getElem?_getD]
      exact congrArg (fun z => (Option.getD z (true, 0)).2) hsel
    have hfst : ((K.sideList negItem (weightedArcs B a ε) s.1)[i]).1 =
        (K.sideList not B.arcs s.1)[i]'(by
          rwa [← map_sideList_weightedArcs a ε, List.length_map]) := by
      rw [getElem_sideList_weightedArcs]
    have hi' : i < (K.sideList not B.arcs s.1).length := by
      rwa [← map_sideList_weightedArcs a ε, List.length_map]
    have hdesc : descent Prod.fst ((K.sideList negItem (weightedArcs B a ε) s.1).take i) =
        descent id ((K.sideList not B.arcs s.1).take i) := by
      rw [← map_sideList_weightedArcs a ε, ← List.map_take]
      simp [descent, List.map_map, Function.comp_def]
    rw [hdesc, hfst] at hci
    have hpos' : selectPos id m (cornerHeight (K := K) id o B.arcs (K.next s.1, s.2))
        (K.sideList not B.arcs s.1) i = k := by
      rw [← hik, selectPos, selectPos, ← map_sideList_weightedArcs a ε, ← List.map_take,
        select_map Prod.fst id Prod.fst fun _ => rfl, List.length_map]
    rw [getElem_sideList_weightedArcs] at hval
    simp only [componentWeight] at hval
    by_cases hlink : Relation.EqvGen (ArcStep B) a (crossingArc B s.1 i)
    swap
    · rw [if_neg hlink] at hval
      exact absurd hval hne
    rw [if_pos hlink] at hval
    have hs := pieceAt_eq_arcSide hU ε hi' hci
    rw [hpos'] at hs
    have hsign : (if 0 < U.counts.sideValue (liftWeight (K := K) (B := B) o m a ε) s k then 0
        else 1 : ℕ) = if (K.sideList not B.arcs s.1)[i] = ε then 0 else 1 := by
      rw [hval]
      split_ifs <;> simp_all
    rw [hsign, hs, hnode]
    exact eqvGen_arcSide hU ho ε hlink
  refine ⟨_, isFitting_liftWeight hU ho a ε, fun s k hk h => ?_, fun s k hk h => ?_, ?_⟩
  · simpa [h] using key s k hk h.ne'
  · simpa [not_lt.2 h.le] using key s k hk h.ne
  · rw [sideSum_besideCycle hU]
    exact hB a.1 a.2 ha' ε

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] [Fintype V] [DecidableEq V]
  [NeZero N] in
/-- Curves fit their own height with no offsets. -/
theorem isShift_self (A : K.Curves) : IsShift A id (fun _ => 0) A.arcs := fun s => by
  simp [Curves.height, Curves.turn]

omit [DecidableEq D] hU ho in
/-- The cover of a flat surface is flat. -/
theorem isFlat_cover (hflat : K.IsFlat) (A : K.Curves) : (A.cover N).IsFlat := by
  classical
  intro Z hZ
  let fib : Δ → Finset (ZMod N) := fun t => univ.filter fun n => (t, n) ∈ Z
  have hclosed : ∀ s (n : ZMod N), ((K.tri s, n) ∈ Z ↔
      (K.tri (K.glue s), n + (A.height s : ℤ)) ∈ Z) := fun s n => by
    refine ⟨hZ (s, n), fun h => ?_⟩
    have h' := hZ (K.glue s, n + (A.height s : ℤ)) h
    have e := (A.cover N).glue_glue (s, n)
    change (A.cover N).glue (K.glue s, n + (A.height s : ℤ)) = (s, n) at e
    rw [e] at h'
    exact h'
  have hcard : ∀ s, (fib (K.tri (K.glue s))).card = (fib (K.tri s)).card := fun s => by
    symm
    refine card_bij (fun n _ => n + (A.height s : ℤ)) (fun n hn => ?_)
      (fun a _ b _ h => add_right_cancel h) fun n hn => ⟨n - (A.height s : ℤ), ?_, by simp⟩
    · simp only [fib, mem_filter, mem_univ, true_and] at hn ⊢
      exact (hclosed s n).1 hn
    · simp only [fib, mem_filter, mem_univ, true_and] at hn ⊢
      exact (hclosed s _).2 (by simpa using hn)
  -- the copies of a vertex
  have hvert : ∀ a b, K.vert a = K.vert b → ∀ h : ZMod N,
      ((K.tri a, h - (A.turn a : ℤ)) ∈ Z ↔ (K.tri b, h - (A.turn b : ℤ)) ∈ Z) := by
    suffices ∀ a b,
        Relation.EqvGen (fun x y => y = K.next (K.next (K.glue (K.next (K.next x))))) a b →
          ∀ h : ZMod N,
            ((K.tri a, h - (A.turn a : ℤ)) ∈ Z ↔ (K.tri b, h - (A.turn b : ℤ)) ∈ Z) from
      fun a b hab => this a b (K.vert_connected a b hab)
    intro a b hab
    induction hab with
    | rel a b hab =>
      subst hab
      intro h
      have h' := hclosed (K.next (K.next a)) (h - (A.turn a : ℤ))
      rw [K.tri_next, K.tri_next] at h'
      rw [h', K.tri_next, K.tri_next, Curves.height, K.next_three]
      push_cast
      ring_nf
    | refl => exact fun _ => Iff.rfl
    | symm _ _ _ ih => exact fun h => (ih h).symm
    | trans _ _ _ _ _ ih ih' => exact fun h => (ih h).trans (ih' h)
  let deg : V → ℕ := fun v => (fib (K.tri (Function.surjInv K.vert_surjective v))).card
  have hdeg : ∀ c, deg (K.vert c) = (fib (K.tri c)).card := fun c => by
    set b := Function.surjInv K.vert_surjective (K.vert c)
    have he : K.vert b = K.vert c := Function.surjInv_eq _ _
    refine card_bij (fun n _ => n + (A.turn b : ℤ) - (A.turn c : ℤ)) (fun n hn => ?_)
      (fun p _ q _ h => by simpa using h)
      fun n hn => ⟨n + (A.turn c : ℤ) - (A.turn b : ℤ), ?_, by ring⟩
    · simp only [fib, mem_filter, mem_univ, true_and] at hn ⊢
      exact (hvert b c he (n + (A.turn b : ℤ))).1 (by simpa using hn)
    · simp only [fib, mem_filter, mem_univ, true_and] at hn ⊢
      exact (hvert b c he (n + (A.turn c : ℤ))).2 (by simpa using hn)
  have hW : ((univ.filter fun s => (A.cover N).tri s ∈ Z).image (A.cover N).vert).card =
      ∑ v, deg v := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset V)) fun _ _ => mem_univ _]
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨c, rfl⟩ := K.vert_surjective v
    rw [hdeg]
    symm
    refine card_bij (fun n _ => (K.vert c, n + (A.turn c : ℤ))) (fun n hn => ?_)
      (fun p _ q _ h => add_right_cancel (congrArg Prod.snd h)) fun z hz => ?_
    · simp only [fib, mem_filter, mem_univ, true_and] at hn
      exact mem_filter.2 ⟨mem_image.2 ⟨(c, n), mem_filter.2 ⟨mem_univ _, hn⟩, rfl⟩, rfl⟩
    · obtain ⟨hz, hz1⟩ := mem_filter.1 hz
      obtain ⟨⟨d, n⟩, hd, rfl⟩ := mem_image.1 hz
      change K.vert d = K.vert c at hz1
      have hd' : (K.tri d, n + (A.turn d : ℤ) - (A.turn d : ℤ)) ∈ Z := by
        rw [add_sub_cancel_right]; exact (mem_filter.1 hd).2
      refine ⟨n + (A.turn d : ℤ) - (A.turn c : ℤ),
        mem_filter.2 ⟨mem_univ _, (hvert d c hz1 _).1 hd'⟩, ?_⟩
      exact Prod.ext hz1.symm (sub_add_cancel _ _)
  have hZcard : Z.card = ∑ t, (fib t).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset Δ)) fun _ _ => mem_univ _]
    refine sum_congr rfl fun t _ =>
      card_bij (fun z _ => z.2) (fun z hz => ?_) (fun p hp q hq h => ?_) fun n hn => ?_
    · obtain ⟨hz', rfl⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨mem_univ _, hz'⟩
    · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
    · exact ⟨(t, n), mem_filter.2 ⟨(mem_filter.1 hn).2, rfl⟩, rfl⟩
  rw [hW, hZcard, mul_sum,
    ← sum_fiberwise_of_maps_to (g := deg) (t := range (N + 1)) (fun v _ => mem_range.2 (by
      have := (fib (K.tri (Function.surjInv K.vert_surjective v))).card_le_univ
      rw [ZMod.card] at this
      exact Nat.lt_succ_of_le this)),
    ← sum_fiberwise_of_maps_to (g := fun t => (fib t).card) (t := range (N + 1)) (fun t _ =>
      mem_range.2 (by
        have := (fib t).card_le_univ
        rw [ZMod.card] at this
        exact Nat.lt_succ_of_le this))]
  refine sum_congr rfl fun d _ => ?_
  have h := hflat (univ.filter fun t => (fib t).card = d) fun s hs => by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [hcard]; exact hs
  have himg : (univ.filter fun s => K.tri s ∈ univ.filter fun t => (fib t).card = d).image K.vert =
      univ.filter fun v => deg v = d := by
    ext v
    obtain ⟨c, rfl⟩ := K.vert_surjective v
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨s, hs, he⟩ => ?_, fun h => ⟨c, by rwa [← hdeg], rfl⟩⟩
    rw [← he, hdeg]
    exact hs
  rw [himg] at h
  rw [sum_congr rfl (fun v hv => by rw [(mem_filter.1 hv).2] :
      ∀ v ∈ univ.filter (fun v => deg v = d),
      2 * deg v = 2 * d), sum_congr rfl (fun t ht => (mem_filter.1 ht).2 :
      ∀ t ∈ univ.filter (fun t => (fib t).card = d), (fib t).card = d), sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, ← h]
  ring

omit [DecidableEq D] [DecidableEq Δ] [Fintype D] [Fintype Δ] [Fintype V] [DecidableEq V] in
/-- In a proposition about parities the colour seen from the first corner and that seen from
the second agree. -/
theorem colour_iff {T P Q X a b k : Prop} (h₁ : T ↔ (P ↔ a)) (h₂ : T ↔ (Q ↔ b)) :
    (X ↔ (P ↔ k)) ↔ (X ↔ (Q ↔ ((a ↔ b) ↔ k))) := by
  by_cases P <;> by_cases Q <;> by_cases a <;> by_cases b <;> simp_all

/-- Colours at the vertices and centres that fit the parities of the arcs are those of a closed
set of pieces. -/
theorem ArcCounts.exists_closed_of_parity (U : K.ArcCounts) (inV : V → Prop) (inT : Δ → Prop)
    (h : ∀ x, inT (K.tri x) ↔ (inV (K.vert x) ↔ Even (U.len x)))
    [DecidablePred inV] [DecidablePred inT] :
    ∃ S : Finset U.Piece, U.IsClosed S ∧ U.verticesIn S = univ.filter inV ∧
      U.centresIn S = univ.filter inT := by
  classical
  let inP : U.Piece → Prop := Sum.elim (fun c => inV (K.vert c.1) ↔ Even c.2.val) inT
  have hgap : ∀ x k, k ≤ U.len x → (inP (U.gap x k) ↔ (inV (K.vert x) ↔ Even k)) := by
    intro x k hk
    rcases hk.lt_or_eq with hlt | he
    · simp [ArcCounts.gap, hlt, inP]
    · rw [U.gap_of_le he.ge]
      subst he
      exact h x
  have hpiece : ∀ x k, k ≤ U.sideLen x →
      (inP (U.pieceAt x k) ↔ (inV (K.vert (K.next x)) ↔ Even k)) ∧
      (inP (U.pieceAt x k) ↔ (inV (K.vert (K.next (K.next x))) ↔ Even (U.sideLen x - k))) := by
    intro x k hk
    have h1 := h (K.next x)
    have h2 := h (K.next (K.next x))
    rw [K.tri_next (K.next x)] at h2
    have key := colour_iff (X := inP (U.pieceAt x k)) (k := Even k) h1 h2
    rw [← Nat.even_add] at key
    rw [Nat.even_sub hk]
    change _ ↔ (_ ↔ (inV (K.vert (K.next (K.next x))) ↔ (Even (U.sideLen x) ↔ Even k))) at key
    by_cases hle : k ≤ U.len (K.next x)
    · have hX : inP (U.pieceAt x k) ↔ (inV (K.vert (K.next x)) ↔ Even k) := by
        rw [U.pieceAt_of_le hle]; exact hgap _ _ hle
      exact ⟨hX, key.1 hX⟩
    · have hX : inP (U.pieceAt x k) ↔
          (inV (K.vert (K.next (K.next x))) ↔ (Even (U.sideLen x) ↔ Even k)) := by
        rw [U.pieceAt_of_ge (by omega), hgap _ _ (by simp only [ArcCounts.sideLen] at *; omega),
          Nat.even_sub hk]
      exact ⟨key.2 hX, hX⟩
  refine ⟨univ.filter inP, ?_, ?_, ?_⟩
  · rintro p q ⟨⟨x, k, hk⟩, rfl, rfl⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    change inP (U.pieceAt x k) at hp
    change inP (U.pieceAt (K.glue x) (U.sideLen x - k))
    rw [(hpiece _ _ (by rw [U.sideLen_glue]; omega)).2, U.sideLen_glue,
      show U.sideLen x - (U.sideLen x - k) = k by omega, K.vert_glue]
    exact (hpiece x k (by omega)).1.1 hp
  · ext z
    obtain ⟨c, rfl⟩ := K.vert_surjective z
    simp only [ArcCounts.verticesIn, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ?_, fun h d hd => ?_⟩
    · simpa [hgap c 0 (Nat.zero_le _)] using h c rfl
    · rw [hgap d 0 (Nat.zero_le _), hd]
      simpa using h
  · ext z
    simp [ArcCounts.centresIn, inP]

/-- **The balance of two systems of curves with one height.** -/
theorem two_mul_sum_add_sum_eq_zero (hflat : K.IsFlat) {A B : K.Curves} (hA : A.IsEssential)
    (hB : B.IsEssential) (u : V → ℤ) (κ : Δ → ℤ)
    (hturn : ∀ s, B.turn s = A.turn s + u (K.vert s) + κ (K.tri s)) :
    2 * ∑ v, u v + ∑ t, κ t = 0 := by
  classical
  set b : ℤ := ∑ s, (((A.arcs s).length : ℤ) + (B.arcs s).length) + ∑ v, |u v| + ∑ t, |κ t| + 1
    with hb
  have hlen : ∀ s, ((A.arcs s).length : ℤ) + (B.arcs s).length < b := fun s => by
    have h1 := single_le_sum (f := fun s => ((A.arcs s).length : ℤ) + (B.arcs s).length)
      (fun i _ => by positivity) (mem_univ s)
    have h2 : (0 : ℤ) ≤ ∑ v, |u v| := sum_nonneg fun i _ => abs_nonneg _
    have h3 : (0 : ℤ) ≤ ∑ t, |κ t| := sum_nonneg fun i _ => abs_nonneg _
    omega
  have hu : ∀ v, |u v| < b := fun v => by
    have h1 := single_le_sum (f := fun v => |u v|) (fun i _ => abs_nonneg _) (mem_univ v)
    have h2 : (0 : ℤ) ≤ ∑ s, (((A.arcs s).length : ℤ) + (B.arcs s).length) :=
      sum_nonneg fun i _ => by positivity
    have h3 : (0 : ℤ) ≤ ∑ t, |κ t| := sum_nonneg fun i _ => abs_nonneg _
    omega
  have hκ : ∀ t, |κ t| < b := fun t => by
    have h1 := single_le_sum (f := fun t => |κ t|) (fun i _ => abs_nonneg _) (mem_univ t)
    have h2 : (0 : ℤ) ≤ ∑ s, (((A.arcs s).length : ℤ) + (B.arcs s).length) :=
      sum_nonneg fun i _ => by positivity
    have h3 : (0 : ℤ) ≤ ∑ v, |u v| := sum_nonneg fun i _ => abs_nonneg _
    omega
  have hbpos : 0 < b := by
    have h1 : (0 : ℤ) ≤ ∑ s, (((A.arcs s).length : ℤ) + (B.arcs s).length) :=
      sum_nonneg fun i _ => by positivity
    have h2 : (0 : ℤ) ≤ ∑ v, |u v| := sum_nonneg fun i _ => abs_nonneg _
    have h3 : (0 : ℤ) ≤ ∑ t, |κ t| := sum_nonneg fun i _ => abs_nonneg _
    omega
  set M : ℤ := 5 * b + 1 with hM
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 20 * b + 20 := ⟨(20 * b + 20).toNat, by omega⟩
  have : NeZero N := ⟨by omega⟩
  set oA : Δ → ℤ := fun _ => 0
  set oB : Δ → ℤ := fun t => -κ t with hoB
  have hsA : IsShift A id oA A.arcs := isShift_self A
  have hsB : IsShift A id oB B.arcs := fun s => by
    have h1 := hturn (K.next s)
    have h2 := hturn (K.next (K.next (K.glue s)))
    rw [K.vert_glue, K.tri_next, K.tri_next] at h2
    rw [K.tri_next] at h1
    simp only [Curves.turn] at h1 h2
    simp only [Curves.height, Curves.turn, hoB]
    omega
  have hab : ∀ {i : ℤ} {l : ℕ}, |i| ≤ l → -(l : ℤ) ≤ i ∧ i ≤ l := fun h => abs_le.1 h
  -- only one of the lifts meets a triangle
  have hexcl : ∀ x y : D × ZMod N, (A.cover N).tri y = (A.cover N).tri x →
      lift (K := K) id oA (0 : ZMod N) A.arcs x ≠ [] →
        lift (K := K) id oB (M : ZMod N) B.arcs y = [] := by
    rintro ⟨s, n⟩ ⟨r, n'⟩ he hx
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    by_contra hy
    obtain ⟨i, hi, hi'⟩ := exists_eq_add_of_select_ne_nil id hx
    obtain ⟨j, hj, hj'⟩ := exists_eq_add_of_select_ne_nil id hy
    simp only [cornerHeight, oA, oB, Int.cast_zero, Int.cast_neg] at hi' hj'
    have he' : ((M + j + κ (K.tri r) - descent id (B.arcs r) - i + descent id (A.arcs s) : ℤ) :
        ZMod N) = ((0 : ℤ) : ZMod N) := by
      push_cast
      linear_combination hi' - hj'
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he'
    have := hlen s
    have := hlen r
    have := abs_lt.1 (hκ (K.tri r))
    have := abs_le.1 (abs_descent_le id (A.arcs s))
    have := abs_le.1 (abs_descent_le id (B.arcs r))
    obtain ⟨_, _⟩ := hab (show |i| ≤ ((A.arcs s).length : ℤ) from hi)
    obtain ⟨_, _⟩ := hab (show |j| ≤ ((B.arcs r).length : ℤ) from hj)
    have := Int.eq_zero_of_abs_lt_dvd he' (by rw [abs_lt]; constructor <;> omega)
    omega
  let comb : D × ZMod N → List Bool := fun x =>
    lift (K := K) id oA (0 : ZMod N) A.arcs x ++ lift (K := K) id oB (M : ZMod N) B.arcs x
  -- on a side the two lifts do not mix
  have hside : ∀ x : D × ZMod N, (A.cover N).sideList not comb x =
      (A.cover N).sideList not (lift (K := K) id oA (0 : ZMod N) A.arcs) x ++
        (A.cover N).sideList not (lift (K := K) id oB (M : ZMod N) B.arcs) x ∧
      ((A.cover N).sideList not (lift (K := K) id oA (0 : ZMod N) A.arcs) x = [] ∨
        (A.cover N).sideList not (lift (K := K) id oB (M : ZMod N) B.arcs) x = []) := by
    intro x
    set P := (A.cover N).next x
    set Q := (A.cover N).next P
    have hP : (A.cover N).tri P = (A.cover N).tri x := (A.cover N).tri_next x
    have hQ : (A.cover N).tri Q = (A.cover N).tri x := ((A.cover N).tri_next P).trans hP
    by_cases h : lift (K := K) id oA (0 : ZMod N) A.arcs P = [] ∧
        lift (K := K) id oA (0 : ZMod N) A.arcs Q = []
    · simp [sideList, comb, P, Q, h.1, h.2]
    · obtain ⟨z, hz, hne⟩ : ∃ z, (A.cover N).tri z = (A.cover N).tri x ∧
          lift (K := K) id oA (0 : ZMod N) A.arcs z ≠ [] := by
        by_contra! hall
        exact h ⟨hall P hP, hall Q hQ⟩
      have h1 := hexcl z P (hP.trans hz.symm) hne
      have h2 := hexcl z Q (hQ.trans hz.symm) hne
      simp [sideList, comb, P, Q, h1, h2]
  let U : (A.cover N).Curves :=
    { arcs := comb
      arcs_glue := fun x => by
        rw [(hside _).1, (hside x).1,
          sideList_lift_glue A id not (fun _ => rfl) _ hsA A.arcs_glue,
          sideList_lift_glue A id not (fun _ => rfl) _ hsB B.arcs_glue]
        rcases (hside x).2 with h | h <;> simp [h] }
  have heA : IsEmbedded A A oA (0 : ZMod N) U := fun x y h hx => by
    show comb y = _
    simp [comb, hexcl x y h hx]
  have heB : IsEmbedded A B oB (M : ZMod N) U := fun x y h hx => by
    show comb y = _
    have : lift (K := K) id oA (0 : ZMod N) A.arcs y = [] := by
      by_contra hy
      exact hx (hexcl y x h.symm hy)
    simp [comb, this]
  -- the colours
  let inV : V × ZMod N → Prop := fun z =>
    ∃ i : ℤ, 1 ≤ i ∧ i + u z.1 ≤ M ∧ z.2 = (i : ZMod N)
  let inT : Δ × ZMod N → Prop := fun z =>
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ M + κ z.1 ∧ z.2 = (i : ZMod N)
  have hparity : ∀ x : D × ZMod N,
      inT ((A.cover N).tri x) ↔ (inV ((A.cover N).vert x) ↔ Even (comb x).length) := by
    rintro ⟨s, n⟩
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℤ, (r : ZMod N) = n ∧ -(7 * b) ≤ r ∧ r < N - 7 * b := by
      have hz : ((((n + ((7 * b : ℤ) : ZMod N))).val : ℤ) : ZMod N) =
          n + ((7 * b : ℤ) : ZMod N) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      refine ⟨((n + ((7 * b : ℤ) : ZMod N)).val : ℤ) - 7 * b, ?_, by omega, ?_⟩
      · rw [Int.cast_sub, hz, add_sub_cancel_right]
      · have := (n + ((7 * b : ℤ) : ZMod N)).val_lt
        omega
    have hl := hlen s
    have hdA := abs_le.1 (abs_descent_le id (A.arcs s))
    have hdB := abs_le.1 (abs_descent_le id (B.arcs s))
    have hu' := abs_lt.1 (hu (K.vert s))
    have hκ' := abs_lt.1 (hκ (K.tri s))
    have ht : descent id (B.arcs s) = descent id (A.arcs s) + u (K.vert s) + κ (K.tri s) := hturn s
    have hunique : ∀ i j : ℤ, |i - j| < N → (i : ZMod N) = (j : ZMod N) → i = j := fun i j h e => by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      have := Int.eq_zero_of_abs_lt_dvd e (by rwa [abs_sub_comm])
      omega
    have hV : inV ((A.cover N).vert (s, n)) ↔
        1 ≤ r + descent id (A.arcs s) ∧ r + descent id (A.arcs s) + u (K.vert s) ≤ M := by
      show (∃ i : ℤ, 1 ≤ i ∧ i + u (K.vert s) ≤ M ∧ n + (A.turn s : ℤ) = (i : ZMod N)) ↔ _
      refine ⟨fun ⟨i, h1, h2, h3⟩ => ?_, fun h => ⟨_, h.1, h.2, ?_⟩⟩
      · have := hunique (r + descent id (A.arcs s)) i (by rw [abs_lt]; constructor <;> omega)
          (by push_cast; rw [hr]; exact h3)
        omega
      · simp [Curves.turn, hr]
    have hT : inT ((A.cover N).tri (s, n)) ↔ 1 ≤ r ∧ r ≤ M + κ (K.tri s) := by
      show (∃ i : ℤ, 1 ≤ i ∧ i ≤ M + κ (K.tri s) ∧ n = (i : ZMod N)) ↔ _
      refine ⟨fun ⟨i, h1, h2, h3⟩ => ?_, fun h => ⟨r, h.1, h.2, hr.symm⟩⟩
      have := hunique r i (by rw [abs_lt]; constructor <;> omega) (hr.trans h3)
      omega
    have hpA := odd_length_select_iff id (0 : ZMod N) 0 (by simp) (A.arcs s)
      (r + descent id (A.arcs s)) (by
        have := abs_cases (r + descent id (A.arcs s) - 0); omega)
    have hpB := odd_length_select_iff id (M : ZMod N) M rfl (B.arcs s)
      (r - κ (K.tri s) + descent id (B.arcs s)) (by
        have := abs_cases (r - κ (K.tri s) + descent id (B.arcs s) - M); omega)
    have eA : lift (K := K) id oA (0 : ZMod N) A.arcs (s, n) =
        select id (0 : ZMod N) ((r + descent id (A.arcs s) : ℤ) : ZMod N) (A.arcs s) := by
      simp [lift, cornerHeight, oA, hr]
    have eB : lift (K := K) id oB (M : ZMod N) B.arcs (s, n) =
        select id (M : ZMod N) ((r - κ (K.tri s) + descent id (B.arcs s) : ℤ) : ZMod N)
          (B.arcs s) := by
      simp [lift, cornerHeight, hoB, hr, sub_eq_add_neg]
    rw [← eA] at hpA
    rw [← eB] at hpB
    rw [hV, hT, show (comb (s, n)).length = _ + _ from List.length_append, Nat.even_add,
      ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hpA, hpB]
    simp only [add_sub_cancel_right]
    omega
  obtain ⟨S, hS, hvS, hTS⟩ := U.counts.exists_closed_of_parity inV inT hparity
  have hW : ∀ v, sideSum N A U (U.counts.linkCycle v) ∈
      Submodule.span ℚ (Set.range K.linkFlux) := fun v => by
    rw [sideSum_linkCycle]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hcount := U.counts.two_mul_card_verticesIn_eq (sideSum N A U) _ hW (isFlat_cover hflat A)
    (fun x hx => by
      by_cases h : select id (0 : ZMod N) (cornerHeight (K := K) id oA A.arcs (K.next x.1.1, x.1.2))
          (K.sideList not A.arcs x.1.1) = []
      · refine exists_witness heB hsB hB x fun h' => ?_
        rw [← sideList_lift A id not (fun _ => rfl)] at h h'
        have h0 : (A.cover N).sideList not comb x.1 = [] := by rw [(hside x.1).1, h, h']; rfl
        have h1 := congrArg List.length h0
        rw [U.length_sideList] at h1
        exact absurd h1 (by simpa using hx.ne')
      · exact exists_witness heA hsA hA x h) hS
  have hcard : ∀ hi : ℤ, 0 ≤ hi → hi < N →
      ((univ.filter fun n : ZMod N => ∃ i : ℤ, 1 ≤ i ∧ i ≤ hi ∧ n = (i : ZMod N)).card : ℤ) =
        hi := fun hi h0 h1 => by
    have : (univ.filter fun n : ZMod N => ∃ i : ℤ, 1 ≤ i ∧ i ≤ hi ∧ n = (i : ZMod N)) =
        (Finset.Icc (1 : ℤ) hi).image (fun i : ℤ => (i : ZMod N)) := by
      ext n
      simp only [mem_filter, mem_univ, true_and, mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨i, a, b, c⟩ => ⟨i, ⟨a, b⟩, c.symm⟩, fun ⟨i, a, c⟩ => ⟨i, a.1, a.2, c.symm⟩⟩
    rw [this, card_image_of_injOn, Int.card_Icc]
    · omega
    · intro i hi' j hj' e
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi' hj'
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; constructor <;> omega)
      omega
  have hnV : ((univ.filter inV).card : ℤ) = ∑ v, (M - u v) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset V)) fun _ _ => mem_univ _,
      Nat.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    have := abs_lt.1 (hu v)
    rw [← hcard (M - u v) (by omega) (by omega)]
    refine congrArg Nat.cast (card_bij (fun z _ => z.2) (fun z hz => ?_) (fun p hp q hq h => ?_)
      fun n hn => ?_)
    · obtain ⟨hz', rfl⟩ := mem_filter.1 hz
      obtain ⟨i, h1, h2, h3⟩ := (mem_filter.1 hz').2
      exact mem_filter.2 ⟨mem_univ _, i, h1, by omega, h3⟩
    · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
    · obtain ⟨i, h1, h2, h3⟩ := (mem_filter.1 hn).2
      exact ⟨(v, n), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, i, h1,
        show i + u v ≤ M by omega, h3⟩, rfl⟩, rfl⟩
  have hnT : ((U.counts.centresIn S).card : ℤ) = ∑ t, (M + κ t) := by
    rw [hTS,
      card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset Δ)) fun _ _ => mem_univ _,
      Nat.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    have := abs_lt.1 (hκ t)
    rw [← hcard (M + κ t) (by omega) (by omega)]
    refine congrArg Nat.cast (card_bij (fun z _ => z.2) (fun z hz => ?_) (fun p hp q hq h => ?_)
      fun n hn => ?_)
    · obtain ⟨hz', rfl⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz').2⟩
    · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
    · exact ⟨(t, n), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hn).2⟩, rfl⟩, rfl⟩
  have hall := hflat univ fun s _ => mem_univ _
  simp only [mem_univ, filter_true, image_univ_of_surjective K.vert_surjective, card_univ] at hall
  have hcount' := congrArg (fun k : ℕ => (k : ℤ)) hcount
  rw [hvS] at hcount'
  push_cast at hcount'
  rw [hnV, hnT] at hcount'
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hcount'
  have hall' : (2 : ℤ) * Fintype.card V = Fintype.card Δ := by exact_mod_cast hall
  linear_combination -hcount' + M * hall'

end TuraevViro.DartSurface

end
