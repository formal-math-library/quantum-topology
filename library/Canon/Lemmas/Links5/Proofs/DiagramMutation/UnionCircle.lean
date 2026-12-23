/-
The circle between the two tangle diagrams of a union.
-/
import Canon.Lemmas.CombinatorialMap.FourPointCut
import Canon.Lemmas.Diagram.ConnectSumCircles
import Canon.Lemmas.Diagram.PieceRel
import Canon.Lemmas.Diagram.UnionIso
import Canon.Lemmas.Tangle.FlowPlanar

/-!
# The circle between the two tangle diagrams of a union

Let `S` and `T` be tangle diagrams with four ends whose arcs at the ends lead to crossings.  In
their union `Diagram.numerator (Diagram.tangleSum S T)` a circle around `T` crosses four arcs.

## Main results

* `Links5.DiagramMutation.sameFace_union`: neighbouring points of the circle border one face, unless
  they lie in different pieces.
* `Links5.DiagramMutation.exists_colouring_union`: the faces have a colouring that agrees on the two
  sides of every segment of the circle.
-/

namespace Links5.DiagramMutation

open Equiv CombinatorialMapB CircleArcs Diagram
open TangleB.PD (boundaryEquiv)

variable {S T : TangleB.PD 2 2} {x : Fin 2 ⊕ Fin 2 → S.Crossing × ZMod 4}
  {y : Fin 2 ⊕ Fin 2 → T.Crossing × ZMod 4}

/-- Whether a crossing of the union belongs to the second tangle diagram. -/
def inSecond (S T : TangleB.PD 2 2) (c : (numerator (tangleSum S T)).Crossing) : Bool :=
  decide (S.numCrossings ≤ (c : ℕ))

/-- The crossings of the first tangle diagram. -/
theorem inSecond_unionLeft (x : S.Crossing × ZMod 4) : inSecond S T (unionLeft S T x).1 = false :=
  decide_eq_false (not_le.2 x.1.2)

/-- The crossings of the second tangle diagram. -/
theorem inSecond_unionRight (y : T.Crossing × ZMod 4) : inSecond S T (unionRight S T y).1 = true :=
  decide_eq_true (Nat.le_add_right _ _)

variable (hx : ∀ p : Fin 2 ⊕ Fin 2, S.edge (.inr (p.map Fin.rev Fin.rev)) = .inl (x p))
  (hy : ∀ p, T.edge (.inr p) = .inl (y p))

include hy in
/-- The arcs at different ends lead to different darts. -/
theorem injective_ends : Function.Injective y := fun p q h =>
  Sum.inr_injective (Function.Involutive.injective T.edge_edge
    ((hy p).trans ((congrArg Sum.inl h).trans (hy q).symm)))

include hx hy in
/-- The arcs across the circle. -/
theorem edge_unionRight_ends (p : Fin 2 ⊕ Fin 2) :
    (numerator (tangleSum S T)).edge (unionRight S T (y p)) = unionLeft S T (x p) := by
  rw [← edge_across (hx p) (hy p), PD.edge_edge]

include hx in
/-- The dart of the first tangle diagram whose arc leads to a given end. -/
theorem eq_end_left {s : S.Crossing × ZMod 4} {q : Fin 2 ⊕ Fin 2} (hs : S.edge (.inl s) = .inr q) :
    s = x (q.map Fin.rev Fin.rev) := by
  have h := hx (q.map Fin.rev Fin.rev)
  rw [Sum.map_map, Fin.rev_involutive.comp_self, Sum.map_id_id, id, ← hs, S.edge_edge] at h
  exact Sum.inl_injective h

include hy in
/-- The dart of the second tangle diagram whose arc leads to a given end. -/
theorem eq_end_right {t : T.Crossing × ZMod 4} {q : Fin 2 ⊕ Fin 2} (ht : T.edge (.inl t) = .inr q) :
    t = y q := by
  have h := hy q
  rw [← ht, T.edge_edge] at h
  exact Sum.inl_injective h

include hx hy in
/-- The arcs of the union stay on one side of the circle or run between two ends. -/
theorem edge_union_cases (d : (numerator (tangleSum S T)).Dart)
    (hd : inSecond S T ((numerator (tangleSum S T)).edge d).1 ≠ inSecond S T d.1) :
    ∃ p, d = unionRight S T (y p) ∨ d = unionLeft S T (x p) := by
  obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := exists_union_dart d
  · rcases hs : S.edge (.inl s) with s' | q
    · exact absurd (by rw [edge_unionLeft hs, inSecond_unionLeft, inSecond_unionLeft]) hd
    · exact ⟨q.map Fin.rev Fin.rev, .inr (congrArg _ (eq_end_left hx hs))⟩
  · rcases ht : T.edge (.inl t) with t' | q
    · exact absurd (by rw [edge_unionRight ht, inSecond_unionRight, inSecond_unionRight]) hd
    · exact ⟨q, .inl (congrArg _ (eq_end_right hy ht))⟩

/-- The circle around the second tangle diagram. -/
def unionCircle :
    CircleArcs (numerator (tangleSum S T)).rotPerm (numerator (tangleSum S T)).edgePerm 4 where
  inside d := inSecond S T d.1
  innerEnd k := unionRight S T (y ((boundaryEquiv 2 2).symm k))
  innerEnd_injective := (bijective_union_dart.1.comp Sum.inr_injective).comp
    ((injective_ends hy).comp (boundaryEquiv 2 2).symm.injective)
  inside_rot _ := rfl
  inside_innerEnd k := inSecond_unionRight _
  inside_edge_innerEnd k := (congrArg (fun d => inSecond S T d.1)
    (edge_unionRight_ends hx hy _)).trans (inSecond_unionLeft _)
  edge_crossing d hd := by
    obtain ⟨p, h⟩ := edge_union_cases hx hy d hd
    refine ⟨boundaryEquiv 2 2 p, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact h.imp_right fun h => h.trans (edge_unionRight_ends hx hy p).symm

/-- The inner ends of the arcs across the circle. -/
theorem ends_true (p : Fin 2 ⊕ Fin 2) :
    (unionCircle hx hy).ends (true, boundaryEquiv 2 2 p) = unionRight S T (y p) :=
  congrArg (fun p => unionRight S T (y p)) ((boundaryEquiv 2 2).symm_apply_apply p)

/-- The outer ends of the arcs across the circle. -/
theorem ends_false (p : Fin 2 ⊕ Fin 2) :
    (unionCircle hx hy).ends (false, boundaryEquiv 2 2 p) = unionLeft S T (x p) :=
  (congrArg (numerator (tangleSum S T)).edge (ends_true hx hy p)).trans
    (edge_unionRight_ends hx hy p)

/-- **The union cut along the circle** has genus zero: its two parts are the two tangle diagrams. -/
theorem isGenusZero_cut_union : IsGenusZero (cutRot (numerator (tangleSum S T)).rotPerm 4)
    ((unionCircle hx hy).cutPerm (numerator (tangleSum S T)).edgePerm_edgePerm) := by
  set D := numerator (tangleSum S T)
  set K := unionCircle hx hy
  let u := Equiv.ofBijective _ (bijective_union_dart (S := S) (T := T))
  let v : S.toRaw.Dart ⊕ T.toRaw.Dart ≃ D.Dart ⊕ Bool × Fin 4 :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr u
      ((Equiv.sumCongr ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans (boundaryEquiv 2 2))
        (boundaryEquiv 2 2)).trans (Equiv.boolProdEquivSum (Fin 4)).symm))
  have h0 := S.isPlanar_toRaw.hasPotentials.sumCongr T.isPlanar_toRaw.hasPotentials
  have hne : ∀ d, D.edgePerm d ≠ d := D.edge_ne
  rw [isGenusZero_iff_euler _ _ (K.cutPerm_cutPerm _) (K.cutPerm_ne _ hne),
    ← hasFacePotentials_iff_euler _ _ (K.cutPerm_cutPerm _) (K.cutPerm_ne _ hne),
    ← hasPotentials_iff_hasFacePotentials]
  refine h0.of_injective v.symm v.symm.injective (fun d => ?_) fun d => ?_
  · rw [Equiv.symm_apply_eq]
    obtain ⟨d, rfl⟩ := v.surjective d
    rw [Equiv.symm_apply_apply]
    rcases d with (s | p) | (t | p)
    · rw [Equiv.sumCongr_apply, Sum.map_inl, TangleB.RawPD.rotPerm_apply_inl]
      rfl
    · rw [Equiv.sumCongr_apply, Sum.map_inl, TangleB.RawPD.rotPerm_apply_inr]
      exact congrArg Sum.inr ((by decide : ∀ p : Fin 2 ⊕ Fin 2,
        endTurn 4 (false, boundaryEquiv 2 2 (p.map Fin.rev Fin.rev)) =
          (false, boundaryEquiv 2 2 (((boundaryEquiv 2 2).symm ((finRotate (2 + 2)).symm
            (boundaryEquiv 2 2 p))).map Fin.rev Fin.rev))) p)
    · rw [Equiv.sumCongr_apply, Sum.map_inr, TangleB.RawPD.rotPerm_apply_inl]
      rfl
    · rw [Equiv.sumCongr_apply, Sum.map_inr, TangleB.RawPD.rotPerm_apply_inr]
      exact congrArg Sum.inr ((by decide : ∀ p : Fin 2 ⊕ Fin 2,
        endTurn 4 (true, boundaryEquiv 2 2 p) =
          (true, boundaryEquiv 2 2 ((boundaryEquiv 2 2).symm ((finRotate (2 + 2)).symm
            (boundaryEquiv 2 2 p))))) p)
  · rw [Equiv.symm_apply_eq]
    obtain ⟨d, rfl⟩ := v.surjective d
    rw [Equiv.symm_apply_apply]
    have hS : ∀ p, K.cutPerm D.edgePerm_edgePerm (v (.inl (.inr p))) =
        v (.inl (S.edge (.inr p))) := fun p => by
      have h := hx (p.map Fin.rev Fin.rev)
      rw [Sum.map_map, Fin.rev_involutive.comp_self, Sum.map_id_id, id] at h
      rw [h]
      exact congrArg Sum.inl (ends_false hx hy _)
    have hT : ∀ p, K.cutPerm D.edgePerm_edgePerm (v (.inr (.inr p))) =
        v (.inr (T.edge (.inr p))) := fun p => by
      rw [hy]
      exact congrArg Sum.inl (ends_true hx hy _)
    have hoff : ∀ d, K.inside (D.edge d) = K.inside d → ∀ q, K.ends q ≠ d := fun d hd q hq => by
      rw [← hq, show D.edge (K.ends q) = _ from K.edge_ends D.edgePerm_edgePerm q, K.inside_ends,
        K.inside_ends] at hd
      exact Bool.not_ne_self _ hd
    have hflip : ∀ {a b}, K.cutPerm D.edgePerm_edgePerm (v a) = v b →
        K.cutPerm D.edgePerm_edgePerm (v b) = v a := fun h => by rw [← h, K.cutPerm_cutPerm]
    rcases d with (s | p) | (t | p)
    · show _ = v (.inl (S.edge (.inl s)))
      rcases hs : S.edge (.inl s) with s' | q
      · have h : D.edge (unionLeft S T s) = unionLeft S T s' := edge_unionLeft hs
        have h' : K.inside (D.edge (unionLeft S T s)) = K.inside (unionLeft S T s) := by
          rw [h]
          exact (inSecond_unionLeft s').trans (inSecond_unionLeft s).symm
        exact (K.cutMap_of_ne (hoff _ h')).trans (congrArg Sum.inl h)
      · refine hflip ((hS q).trans ?_)
        rw [← hs, S.edge_edge]
        rfl
    · exact hS p
    · show _ = v (.inr (T.edge (.inl t)))
      rcases ht : T.edge (.inl t) with t' | q
      · have h : D.edge (unionRight S T t) = unionRight S T t' := edge_unionRight ht
        have h' : K.inside (D.edge (unionRight S T t)) = K.inside (unionRight S T t) := by
          rw [h]
          exact (inSecond_unionRight t').trans (inSecond_unionRight t).symm
        exact (K.cutMap_of_ne (hoff _ h')).trans (congrArg Sum.inl h)
      · refine hflip ((hT q).trans ?_)
        rw [← ht, T.edge_edge]
        rfl
    · exact hT p

/-- The end of a tangle diagram at a point of the circle. -/
def endAt (k : ZMod 4) : Fin 2 ⊕ Fin 2 := (boundaryEquiv 2 2).symm k

include hx hy in
/-- **Neighbouring points of the circle border one face**, unless they lie in different pieces. -/
theorem sameFace_union (k : ZMod 4) :
    ((numerator (tangleSum S T)).rotPerm * (numerator (tangleSum S T)).edgePerm).SameCycle
        (unionLeft S T (x (endAt k))) (unionRight S T (y (endAt (k + 1)))) ∨
      ¬Relation.ReflTransGen (numerator (tangleSum S T)).Adj (unionRight S T (y (endAt k))).1
        (unionRight S T (y (endAt (k + 1)))).1 := by
  refine ((unionCircle hx hy).sameFace (numerator (tangleSum S T)).edgePerm_edgePerm
    (isGenusZero_cut_union hx hy) k).imp (fun h => ?_) fun h hr => h ((PD.rel_sup_iff _ _ _).2 hr)
  rw [← edge_unionRight_ends hx hy]
  exact h

/-- The darts of a tangle diagram have a colouring that changes along every arc, at every turn about
a crossing and from each end to the next. -/
theorem exists_colouring_tangle (T : TangleB.PD 2 2) :
    ∃ g : (T.Crossing × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool, (∀ d, g (T.edge d) = !g d) ∧
      (∀ t : T.Crossing × ZMod 4, g (.inl (t.1, t.2 + 1)) = !g (.inl t)) ∧
        ∀ k, g (.inr (endAt (k + 1))) = !g (.inr (endAt k)) := by
  obtain ⟨g, hg1, hg2⟩ := T.isPlanar_toRaw.exists_checkerboard
  have hg := TangleB.RawPD.checkerboard_rotPerm hg1 hg2
  refine ⟨g, hg2, fun t => ?_, fun k => ?_⟩
  · exact (congrArg g (T.toRaw.rotPerm_apply_inl t).symm).trans (hg (.inl t))
  · have h := hg (.inr (endAt (k + 1)))
    rw [TangleB.RawPD.rotPerm_apply_inr] at h
    refine (Bool.not_not _).symm.trans (congrArg not (h.symm.trans ?_))
    exact congrArg (fun p => g (.inr p)) ((by decide : ∀ k, (boundaryEquiv 2 2).symm
      ((finRotate (2 + 2)).symm (boundaryEquiv 2 2 (endAt (k + 1)))) = endAt k) k)

include hx hy in
/-- **A colouring of the faces** that agrees on the two sides of every segment of the circle. -/
theorem exists_colouring_union : ∃ χ : (numerator (tangleSum S T)).Dart → Bool,
    (∀ d, χ ((numerator (tangleSum S T)).rot ((numerator (tangleSum S T)).edge d)) = χ d) ∧
      (∀ d, χ ((numerator (tangleSum S T)).edge d) = !χ d) ∧
        ∀ k, χ (unionLeft S T (x (endAt k))) = χ (unionRight S T (y (endAt (k + 1)))) := by
  obtain ⟨f, hfe, hfr, hfa⟩ := exists_colouring_tangle S
  obtain ⟨g, hge, hgr, hga⟩ := exists_colouring_tangle T
  set D := numerator (tangleSum S T)
  let u := Equiv.ofBijective _ (bijective_union_dart (S := S) (T := T))
  -- the colours at the ends of the first tangle diagram alternate in the order of the second
  let m : ZMod 4 → Bool := fun k => f (.inr ((endAt k).map Fin.rev Fin.rev))
  have hm : ∀ k, m (k + 1) = !m k := fun k => by
    have h := hfa (-k)
    rw [(by decide : ∀ k, endAt (-k + 1) = (endAt k).map Fin.rev Fin.rev) k,
      (by decide : ∀ k, endAt (-k) = (endAt (k + 1)).map Fin.rev Fin.rev) k] at h
    exact (Bool.not_not _).symm.trans (congrArg not h.symm)
  set c := m 0 == g (.inr (endAt 0))
  have hc : ∀ k, (m k == g (.inr (endAt k))) = c :=
    (by decide : ∀ h : ZMod 4 → Bool, (∀ k, h (k + 1) = h k) → ∀ k, h k = h 0) _ fun k => by
      rw [hm, hga]
      exact (by decide : ∀ a b : Bool, ((!a) == !b) = (a == b)) _ _
  let χ : D.Dart → Bool := fun d =>
    Sum.elim (fun s => f (.inl s)) (fun t => g (.inl t) != c) (u.symm d)
  have hχl : ∀ s, χ (unionLeft S T s) = f (.inl s) := fun s =>
    congrArg (Sum.elim _ _) (u.symm_apply_apply (.inl s))
  have hχr : ∀ t, χ (unionRight S T t) = (g (.inl t) != c) := fun t =>
    congrArg (Sum.elim _ _) (u.symm_apply_apply (.inr t))
  have hχx : ∀ k, χ (unionLeft S T (x (endAt k))) = !m k := fun k => by rw [hχl, ← hx, hfe]
  have hχy : ∀ k, χ (unionRight S T (y (endAt k))) = m k := fun k => by
    rw [hχr, ← hc k, ← hy, hge]
    exact (by decide : ∀ a b : Bool, ((!b) != (a == b)) = a) _ _
  have hrot : ∀ d, χ (D.rot d) = !χ d := fun d => by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := exists_union_dart d
    · rw [hχl, ← hfr]
      exact hχl (s.1, s.2 + 1)
    · rw [hχr]
      refine (hχr (t.1, t.2 + 1)).trans ?_
      rw [hgr, Bool.not_bne]
  have hedge : ∀ d, χ (D.edge d) = !χ d := fun d => by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := exists_union_dart d
    · rcases hs : S.edge (.inl s) with s' | q
      · rw [edge_unionLeft hs, hχl, hχl, ← hs, hfe]
      · obtain ⟨k, hk⟩ := (boundaryEquiv 2 2).symm.surjective (q.map Fin.rev Fin.rev)
        rw [eq_end_left hx hs, ← hk, edge_across (hx _) (hy _)]
        exact (hχy k).trans ((Bool.not_not _).symm.trans (congrArg not (hχx k).symm))
    · rcases ht : T.edge (.inl t) with t' | q
      · rw [edge_unionRight ht, hχr, hχr, ← ht, hge, Bool.not_bne]
      · obtain ⟨k, hk⟩ := (boundaryEquiv 2 2).symm.surjective q
        rw [eq_end_right hy ht, ← hk, edge_unionRight_ends hx hy]
        exact (hχx k).trans (congrArg not (hχy k).symm)
  refine ⟨χ, fun d => by rw [hrot, hedge, Bool.not_not], hedge, fun k => ?_⟩
  rw [hχy, hχx, hm]

end Links5.DiagramMutation
