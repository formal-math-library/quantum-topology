import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermAngles
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.PushOff
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.VisitOrder

/-!
# Times for the germ on the routes of a layout

Along a component of the routes of an alternating layout, counted from an upper visit, the visits
are upper and lower in turn and the second step of each route is level. A schedule of the germ can
have all its times rational and inside these steps: those of the other drawing on the first route
and one interval on each later route.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes`

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_targetTimes`
-/

noncomputable section

open Real Set
open scoped Real

namespace Canon.UnorientedDiagram.Layout.IsValid

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid)
  {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))

/-- Component `i` of the routes, counted from place `start`, has its visits at the offsets `vt`,
upper and lower in turn, and the schedule turns only inside level second steps of the routes. -/
structure IsTargetTimes (i : Fin (hP.routeDrawing e r hedge).numPolygons) (start : ℕ)
    (S : Flyping.GermSchedule) (vt : ℕ → ℕ) : Prop where
  start_lt : start < (hP.routeDrawing e r hedge).size i
  visitCount : 2 * (S.halfEdges + 1) = (hP.routeDrawing e r hedge).visitCount i
  vt_zero : vt 0 = 0
  vt_last : vt (2 * S.halfEdges + 2) = (hP.routeDrawing e r hedge).size i
  vt_lt : ∀ l, vt l + 2 < vt (l + 1)
  visit : ∀ l ≤ 2 * S.halfEdges + 2, ∃ w,
    (hP.routeDrawing e r hedge).place i (start + vt l) =
      (hP.routeDrawing e r hedge).atVisit w ∧ startsOver e r w = decide (Even l)
  visit_only : ∀ k < (hP.routeDrawing e r hedge).size i,
    (((hP.routeDrawing e r hedge).place i (start + k)).2 : ℕ) = 0 →
      ∃ l ≤ 2 * S.halfEdges + 1, vt l = k
  level : ∀ l a, 1 ≤ a → vt l + a < vt (l + 1) →
    (hP.routeDrawing e r hedge).polygon i (start + (vt l + a)) 2 = 0
  first_edge : ((1 : ℝ) / (hP.routeDrawing e r hedge).size i < S.z 0) ∧
    S.close < (2 : ℝ) / (hP.routeDrawing e r hedge).size i
  later_edge : ∀ j ≤ 2 * S.halfEdges,
    ((vt (j + 1) + 1 : ℕ) : ℝ) / (hP.routeDrawing e r hedge).size i < S.edgeStart j ∧
      S.edgeEnd j < ((vt (j + 1) + 2 : ℕ) : ℝ) / (hP.routeDrawing e r hedge).size i
  rat_z : ∀ k, ∃ q : ℚ, (q : ℝ) = S.z k
  rat_twist : ∃ a b c : ℚ, (a : ℝ) = S.twistStart ∧ (b : ℝ) = S.twistEnd ∧ (c : ℝ) = S.close
  rat_edge : ∀ j, ∃ a b : ℚ, (a : ℝ) = S.edgeStart j ∧ (b : ℝ) = S.edgeEnd j

/-- **Times for the germ exist**, with any degree and any number of visits of the other
drawing. -/
theorem exists_targetTimes (halt : D.IsAlternating)
    (i : Fin (hP.routeDrawing e r hedge).numPolygons) (d n : ℕ) :
    ∃ (start : ℕ) (S : Flyping.GermSchedule) (vt : ℕ → ℕ),
      S.degree = d ∧ S.lastVisit = n ∧ hP.IsTargetTimes e r hedge i start S vt := by
  classical
  let Q := hP.routeDrawing e r hedge
  obtain ⟨w₁, hw₁, hover⟩ : ∃ w, Quotient.mk _ (Q.atVisit w) = Q.cycle i ∧
      startsOver e r w = true := by
    have hpl := Q.mk_place i 0
    set x := Q.place i 0
    have hx : Quotient.mk (Equiv.Perm.SameCycle.setoid Q.next) (Q.atVisit x.1) = Q.cycle i := by
      obtain ⟨j, k, hk, hp⟩ := Q.exists_place (Q.atVisit x.1)
      obtain ⟨j₀, -, -, -, hstep, -⟩ :=
        Q.exists_visitOrder j x.1 (by rw [← hp, Q.mk_place])
      rw [← hp, Q.mk_place, ← Q.mk_place j (j₀ + (0 + x.2))]
      have h0 := hstep 0 x.2 (by simp)
      simp only [Finset.range_zero, Finset.sum_empty] at h0
      rw [h0, ← hpl]
      rfl
    cases hw : startsOver e r x.1
    · obtain ⟨j₀, -, -, -, hstep, -⟩ := Q.exists_visitOrder i x.1 hx
      refine ⟨E.visitPerm x.1, ?_, by rw [startsOver_visitPerm e r hedge halt, hw]; rfl⟩
      have h1 := hstep 1 0 (by have := Q.two_le_length (E.visitPerm x.1); simpa using by omega)
      rw [show Q.atVisit (E.visitPerm x.1) = Q.place i _ from h1.symm, Q.mk_place]
    · exact ⟨x.1, hx, hw⟩
  obtain ⟨j₀, hj₀, hlast, hW, hstep, hcover⟩ := Q.exists_visitOrder i w₁ hw₁
  set vt := fun l => ∑ j ∈ Finset.range l, Q.length (E.visitPerm^[j] w₁) with hvt
  let m := Q.size i
  have hm0 : 0 < m := Q.size_pos i
  have hlen : ∀ w, 2 < Q.length w := fun w => hP.two_lt_routeLength _
  have hvt1 : ∀ l, vt l + 2 < vt (l + 1) := fun l => by
    simp only [hvt, Finset.sum_range_succ]
    have := hlen (E.visitPerm^[l] w₁)
    omega
  have hflip : ∀ l, startsOver e r (E.visitPerm^[l] w₁) = decide (Even l) := by
    intro l
    induction l with
    | zero => simpa using hover
    | succ l ih =>
      rw [Function.iterate_succ_apply', startsOver_visitPerm e r hedge halt, ih, ← decide_not]
      simp [Nat.even_add_one]
  -- the visits come in pairs
  obtain ⟨h, hh⟩ : ∃ h, Q.visitCount i = 2 * (h + 1) := by
    have he : Even (Q.visitCount i) := by
      have := hflip (Q.visitCount i)
      rw [show E.visitPerm^[Q.visitCount i] w₁ = w₁ from hW, hover] at this
      simpa using this
    obtain ⟨k, hk⟩ := he
    refine ⟨k - 1, ?_⟩
    have : Q.visitCount i ≠ 0 := fun h0 => by
      rw [h0] at hlast
      have := Q.size_pos i
      have : vt 0 = 0 := rfl
      omega
    omega
  rw [hh, show 2 * (h + 1) = 2 * h + 2 by ring] at hlast hcover
  -- times inside the second step of a route
  let T : ℕ → ℚ → ℚ := fun l b => ((vt l : ℚ) + 1 + b) / m
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm0
  have hmono : ∀ {l l'}, l ≤ l' → vt l ≤ vt l' := fun h => by
    induction h with
    | refl => rfl
    | step _ ih => exact ih.trans (by linarith [hvt1 ‹_›])
  have hT : ∀ {l b b'}, b < b' → (T l b : ℝ) < T l b' := fun hb =>
    Rat.cast_lt.2 (div_lt_div_of_pos_right (by linarith) hm')
  have hT' : ∀ {l l' b b'}, l < l' → b < 1 → 0 < b' → (T l b : ℝ) < T l' b' := by
    intro l l' b b' hl hb hb'
    have : vt l + 2 < vt l' := (hvt1 l).trans_le (hmono (Nat.succ_le_of_lt hl))
    have : (vt l : ℚ) + 2 < vt l' := by exact_mod_cast this
    exact Rat.cast_lt.2 (div_lt_div_of_pos_right (by linarith) hm')
  have hTm : ∀ {l b}, (T l b : ℝ) = ((vt l : ℝ) + 1 + b) / m := fun {l b} => by
    simp only [T]
    push_cast
    rfl
  set N : ℚ := n + 5
  have hN : 0 < N := by positivity
  have hNn : ∀ k : ℕ, k ≤ n + 4 → (k : ℚ) / N < 1 := fun k hk => by
    rw [div_lt_one hN]
    have : (k : ℚ) ≤ n + 4 := by exact_mod_cast hk
    simp only [N]
    linarith
  let S : Flyping.GermSchedule :=
    { degree := d
      halfEdges := h
      lastVisit := n
      z := fun k => (T 0 ((k + 1 : ℕ) / N) : ℝ)
      twistStart := (T 0 ((n + 2 : ℕ) / N) : ℝ)
      twistEnd := (T 0 ((n + 3 : ℕ) / N) : ℝ)
      close := (T 0 ((n + 4 : ℕ) / N) : ℝ)
      edgeStart := fun j => (T (j + 1) (1 / 3) : ℝ)
      edgeEnd := fun j => (T (j + 1) (2 / 3) : ℝ)
      z_pos := by
        simp only [hTm]
        have : (0 : ℝ) < (((0 + 1 : ℕ) : ℚ) / N : ℚ) := Rat.cast_pos.2 (div_pos (by simp) hN)
        exact div_pos (by positivity) (by exact_mod_cast hm0)
      z_lt := fun k _ => hT (div_lt_div_of_pos_right (by push_cast; linarith) hN)
      z_lt_twistStart := hT (div_lt_div_of_pos_right (by push_cast; linarith) hN)
      twistStart_lt := hT (div_lt_div_of_pos_right (by push_cast; linarith) hN)
      twistEnd_lt := hT (div_lt_div_of_pos_right (by push_cast; linarith) hN)
      close_lt := hT' zero_lt_one (hNn _ le_rfl) (by norm_num)
      edgeStart_lt := fun j _ => hT (by norm_num)
      edgeEnd_lt := fun j _ => hT' (Nat.lt_succ_self _) (by norm_num) (by norm_num)
      edgeEnd_lt_one := by
        simp only [hTm]
        rw [div_lt_one (by exact_mod_cast hm0)]
        have : vt (2 * h + 1) + 2 < m := (hvt1 _).trans_eq hlast
        have : ((vt (2 * h + 1) : ℝ)) + 2 < m := by exact_mod_cast this
        push_cast
        linarith }
  have hz1 : (1 : ℝ) / m < S.z 0 := by
    show _ < (T 0 _ : ℝ)
    rw [hTm, show vt 0 = 0 from rfl, Nat.cast_zero, zero_add]
    have : (0 : ℝ) < (((0 + 1 : ℕ) : ℚ) / N : ℚ) := Rat.cast_pos.2 (div_pos (by simp) hN)
    exact div_lt_div_of_pos_right (by linarith) (by exact_mod_cast hm0)
  have hclose : S.close < (2 : ℝ) / m := by
    show (T 0 _ : ℝ) < _
    rw [hTm, show vt 0 = 0 from rfl, Nat.cast_zero, zero_add]
    have : ((((n + 4 : ℕ) : ℚ) / N : ℚ) : ℝ) < 1 := by exact_mod_cast hNn _ le_rfl
    exact div_lt_div_of_pos_right (by linarith) (by exact_mod_cast hm0)
  have hlater : ∀ j, ((vt (j + 1) + 1 : ℕ) : ℝ) / m < S.edgeStart j ∧
      S.edgeEnd j < ((vt (j + 1) + 2 : ℕ) : ℝ) / m := fun j => by
    show _ < (T (j + 1) _ : ℝ) ∧ (T (j + 1) _ : ℝ) < _
    rw [hTm, hTm]
    constructor <;> refine div_lt_div_of_pos_right ?_ (by exact_mod_cast hm0) <;> push_cast <;>
      linarith
  refine ⟨j₀, S, vt, rfl, rfl, ⟨hj₀, hh.symm, rfl, hlast, hvt1, fun l hl => ?_, fun k hk h0 => ?_,
    fun l a ha hla => ?_, ⟨hz1, hclose⟩, fun j _ => hlater j, fun k => ⟨_, rfl⟩,
    ⟨_, _, _, rfl, rfl, rfl⟩, fun j => ⟨_, _, rfl, rfl⟩⟩⟩
  · refine ⟨E.visitPerm^[l] w₁, ?_, hflip l⟩
    have := hstep l 0 (lt_trans two_pos (hlen _))
    rwa [Nat.add_zero] at this
  · obtain ⟨l, hl, a, ha, rfl⟩ := hcover k hk
    rw [hstep l a ha] at h0
    refine ⟨l, show l ≤ 2 * h + 1 by omega, ?_⟩
    simp only at h0
    simp [h0, hvt]
  · have ha' : a < Q.length (E.visitPerm^[l] w₁) := by
      simp only [hvt, Finset.sum_range_succ] at hla
      omega
    rw [LinkDiagram.PathDrawing.polygon, hstep l a ha']
    show P.spotPoint (P.routeSpot _ a) 2 = 0
    rw [routeSpot, if_neg (by omega), if_pos (show a < P.routeLength _ from ha')]
    simp [spotPoint, spacePoint]

end Canon.UnorientedDiagram.Layout.IsValid
