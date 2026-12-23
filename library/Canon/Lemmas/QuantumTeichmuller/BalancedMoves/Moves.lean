import Canon.Lemmas.FurtherNotions.KnotTriangulations.EdgeWeight
import Canon.Lemmas.QuantumTeichmuller.BalancedBoundary
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Angles
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Edges

/-!
# 3-2 moves between fully balanced shapes

A 3-2 move between two shapes gives one for all shapes whose angles are related in the same way.
Related angles have the same weights, so a 3-2 move keeps the fully balanced shapes.

## Main results

* `ThreeTwoData.AreRelated.forall_weightForm_iff`
* `ThreeTwoData.IsAlternating.isThreeTwoMove`
* `OrderedTriangulation.Shape.IsThreeTwoMove.exists_areRelated`
* `OrderedTriangulation.Shape.IsThreeTwoMove.isFullyBalanced_iff`
-/

noncomputable section

open FurtherNotions.KnotTriangulations QuantumTeichmuller.OrderedTriangulation
open scoped Real

namespace QuantumTeichmuller

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

namespace ThreeTwoData

variable {D : ThreeTwoData X Y B} {w w' : X.Tet → Fin 3 → ℝ} {v v' : Y.Tet → Fin 3 → ℝ} {m m' : ℝ}

theorem AreRelated.add (h : D.AreRelated w v m) (h' : D.AreRelated w' v' m') :
    D.AreRelated (w + w') (v + v') (m + m') := by
  refine ⟨fun o => ?_, ?_, fun i j hij hne => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, h.1, h'.1]
  · simp only [Pi.add_apply, fiveAngle_add, Finset.sum_add_distrib]
    linarith [h.2.1, h'.2.1]
  · simp only [Pi.add_apply, fiveAngle_add, Finset.sum_add_distrib]
    rw [h.2.2 i j hij hne, h'.2.2 i j hij hne]

theorem AreRelated.smul (h : D.AreRelated w v m) (c : ℝ) :
    D.AreRelated (c • w) (c • v) (c * m) := by
  refine ⟨fun o => ?_, ?_, fun i j hij hne => ?_⟩
  · rw [Pi.smul_apply, Pi.smul_apply, h.1]
  · simp only [Pi.smul_apply, fiveAngle_smul, ← Finset.mul_sum, h.2.1]
    ring
  · simp only [Pi.smul_apply, fiveAngle_smul, ← Finset.mul_sum, h.2.2 i j hij hne]

theorem AreRelated.add_smul_sub (h : D.AreRelated w v m) (h' : D.AreRelated w' v' m) (c : ℝ) :
    D.AreRelated (w + c • (w' - w)) (v + c • (v' - v)) m := by
  have := h.add ((h'.add (h.smul (-1))).smul c)
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, neg_mul, one_mul, sub_self, mul_zero,
    add_zero] using this

/-- The relations of the angles of the two sides at three of the edges. -/
theorem AreRelated.edge {w : X.Tet → Fin 3 → ℝ} {v : Y.Tet → Fin 3 → ℝ} {m : ℝ}
    (h : D.AreRelated w v m) {A : Fin 5 → Fin 3 → ℝ}
    (hA : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, w (D.u (.inl r)) = A r.1)
    (hA' : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, v (D.v (.inl r)) = A r.1)
    {r s t : Fin 5} (hn : [r, s, t, D.p, D.q].Nodup) :
    fiveAngle r D.p s (A r) + fiveAngle t D.p s (A t) = fiveAngle D.q D.p s (A D.q) ∧
      fiveAngle r D.q s (A r) + fiveAngle t D.q s (A t) = fiveAngle D.p D.q s (A D.p) ∧
      fiveAngle s r t (A s) = fiveAngle D.p r t (A D.p) + fiveAngle D.q r t (A D.q) := by
  have key : ∀ i j, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
      fiveAngle r i j (A r) + fiveAngle s i j (A s) + fiveAngle t i j (A t) =
        fiveAngle D.p i j (A D.p) + fiveAngle D.q i j (A D.q) := fun i j hij hne => by
    have h1 := h.2.2 i j hij hne
    simp only [hA, hA'] at h1
    rw [D.sum_three fun r => fiveAngle r i j (A r), D.sum_two fun r => fiveAngle r i j (A r)] at h1
    have h2 := sum_univ_of_nodup D.nodup fun r => fiveAngle r i j (A r)
    have h3 := sum_univ_of_nodup hn fun r => fiveAngle r i j (A r)
    linarith
  have hpair : ∀ {i j : Fin 5}, j ≠ D.p → j ≠ D.q → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} :=
    fun h1 h2 he => by
      have := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
  have zero : ∀ {k l : Fin 5}, k ≠ l → ∀ w, fiveAngle l k l w = 0 := fun hkl w => by
    rw [fiveAngle_comm, fiveAngle_left _ _ hkl.symm]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨-, hrt, -, -⟩, ⟨-, hsp, hsq⟩, ⟨htp, htq⟩, -⟩ := hn
  have e1 := key D.p s (Ne.symm hsp) (hpair hsp hsq)
  have e2 := key D.q s (Ne.symm hsq) (hpair hsp hsq)
  have e3 := key r t hrt (hpair htp htq)
  rw [zero (Ne.symm hsp), fiveAngle_left _ _ (Ne.symm hsp)] at e1
  rw [zero (Ne.symm hsq), fiveAngle_left _ _ (Ne.symm hsq)] at e2
  rw [zero hrt, fiveAngle_left _ _ hrt] at e3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The angles of the side of two tetrahedra are determined by those of the other side. -/
theorem AreRelated.unique (h : D.AreRelated w v m) (h' : D.AreRelated w v' m) : v = v' := by
  have key : ∀ (i j : Fin 5) (k : Fin 3), i ≠ j → ∃ r s t, [r, s, t, i, j].Nodup ∧
      [r, s, t, j, i].Nodup ∧ j ≠ s ∧ oppositeIndex i j s = some k := by
    decide +kernel
  let A : (Y.Tet → Fin 3 → ℝ) → Fin 5 → Fin 3 → ℝ := fun v r =>
    if h : r ≠ D.p ∧ r ≠ D.q then w (D.u (.inl ⟨r, h⟩)) else v (D.v (.inl ⟨r, by tauto⟩))
  have hA : ∀ v (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}), w (D.u (.inl r)) = A v r.1 :=
    fun v r => by simp only [A, dif_pos r.2]
  have hA' : ∀ v (r : {r : Fin 5 // r = D.p ∨ r = D.q}), v (D.v (.inl r)) = A v r.1 :=
    fun v r => by
      have hr : ¬(r.1 ≠ D.p ∧ r.1 ≠ D.q) := by have := r.2; tauto
      simp only [A, dif_neg hr]
  have hAA : ∀ r, r ≠ D.p → r ≠ D.q → A v r = A v' r := fun r h1 h2 =>
    (hA v ⟨r, h1, h2⟩).symm.trans (hA v' ⟨r, h1, h2⟩)
  funext t k
  obtain ⟨⟨r, rfl | rfl⟩ | o, rfl⟩ := D.v.surjective t
  · obtain ⟨r, s, t, hn, -, hs, hk⟩ := key D.p D.q k D.pq_lt.ne
    have h1 := (h.edge (hA v) (hA' v) hn).2.1
    have h2 := (h'.edge (hA v') (hA' v') hn).2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [fiveAngle_eq_oppositeIndex D.p _ _ hs, hk] at h1 h2
    rw [hA' v, hA' v']
    refine h1.symm.trans (Eq.trans ?_ h2)
    rw [hAA r hn.1.2.2.1 hn.1.2.2.2, hAA t hn.2.2.1.1 hn.2.2.1.2]
  · obtain ⟨r, s, t, -, hn, hs, hk⟩ := key D.q D.p k D.pq_lt.ne'
    have h1 := (h.edge (hA v) (hA' v) hn).1
    have h2 := (h'.edge (hA v') (hA' v') hn).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [fiveAngle_eq_oppositeIndex D.q _ _ hs, hk] at h1 h2
    rw [hA' v, hA' v']
    refine h1.symm.trans (Eq.trans ?_ h2)
    rw [hAA r hn.1.2.2.1 hn.1.2.2.2, hAA t hn.2.2.1.1 hn.2.2.1.2]
  · rw [h.1, h'.1]

/-- Some shapes of the two sides are related. -/
theorem exists_areRelated (D : ThreeTwoData X Y B) :
    ∃ (α : X.Shape) (β : Y.Shape), D.AreRelated α.angle β.angle π := by
  have key : ∀ r i j : Fin 5, r ≠ i → r ≠ j → i ≠ j → (oppositeIndex r i j).isSome := by
    decide +kernel
  have hk : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, ∃ k, oppositeIndex r.1 D.p D.q = some k :=
    fun r => Option.isSome_iff_exists.1 (key _ _ _ r.2.1 r.2.2 D.pq_lt.ne)
  choose k hk using hk
  let α : X.Shape :=
    { angle := fun t => Sum.elim (fun r => Function.update (fun _ => π / 6) (k r) (2 * π / 3))
        (fun _ _ => π / 3) (D.u.symm t)
      angle_pos := fun t j => by
        rcases D.u.symm t with r | o
        · rw [Sum.elim_inl, Function.update_apply]
          split <;> positivity
        · exact div_pos Real.pi_pos three_pos
      sum_angle := fun t => by
        rcases D.u.symm t with r | o
        · rw [Sum.elim_inl, Finset.sum_update_of_mem (Finset.mem_univ _)]
          simp [Finset.card_sdiff]
          ring
        · simp
          ring }
  obtain ⟨S, hS⟩ := D.exists_drop
  have h : ∀ r, fiveAngle r.1 D.p D.q (α.angle (D.u (.inl r))) = 2 * π / 3 := fun r => by
    rw [fiveAngle_eq_oppositeIndex _ _ _ D.pq_lt.ne, hk]
    simp [α]
  obtain ⟨h1, h2, h3⟩ := hS α.angle π α.sum_angle (by
    simp only [h]
    rw [D.sum_three fun _ => 2 * π / 3]
    ring)
  exact ⟨α, ⟨S α.angle, h2 α.angle_pos, h1⟩, h3⟩

/-- Opposite edges have the same angle. -/
private theorem fiveAngle_opposite (a : Fin 3 → ℝ) {x i j k l : Fin 5}
    (h : [x, i, j, k, l].Nodup) : fiveAngle x i j a = fiveAngle x k l a := by
  have key : ∀ x i j k l : Fin 5, [x, i, j, k, l].Nodup →
      i ≠ j ∧ k ≠ l ∧ oppositeIndex x i j = oppositeIndex x k l := by
    decide +kernel
  obtain ⟨h1, h2, h3⟩ := key x i j k l h
  rw [fiveAngle_eq_oppositeIndex _ _ _ h1, fiveAngle_eq_oppositeIndex _ _ _ h2, h3]

/-- The sum of the angles at a vertex. -/
private theorem fiveAngle_vertex (a : Fin 3 → ℝ) {x i j k l : Fin 5}
    (h : [x, i, j, k, l].Nodup) :
    fiveAngle x i j a + fiveAngle x i k a + fiveAngle x i l a = ∑ n, a n := by
  have key : ∀ x i j k l : Fin 5, [x, i, j, k, l].Nodup →
      i ≠ j ∧ (oppositeIndex x i j).isSome = true ∧
        oppositeIndex x i j ≠ oppositeIndex x i k := by
    decide +kernel
  have perm : ∀ x i j k l : Fin 5, [x, i, j, k, l].Nodup →
      [x, i, k, l, j].Nodup ∧ [x, i, l, j, k].Nodup := by
    decide +kernel
  obtain ⟨n1, n2⟩ := perm x i j k l h
  obtain ⟨hj, sj, hjk⟩ := key x i j k l h
  obtain ⟨hk, sk, hkl⟩ := key x i k l j n1
  obtain ⟨hl, sl, hlj⟩ := key x i l j k n2
  obtain ⟨b, h1⟩ := Option.isSome_iff_exists.1 sj
  obtain ⟨c, h2⟩ := Option.isSome_iff_exists.1 sk
  obtain ⟨d, h3⟩ := Option.isSome_iff_exists.1 sl
  have hbc : b ≠ c := fun e => hjk (by rw [h1, h2, e])
  have hcd : c ≠ d := fun e => hkl (by rw [h2, h3, e])
  have hbd : b ≠ d := fun e => hlj (by rw [h3, h1, e])
  have hb : b ∉ ({c, d} : Finset (Fin 3)) := by simp [hbc, hbd]
  have hc : c ∉ ({d} : Finset (Fin 3)) := by simp [hcd]
  have hu : ({b, c, d} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ ((Finset.card_eq_three.2 ⟨b, c, d, hbc, hbd, hcd, rfl⟩).trans
      (Fintype.card_fin 3).symm)
  have h4 : ∑ n, a n = a b + a c + a d := by
    rw [← hu, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton, add_assoc]
  rw [fiveAngle_eq_oppositeIndex _ _ _ hj, fiveAngle_eq_oppositeIndex _ _ _ hk,
    fiveAngle_eq_oppositeIndex _ _ _ hl, h1, h2, h3]
  exact h4.symm

private theorem sum_add_sum (h : D.AreRelated w v m) {A : Fin 5 → Fin 3 → ℝ}
    (hA : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, w (D.u (.inl r)) = A r.1)
    (hA' : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, v (D.v (.inl r)) = A r.1)
    {r s t : Fin 5} (hn : [r, s, t, D.p, D.q].Nodup) :
    ∑ j, A r j + ∑ j, A t j = 2 * m := by
  have perm : ∀ r s t p q : Fin 5, [r, s, t, p, q].Nodup →
      [s, r, t, p, q].Nodup ∧ [p, r, t, q, s].Nodup ∧ [q, r, t, p, s].Nodup ∧
      [r, q, s, p, t].Nodup ∧ [t, q, s, p, r].Nodup ∧ [r, p, s, t, q].Nodup ∧
      [t, p, s, r, q].Nodup := by
    decide +kernel
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := perm _ _ _ _ _ hn
  obtain ⟨e1, e2, e3⟩ := h.edge hA hA' hn
  have e := h.2.1
  simp only [hA] at e
  rw [D.sum_three fun r => fiveAngle r D.p D.q (A r)] at e
  have f1 := sum_univ_of_nodup D.nodup fun r => fiveAngle r D.p D.q (A r)
  have f2 := sum_univ_of_nodup hn fun r => fiveAngle r D.p D.q (A r)
  have o1 := fiveAngle_opposite (A s) n1
  have o2 := fiveAngle_opposite (A D.p) n2
  have o3 := fiveAngle_opposite (A D.q) n3
  have o4 := fiveAngle_opposite (A r) n4
  have o5 := fiveAngle_opposite (A t) n5
  have v1 := fiveAngle_vertex (A r) n6
  have v2 := fiveAngle_vertex (A t) n7
  linarith

/-- Related angles have the sum `m` in each of the three tetrahedra. -/
private theorem sum_angle_three (h : D.AreRelated w v m)
    (x : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) : ∑ j, w (D.u (.inl x)) j = m := by
  have key : ∀ r p q : Fin 5, r ≠ p → r ≠ q → p ≠ q → ∃ s t, [r, s, t, p, q].Nodup ∧
      [r, t, s, p, q].Nodup ∧ [s, r, t, p, q].Nodup := by
    decide +kernel
  let A : Fin 5 → Fin 3 → ℝ := fun r =>
    if h : r ≠ D.p ∧ r ≠ D.q then w (D.u (.inl ⟨r, h⟩)) else v (D.v (.inl ⟨r, by tauto⟩))
  have hA : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, w (D.u (.inl r)) = A r.1 :=
    fun r => by simp only [A, dif_pos r.2]
  have hA' : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, v (D.v (.inl r)) = A r.1 :=
    fun r => by
      have hr : ¬(r.1 ≠ D.p ∧ r.1 ≠ D.q) := by have := r.2; tauto
      simp only [A, dif_neg hr]
  obtain ⟨s, t, n1, n2, n3⟩ := key x.1 D.p D.q x.2.1 x.2.2 D.pq_lt.ne
  have h1 := sum_add_sum h hA hA' n1
  have h2 := sum_add_sum h hA hA' n2
  have h3 := sum_add_sum h hA hA' n3
  rw [hA x]
  linarith

private theorem exists_pos_add_smul {ι : Type*} [Finite ι] {a : ι → Fin 3 → ℝ}
    (b : ι → Fin 3 → ℝ) (ha : ∀ t j, 0 < a t j) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t j, 0 < (a + c • b) t j := by
  have h : ∀ᶠ c in nhds (0 : ℝ), ∀ t j, 0 < (a + c • b) t j := by
    refine Filter.eventually_all.2 fun t => Filter.eventually_all.2 fun j => ?_
    have hc : Continuous fun c : ℝ => (a + c • b) t j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have ho : IsOpen {c : ℝ | 0 < (a + c • b) t j} := isOpen_lt continuous_const hc
    exact ho.mem_nhds (by simpa using ha t j)
  have h' : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < c := self_mem_nhdsWithin
  obtain ⟨c, hc, h0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and h').exists
  exact ⟨c, h0.ne', hc⟩

/-- The other tetrahedra have no edge at the edge around which the move is made. -/
private theorem weightForm_pivot_rest (hw : ∀ r, w (D.u (.inl r)) = 0) :
    weightForm X D.pivot w = 0 := by
  have hP : ∀ x : X.Tet × _, X.edge x.1 x.2 = D.pivot → D.labelThree x = .inl {D.p, D.q} :=
    fun x hx => by rwa [D.edge_eq_pivot_iff] at hx
  simp only [weightForm_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun e _ => ?_
  obtain ⟨r | o, rfl⟩ := D.u.surjective t
  · simp only [hw, Pi.zero_apply, ite_self]
  · refine if_neg fun he => ?_
    have := hP (D.u (.inr o), e) he
    simp [labelThree] at this

/-- The other tetrahedra give the same weights on both sides. -/
private theorem weightForm_edgeThree_rest (hw : ∀ r, w (D.u (.inl r)) = 0)
    (hv : ∀ r, v (D.v (.inl r)) = 0) (hr : ∀ o, v (D.v (.inr o)) = w (D.u (.inr o)))
    (d : Y.Edge) : weightForm X (D.edgeThree d) w = weightForm Y d v := by
  have hX : ∀ x : X.Tet × _, X.edge x.1 x.2 = D.edgeThree d ↔
      ∃ y, D.labelTwo y = D.labelThree x ∧ Y.edge y.1 y.2 = d :=
    fun x => D.edge_eq_edgeThree_iff
  have hrest : ∀ o e, X.edge (D.u (.inr o)) e = D.edgeThree d ↔
      Y.edge (D.v (.inr o)) e = d := fun o e => by
    have hl : D.labelTwo (D.v (.inr o), e) = D.labelThree (D.u (.inr o), e) := by
      simp [labelThree, labelTwo]
    exact (hX (D.u (.inr o), e)).trans
      ⟨fun ⟨y, hy, he⟩ => (D.edge_eq_of_labelTwo (hl.trans hy.symm)).trans he,
        fun he => ⟨(D.v (.inr o), e), hl, he⟩⟩
  haveI : Fintype D.Rest := Fintype.ofInjective (fun o => D.u (.inr o))
    fun a b hab => Sum.inr_injective (D.u.injective hab)
  simp only [weightForm_apply, Fintype.sum_prod_type]
  rw [← D.u.sum_comp, ← D.v.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hw, hv, Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e _ => ?_
  rw [hr]
  by_cases he : Y.edge (D.v (.inr o)) e = d
  · exact (if_pos ((hrest o e).2 he)).trans (if_pos he).symm
  · exact (if_neg fun h => he ((hrest o e).1 h)).trans (if_neg he).symm

private theorem weightForm_shape {α : X.Shape} {β : Y.Shape}
    (h : D.AreRelated α.angle β.angle π) : weightForm X D.pivot α.angle = 2 * π ∧
      ∀ d, weightForm X (D.edgeThree d) α.angle = weightForm Y d β.angle := by
  simp only [weightForm_angle]
  exact ⟨(D.weight_pivot α).trans h.2.1, D.weight_edgeThree h.1 h.2.2⟩

/-- The weights of related angles. -/
private theorem weightForm_of_areRelated (h : D.AreRelated w v m) :
    weightForm X D.pivot w = 2 * m ∧
      ∀ d, weightForm X (D.edgeThree d) w = weightForm Y d v := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  obtain ⟨k, rfl⟩ : ∃ k, m = k * π := ⟨m / π, by field_simp⟩
  obtain ⟨α, β, h0⟩ := D.exists_areRelated
  obtain ⟨w₁, hw, hw'⟩ : ∃ w₁ : X.Tet → Fin 3 → ℝ,
      (∀ r, w₁ (D.u (.inl r)) = w (D.u (.inl r))) ∧
        ∀ o, w₁ (D.u (.inr o)) = k • α.angle (D.u (.inr o)) :=
    ⟨fun t => Sum.elim (fun r => w (D.u (.inl r))) (fun o => k • α.angle (D.u (.inr o)))
      (D.u.symm t), fun r => by simp only [Equiv.symm_apply_apply, Sum.elim_inl],
      fun o => by simp only [Equiv.symm_apply_apply, Sum.elim_inr]⟩
  obtain ⟨v₁, hv, hv'⟩ : ∃ v₁ : Y.Tet → Fin 3 → ℝ,
      (∀ r, v₁ (D.v (.inl r)) = v (D.v (.inl r))) ∧
        ∀ o, v₁ (D.v (.inr o)) = k • β.angle (D.v (.inr o)) :=
    ⟨fun t => Sum.elim (fun r => v (D.v (.inl r))) (fun o => k • β.angle (D.v (.inr o)))
      (D.v.symm t), fun r => by simp only [Equiv.symm_apply_apply, Sum.elim_inl],
      fun o => by simp only [Equiv.symm_apply_apply, Sum.elim_inr]⟩
  have h1 : D.AreRelated w₁ v₁ (k * π) := by
    refine ⟨fun o => by rw [hv', hw', h0.1], ?_, fun i j hij hne => ?_⟩
    · simp only [hw]
      exact h.2.1
    · simp only [hw, hv]
      exact h.2.2 i j hij hne
  have hs : ∀ t, ∑ j, w₁ t j = k * π := fun t => by
    obtain ⟨r | o, rfl⟩ := D.u.surjective t
    · exact sum_angle_three h1 r
    · rw [hw']
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, α.sum_angle]
  obtain ⟨c, hc, hpos⟩ := exists_pos_add_smul (w₁ + -k • α.angle) α.angle_pos
  have hsum : ∀ t, ∑ j, (α.angle + c • (w₁ + -k • α.angle)) t j = π := fun t => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hs, α.sum_angle]
    ring
  have h2 : D.AreRelated (α.angle + c • (w₁ + -k • α.angle))
      (β.angle + c • (v₁ + -k • β.angle)) π := by
    have := h0.add ((h1.add (h0.smul (-k))).smul c)
    rwa [show π + c * (k * π + -k * π) = π by ring] at this
  obtain ⟨S, hS⟩ := D.exists_drop
  obtain ⟨g1, g2, g3⟩ := hS _ π hsum h2.2.1
  have hv2 := h2.unique g3
  obtain ⟨p0, q0⟩ := weightForm_shape h0
  obtain ⟨p2, q2⟩ := weightForm_shape (D := D) (α := ⟨_, hpos, hsum⟩)
    (β := ⟨β.angle + c • (v₁ + -k • β.angle), by rw [hv2]; exact g2 hpos,
      by rw [hv2]; exact g1⟩) h2
  simp only [map_add, map_smul, smul_eq_mul] at p2 q2
  have z : ∀ r, (w - w₁) (D.u (.inl r)) = 0 := fun r => by rw [Pi.sub_apply, hw, sub_self]
  have z' : ∀ r, (v - v₁) (D.v (.inl r)) = 0 := fun r => by rw [Pi.sub_apply, hv, sub_self]
  refine ⟨?_, fun d => ?_⟩
  · have e1 : weightForm X D.pivot w₁ = 2 * (k * π) := by
      refine mul_left_cancel₀ hc ?_
      rw [p0] at p2
      linarith
    have e2 := weightForm_pivot_rest (D := D) z
    rw [map_sub] at e2
    linarith
  · have e1 : weightForm X (D.edgeThree d) w₁ = weightForm Y d v₁ := by
      refine mul_left_cancel₀ hc ?_
      have e := q2 d
      rw [q0 d] at e
      linarith
    have e2 := weightForm_edgeThree_rest (D := D) z z'
      (fun o => by rw [Pi.sub_apply, Pi.sub_apply, h.1, h1.1]) d
    rw [map_sub, map_sub] at e2
    linarith

/-- Related angles have weight `2m` at the edge around which the move is made, and all weights of
one side are `2m` if those of the other side are. -/
theorem AreRelated.forall_weightForm_iff (h : D.AreRelated w v m) :
    (∀ d, weightForm X d w = 2 * m) ↔ ∀ d, weightForm Y d v = 2 * m := by
  obtain ⟨hp, key⟩ := weightForm_of_areRelated h
  refine ⟨fun H d => key d ▸ H _, fun H d => ?_⟩
  by_cases hd : d = D.pivot
  · rw [hd, hp]
  · obtain ⟨d, rfl⟩ : d ∈ Set.range D.edgeThree := D.range_edgeThree ▸ hd
    exact (key d).trans (H d)

variable (D) in
/-- The drop of the level in a 3-2 move as a linear function of the angles. -/
def levelDrop : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun w := 0 - (6 * π)⁻¹ * ∑ r, fiveAngle r.1 D.p D.q
    (X.cyclicDiff (D.u (.inl r)) (w (D.u (.inl r))))
  map_add' w w' := by
    have e : ∀ t, X.cyclicDiff t ((w + w') t) = X.cyclicDiff t (w t) + X.cyclicDiff t (w' t) :=
      fun t => by
        funext j
        simp only [cyclicDiff, Pi.add_apply]
        ring
    simp only [e, fiveAngle_add, Finset.sum_add_distrib]
    ring
  map_smul' c w := by
    have e : ∀ t, X.cyclicDiff t ((c • w) t) = c • X.cyclicDiff t (w t) := fun t => by
      funext j
      simp only [cyclicDiff, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [e, fiveAngle_smul, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

/-- Related shapes differ by a 3-2 move. -/
theorem IsAlternating.isThreeTwoMove (hD : D.IsAlternating) {α : X.Shape} {β : Y.Shape}
    (h : D.AreRelated α.angle β.angle π) : α.IsThreeTwoMove β 0 (D.levelDrop α.angle) B := by
  obtain ⟨σ, hX, hY⟩ := hD
  exact ⟨D.Rest, D.p, D.q, σ, D.u, D.v, D.pq_lt, hX, hY, fun o => ⟨D.sign_rest o, h.1 o⟩,
    D.glue_three, D.glue_two, D.corr_partner, D.corr_boundary, h.2.1, h.2.2, rfl⟩

end ThreeTwoData

namespace OrderedTriangulation

theorem Shape.isFullyBalanced_iff {α : X.Shape} :
    α.IsFullyBalanced ↔ X.IsClosed ∧ ∀ d, α.weight d = 2 * π :=
  ⟨fun h => ⟨h.isClosed, fun d => (h d).2⟩, fun h d => ⟨fun _ _ _ hs => (h.1 _ hs).elim, h.2 d⟩⟩

namespace Shape.IsThreeTwoMove

variable {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}

/-- The angles of a 3-2 move are related. -/
theorem exists_areRelated (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    ∃ D : ThreeTwoData X Y B, D.IsAlternating ∧ D.AreRelated α.angle β.angle π := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, hsX, hsY, hrest, hgX, hgY, hcorr, hB, h2π, hedge, -⟩ := h
  obtain ⟨a, a', a'', ha, ha', hmem⟩ := exists_three_of_two hpq
  exact ⟨⟨Rest, p, q, a, a', a'', u, v, hpq, ha, ha', hmem, fun o => (hrest o).1, hgX, hgY, hcorr,
    hB⟩, ⟨σ, hsX, hsY⟩, fun o => (hrest o).2, h2π, hedge⟩

/-- A 3-2 move keeps the fully balanced shapes. -/
theorem isFullyBalanced_iff (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    α.IsFullyBalanced ↔ β.IsFullyBalanced := by
  obtain ⟨D, -, hD⟩ := h.exists_areRelated
  have := hD.forall_weightForm_iff
  simp only [weightForm_angle] at this
  rw [Shape.isFullyBalanced_iff, Shape.isFullyBalanced_iff, this]
  exact and_congr_left fun _ => ⟨fun hX s hs => hX _ (B.symm ⟨s, hs⟩).2,
    fun hY s hs => hY _ (B ⟨s, hs⟩).2⟩

end Shape.IsThreeTwoMove

end OrderedTriangulation

end QuantumTeichmuller

end
