/-
The parity of the number of crossings of a radial line with an annular diagram is additive under
gluing.
-/
import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.EssentialWinding
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws

/-!
# Crossing parity

The radial line between the two intervals in front of the points numbered zero meets a curve
whose lift joins the periods `q` and `q + c` in `|c|` points, and each closed curve around the
hole once. Gluing keeps the parity of the number of meeting points, because each closed curve
that it forms has winding zero or `±1`.

## Main results

* `AnnularTL.Winding.crossParity_gauge`: moving the marked points by periods.
* `AnnularTL.Diagram.crossingParity_comp`: the crossing parity of a composite is the sum.
* `AnnularTL.Diagram.crossingParity_adjoint`, `crossingParity_twist`.
-/

namespace AnnularTL

namespace Winding

variable {W : Type*} [Fintype W]

/-- The parity of the number of times that the curves of a pairing with windings pass from one
period to the next. -/
def crossParity (σ : W → W × ℤ) : ZMod 2 :=
  ∑ x, ((σ x).2.toNat : ZMod 2)

/-- A winding contributes the parity of itself from the two ends of its curve. -/
theorem toNat_add_toNat_neg (c : ℤ) : (c.toNat : ZMod 2) + ((-c).toNat : ℕ) = (c : ZMod 2) := by
  rcases le_total 0 c with h | h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    obtain rfl : c = -(m : ℤ) := by omega
    simp

/-- Choosing other lifts of the marked points adds the parity of the numbers of periods by which
they move. -/
theorem crossParity_gauge [DecidableEq W] {σ : W → W × ℤ} (hσ : IsPartial σ ∅) (φ : W → ℤ) :
    crossParity (fun x => ((σ x).1, (σ x).2 + φ (σ x).1 - φ x)) =
      crossParity σ + ∑ x, (φ x : ZMod 2) := by
  have h : ∑ x, ((((σ x).2 + φ (σ x).1 - φ x).toNat : ZMod 2) +
      ((σ x).2.toNat : ZMod 2) + (φ x : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun x _ => (σ x).1) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro x _
      have hs := hσ.symm x
      simp only [hs]
      have e1 := toNat_add_toNat_neg ((σ x).2 + φ (σ x).1 - φ x)
      have e2 := toNat_add_toNat_neg (σ x).2
      rw [show -(σ x).2 + φ x - φ (σ x).1 = -((σ x).2 + φ (σ x).1 - φ x) by ring]
      push_cast at e1 ⊢
      generalize (((σ x).2 + φ (σ x).1 - φ x).toNat : ZMod 2) = A at e1 ⊢
      generalize ((-((σ x).2 + φ (σ x).1 - φ x)).toNat : ZMod 2) = A' at e1 ⊢
      generalize ((σ x).2.toNat : ZMod 2) = B at e2 ⊢
      generalize ((-(σ x).2).toNat : ZMod 2) = B' at e2 ⊢
      generalize ((σ x).2 : ZMod 2) = c at e1 e2 ⊢
      generalize (φ x : ZMod 2) = a at e1 ⊢
      generalize (φ (σ x).1 : ZMod 2) = b at e1 ⊢
      subst e2
      revert e1
      revert A A' B B' a b
      decide
    · exact fun x _ _ => fun h => (hσ.fixed x).1 h
    · intro x _
      simp [hσ.symm x]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp only [crossParity]
  generalize (∑ x, ((((σ x).2 + φ (σ x).1 - φ x).toNat : ℕ) : ZMod 2)) = A at h ⊢
  generalize (∑ x, (((σ x).2.toNat : ℕ) : ZMod 2)) = B at h ⊢
  generalize (∑ x, (φ x : ZMod 2)) = C at h ⊢
  revert A B C
  decide

omit [Fintype W] in
/-- A fixed point of a pairing with windings has winding zero. -/
theorem IsPartial.winding_eq_zero [DecidableEq W] {σ : W → W × ℤ} {S : Set W} (h : IsPartial σ S)
    {x : W} (hx : x ∈ S) : (σ x).2 = 0 := by
  have hs := h.symm x
  rw [(h.fixed x).2 hx] at hs
  have := congrArg Prod.snd hs
  simp only at this
  omega

/-- One gluing loses exactly the winding of the curve that it closes. -/
theorem crossParity_glueArc [DecidableEq W] {σ : W → W × ℤ} {S : Set W} (h : IsPartial σ S)
    {y y' : W} (hy : y ∉ S) (hy' : y' ∉ S) (hne : y ≠ y') :
    crossParity (glueArc σ y y') + (if (σ y).1 = y' then ((σ y).2 : ZMod 2) else 0) =
      crossParity σ := by
  classical
  obtain ⟨z, a, hz⟩ : ∃ z a, σ y = (z, a) := ⟨_, _, rfl⟩
  obtain ⟨z', b, hz'⟩ : ∃ z b, σ y' = (z, b) := ⟨_, _, rfl⟩
  have hzy : z ≠ y := fun e => hy ((h.fixed y).1 (by rw [hz, e]))
  have hzy' : z' ≠ y' := fun e => hy' ((h.fixed y').1 (by rw [hz', e]))
  have sz : σ z = (y, -a) := by simpa [hz] using h.symm y
  have sz' : σ z' = (y', -b) := by simpa [hz'] using h.symm y'
  let d : W → ZMod 2 := fun x => ((glueArc σ y y' x).2.toNat : ℕ) + ((σ x).2.toNat : ℕ)
  have hd : ∀ x, x ∉ ({y, y', z, z'} : Finset W) → d x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    have h3 : (σ x).1 ≠ y := fun e => by
      have := h.symm x
      rw [e, hz] at this
      exact hx3 (congrArg Prod.fst this).symm
    have h4 : (σ x).1 ≠ y' := fun e => by
      have := h.symm x
      rw [e, hz'] at this
      exact hx4 (congrArg Prod.fst this).symm
    simp only [d, glueArc, hx1, hx2, h3, h4, or_self, if_false, CharTwo.add_self_eq_zero]
  have hsum : ∑ x, d x = ∑ x ∈ ({y, y', z, z'} : Finset W), d x :=
    (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hd x hx).symm
  have hval : ∑ x ∈ ({y, y', z, z'} : Finset W), d x =
      if (σ y).1 = y' then ((σ y).2 : ZMod 2) else 0 := by
    have hy0 : glueArc σ y y' y = (y, 0) := by simp [glueArc]
    have hy0' : glueArc σ y y' y' = (y', 0) := by simp [glueArc]
    by_cases hc : z = y'
    · subst hc
      have := sz.symm.trans hz'
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [hz, if_pos rfl, show ({y, z, z, y} : Finset W) = {y, z} by ext; simp; tauto,
        Finset.sum_pair hne]
      simp only [d, hy0, hy0', hz, sz]
      have := toNat_add_toNat_neg a
      simpa using this
    · have hzy2 : z' ≠ y := fun e => by
        rw [e, hz] at sz'
        exact hc (congrArg Prod.fst sz')
      have hzz : z ≠ z' := fun e => by
        rw [e, sz'] at sz
        exact hne (congrArg Prod.fst sz).symm
      rw [if_neg (by rw [hz]; exact hc)]
      have g1 : glueArc σ y y' z = (z', -a + b) := by
        simp [glueArc, hzy, hc, sz, hz']
      have g2 : glueArc σ y y' z' = (z, -b + a) := by
        simp [glueArc, hzy2, hzy', sz', hz, hne.symm]
      rw [Finset.sum_insert (by simp [hne, hzy.symm, hzy2.symm]),
        Finset.sum_insert (by simp [Ne.symm hc, hzy'.symm]), Finset.sum_pair hzz]
      simp only [d, hy0, hy0', g1, g2, hz, hz', sz, sz', Int.toNat_zero, Nat.cast_zero, zero_add]
      have e1 := toNat_add_toNat_neg (-a + b)
      have e2 := toNat_add_toNat_neg a
      have e3 := toNat_add_toNat_neg b
      rw [show -(-a + b) = -b + a by ring] at e1
      push_cast at e1
      generalize ((-a + b).toNat : ZMod 2) = A at e1 ⊢
      generalize ((-b + a).toNat : ZMod 2) = B at e1 ⊢
      generalize (a.toNat : ZMod 2) = C at e2 ⊢
      generalize ((-a).toNat : ZMod 2) = C' at e2 ⊢
      generalize (b.toNat : ZMod 2) = D at e3 ⊢
      generalize ((-b).toNat : ZMod 2) = D' at e3 ⊢
      rw [← e2, ← e3] at e1
      clear e2 e3 g1 g2
      revert A B C C' D D'
      decide
  rw [hval] at hsum
  simp only [d, Finset.sum_add_distrib] at hsum
  simp only [crossParity] at *
  rw [← hsum]
  generalize (∑ x, (((glueArc σ y y' x).2.toNat : ℕ) : ZMod 2)) = A
  generalize (∑ x, (((σ x).2.toNat : ℕ) : ZMod 2)) = B
  revert A B
  decide

variable {n p s : ℕ} (E : Diagram p s) (D : Diagram n p)

open Gluing Sum in
/-- A curve closed by a gluing step in the fold over the middle points winds at most once. -/
theorem winding_of_closes {pre : List (Fin p)} {r : Fin p}
    {τ : Node n p s → Node n p s × ℤ}
    (hτ : IsPartial τ {z | z ∈ ends (pre.map midPair)})
    (hruns : ∀ z ∉ ends (pre.map (midPair (n := n) (s := s))), Runs E D pre z (τ z))
    (hpre : ∀ i, i ∈ pre ↔ r < i) (hc : (τ (inl (inr r))).1 = inr (inl r)) :
    (τ (inl (inr r))).2 = 0 ∨ (τ (inl (inr r))).2 = 1 ∨ (τ (inl (inr r))).2 = -1 := by
  by_cases h0 : (τ (inl (inr r))).2 = 0
  · exact Or.inl h0
  right
  have hy' : (inr (inl r) : Node n p s) ∉ ends (pre.map midPair) := by
    rw [mem_ends_midPair]; simp [hpre]
  obtain ⟨k, hk, hin⟩ := hruns _ hy'
  have e0 : ∀ i, walk E D (i + 1) (inr ((0, r), true)) =
      walk E D i (arrive (both E D (inr (inl r)))) := fun i => by
    rw [walk_succ_inr, step_true]; simp [moveBy]
  have hsymm : τ (inr (inl r)) = (inl (inr r), -(τ (inl (inr r))).2) := by
    have := hτ.symm (inl (inr r))
    rwa [hc] at this
  have hper : walk E D (k + 1) (inr ((0, r), true)) =
      inr (translateState (-(τ (inl (inr r))).2) ((0, r), true)) := by
    rw [e0, hk, hsymm]
    simp [arrive, translateState, Point.translate]
  have hfirst : ∀ t, 0 < t → t < k + 1 → ∀ u, walk E D t (inr ((0, r), true)) = inr u →
      u.1.2 ≠ r := by
    intro t ht htk u hu he
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    rw [e0] at hu
    have := hin i (by omega)
    rw [hu] at this
    have hlt := (hpre _).1 this
    rw [he] at hlt
    exact lt_irrefl _ hlt
  rcases winding_eq_one_or_neg_one (by omega) (neg_ne_zero.2 h0) hper hfirst with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

open Gluing Sum in
/-- Along the fold, the crossing parity and the number of closed curves around the hole have a
constant sum. -/
theorem crossParity_fold (pre post : List (Fin p))
    (hl : (List.finRange p).reverse = pre ++ post) :
    crossParity (glueList (both E D, 0, 0) (pre.map midPair)).1 +
        ((glueList (both E D, 0, 0) (pre.map midPair)).2.2 : ZMod 2) =
      crossParity (both E D) := by
  induction pre using List.reverseRecOn generalizing post with
  | nil => simp [glueList]
  | append_singleton pre r ih =>
    have hsum := ih (r :: post) (by simpa using hl)
    obtain ⟨hruns, -⟩ := fold_invariant E D pre (r :: post) (by simpa using hl)
    have hnd : (pre ++ r :: post).Nodup := by
      rw [show pre ++ r :: post = (List.finRange p).reverse by simpa using hl.symm]
      simpa using List.nodup_finRange p
    have hsort : (pre ++ r :: post).Pairwise (fun a b => b < a) := by
      rw [show pre ++ r :: post = (List.finRange p).reverse by simpa using hl.symm,
        List.pairwise_reverse]
      exact List.pairwise_lt_finRange p
    have hpre : ∀ i, i ∈ pre ↔ r < i := fun i => by
      rw [List.pairwise_append] at hsort
      refine ⟨fun hi => hsort.2.2 i hi r (by simp), fun hi => ?_⟩
      have hmem : i ∈ pre ++ r :: post := by
        rw [show pre ++ r :: post = (List.finRange p).reverse by simpa using hl.symm]
        simp
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with h | rfl | h
      · exact h
      · exact absurd hi (lt_irrefl _)
      · exact absurd (List.rel_of_pairwise_cons hsort.2.1 h) (not_lt.2 hi.le)
    have hnd' : (ends (pre.map (midPair (n := n) (s := s)))).Nodup := by
      simp only [ends, List.flatMap_map]
      rw [List.nodup_flatMap]
      refine ⟨fun x _ => by simp, List.Pairwise.imp ?_ (List.nodup_append'.1 hnd).1⟩
      intro i j hij
      simp [Function.onFun, List.disjoint_left, hij]
    have hpart := (isPartial_joinArcs (isPartial_wind D) (isPartial_wind E)).glueList
      (l := pre.map (midPair (n := n) (s := s))) hnd' (fun x _ => by simp) 0 0
    rw [Set.empty_union] at hpart
    rw [List.map_append, List.map_singleton, glueList_append]
    generalize hg : glueList (both E D, 0, 0) (pre.map midPair) = g at hruns hsum hpart
    obtain ⟨τ, c, e⟩ := g
    simp only at hruns hsum hpart
    have hy : (inl (inr r) : Node n p s) ∉ ends (pre.map midPair) := by
      rw [mem_ends_midPair]; simp [hpre]
    have hy' : (inr (inl r) : Node n p s) ∉ ends (pre.map midPair) := by
      rw [mem_ends_midPair]; simp [hpre]
    have hstep := crossParity_glueArc hpart (y := inl (inr r)) (y' := inr (inl r)) hy hy' (by simp)
    show crossParity (Winding.glueArc τ (inl (inr r)) (inr (inl r))) +
      ((glueStep (τ, c, e) (midPair r)).2.2 : ZMod 2) = _
    rw [← hsum, ← hstep]
    simp only [glueStep]
    by_cases hclose : (τ (inl (inr r))).1 = inr (inl r)
    · rcases winding_of_closes E D hpart hruns hpre hclose with h | h | h <;>
        simp [hclose, h] <;>
        generalize crossParity (Winding.glueArc τ (inl (inr r)) (inr (inl r))) = A <;>
        generalize (e : ZMod 2) = B <;> revert A B <;> decide
    · simp [hclose]

open Sum in
/-- Gluing keeps the crossing parity up to the closed curves around the hole that it forms. -/
theorem crossParity_glue :
    crossParity (glue (wind D) (wind E)).1 + (Gluing.essentialCircles E D : ZMod 2) =
      crossParity (wind D) + crossParity (wind E) := by
  have h := crossParity_fold E D (List.finRange p).reverse [] (by simp)
  rw [← glueList_midPairs] at h
  have hc := circles_eq E D
  have hfix := isPartial_glueList_mid (isPartial_wind D) (isPartial_wind E)
  have hout : crossParity (glueList (both E D, 0, 0) (midPairs n p s)).1 =
      crossParity (glue (wind D) (wind E)).1 := by
    simp only [crossParity, Fintype.sum_sum_type]
    have hm1 : ∀ j, ((glueList (both E D, 0, 0) (midPairs n p s)).1 (inl (inr j))).2 = 0 :=
      fun j => hfix.winding_eq_zero ⟨j, Or.inl rfl⟩
    have hm2 : ∀ j, ((glueList (both E D, 0, 0) (midPairs n p s)).1 (inr (inl j))).2 = 0 :=
      fun j => hfix.winding_eq_zero ⟨j, Or.inr rfl⟩
    have ho1 : ∀ i, ((glueList (both E D, 0, 0) (midPairs n p s)).1 (inl (inl i))).2 =
        ((glue (wind D) (wind E)).1 (inl i)).2 := fun i =>
      by
        simpa [pushArc] using
          congrArg Prod.snd (glue_spec (isPartial_wind D) (isPartial_wind E) (inl i))
    have ho2 : ∀ i, ((glueList (both E D, 0, 0) (midPairs n p s)).1 (inr (inr i))).2 =
        ((glue (wind D) (wind E)).1 (inr i)).2 := fun i =>
      by
        simpa [pushArc] using
          congrArg Prod.snd (glue_spec (isPartial_wind D) (isPartial_wind E) (inr i))
    simp [hm1, hm2, ho1, ho2]
  rw [hout] at h
  have he : (glueList (both E D, 0, 0) (midPairs n p s)).2.2 = Gluing.essentialCircles E D :=
    congrArg Prod.snd hc
  rw [he] at h
  rw [h]
  simp only [crossParity, both, joinArcs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    pushArc]

end Winding

namespace Diagram

variable {n p s : ℕ}

/-- The parity of the number of crossings of a diagram with the radial line between the
intervals in front of the two points numbered zero. -/
def crossingParity (D : Diagram n p) : ZMod 2 :=
  D.loops + Winding.crossParity (Winding.wind D)

/-- **The crossing parity is additive under composition.** -/
theorem crossingParity_comp (E : Diagram p s) (D : Diagram n p) :
    (E.comp D).crossingParity = D.crossingParity + E.crossingParity := by
  have h := Winding.crossParity_glue E D
  simp only [crossingParity, Winding.wind_comp]
  show ((D.loops + E.loops + Gluing.essentialCircles E D : ℕ) : ZMod 2) + _ = _
  push_cast
  rw [show (D.loops : ZMod 2) + E.loops + Gluing.essentialCircles E D +
      Winding.crossParity (Winding.glue (Winding.wind D) (Winding.wind E)).1 =
      D.loops + E.loops + (Winding.crossParity (Winding.glue (Winding.wind D) (Winding.wind E)).1 +
        Gluing.essentialCircles E D) by ring, h]
  ring

/-- Reflection keeps the crossing parity. -/
theorem crossingParity_adjoint (D : Diagram n p) :
    D.adjoint.crossingParity = D.crossingParity := by
  have hw : ∀ x, (Winding.wind D.adjoint x).2 = (Winding.wind D x.swap).2 := by
    intro x
    rcases x with i | i <;>
      simp only [Winding.wind, Winding.lift, Diagram.adjoint, Sum.map_inl, Sum.map_inr,
        Sum.swap_inl, Sum.swap_inr]
    · rcases D.arc (Sum.inr (0, i)) with y | y <;> rfl
    · rcases D.arc (Sum.inl (0, i)) with y | y <;> rfl
  simp only [crossingParity, Winding.crossParity, hw]
  refine congrArg₂ (· + ·) rfl ?_
  exact Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun x => by cases x <;> rfl

/-- Whole turns of the inner circle change the crossing parity by the number of inner points
times the turns. -/
theorem crossingParity_twist (c : ℤ) (D : Diagram n p) :
    (D.twist c).crossingParity = D.crossingParity + (c * n : ℤ) := by
  let φ : Fin n ⊕ Fin p → ℤ := Sum.elim (fun _ => -c) fun _ => 0
  have hw : Winding.wind (D.twist c) = fun x =>
      ((Winding.wind D x).1, (Winding.wind D x).2 + φ (Winding.wind D x).1 - φ x) := by
    funext x
    have hsh : ∀ (q : ℤ) (z : Fin n ⊕ Fin p),
        Boundary.shiftInner (c * n) (Winding.lift q z) = Winding.lift (q - φ z) z ∧
          Boundary.shiftInner (-(c * n)) (Winding.lift q z) = Winding.lift (q + φ z) z := by
      intro q z
      rcases z with i | i
      · constructor <;>
          refine congrArg Sum.inl (Point.pos_injective ?_) <;>
          rw [Point.pos_shift] <;> simp [φ, Point.pos] <;> ring
      · constructor <;> simp [φ, Winding.lift, Boundary.shiftInner]
    show Winding.split ((D.arc ((Winding.lift 0 x).shiftInner (c * n))).shiftInner (-(c * n))) = _
    rw [(hsh 0 x).1, Winding.arc_lift, (hsh _ _).2, Winding.split_lift]
    refine Prod.ext rfl ?_
    simp only
    ring
  simp only [crossingParity, hw, Winding.crossParity_gauge (Winding.isPartial_wind D) φ]
  show (D.loops : ZMod 2) + _ = _
  rw [Fintype.sum_sum_type]
  simp [φ]
  generalize ((c : ℤ) : ZMod 2) = a
  generalize (n : ZMod 2) = b
  generalize (D.loops : ZMod 2) = l
  generalize Winding.crossParity (Winding.wind D) = T
  revert a b l T
  decide

end Diagram

end AnnularTL
