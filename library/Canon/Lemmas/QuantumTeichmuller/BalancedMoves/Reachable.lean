import Canon.Lemmas.RefinedNotions.StateContinuation.Reachable
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.FiveGauge
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Moves

/-!
# Reachable angles and 3-2 moves

Gauge transformations of the two sides of a 3-2 move correspond to each other.  So if angles of the
side of three tetrahedra are reachable, then so are the related angles of the side of two.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.IsReachable.of_areRelated`
-/

open QuantumTeichmuller.OrderedTriangulation
open scoped Real

noncomputable section

namespace QuantumTeichmuller

namespace ThreeTwoData

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace} {D : ThreeTwoData X Y B}

/-- The angles by which a gauge transformation changes the two sides of a 3-2 move are related. -/
theorem IsAlternating.areRelated (hD : D.IsAlternating) (g : X.Edge → ℝ) :
    D.AreRelated (fun t => X.cyclicDiff t (X.pairSum g t))
      (fun t => Y.cyclicDiff t (Y.pairSum (g ∘ D.edgeThree) t)) 0 := by
  classical
  obtain ⟨σ, hX, hY⟩ := hD
  let G : Finset (Fin 5) → ℝ := fun S =>
    if h : ∃ x, D.labelThree x = .inl S then g (X.edge h.choose.1 h.choose.2) else 0
  have hG : ∀ x S, D.labelThree x = .inl S → g (X.edge x.1 x.2) = G S := fun x S hx => by
    have h : ∃ x, D.labelThree x = .inl S := ⟨x, hx⟩
    simp only [G, dif_pos h, D.edge_eq_of_labelThree (hx.trans h.choose_spec.symm)]
  have h3 : ∀ r, X.pairSum g (D.u (.inl r)) = fivePairSum G r.1 := fun r => by
    funext k
    exact Finset.sum_congr rfl fun s _ => by rw [← hG _ _ (D.labelThree_inl r s)]
  have h2 : ∀ c, Y.pairSum (g ∘ D.edgeThree) (D.v (.inl c)) = fivePairSum G c.1 := fun c => by
    funext k
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨x, hx⟩ := D.exists_labelThree (D.v (.inl c), s)
    rw [Function.comp_apply, D.edgeThree_edge hx, hG x _ (hx.trans (D.labelTwo_inl c s))]
  have hs : ∀ (e : ℝ) (r i j : Fin 5) (w : Fin 3 → ℝ),
      fiveAngle r i j (fun x => e * (w (x + 1) - w (x - 1))) =
        e * fiveAngle r i j (fun x => w (x + 1) - w (x - 1)) := fun e r i j w =>
    fiveAngle_smul r i j e _
  let f : Fin 5 → Fin 5 → Fin 5 → ℝ := fun i j r => (-1) ^ (r : ℕ) *
    fiveAngle r i j (fun x => fivePairSum G r (x + 1) - fivePairSum G r (x - 1))
  have e3 : ∀ i j, ∑ r, fiveAngle r.1 i j
      (X.cyclicDiff (D.u (.inl r)) (X.pairSum g (D.u (.inl r)))) =
        -((σ : ℤ) : ℝ) * (f i j D.a + f i j D.a' + f i j D.a'') := fun i j => by
    rw [← D.sum_three, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h3]
    refine (hs _ _ _ _ _).trans ?_
    rw [hX]
    push_cast
    simp only [f]
    ring
  have e2 : ∀ i j, ∑ c, fiveAngle c.1 i j
      (Y.cyclicDiff (D.v (.inl c)) (Y.pairSum (g ∘ D.edgeThree) (D.v (.inl c)))) =
        ((σ : ℤ) : ℝ) * (f i j D.p + f i j D.q) := fun i j => by
    rw [← D.sum_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h2]
    refine (hs _ _ _ _ _).trans ?_
    rw [hY]
    push_cast
    simp only [f]
    ring
  have key : ∀ i j, i ≠ j → f i j D.a + f i j D.a' + f i j D.a'' + f i j D.p + f i j D.q = 0 :=
    fun i j hij => by rw [← sum_univ_of_nodup D.nodup, ← sum_fiveAngle_cyclic G hij]
  refine ⟨fun o => ?_, ?_, fun i j hij _ => ?_⟩
  · funext j
    have h : ∀ k, Y.pairSum (g ∘ D.edgeThree) (D.v (.inr o)) k = X.pairSum g (D.u (.inr o)) k :=
      fun k => Finset.sum_congr rfl fun s _ => by
        rw [Function.comp_apply, D.edgeThree_edge (x := (D.u (.inr o), s))
          (y := (D.v (.inr o), s)) (by simp)]
    simp only [cyclicDiff, h, D.sign_rest]
  · have h := key _ _ D.pq_lt.ne
    simp only [f, fiveAngle_left _ _ D.pq_lt.ne, fiveAngle_comm D.q D.p D.q,
      fiveAngle_left _ _ D.pq_lt.ne', mul_zero, add_zero] at h
    rw [e3]
    simp only [f, h, mul_zero]
  · rw [e3, e2]
    linear_combination -((σ : ℤ) : ℝ) * key i j hij

/-- Gauge transformations of the two sides of a 3-2 move. -/
theorem AreRelated.gaugedAngle {a : X.Tet → Fin 3 → ℝ} {v : Y.Tet → Fin 3 → ℝ} {m : ℝ}
    (h : D.AreRelated a v m) (hD : D.IsAlternating) (g : X.Edge → ℝ) :
    D.AreRelated (X.gaugedAngle a g) (Y.gaugedAngle v (g ∘ D.edgeThree)) m := by
  have := h.add ((hD.areRelated g).smul π)
  rwa [mul_zero, add_zero] at this

end ThreeTwoData

/-- A convex combination of two pairs of numbers with positive sums, whose first and second members
are positive, is positive. -/
theorem exists_convex_pos {x y x' y' : ℝ} (hx : 0 < x) (h : 0 < x + y) (hy : 0 < y')
    (h' : 0 < x' + y') : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < x + c * (x' - x) ∧ 0 < y + c * (y' - y) := by
  by_cases h1 : 0 < y
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa, by simpa⟩
  by_cases h2 : 0 < x'
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa, by simpa⟩
  -- the point where the two are equal
  have hd : 0 < x - x' + (y' - y) := by linarith
  refine ⟨(x - y) / (x - x' + (y' - y)), ⟨div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith)⟩, ?_, ?_⟩
  all_goals
    rw [div_mul_eq_mul_div]
    field_simp
    nlinarith [mul_pos hx hy, mul_nonneg (neg_nonneg.2 (not_lt.1 h1)) (neg_nonneg.2 (not_lt.1 h2))]

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace} {D : ThreeTwoData X Y B}

/-- **Reachable angles pass to the side of two tetrahedra.** -/
theorem IsReachable.of_areRelated {a : X.Tet → Fin 3 → ℝ} {v : Y.Tet → Fin 3 → ℝ}
    (ha : X.IsReachable a) (hD : D.IsAlternating) (hY : Y.IsClosed) (hv : ∀ t, ∑ j, v t j = π)
    (h : D.AreRelated a v π) : Y.IsReachable v := by
  classical
  refine ⟨hv, fun q => ?_⟩
  have index : ∀ (r p : Fin 5) (m : Fin 3), r ≠ p → ∃ s, s ≠ r ∧ s ≠ p ∧
      oppositeIndex r p s = some m := by
    decide +kernel
  obtain ⟨s, hsq, hsp, hs⟩ := index D.q D.p (q (D.v (.inl ⟨D.q, Or.inr rfl⟩))) D.pq_lt.ne'
  obtain ⟨s', hsp', hsq', hs'⟩ := index D.p D.q (q (D.v (.inl ⟨D.p, Or.inl rfl⟩))) D.pq_lt.ne
  -- the angles of the five tetrahedra after a gauge transformation
  obtain ⟨A, hA, hA'⟩ : ∃ A : (X.Edge → ℝ) → Fin 5 → Fin 3 → ℝ,
      (∀ g (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}), X.gaugedAngle a g (D.u (.inl r)) = A g r.1) ∧
      ∀ g (r : {r : Fin 5 // r = D.p ∨ r = D.q}),
        Y.gaugedAngle v (g ∘ D.edgeThree) (D.v (.inl r)) = A g r.1 :=
    ⟨fun g r => if h : r ≠ D.p ∧ r ≠ D.q then X.gaugedAngle a g (D.u (.inl ⟨r, h⟩))
      else Y.gaugedAngle v (g ∘ D.edgeThree) (D.v (.inl ⟨r, by tauto⟩)),
      fun g r => by simp only [dif_pos r.2], fun g r => by
        have hr : ¬(r.1 ≠ D.p ∧ r.1 ≠ D.q) := by have := r.2; tauto
        simp only [dif_neg hr]⟩
  have edge := fun g {r s t : Fin 5} => (h.gaugedAngle hD g).edge (hA g) (hA' g) (r := r) (s := s)
    (t := t)
  -- angles of the three tetrahedra can be made positive
  have pos : ∀ E : Fin 5 → Fin 5 × Fin 5, (∀ r, r ≠ D.p ∧ r ≠ D.q → r ≠ (E r).1 ∧ r ≠ (E r).2 ∧
      (E r).1 ≠ (E r).2) → ∃ g, (∀ r, r ≠ D.p ∧ r ≠ D.q → 0 < fiveAngle r (E r).1 (E r).2 (A g r)) ∧
        ∀ o, 0 < Y.gaugedAngle v (g ∘ D.edgeThree) (D.v (.inr o)) (q (D.v (.inr o))) :=
    fun E hE => by
      obtain ⟨g, -, hg⟩ := ha.2 fun t => Sum.elim
        (fun r => (oppositeIndex r.1 (E r.1).1 (E r.1).2).getD 0) (fun o => q (D.v (.inr o)))
        (D.u.symm t)
      refine ⟨g, fun r hr => ?_, fun o => ?_⟩
      · have some : ∀ r i j : Fin 5, r ≠ i ∧ r ≠ j ∧ i ≠ j → (oppositeIndex r i j).isSome := by
          decide +kernel
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (some _ _ _ (hE r hr))
        have h1 := hg (D.u (.inl ⟨r, hr⟩))
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, hm, Option.getD_some] at h1
        rw [fiveAngle_eq_oppositeIndex _ _ _ (hE r hr).2.2, hm, ← hA g ⟨r, hr⟩]
        exact h1
      · have h1 := hg (D.u (.inr o))
        simp only [Equiv.symm_apply_apply, Sum.elim_inr] at h1
        rw [(h.gaugedAngle hD g).1 o]
        exact h1
  -- the two conditions that are left
  have fin : ∀ g' : Y.Edge → ℝ,
      0 < fiveAngle D.q D.p s (Y.gaugedAngle v g' (D.v (.inl ⟨D.q, Or.inr rfl⟩))) →
      0 < fiveAngle D.p D.q s' (Y.gaugedAngle v g' (D.v (.inl ⟨D.p, Or.inl rfl⟩))) →
      (∀ o, 0 < Y.gaugedAngle v g' (D.v (.inr o)) (q (D.v (.inr o)))) →
      ∃ g : Y.Edge → ℝ, (∀ d, ¬ Y.IsInternalEdge d → g d = 0) ∧
        ∀ t, 0 < v t (q t) + π * Y.cyclicDiff t (Y.pairSum g t) (q t) := fun g' h1 h2 h3 => by
    rw [fiveAngle_eq_oppositeIndex _ _ _ hsp.symm, hs] at h1
    rw [fiveAngle_eq_oppositeIndex _ _ _ hsq'.symm, hs'] at h2
    refine ⟨g', fun d hd => (hd fun _ _ _ hs => (hY _ hs).elim).elim, fun t => ?_⟩
    obtain ⟨⟨r, rfl | rfl⟩ | o, rfl⟩ := D.v.surjective t
    exacts [h2, h1, h3 o]
  by_cases hss : s = s'
  · subst hss
    obtain ⟨r, t, hn⟩ := exists_nodup D.pq_lt.ne ⟨hsp, hsq⟩
    have n1 : [r, s, t, D.p, D.q].Nodup := by clear * - hn; grind
    have n2 : [D.p, r, t, D.q, s].Nodup := by clear * - hn; grind
    have n3 : [D.q, r, t, D.p, s].Nodup := by clear * - hn; grind
    have hn' := n1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    -- the angle at the edge of the base is positive, and one of its two parts
    have two : ∀ i, i = D.p ∨ i = D.q → ∃ g,
        0 < fiveAngle D.q D.p s (A g D.q) + fiveAngle D.p D.q s (A g D.p) ∧
        0 < fiveAngle r i s (A g r) + fiveAngle t i s (A g t) ∧
        ∀ o, 0 < Y.gaugedAngle v (g ∘ D.edgeThree) (D.v (.inr o)) (q (D.v (.inr o))) :=
      fun i hi => by
        obtain ⟨g, h1, h2⟩ := pos (fun z => if z = s then (r, t) else (i, s)) fun z hz => by
          have hi' : z ≠ i ∧ i ≠ s := by rcases hi with rfl | rfl <;> tauto
          by_cases hzs : z = s
          · simp only [hzs, if_pos]
            tauto
          · simp only [if_neg hzs]
            tauto
        refine ⟨g, ?_, add_pos ?_ ?_, h2⟩
        · have h3 := h1 s (by clear * - hn'; tauto)
          simp only [if_pos] at h3
          rw [(edge g n1).2.2, fiveAngle_opposite n2, fiveAngle_opposite n3] at h3
          linarith
        · simpa only [if_neg (show r ≠ s by tauto)] using h1 r (by clear * - hn'; tauto)
        · simpa only [if_neg (show t ≠ s by tauto)] using h1 t (by clear * - hn'; tauto)
    obtain ⟨g, h1, h2, h3⟩ := two D.p (Or.inl rfl)
    obtain ⟨g', h1', h2', h3'⟩ := two D.q (Or.inr rfl)
    rw [(edge g n1).1] at h2
    rw [(edge g' n1).2.1] at h2'
    obtain ⟨c, hc, h4, h5⟩ := exists_convex_pos h2 h1 h2' h1'
    have lin : ∀ t, Y.gaugedAngle v (g ∘ D.edgeThree + c • (g' ∘ D.edgeThree - g ∘ D.edgeThree)) t =
        Y.gaugedAngle v (g ∘ D.edgeThree) t + c • (Y.gaugedAngle v (g' ∘ D.edgeThree) t -
          Y.gaugedAngle v (g ∘ D.edgeThree) t) := fun t => by
      rw [← gaugedAngle_segment, sub_self, smul_zero, add_zero]
    have lin' : ∀ (r i j : Fin 5) (w w' : Fin 3 → ℝ), fiveAngle r i j (w + c • (w' - w)) =
        fiveAngle r i j w + c * (fiveAngle r i j w' - fiveAngle r i j w) := fun r i j w w' => by
      rw [fiveAngle_add, fiveAngle_smul, sub_eq_add_neg, fiveAngle_add, ← neg_one_smul ℝ w,
        fiveAngle_smul]
      ring
    refine fin (g ∘ D.edgeThree + c • (g' ∘ D.edgeThree - g ∘ D.edgeThree)) ?_ ?_ fun o => ?_
    · rwa [lin, lin', hA', hA']
    · rwa [lin, lin', hA', hA']
    · rw [lin]
      exact (convex_Ioi (0 : ℝ)).add_smul_sub_mem (h3 o) (h3' o) hc
  · obtain ⟨t, hn⟩ : ∃ t, [s', s, t, D.p, D.q].Nodup := by
      have key : ∀ p q s s' : Fin 5, p ≠ q → s ≠ q → s ≠ p → s' ≠ p → s' ≠ q → s ≠ s' →
          ∃ t, [s', s, t, p, q].Nodup := by
        decide +kernel
      exact key _ _ _ _ D.pq_lt.ne hsq hsp hsp' hsq' hss
    have n1 : [s, s', t, D.p, D.q].Nodup := by clear * - hn; grind
    have n2 : [t, D.q, s', D.p, s].Nodup := by clear * - hn; grind
    have hn' := hn
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨g, h1, h2⟩ := pos (fun z => if z = s then (D.q, s') else (D.p, s)) fun z hz => by
      by_cases hzs : z = s
      · simp only [hzs, if_pos]
        tauto
      · simp only [if_neg hzs]
        tauto
    have e1 := h1 s (by clear * - hn'; tauto)
    have e2 := h1 s' (by clear * - hn'; tauto)
    have e3 := h1 t (by clear * - hn'; tauto)
    simp only [if_pos, if_neg (show s' ≠ s by tauto), if_neg (show t ≠ s by tauto)] at e1 e2 e3
    refine fin (g ∘ D.edgeThree) ?_ ?_ h2
    · rw [hA', ← (edge g hn).1]
      exact add_pos e2 e3
    · rw [hA', ← (edge g n1).2.1, fiveAngle_opposite n2]
      exact add_pos e1 e3

end OrderedTriangulation

end QuantumTeichmuller
