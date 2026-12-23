import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Trisection.Proofs.Evaluation.GaussSweep
import Canon.Trisection.Proofs.Evaluation.PassageSystem
import Canon.Virtual.GaussDiagramOf

/-!
# Passages of crossings and Gauss diagrams

The proofs on trisections record a link diagram by the passages of its curves through the crossings,
over or under, in their order along every curve. This is the official Gauss diagram: a crossing is
an arrow, its tail the passage over and its head the passage under.

## Main results

* `exists_circle_eq_curvePassages_iff`: the passages along the curves of a picture.
* `hasGaussDiagram_iff`: the passages of a link in space.
-/

open Set Real
open scoped Manifold

namespace Published3.Links.TrisectionPassages

open HandleCalculus Canon.BeadCalculus.Sweep

/-- **Pictures.** The words of the passages along the curves of a picture are the circles of an
official Gauss diagram, with given signs, exactly when every crossing is passed once over and once
under. -/
theorem exists_circle_eq_curvePassages_iff {n : ℕ} {N : Fin n → ℕ} {C : Type} [Finite C]
    [DecidableEq C] (P : Picture N C) (ε : C → ℤˣ) :
    (∃ (G : GaussDiagramB n) (e : C ≃ Fin G.arrows),
      (∀ i, G.circle i = ((curvePassages P i).map fun p => (e p.1, !p.2) : List _)) ∧
        ∀ c, G.sign (e c) = ε c) ↔
      ∀ c o, ∑ i, (curvePassages P i).count (c, o) = 1 := by
  have hinj {m : ℕ} (e : C ≃ Fin m) : Function.Injective fun p : C × Bool => (e p.1, !p.2) :=
    (e.prodCongr (Bool.involutive_not.toPerm _)).injective
  constructor
  · rintro ⟨G, e, hG, -⟩ c o
    obtain ⟨i, hi⟩ := G.mem_iff (e c, !o)
    have hmem (j : Fin n) : (c, o) ∈ curvePassages P j ↔ j = i := by
      rw [← hi j, hG j, Cycle.mem_coe_iff]
      exact (List.mem_map_of_injective (hinj e)).symm
    have hn (j : Fin n) : (curvePassages P j).Nodup := by
      have := G.nodup j
      rw [hG j, Cycle.nodup_coe_iff] at this
      exact this.of_map _
    simp only [(hn _).count, hmem]
    simp
  · intro h
    have hone (x : C × Bool) : ∃ i, ∀ j, x ∈ curvePassages P j ↔ j = i := by
      have hx := h x.1 x.2
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.trans_ne one_ne_zero)
      refine ⟨i, fun j => ⟨fun hj => by_contra fun hji => ?_, ?_⟩⟩
      · rw [← Finset.add_sum_erase _ _ hi] at hx
        have h0 : ∑ k ∈ Finset.univ.erase i, (curvePassages P k).count (x.1, x.2) = 0 := by omega
        exact List.count_eq_zero.1 (Finset.sum_eq_zero_iff.1 h0 j
          (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)) hj
      · rintro rfl
        exact List.count_pos_iff.1 (Nat.pos_of_ne_zero hne)
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin C
    refine ⟨⟨m, fun i => ((curvePassages P i).map fun p => (e p.1, !p.2) : List _), fun i => ?_,
      fun x => ?_, ε ∘ e.symm⟩, e, fun i => rfl, fun c => congrArg ε (e.symm_apply_apply c)⟩
    · refine Cycle.nodup_coe_iff.2 (List.Nodup.map (hinj e) (List.nodup_iff_count_le_one.2 ?_))
      rintro ⟨c, o⟩
      exact (Finset.single_le_sum (f := fun j => (curvePassages P j).count (c, o))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (h c o)
    · obtain ⟨i, hi⟩ := hone (e.symm x.1, !x.2)
      refine ⟨i, fun j => ?_⟩
      rw [← hi j, Cycle.mem_coe_iff, ← List.mem_map_of_injective (hinj e)]
      simp

/-- A list whose values increase within one period is, up to a rotation, one whose fractional parts
increase. -/
private theorem exists_isRotated_pairwise_fract {α : Type*} (f : α → ℝ) (r : ℝ) (l : List α)
    (hl : ∀ x ∈ l, f x ∈ Ioc r (r + 1)) (hs : l.Pairwise fun x y => f x < f y) :
    ∃ l' : List α, l' ~r l ∧ l'.Pairwise fun x y => Int.fract (f x) < Int.fract (f y) := by
  set k : ℤ := ⌊r⌋ + 1
  have hk : (k : ℝ) - 1 ≤ r ∧ r < k := by
    push_cast [k]
    exact ⟨by linarith [Int.floor_le r], Int.lt_floor_add_one r⟩
  have hsplit : ∀ l : List α, l.Pairwise (fun x y => f x < f y) →
      l.filter (fun x => f x < k) ++ l.filter (fun x => ¬ f x < k) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hl
      by_cases h : f a < k
      · simpa [h] using ih hl
      · have h' : ∀ x ∈ a :: l, ¬ f x < k := List.forall_mem_cons.2
          ⟨h, fun x hx => not_lt.2 ((not_lt.1 h).trans (ha x hx).le)⟩
        rw [List.filter_eq_nil_iff.2 (by simpa using h'), List.nil_append,
          List.filter_eq_self.2 (by simpa using h')]
  have hlow : ∀ x ∈ l, f x < k → Int.fract (f x) = f x - (k - 1) := fun x hx h => by
    refine Int.fract_eq_iff.2 ⟨by linarith [(hl x hx).1], by linarith, k - 1, by push_cast; ring⟩
  have hhigh : ∀ x ∈ l, ¬ f x < k → Int.fract (f x) = f x - k := fun x hx h => by
    refine Int.fract_eq_iff.2 ⟨by linarith, by linarith [(hl x hx).2], k, by ring⟩
  refine ⟨l.filter (fun x => ¬ f x < k) ++ l.filter (fun x => f x < k), ?_, ?_⟩
  · conv_rhs => rw [← hsplit l hs]
    exact List.isRotated_append
  · refine List.pairwise_append.2 ⟨?_, ?_, fun x hx y hy => ?_⟩
    · refine (hs.filter _).imp_of_mem fun {x y} hx hy h => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      rw [hhigh x hx.1 hx.2, hhigh y hy.1 hy.2]
      linarith
    · refine (hs.filter _).imp_of_mem fun {x y} hx hy h => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      rw [hlow x hx.1 hx.2, hlow y hy.1 hy.2]
      linarith
    · simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      rw [hhigh x hx.1 hx.2, hlow y hy.1 hy.2]
      linarith [(hl x hx.1).2, (hl y hy.1).1]

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D : Diagram.PlaneDiagram n}

/-- The passages of the proofs, said with the projection of the link. -/
private theorem hasPassageSystem_iff (hD : D.IsProjectionOf L) {C : Type*}
    {pass : C × Bool → Fin n × ℝ} {r : Fin n → ℝ} {ε : C → Bool} :
    HasPassageSystem L.toPeriodOne pass r ε ↔ Function.Injective pass ∧
      (∀ x, (pass x).2 ∈ Ioc (r (pass x).1) (r (pass x).1 + 1)) ∧
      (∀ c, (D (pass (c, true)).1 (2 * π * (pass (c, true)).2) =
            D (pass (c, false)).1 (2 * π * (pass (c, false)).2) ∧
          D.IsOver (pass (c, true)).1 (2 * π * (pass (c, true)).2) ∧
          ¬ D.IsOver (pass (c, false)).1 (2 * π * (pass (c, false)).2)) ∧
        (ε c = true ↔
          D.localWrithe (D (pass (c, true)).1 (2 * π * (pass (c, true)).2)) = 1)) ∧
      ∀ i j s t, D i (2 * π * s) = D j (2 * π * t) → D.IsOver i (2 * π * s) →
        ¬ D.IsOver j (2 * π * t) → ∃ c, (pass (c, true)).1 = i ∧ (pass (c, false)).1 = j ∧
          (∃ z : ℤ, s = (pass (c, true)).2 + z) ∧ ∃ z : ℤ, t = (pass (c, false)).2 + z := by
  have hpi : (0 : ℝ) < 2 * π * (2 * π) := by positivity
  have hsign {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hi : D.IsOver i s)
      (hj : ¬ D.IsOver j t) : D.localWrithe (D i s) = 1 ↔
        0 < Diagram.planeDet (deriv (D i) s) (deriv (D j) t) := by
    rw [D.localWrithe_of_over h (fun h' => hj ((D.over_iff_of_sameParam h').1 hi)) hi]
    split_ifs with h0 <;> simp [h0]
  constructor
  · intro h
    have key (c : C) : (D (pass (c, true)).1 (2 * π * (pass (c, true)).2) =
            D (pass (c, false)).1 (2 * π * (pass (c, false)).2) ∧
          D.IsOver (pass (c, true)).1 (2 * π * (pass (c, true)).2) ∧
          ¬ D.IsOver (pass (c, false)).1 (2 * π * (pass (c, false)).2)) ∧
        (ε c = true ↔
          D.localWrithe (D (pass (c, true)).1 (2 * π * (pass (c, true)).2)) = 1) := by
      have he := (Diagram.shadow_eq_shadow_iff hD).1 (h.meet c)
      have hne : ¬ Diagram.SameParam (pass (c, true)).1 (pass (c, false)).1
          (2 * π * (pass (c, true)).2) (2 * π * (pass (c, false)).2) := fun h' => by
        obtain ⟨h1, z, h2⟩ := Diagram.sameParam_two_pi_mul_iff_add.1 h'
        exact Bool.false_ne_true (congrArg Prod.snd (h.eq_of_congr (x := (c, true))
          (y := (c, false)) h1 ⟨-z, by push_cast; linarith⟩))
      have ho := (hD.2 _ _ _ _ he hne).2 (h.under_lt_over c)
      have hu := (D.isOver_xor he hne).1 ho
      refine ⟨⟨he, ho, hu⟩, ?_⟩
      rw [hsign he ho hu, h.sign_eq c, decide_eq_true_iff]
      exact (iff_of_eq (congrArg (0 < ·) (Diagram.planeCross_deriv_shadow hD _ _ _ _))).trans
        (mul_pos_iff_of_pos_left hpi)
    refine ⟨h.injective, h.mem_window, key, fun i j s t he hi hj => ?_⟩
    rcases h.complete i j s t ((Diagram.shadow_eq_shadow_iff hD).2 he) with
      ⟨h1, z, h2⟩ | ⟨c, o, h1, h2, h3, h4⟩
    · exact (hj ((D.over_iff_of_sameParam (Diagram.sameParam_two_pi_mul_iff_add.2
        ⟨h1, -z, by push_cast; linarith⟩)).1 hi)).elim
    · cases o
      · obtain ⟨z, hz⟩ := h3
        exact ((key c).1.2.2 ((D.over_iff_of_sameParam (Diagram.sameParam_two_pi_mul_iff_add.2
          ⟨h1.symm, z, hz⟩)).1 hi)).elim
      · exact ⟨c, h1, h2, h3, h4⟩
  · rintro ⟨hinj, hwin, hc, hcomp⟩
    have hne (c : C) : ¬ Diagram.SameParam (pass (c, true)).1 (pass (c, false)).1
        (2 * π * (pass (c, true)).2) (2 * π * (pass (c, false)).2) := fun h' =>
      (hc c).1.2.2 ((D.over_iff_of_sameParam h').1 (hc c).1.2.1)
    refine ⟨hinj, hwin, fun c => (Diagram.shadow_eq_shadow_iff hD).2 (hc c).1.1,
      fun c => (hD.2 _ _ _ _ (hc c).1.1 (hne c)).1 (hc c).1.2.1,
      fun c => (Diagram.planeCross_deriv_shadow hD _ _ _ _).trans_ne
        (mul_ne_zero hpi.ne' (D.planeDet_deriv_ne_zero (hc c).1.1 (hne c))),
      fun c => Bool.eq_iff_iff.2 ?_, fun i j s t he => ?_⟩
    · rw [(hc c).2, hsign (hc c).1.1 (hc c).1.2.1 (hc c).1.2.2, decide_eq_true_iff]
      exact ((iff_of_eq (congrArg (0 < ·) (Diagram.planeCross_deriv_shadow hD _ _ _ _))).trans
        (mul_pos_iff_of_pos_left hpi)).symm
    · replace he := (Diagram.shadow_eq_shadow_iff hD).1 he
      by_cases h : Diagram.SameParam i j (2 * π * s) (2 * π * t)
      · obtain ⟨h1, z, h2⟩ := Diagram.sameParam_two_pi_mul_iff_add.1 h
        exact .inl ⟨h1, -z, by push_cast; linarith⟩
      · by_cases hi : D.IsOver i (2 * π * s)
        · obtain ⟨c, h1, h2, h3, h4⟩ := hcomp i j s t he hi ((D.isOver_xor he h).1 hi)
          exact .inr ⟨c, true, h1, h2, h3, h4⟩
        · have hj := not_not.1 (mt (D.isOver_xor he h).2 hi)
          obtain ⟨c, h1, h2, h3, h4⟩ := hcomp j i t s he.symm hj hi
          exact .inr ⟨c, false, h2, h1, h4, h3⟩

/-- A parameter of period one and its fractional part give one point of a component. -/
private theorem sameParam_fract (i : Fin n) (s : ℝ) :
    Diagram.SameParam i i (2 * π * Int.fract s) (2 * π * s) :=
  Diagram.sameParam_two_pi_mul_iff_add.2 ⟨rfl, -⌊s⌋, by rw [Int.fract]; push_cast; ring⟩

/-- Exchanging over and under twice does nothing. -/
private theorem mem_map_not {m : ℕ} {l : List (Fin m × Bool)} {x : Fin m × Bool} :
    x ∈ l.map (fun y => (y.1, !y.2)) ↔ (x.1, !x.2) ∈ l := by
  rw [List.mem_map]
  refine ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa using hy

/-- The Gauss diagram gives the passages. -/
private theorem exists_pass_of_hasGaussDiagram (hD : D.IsProjectionOf L) {G : GaussDiagramB n}
    (hG : D.HasGaussDiagram G) : ∃ (pass : Fin G.arrows × Bool → Fin n × ℝ) (r : Fin n → ℝ)
      (l : Fin n → List (Fin G.arrows × Bool)),
      HasPassageSystem L.toPeriodOne pass r (fun a => decide (G.sign a = 1)) ∧
        (∀ i, (l i).Pairwise fun x y => (pass x).2 < (pass y).2) ∧
        (∀ i x, x ∈ l i ↔ (pass x).1 = i) ∧
        ∀ i, G.circle i = ((l i).map fun x => (x.1, !x.2) : List _) := by
  obtain ⟨ends, θ, h1, h2, h3, h4, h5⟩ := hG
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hcomp : ∀ e, ∃ i, ∀ j, e ∈ ends j ↔ j = i := fun e => by
    obtain ⟨i, hi⟩ := G.mem_iff e
    exact ⟨i, fun j => by rw [← hi j, h1 j, Cycle.mem_coe_iff]⟩
  choose comp hcomp using hcomp
  obtain ⟨M, hM, hM1⟩ : ∃ M, (∀ e, θ e / (2 * π) ≤ M) ∧ M < 1 := by
    refine ((Filter.eventually_all.2 fun e => ?_).and self_mem_nhdsWithin :
      ∀ᶠ M in nhdsWithin (1 : ℝ) (Iio 1), (∀ e, θ e / (2 * π) ≤ M) ∧ M < 1).exists
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT ((div_lt_one hpi).2 (h3 e).2)) fun _ h => h.1.le
  have hθ (e) : 2 * π * (θ e / (2 * π)) = θ e := mul_div_cancel₀ _ hpi.ne'
  refine ⟨fun x => (comp (x.1, !x.2), θ (x.1, !x.2) / (2 * π)), fun _ => M - 1,
    fun i => (ends i).map fun x => (x.1, !x.2), (hasPassageSystem_iff hD).2 ⟨fun x y h => ?_,
      fun x => ⟨?_, ?_⟩, fun a => ?_, fun i j s t he hi hj => ?_⟩, fun i => ?_, fun i x => ?_,
    fun i => ?_⟩
  · obtain ⟨hc, ht⟩ := Prod.mk.inj h
    replace ht := (div_left_inj' hpi.ne').1 ht
    by_contra hxy
    have hsymm : Std.Symm fun e e' => θ e ≠ θ e' := ⟨fun _ _ => Ne.symm⟩
    refine ((h2 (comp (x.1, !x.2))).imp (S := fun e e' => θ e ≠ θ e') fun h => h.ne).forall
      ((hcomp _ _).2 rfl) ((hcomp (y.1, !y.2) _).2 hc) (fun e => hxy ?_) ht
    exact Prod.ext (Prod.mk.inj e).1 (Bool.not_inj (Prod.mk.inj e).2)
  · linarith [div_nonneg (h3 (x.1, !x.2)).1 hpi.le]
  · linarith [hM (x.1, !x.2)]
  · simp only [Bool.not_true, Bool.not_false, hθ, decide_eq_true_iff]
    exact h4 a _ _ ((hcomp _ _).2 rfl) ((hcomp _ _).2 rfl)
  · obtain ⟨a, ha, ha', hs, ht⟩ := h5 i (2 * π * Int.fract s) j (2 * π * Int.fract t)
      (by positivity) (mul_lt_of_lt_one_right hpi (Int.fract_lt_one s)) (by positivity)
      (mul_lt_of_lt_one_right hpi (Int.fract_lt_one t))
      ⟨by rw [D.apply_eq_of_sameParam (sameParam_fract i s),
        D.apply_eq_of_sameParam (sameParam_fract j t), he],
        (D.over_iff_of_sameParam (sameParam_fract i s)).2 hi,
        fun h => hj ((D.over_iff_of_sameParam (sameParam_fract j t)).1 h)⟩
    refine ⟨a, ((hcomp _ _).1 ha).symm, ((hcomp _ _).1 ha').symm, ⟨⌊s⌋, ?_⟩, ⌊t⌋, ?_⟩
    · simp only [Bool.not_true, hs, mul_div_cancel_left₀ _ hpi.ne', Int.fract_add_floor]
    · simp only [Bool.not_false, ht, mul_div_cancel_left₀ _ hpi.ne', Int.fract_add_floor]
  · refine List.pairwise_map.2 ((h2 i).imp fun {x y} h => ?_)
    simpa using div_lt_div_of_pos_right h hpi
  · rw [mem_map_not, hcomp, eq_comm]
  · rw [h1 i, List.map_map]
    simp [Function.comp_def]

/-- **Links in space.** The official Gauss diagrams of the projection of a link are those whose
circles list the passages of the proofs, for the link run with period one. -/
theorem hasGaussDiagram_iff (hD : D.IsProjectionOf L) (G : GaussDiagramB n) :
    D.HasGaussDiagram G ↔ ∃ (pass : Fin G.arrows × Bool → Fin n × ℝ) (r : Fin n → ℝ)
      (l : Fin n → List (Fin G.arrows × Bool)),
      HasPassageSystem L.toPeriodOne pass r (fun a => decide (G.sign a = 1)) ∧
        (∀ i, (l i).Pairwise fun x y => (pass x).2 < (pass y).2) ∧
        (∀ i x, x ∈ l i ↔ (pass x).1 = i) ∧
        ∀ i, G.circle i = ((l i).map fun x => (x.1, !x.2) : List _) := by
  refine ⟨exists_pass_of_hasGaussDiagram hD, ?_⟩
  rintro ⟨pass, r, l, hp, hs, hl, hc⟩
  have hpi : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨hinj, hwin, hcr, hcomp⟩ := (hasPassageSystem_iff hD).1 hp
  choose l' hrot hs' using fun i => exists_isRotated_pairwise_fract (fun x => (pass x).2) (r i)
    (l i) (fun x hx => (hl i x).1 hx ▸ hwin x) (hs i)
  refine ⟨fun i => (l' i).map fun x => (x.1, !x.2),
    fun e => 2 * π * Int.fract (pass (e.1, !e.2)).2, fun i => ?_, fun i => ?_, fun e => ?_,
    fun a i j hi hj => ?_, fun i s j t hs0 hs1 ht0 ht1 h => ?_⟩
  · rw [hc i]
    exact Cycle.coe_eq_coe.2 ((hrot i).symm.map _)
  · refine List.pairwise_map.2 ((hs' i).imp fun {x y} h => ?_)
    simpa using mul_lt_mul_of_pos_left h hpi
  · exact ⟨by positivity, mul_lt_of_lt_one_right hpi (Int.fract_lt_one _)⟩
  · obtain rfl := (hl i _).1 ((hrot i).mem_iff.1 (mem_map_not.1 hi))
    obtain rfl := (hl j _).1 ((hrot j).mem_iff.1 (mem_map_not.1 hj))
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hcr a
    rw [decide_eq_true_iff] at h4
    simp only [Bool.not_true, Bool.not_false, D.apply_eq_of_sameParam (sameParam_fract _ _),
      D.over_iff_of_sameParam (sameParam_fract _ _)]
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  · have hs2 : 2 * π * (s / (2 * π)) = s := mul_div_cancel₀ _ hpi.ne'
    have ht2 : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ _ hpi.ne'
    obtain ⟨a, rfl, rfl, ⟨z, hz⟩, w, hw⟩ := hcomp i j (s / (2 * π)) (t / (2 * π))
      (by rw [hs2, ht2]; exact h.1) (by rw [hs2]; exact h.2.1) (by rw [ht2]; exact h.2.2)
    refine ⟨a, mem_map_not.2 ((hrot _).mem_iff.2 ((hl _ _).2 rfl)),
      mem_map_not.2 ((hrot _).mem_iff.2 ((hl _ _).2 rfl)), ?_, ?_⟩
    · have := Int.fract_eq_self.2 ⟨div_nonneg hs0 hpi.le, (div_lt_one hpi).2 hs1⟩
      rw [hz, Int.fract_add_intCast, ← hz] at this
      exact (congrArg (2 * π * ·) this).trans hs2
    · have := Int.fract_eq_self.2 ⟨div_nonneg ht0 hpi.le, (div_lt_one hpi).2 ht1⟩
      rw [hw, Int.fract_add_intCast, ← hw] at this
      exact (congrArg (2 * π * ·) this).trans ht2

end Published3.Links.TrisectionPassages
