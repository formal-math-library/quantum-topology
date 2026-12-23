import Canon.Other.Proofs.Lemmas.Knot.Polygon.SpokeLinking
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Projection

/-!
# Push-offs of drawn codes

Spokes along the paths of a drawing that stand vertical at the visits, lie level between them,
and make a quarter turn, always in one sense, from each visit to the level part and from there to
the next visit give push-offs of the components. Each has as linking number with its component
the sum of the signs of the crossings of the component with itself plus or minus half the number
of its visits.

## Main definitions

* `Canon.LinkDiagram.PathDrawing.IsQuarterTurning`

## Main results

* `Canon.LinkDiagram.PathDrawing.exists_loopLinking_spokes`
* `Canon.LinkDiagram.PathDrawing.two_mul_abs_selfWrithe_le`
-/

noncomputable section

open Set Function Complex Filter Finset
open scoped Topology

namespace Canon.LinkDiagram.PathDrawing

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- The number of visits of crossings on a component. -/
def visitCount (i : Fin P.numPolygons) : ℕ :=
  Nat.card {w : Fin D.numCrossings × Bool // Quotient.mk _ (P.atVisit w) = P.cycle i}

open Classical in
/-- The sum of the signs of the crossings of a component with itself. -/
def selfWrithe (i : Fin P.numPolygons) : ℤ :=
  ∑ c, if Quotient.mk _ (P.atVisit (c, true)) = P.cycle i ∧
    Quotient.mk _ (P.atVisit (c, false)) = P.cycle i then D.sign c else 0

/-- The quarter turns from a place to the next: one where the step leaves or enters a visit. -/
def turnStep (x : P.Place) : ℤ :=
  (if (x.2 : ℕ) = 0 then 1 else 0) + if ((P.next x).2 : ℕ) = 0 then 1 else 0

/-- Spokes `S` at the places of a drawing with `e` quarter turns, counted modulo four, from the
blackboard direction towards the vertical: vertical at most at the visits, else on the side of
both steps that the turns say, and turning in the sense `ε` by a quarter where a step leaves or
enters a visit. -/
structure IsQuarterTurning (S : P.Place → Space) (e : P.Place → ℤ) (ε : ℤ) : Prop where
  sense : ε = 1 ∨ ε = -1
  next_eq : ∀ x, e (P.next x) ≡ e x + ε * P.turnStep x [ZMOD 4]
  odd_visit : ∀ x, Odd (e x) → (x.2 : ℕ) = 0
  vertical : ∀ x, Odd (e x) → S x 0 = 0 ∧ S x 1 = 0 ∧ ((-I) ^ e x).im * S x 2 < 0
  side : ∀ x, Even (e x) → ∀ y, y = x ∨ y = P.next.symm x →
    0 < ((-I) ^ e x).re * Link.planeCross (P.step y 0, P.step y 1) (S x 0, S x 1)

/-- A place at the start of a path is a visit. -/
theorem eq_atVisit {x : P.Place} (h : (x.2 : ℕ) = 0) : x = P.atVisit x.1 :=
  Sigma.ext rfl (heq_of_eq (Fin.ext h))

/-- A step turns by one quarter at most. -/
theorem turnStep_mem (x : P.Place) : P.turnStep x = 0 ∨ P.turnStep x = 1 := by
  rw [turnStep]
  split_ifs with h₁ h₂ <;> norm_num
  have h := h₂
  rw [show P.next x = P.nextFun x from rfl, nextFun,
    dif_pos (by have := P.two_le_length x.1; omega)] at h
  simp at h

/-- Round a component the visits are met once each. -/
theorem sum_visit (i : Fin P.numPolygons) :
    (∑ k ∈ range (P.size i), if ((P.place i k).2 : ℕ) = 0 then (1 : ℤ) else 0) =
      P.visitCount i := by
  classical
  rw [sum_boole, visitCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  refine card_bij (fun k _ => (P.place i k).1) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
    rw [← P.eq_atVisit hk.2, P.mk_place]
  · intro k hk l hl e
    simp only [mem_filter, Finset.mem_range] at hk hl
    exact (P.place_inj hk.1 hl.1 (by rw [P.eq_atVisit hk.2, P.eq_atVisit hl.2, e])).2
  · intro w hw
    simp only [mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨j, k, hk, hp⟩ := P.exists_place (P.atVisit w)
    obtain rfl : j = i := P.cycle.injective (by rw [← hw, ← hp, P.mk_place])
    refine ⟨k, ?_, by rw [hp]; rfl⟩
    simp only [mem_filter, Finset.mem_range]
    exact ⟨hk, by rw [hp]; rfl⟩

/-- Round a component there are two quarter turns for each visit. -/
theorem sum_turnStep (i : Fin P.numPolygons) :
    ∑ k ∈ range (P.size i), P.turnStep (P.place i k) = 2 * P.visitCount i := by
  simp only [turnStep, sum_add_distrib]
  rw [show (∑ k ∈ range (P.size i), if ((P.next (P.place i k)).2 : ℕ) = 0 then (1 : ℤ) else 0) =
      ∑ k ∈ range (P.size i), if ((P.place i (k + 1)).2 : ℕ) = 0 then (1 : ℤ) else 0 from
    sum_congr rfl fun k _ => by rw [place_succ]]
  have h := sum_range_succ' (fun k => if ((P.place i k).2 : ℕ) = 0 then (1 : ℤ) else 0) (P.size i)
  rw [sum_range_succ] at h
  have h0 : P.place i (P.size i) = P.place i 0 := by simpa using P.place_add_size i 0
  rw [h0] at h
  linarith [P.sum_visit i]

/-- The velocity of a polygon on the step at a place. -/
theorem velocity_polygon (i : Fin P.numPolygons) (k : ℕ) :
    Polygon.velocity (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) k =
      (P.size i : ℝ) • (P.point (P.next (P.place i k)) - P.point (P.place i k)) := by
  simp only [Polygon.velocity, Polygon.uniformTime, polygon, place_succ, place_mod]
  congr 1
  push_cast
  rw [← sub_div, add_sub_cancel_left, one_div, inv_inv]

/-- The velocity on the step that enters a place. -/
theorem velocity_polygon_pred (i : Fin P.numPolygons) (k : ℕ) :
    Polygon.velocity (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i))
        (k + (P.size i - 1)) =
      (P.size i : ℝ) • (P.point (P.place i k) - P.point (P.next.symm (P.place i k))) := by
  have e : P.next (P.place i (k + (P.size i - 1))) = P.place i k := by
    rw [← place_succ, add_assoc, Nat.sub_add_cancel (P.size_pos i), place_add_size]
  rw [velocity_polygon, e, show P.place i (k + (P.size i - 1)) = P.next.symm (P.place i k) by
    rw [← e, Equiv.symm_apply_apply]]

omit P in
/-- Powers of `-I` depend on the exponent modulo four. -/
theorem neg_I_zpow_congr {a b : ℤ} (h : a ≡ b [ZMOD 4]) : (-I) ^ a = (-I) ^ b := by
  obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.1 h
  rw [zpow_add₀ (by simp), zpow_mul, show (-I) ^ (4 : ℤ) = 1 by
    rw [zpow_ofNat]; linear_combination I_pow_four, one_zpow, mul_one]

namespace IsQuarterTurning

variable {P} {S : P.Place → Space} {e : P.Place → ℤ} {ε : ℤ} (h : P.IsQuarterTurning S e ε)
include h

/-- On a component the spokes are turned spokes, with whole turns half as many as visits. -/
theorem exists_isTurnedSpokes (i : Fin P.numPolygons) :
    ∃ (q : ℕ → ℤ) (K : ℤ), 2 * K = ε * P.visitCount i ∧
      Polygon.IsTurnedSpokes (P.size i) (P.polygon i) (fun k => S (P.place i k)) q K := by
  set q : ℕ → ℤ := fun k => e (P.place i 0) + ε * ∑ l ∈ range k, P.turnStep (P.place i l)
  have hq : ∀ k, q k ≡ e (P.place i k) [ZMOD 4] := fun k => by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      rw [place_succ]
      refine Int.ModEq.trans ?_ (h.next_eq _).symm
      simp only [q, sum_range_succ, mul_add, ← add_assoc]
      exact ih.add_right _
  have hlast : q (P.size i) = q 0 + 2 * (ε * P.visitCount i) := by
    simp only [q, P.sum_turnStep, range_zero, sum_empty, mul_zero, add_zero]
    ring
  obtain ⟨K, hK⟩ : ∃ K, ε * (P.visitCount i : ℤ) = 2 * K := by
    have h4 := (hq (P.size i)).trans (show e (P.place i (P.size i)) ≡ q 0 [ZMOD 4] by
      rw [show P.place i (P.size i) = P.place i 0 by simpa using P.place_add_size i 0]
      exact (hq 0).symm)
    rw [hlast] at h4
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.1 h4.symm
    exact ⟨t, by linarith⟩
  have hpar : ∀ k, Odd (q k) ↔ Odd (e (P.place i k)) := fun k => by
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.1 (hq k)
    simp [ht, Int.odd_add, show Even (4 * t) from ⟨2 * t, by ring⟩]
  have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  refine ⟨q, K, hK.symm, ⟨by simpa using congrArg S (P.place_add_size i 0), ?_, fun k _ => ?_,
    fun k _ a ha => ?_, fun k _ ho => ?_⟩⟩
  · rw [hlast, hK]; ring
  · simp only [q, sum_range_succ]
    rcases P.turnStep_mem (P.place i k) with e₁ | e₁ <;> rcases h.sense with rfl | rfl <;>
      simp [e₁]
  · set x := P.place i k with hx
    have hv₁ : ∀ l, Polygon.cornerVelocity (P.size i) (P.polygon i) k 1 l =
        P.size i * (P.point (P.next x) l - P.point x l) := fun l => by
      simp [Polygon.cornerVelocity, Polygon.bend, velocity_polygon, hx]
    have hv₀ : ∀ l, Polygon.cornerVelocity (P.size i) (P.polygon i) k 0 l =
        P.size i * (P.point x l - P.point (P.next.symm x) l) := fun l => by
      simp [Polygon.cornerVelocity, velocity_polygon_pred, hx]
    have hstep : ∀ y, P.step y 0 = P.point (P.next y) 0 - P.point y 0 ∧
        P.step y 1 = P.point (P.next y) 1 - P.point y 1 := fun y => by
      simp [step, planar_apply]
    rcases Int.even_or_odd (e x) with he | ho
    · have hqe : Even (q k) := by
        rwa [← Int.not_odd_iff_even, hpar, Int.not_odd_iff_even]
      refine Polygon.coord_pos_of_even (W := fun k => S (P.place i k)) hqe ?_ ?_ ha <;>
        rw [neg_I_zpow_congr (hq k), mul_comm, shadowNormalCoord_re]
      · have := h.side x he _ (.inr rfl)
        simp only [Link.planeCross, hstep, Equiv.apply_symm_apply] at this
        rw [hv₀, hv₀]
        linarith [mul_pos hm this]
      · have := h.side x he _ (.inl rfl)
        simp only [Link.planeCross, hstep] at this
        rw [hv₁, hv₁]
        linarith [mul_pos hm this]
    · obtain ⟨h0, h1, h2⟩ := h.vertical x ho
      refine Polygon.coord_pos_of_vertical (W := fun k => S (P.place i k)) ((hpar k).2 ho) h0 h1
        (by rwa [neg_I_zpow_congr (hq k)])
        ?_ ha
      have hs := P.step_pred_atVisit x.1
      rw [← P.eq_atVisit (h.odd_visit x ho)] at hs
      have hs0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
      have hs1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
      simp only [hstep, Equiv.apply_symm_apply] at hs0 hs1
      rw [hv₀, hv₀, hv₁, hv₁, hs0, hs1]
      have hne : 0 < P.step x 0 ^ 2 + P.step x 1 ^ 2 := by
        by_contra hcon
        refine P.step_ne_zero x (PiLp.ext fun l => ?_)
        fin_cases l <;> simp <;> nlinarith [sq_nonneg (P.step x 0), sq_nonneg (P.step x 1)]
      rw [(hstep x).1, (hstep x).2] at hne
      nlinarith [mul_pos (mul_pos hm hm) hne]
  · obtain ⟨h0, h1, -⟩ := h.vertical _ ((hpar k).1 ho)
    exact ⟨h0, h1⟩

end IsQuarterTurning

/-- **Push-offs along quarter-turning spokes.** All short shifts along them miss their components,
and twice the linking number is twice the self-writhe plus the visits, signed by the sense. -/
theorem exists_loopLinking_spokes (hfree : D.numFreeCircles = 0) {S : P.Place → Space}
    {e : P.Place → ℤ} {ε : ℤ} (h : P.IsQuarterTurning S e ε) :
    ∃ s₁ > (0 : ℝ), ∀ i, ∀ s ∈ Ioc 0 s₁,
      (∀ a b, Polygon.curve (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) (max · 0) a ≠
        Polygon.curve (P.size i) (fun k => P.polygon i k + s • S (P.place i k))
          (Polygon.uniformTime (P.size i)) (max · 0) b) ∧
      2 * loopLinking
          (Polygon.curve (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) (max · 0))
          (Polygon.curve (P.size i) (fun k => P.polygon i k + s • S (P.place i k))
            (Polygon.uniformTime (P.size i)) (max · 0)) =
        2 * P.selfWrithe i + ε * P.visitCount i := by
  classical
  choose q K hK hT using h.exists_isTurnedSpokes
  choose δ₁ hδ₁ s₁ hs₁ havoid hlink using fun i =>
    (hT i).exists_loopLinking_pushOff (P.isEmbedded_polygon i)
  obtain ⟨a, ha, hA⟩ := Polygon.exists_link_rounding P.isEmbedded_polygon
    fun i j hij => P.disjoint_pointSet hij
  obtain ⟨b, hb, hB⟩ := P.exists_isProjectionVia hfree
  obtain ⟨δ, hδa, hδb, hδ⟩ := ((Eventually.and (Ioo_mem_nhdsGT ha)
    (Eventually.and (Ioo_mem_nhdsGT hb)
      (eventually_all.2 fun i => Ioo_mem_nhdsGT (hδ₁ i)))).exists : ∃ δ : ℝ, _)
  obtain ⟨σ, hσ, hσs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_all.2 fun i => Ioc_mem_nhdsGT (hs₁ i))
  refine ⟨σ, hσ, fun i s hs => ⟨havoid i s (hσs hs i), ?_⟩⟩
  obtain ⟨L, hn, hL⟩ := hA δ hδa
  obtain ⟨hg, strand, ⟨hinj, hrange, hc, hedge, hcirc⟩, hplace⟩ := hB δ hδb L hn hL
  let V : D.Visits L := ⟨hg, strand, hinj, hrange, fun c => (hc c).1, fun c => (hc c).2.1,
    fun c => (hc c).2.2, hedge, hcirc⟩
  have hcomp : L.curve (Fin.cast hn.symm i) = _ := hL (Fin.cast hn.symm i)
  rw [Fin.cast_cast, Fin.cast_eq_self] at hcomp
  rw [hlink i δ (hδ i) L D V _ hcomp s (hσs hs i), mul_add, hK]
  congr 2
  refine Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  have key : ∀ b, (strand (c, b)).1 = Fin.cast hn.symm i ↔
      Quotient.mk _ (P.atVisit (c, xor b (D.isPositive c))) = P.cycle i := fun b => by
    rw [hplace (c, b), P.cycle.injective.eq_iff]
    constructor
    · intro e
      rw [e, Fin.cast_cast, Fin.cast_eq_self]
    · intro e
      rw [← e, Fin.cast_cast, Fin.cast_eq_self]
  show (strand (c, true)).1 = _ ∧ (strand (c, false)).1 = _ ↔ _
  rw [key, key]
  cases D.isPositive c <;> simp [and_comm]

/-- Twice the self-writhe is no more in size than the visits. -/
theorem two_mul_abs_selfWrithe_le (i : Fin P.numPolygons) :
    2 * |P.selfWrithe i| ≤ P.visitCount i := by
  classical
  set T := Finset.univ.filter fun c : Fin D.numCrossings =>
    Quotient.mk _ (P.atVisit (c, true)) = P.cycle i ∧
      Quotient.mk _ (P.atVisit (c, false)) = P.cycle i
  have h1 : |P.selfWrithe i| ≤ (T.card : ℤ) := by
    rw [selfWrithe, ← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    rw [Finset.sum_congr rfl fun c _ => show |D.sign c| = (1 : ℤ) by
      rw [sign]; split_ifs <;> rfl]
    simp [T]
  have h2 : (T ×ˢ (Finset.univ : Finset Bool)).card ≤ P.visitCount i := by
    rw [visitCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨c, b⟩ := w
    simp only [T, Finset.mem_product, mem_filter, Finset.mem_univ, true_and, and_true] at hw ⊢
    cases b
    · exact hw.2
    · exact hw.1
  rw [card_product, Finset.card_univ, Fintype.card_bool] at h2
  linarith [show ((T.card * 2 : ℕ) : ℤ) ≤ P.visitCount i by exact_mod_cast h2]

end Canon.LinkDiagram.PathDrawing
