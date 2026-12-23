import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SlabPlaces
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReplaceInCube
import Canon.Lyubashenko.Proofs.Bichrome.EncircledRow
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue

/-!
# Two flat coupons put into a straight row

A closed graph in space that runs straight through the cube at the lanes of a row can be changed
in the cube alone to end the row on a flat coupon and to issue it again from a second one above,
with both squares at given heights and straight ribbons to them.

## Main results

* `Canon.Skein.RibbonLevel.exists_span_straightCoupon`: a square with straight strands from its
  places spans a slab.
* `Canon.Skein.exists_graph_couponPair_in_cube`: the graph with the two coupons.
* `Lyubashenko.Bichrome.IsAdmissibleGraph.of_couponPair`: it is admissible if the first one is.
-/

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Skein

open RibbonExamples (Space framedPoint)
open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace RibbonLevel

/-- A straight strand at a place gives the decorated points of a vertical line. -/
lemma mem_lineRibbons_slabStrand {e : TangleEnd κ} {a b hi x : ℝ} (hab : a < b)
    (hhi : a + 3 * (b - a) / 4 < hi) {d : RibbonPoint κ (𝓡 3) Space} :
    (∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      d = ((slabStrand e hab hhi x x 0).band t,
        framedPoint ((slabStrand e hab hhi x x 0).point ((slabStrand e hab hhi x x 0).height t))
          (r • (slabStrand e hab hhi x x 0).rate •
            (slabStrand e hab hhi x x 0).slope ((slabStrand e hab hhi x x 0).height t)),
        (slabStrand e hab hhi x x 0).colour)) ↔
    ∃ y ∈ Icc a hi, ∃ r : ℝ, 0 < r ∧ d = (framedPoint !₂[x, y, 0] (lineFraming e.2),
      framedPoint !₂[x, y, 0] ((bif e.2 then r else -r) • EuclideanSpace.single 1 1), e.1) := by
  set S := slabStrand e hab hhi x x 0 with hS
  have hSx : S.x = fun _ => x := funext fun y => by simp [hS, slabStrand, wall]
  have hSw : S.w = fun _ => 0 := funext fun y => by simp [hS, slabStrand]
  have hpt : ∀ y, S.point y = !₂[x, y, 0] := fun y => by simp [StepStrand.point, hSx, hSw]
  have hsl : ∀ y, S.slope y = (EuclideanSpace.single 1 1 : Space) := fun y => by
    simp only [StepStrand.slope, hSx, hSw, deriv_const]
    ext k; fin_cases k <;> simp
  have hfr : S.framing = lineFraming e.2 := by
    simp [StepStrand.framing, lineFraming, hS, slabStrand]
  have hrate : S.rate = bif e.2 then hi - a else -(hi - a) := by
    simp [StepStrand.rate, hS, slabStrand]
  have hlt : 0 < hi - a := by linarith
  constructor
  · rintro ⟨t, ht, r, hr, rfl⟩
    refine ⟨S.height t, S.bijOn_height.mapsTo ht, r * (hi - a), mul_pos hr hlt, ?_⟩
    simp only [StepStrand.band, hpt, hfr, hsl, hrate, smul_smul]
    refine Prod.ext rfl (Prod.ext (congrArg (framedPoint _) (congrArg (· • _) ?_)) rfl)
    cases e.2 <;> simp
    ring
  · rintro ⟨y, hy, r, hr, rfl⟩
    obtain ⟨t, ht, he⟩ := S.bijOn_height.surjOn hy
    refine ⟨t, ht, r / (hi - a), div_pos hr hlt, ?_⟩
    simp only [StepStrand.band, he, hpt, hfr, hsl, hrate, smul_smul]
    refine Prod.ext rfl (Prod.ext (congrArg (framedPoint _) (congrArg (· • _) ?_)) rfl)
    cases e.2 <;> simp [div_mul_cancel₀ _ hlt.ne']
    field_simp
    ring

/-- The place of the strand `i` of `n` on a side of a square of left corner `c` and width `r`. -/
def portLane (c r : ℝ) (n : ℕ) (i : Fin n) : ℝ := c + r * (((i : ℕ) + 1) / (n + 1))

lemma portLane_mem (c : ℝ) {r : ℝ} (hr : 0 < r) {n : ℕ} (i : Fin n) :
    portLane c r n i ∈ Ioo c (c + r) := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h1 : ((i : ℕ) + 1 : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  exact ⟨lt_add_of_pos_right _ (by positivity), by simp only [portLane]; nlinarith⟩

lemma portLane_strictMono (c : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    StrictMono (portLane c r n) := fun i j hij => by
  have : ((i : ℕ) : ℝ) + 1 < (j : ℕ) + 1 := by exact_mod_cast Nat.succ_lt_succ hij
  simp only [portLane]
  gcongr

/-- A flat square with straight strands from its places to the two faces spans a slab and shows
the coupon. -/
theorem exists_span_straightCoupon {s t : List (TangleEnd κ)} (box : Coupon s t) {c r : ℝ}
    (hr : 0 < r) (hc : -1 < c) (hcr : c + r < 1) {a a' b' b : ℝ} (ha : a < a') (hab' : a' < b')
    (hb : b' < b) :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space,
      IsSpan A s t (portLane c r s.length) (portLane c r t.length) a b ∧
      IsSlice A.picture ⟨[], .coupon box, []⟩ a b ∧
      A.picture =
        (lineRibbons s (portLane c r s.length) (Icc a a') ∪
          lineRibbons t (portLane c r t.length) (Icc b' b),
          {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[c, a', 0] r (b' - a') p,
            (⟨s, t, box⟩ : CouponLabel κ Coupon))}) := by
  set lab : CouponLabel κ Coupon := ⟨s, t, box⟩ with hlab
  let Q₀ : FlatSquare κ Coupon :=
    { corner := !₂[c, a', 0], width := r, height := b' - a', label := lab
      width_pos := hr, height_pos := by linarith }
  let Q : Fin 1 → FlatSquare κ Coupon := fun _ => Q₀
  let u := portLane c r s.length
  let v := portLane c r t.length
  have hhi₁ : a + 3 * (a' - a) / 4 < a' := by linarith
  have hhi₂ : b' + 3 * (b - b') / 4 < b := by linarith
  let S : Fin (s.length + t.length) → StepStrand κ :=
    Fin.append (fun i => slabStrand (s.get i) ha hhi₁ (u i) (u i) 0)
      fun j => slabStrand (t.get j) hb hhi₂ (v j) (v j) 0
  have hSl : ∀ i, S (Fin.castAdd _ i) = slabStrand (s.get i) ha hhi₁ (u i) (u i) 0 :=
    fun i => Fin.append_left _ _ i
  have hSr : ∀ j, S (Fin.natAdd _ j) = slabStrand (t.get j) hb hhi₂ (v j) (v j) 0 :=
    fun j => Fin.append_right _ _ j
  have hxl : ∀ i y, (S (Fin.castAdd t.length i)).x y = u i := fun i y => by
    simp [hSl, slabStrand, wall]
  have hxr : ∀ j y, (S (Fin.natAdd s.length j)).x y = v j := fun j y => by
    simp [hSr, slabStrand, wall]
  have hw : ∀ i y, (S i).w y = 0 := by
    refine Fin.addCases (fun i y => ?_) fun j y => ?_
    · simp [hSl, slabStrand]
    · simp [hSr, slabStrand]
  have hu : ∀ i, u i ∈ Ioo c (c + r) := portLane_mem c hr
  have hv : ∀ j, v j ∈ Ioo c (c + r) := portLane_mem c hr
  have hbd : ∀ i, a ≤ (S i).lo ∧ (S i).hi ≤ b ∧
      ∀ y ∈ Icc (S i).lo (S i).hi, |(S i).x y| < 1 ∧ |(S i).w y| < 1 := by
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · refine ⟨by simp [hSl, slabStrand], by simp [hSl, slabStrand]; linarith, fun y _ => ?_⟩
      rw [hxl, hw, abs_lt]
      exact ⟨⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩, by simp⟩
    · refine ⟨by simp [hSr, slabStrand]; linarith, by simp [hSr, slabStrand], fun y _ => ?_⟩
      rw [hxr, hw, abs_lt]
      exact ⟨⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩, by simp⟩
  have hne : ∀ i j, i ≠ j → ∀ y ∈ Icc (S i).lo (S i).hi, y ∈ Icc (S j).lo (S j).hi →
      (S i).point y ≠ (S j).point y := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij y hy hy' he <;>
      have e := congrArg (fun z : Space => z 0) he
    · simp only [StepStrand.point_apply_zero, hxl] at e
      exact hij (congrArg _ ((portLane_strictMono c hr _).injective e))
    · simp only [hSl, hSr, slabStrand] at hy hy'
      linarith [hy.2, hy'.1]
    · simp only [hSl, hSr, slabStrand] at hy hy'
      linarith [hy.1, hy'.2]
    · simp only [StepStrand.point_apply_zero, hxr] at e
      exact hij (congrArg _ ((portLane_strictMono c hr _).injective e))
  have hport : ∀ p : lab.Port, Q₀.map (lab.portPoint p) =
      !₂[Sum.elim u v p, Sum.elim (fun _ => a') (fun _ => b') p, 0] := fun p => by
    ext k
    rcases p with p | p <;> fin_cases k <;>
      simp [FlatSquare.map, RibbonExamples.flatCoupon_apply, Q₀, CouponLabel.portPoint, lab, u, v,
        portLane]
  have hsqy : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, Q₀.map q 0 ∈ Icc c (c + r) ∧
      Q₀.map q 1 ∈ Icc a' b' ∧ Q₀.map q 2 = 0 := fun q hq => by
    obtain ⟨h0, h1, h2⟩ := Q₀.map_mem ⟨q, hq⟩
    simp [Q₀] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hptl : ∀ i, (stepArrangement S Q).endPoint (Fin.castAdd _ i, topEnd (s.get i)) =
      (stepArrangement S Q).portAt ⟨(0 : Fin 1), .inl i⟩ := fun i => by
    show ((S (Fin.castAdd _ i)).band _).proj = Q₀.map (lab.portPoint (.inl i))
    rw [hSl, isLineEnd_slabStrand_top.proj_eq, hport]
    rfl
  have hptr : ∀ j, (stepArrangement S Q).endPoint (Fin.natAdd _ j, bottomEnd (t.get j)) =
      (stepArrangement S Q).portAt ⟨(0 : Fin 1), .inr j⟩ := fun j => by
    show ((S (Fin.natAdd _ j)).band _).proj = Q₀.map (lab.portPoint (.inr j))
    rw [hSr, isLineEnd_slabStrand_bottom.proj_eq, hport]
    rfl
  have hface : ∀ i (d : Fin 2), ((S i).height ((d : ℕ) : ℝ) ∈ Icc a' b' ∨
      (S i).height ((d : ℕ) : ℝ) ∈ Ioo a b) → (∃ k, i = Fin.castAdd _ k ∧ d = topEnd (s.get k)) ∨
      ∃ k, i = Fin.natAdd _ k ∧ d = bottomEnd (t.get k) := by
    intro i d
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> intro h
    · refine .inl ⟨k, rfl, ?_⟩
      obtain ⟨e0, e1⟩ := (S (Fin.castAdd t.length k)).height_zero_one
      rw [hSl] at h e0 e1
      cases hup : (s.get k).2 <;> fin_cases d <;>
        simp only [slabStrand, hup, topEnd, cond_true, cond_false, Fin.zero_eta, Fin.mk_one,
          Nat.cast_zero, Nat.cast_one] at e0 e1 h ⊢ <;>
        rcases h with h | h <;> linarith [h.1, e0, e1]
    · refine .inr ⟨k, rfl, ?_⟩
      obtain ⟨e0, e1⟩ := (S (Fin.natAdd s.length k)).height_zero_one
      rw [hSr] at h e0 e1
      cases hup : (t.get k).2 <;> fin_cases d <;>
        simp only [slabStrand, hup, bottomEnd, cond_true, cond_false, Fin.zero_eta, Fin.mk_one,
          Nat.cast_zero, Nat.cast_one] at e0 e1 h ⊢ <;>
        rcases h with h | h <;> linarith [h.2, e0, e1]
  have hint : ∀ i (d : Fin 2), ((S i).height ((d : ℕ) : ℝ) ∈ Icc a' b' ∨
      (S i).height ((d : ℕ) : ℝ) ∈ Ioo a b) → (stepArrangement S Q).IsAttached (i, d) := by
    intro i d h
    rcases hface i d h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    exacts [⟨_, hptl k⟩, ⟨_, hptr k⟩]
  have hinner : ∀ i, ∀ x ∈ Ioo (0 : ℝ) 1, ((S i).band x).proj 1 ∉ Icc a' b' := by
    intro i x hx hm
    have hm' : (S i).height x ∈ Icc a' b' := hm
    rw [StepStrand.height_eq] at hm'
    revert hm'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [hSl]
      cases hup : (s.get k).2 <;> simp only [StepStrand.rate, slabStrand, hup, cond_true,
        cond_false] <;> intro h <;> nlinarith [h.1, hx.1, hx.2]
    · rw [hSr]
      cases hup : (t.get k).2 <;> simp only [StepStrand.rate, slabStrand, hup, cond_true,
        cond_false] <;> intro h <;> nlinarith [h.2, hx.1, hx.2]
  have hJ : (stepArrangement S Q).IsJoinable := by
    refine isJoinable_stepArrangement hne (fun j j' => Subsingleton.elim j j') ?_ ?_ ?_ ?_
    · rintro i x hx j ⟨q, hq, e⟩
      exact hinner i x hx (congrArg (fun z : Space => z 1) e ▸ (hsqy q hq).2.1)
    · rintro ⟨i, d⟩ hn j ⟨q, hq, e⟩
      exact hn (hint i d (.inl ((show Q₀.map q 1 = (S i).height ((d : ℕ) : ℝ) from
        congrArg (fun z : Space => z 1) e) ▸ (hsqy q hq).2.1)))
    · rintro ⟨j, p⟩
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rcases p with k | k
      exacts [⟨_, hptl k⟩, ⟨_, hptr k⟩]
    · intro i d j p he
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have hh : (S i).height ((d : ℕ) : ℝ) ∈ Icc a' b' := by
        have h := congrArg (fun z : Space => z 1) he
        exact (show (S i).height ((d : ℕ) : ℝ) = Q₀.map (lab.portPoint p) 1 from h) ▸
          (hsqy _ (lab.portPoint_mem p)).2.1
      have hd : ∀ w : ℝ × ℝ, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Q₀.map (lab.portPoint p) w =
          (r * w.1) • EuclideanSpace.single 0 1 +
            ((b' - a') * w.2) • EuclideanSpace.single 1 1 := fun w =>
        RibbonExamples.differential_flatCoupon _ _ _ _ w
      have hh3 : (0 : ℝ) < b' - a' := by linarith
      have fin : ∀ (T : StepStrand κ), T.width = 1 →
          T.slope (T.height ((d : ℕ) : ℝ)) = EuclideanSpace.single 1 1 →
          T.colour = (lab.portEnd p).1 → T.up = (lab.portEnd p).2 →
          decide (d = 1) = lab.arrives p →
          AttachesAt T.band T.colour d Q₀.map lab p := by
        intro T hT hsl hcol hup harr
        have hrp := T.rate_pos
        refine ⟨hcol, harr, T.rate / (b' - a'), (bif T.up then -1 else 1) / r, ?_, ?_, ?_, ?_⟩
        · cases h : T.up <;> simp [h] at hrp <;> simp [← hup, h] <;>
            [exact div_neg_of_neg_of_pos hrp hh3; exact div_pos hrp hh3]
        · cases h : T.up <;> simp [h] at hrp ⊢
          · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hrp hh3) (by positivity)
          · exact mul_neg_of_pos_of_neg (div_pos hrp hh3)
              (div_neg_of_neg_of_pos (by norm_num) hr)
        · show (velocityIn T.band (Icc 0 1) ((d : ℕ) : ℝ) : Space) = _
          rw [show (velocityIn T.band (Icc 0 1) ((d : ℕ) : ℝ) : Space) =
            T.rate • T.slope (T.height ((d : ℕ) : ℝ)) from T.velocity_band (arcEnd_mem_Icc d),
            hsl, hd]
          simp [smul_smul, div_mul_cancel₀ _ hh3.ne']
        · show (T.framing : Space) = _
          rw [hd]
          cases h : T.up <;> simp [StepStrand.framing, h, hT, smul_smul, hr.ne']
      have hslope : ∀ (e : TangleEnd κ) (lo hi : ℝ) (h₁ : lo < hi)
          (h₂ : lo + 3 * (hi - lo) / 4 < hi)
          (x y : ℝ), (slabStrand e h₁ h₂ x x 0).slope y = EuclideanSpace.single 1 1 :=
          fun e lo hi h₁ h₂ x y => by
        have h1 : (slabStrand e h₁ h₂ x x 0).x = fun _ => x :=
          funext fun y => by simp [slabStrand, wall]
        have h2 : (slabStrand e h₁ h₂ x x 0).w = fun _ => 0 :=
          funext fun y => by simp [slabStrand]
        ext n
        fin_cases n <;> simp [StepStrand.slope, h1, h2]
      rcases hface i d (.inl hh) with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · obtain rfl : p = .inl k := lab.portPoint_injective
          (RibbonExamples.flatCoupon_injective _ hr.ne' hh3.ne'
            (show Q₀.map (lab.portPoint p) = Q₀.map (lab.portPoint (.inl k)) from
              he.symm.trans (hptl k)))
        refine hSl k ▸ fin _ rfl (hslope _ _ _ _ _ _ _) rfl rfl ?_
        show decide ((bif (s.get k).2 then (1 : Fin 2) else 0) = 1) = (s.get k).2
        cases (s.get k).2 <;> rfl
      · obtain rfl : p = .inr k := lab.portPoint_injective
          (RibbonExamples.flatCoupon_injective _ hr.ne' hh3.ne'
            (show Q₀.map (lab.portPoint p) = Q₀.map (lab.portPoint (.inr k)) from
              he.symm.trans (hptr k)))
        refine hSr k ▸ fin _ rfl (hslope _ _ _ _ _ _ _) rfl rfl ?_
        show decide ((bif (t.get k).2 then (0 : Fin 2) else 1) = 1) = !(t.get k).2
        cases (t.get k).2 <;> rfl
  refine ⟨stepArrangement S Q, isSpan_stepArrangement hJ hbd ?_
      (Fin.castAdd _) (fun i => ?_) ?_ (Fin.natAdd _) (fun j => ?_) ?_ fun i => ?_, ?_, ?_⟩
  · intro j q hq
    obtain ⟨h0, h1, h2⟩ := hsqy q hq
    show |Q₀.map q 0| < 1 ∧ Q₀.map q 1 ∈ Ioo a b ∧ |Q₀.map q 2| < 1
    exact ⟨abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩, by simp [h2]⟩
  · rw [hSl]
    exact isLineEnd_slabStrand_bottom
  · refine Fin.addCases (fun k _ => ⟨k, rfl⟩) fun k hk => ?_
    rw [hSr] at hk
    change b' = a at hk
    linarith
  · rw [hSr]
    exact isLineEnd_slabStrand_top
  · refine Fin.addCases (fun k hk => ?_) fun k _ => ⟨k, rfl⟩
    rw [hSl] at hk
    change a' = b at hk
    linarith
  · exact ⟨fun hn h => absurd (hint i 1 (.inr h)) hn, fun hn h => absurd (hint i 0 (.inr h)) hn⟩
  · rw [picture_stepArrangement]
    refine isSlice_coupon_places (p := fun _ => -1) (q := fun _ => 1) continuousOn_const
      continuousOn_const (0 : Fin 1) (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)
      (Fin.castAdd _) (Fin.natAdd _) rfl ⟨by simpa [Q, Q₀] using ha, by simp [Q, Q₀]; linarith⟩
      ⟨fun i => i.elim0, fun i => i.elim0⟩ ⟨fun i => i.elim0, fun i => i.elim0⟩
      (fun i => i.elim0) (fun i => i.elim0) (fun y _ => ?_) (fun i => ?_) (fun j => ?_) ?_
      fun j hj => absurd (Subsingleton.elim j 0) hj
    · simp [Q, Q₀]
      exact ⟨hc, hcr⟩
    · refine ⟨by simp [hSl, slabStrand, StepStrand.tip], by simp [hSl, slabStrand],
        by simp [hSl, slabStrand, Q, Q₀], by simp [hw, Q, Q₀], fun y _ => ?_⟩
      rw [hxl]
      simp [Q, Q₀, u, portLane]
    · refine ⟨by simp [hSr, slabStrand, StepStrand.tip], by simp [hSr, slabStrand],
        by simp [hSr, slabStrand, Q, Q₀], by simp [hw, Q, Q₀], fun y _ => ?_⟩
      rw [hxr]
      simp [Q, Q₀, v, portLane]
    · exact Fin.addCases (fun k _ _ => .inr (.inr (.inl ⟨k, rfl⟩)))
        fun k _ _ => .inr (.inr (.inr ⟨k, rfl⟩))
  · rw [picture_stepArrangement]
    refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun q => ?_)
    · rw [show d ∈ (stepPicture S Q).1 ↔ _ from mem_ribbons_stepPicture S Q]
      constructor
      · rintro ⟨i, h⟩
        revert h
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> intro h
        · rw [hSl] at h
          exact .inl ⟨k, (mem_lineRibbons_slabStrand ha hhi₁).1 h⟩
        · rw [hSr] at h
          exact .inr ⟨k, (mem_lineRibbons_slabStrand hb hhi₂).1 h⟩
      · rintro (⟨k, h⟩ | ⟨k, h⟩)
        · exact ⟨Fin.castAdd _ k, by rw [hSl]; exact (mem_lineRibbons_slabStrand ha hhi₁).2 h⟩
        · exact ⟨Fin.natAdd _ k, by rw [hSr]; exact (mem_lineRibbons_slabStrand hb hhi₂).2 h⟩
    · exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, (mem_singleton_iff.1 h).symm⟩⟩

end RibbonLevel

open RibbonLevel

/-- A tangle shows two flat squares of width `3 / 4` over the middle line, one over the other,
with straight strands from their places and given framings along the outer rows. -/
private lemma exists_tangle_couponPair {s : List (TangleEnd κ)} {δ : ℝ} (hδ : 0 < δ)
    {x : Fin s.length → ℝ} (hx : x = portLane (-(3 / 8)) (3 / 4) s.length)
    {W : Fin s.length → ℝ → Space} (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hW2 : ∀ j w, W j w 2 = 0)
    (hW0 : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (1 + δ), rowSign (s.get j) * W j w 0 < 0)
    (f : Coupon s []) (g : Coupon [] s) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : -1 < a₁) (h₁ : a₁ < b₁)
    (h : b₁ < a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 1) :
    ∃ S₀ : RibbonTangle.Tangle κ Coupon,
      ShowsInCube id S₀ ((SlicedTangle.couponDiagram f).comp (SlicedTangle.couponDiagram g)) δ x x
        (RibbonPicture.ofGraph S₀) ∧
      (∀ i b k, S₀.endpoint (i, b) = Sum.inr k →
        |(S₀.edge i ((b : ℕ) : ℝ)).proj 1| = 1 + δ) ∧
      (∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), ∀ p ∈ (RibbonPicture.ofGraph S₀).ribbons,
        p.framed.proj = !₂[x j, w, 0] → p.framed.2 = W j w) ∧
      (∀ j, ∀ w ∈ Icc 1 (1 + δ), ∀ p ∈ (RibbonPicture.ofGraph S₀).ribbons,
        p.framed.proj = !₂[x j, w, 0] → p.framed.2 = W j w) ∧
      ((RibbonPicture.ofGraph S₀).restrict closedBox).coupons =
        {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₁, 0] (3 / 4) (b₁ - a₁) p,
            (⟨s, [], f⟩ : CouponLabel κ Coupon)),
          (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₂, 0] (3 / 4) (b₂ - a₂) p,
            ⟨[], s, g⟩)} ∧
      ((RibbonPicture.ofGraph S₀).restrict closedBox).cores =
        {q | ∃ j, ∃ y ∈ Icc (-1) a₁ ∪ Icc b₂ 1, ∃ r : ℝ, 0 < r ∧
          q = (!₂[x j, y, 0], ⟨!₂[x j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩,
            (s.get j).1)} := by
  have hxs : StrictMono x := hx ▸ portLane_strictMono _ (by norm_num) _
  have hxm : ∀ i, |x i| < 1 := fun i => by
    have := portLane_mem (-(3 / 8)) (show (0 : ℝ) < 3 / 4 by norm_num) i
    rw [← hx] at this
    exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  -- a margin below the first and above the second square
  set ε := min ((a₁ + 1) / 2) ((1 - b₂) / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεa : -1 + ε < a₁ := by linarith [min_le_left ((a₁ + 1) / 2) ((1 - b₂) / 2)]
  have hεb : b₂ < 1 - ε := by linarith [min_le_right ((a₁ + 1) / 2) ((1 - b₂) / 2)]
  have hε1 : ε < 1 := by linarith
  -- the two squares in a span
  set μ := (b₁ + a₂) / 2
  obtain ⟨c, hbc, hcm⟩ := exists_between hεb
  obtain ⟨A₁, hA₁, hs₁, hp₁⟩ := exists_span_straightCoupon f (c := -(3 / 8)) (r := 3 / 4)
    (a := -1 + ε) (a' := a₁) (b' := b₁) (b := μ) (by norm_num) (by norm_num) (by norm_num) hεa h₁
    (by simp only [μ]; linarith)
  obtain ⟨A₂, hA₂, hs₂, hp₂⟩ := exists_span_straightCoupon g (c := -(3 / 8)) (r := 3 / 4)
    (a := μ) (a' := a₂) (b' := b₂) (b := c) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [μ]; linarith) h₂ hbc
  obtain ⟨A₃, hA₃, hp₃⟩ := exists_span_straight (Coupon := Coupon) s hcm hxs hxm
  rw [← hx] at hA₁ hA₂ hp₁ hp₂
  have hμc : μ < c := by simp only [μ]; linarith
  have hA₂₃ := hA₂.sum hA₃ hxs.injective hμc hcm
  have hinj₀ : Function.Injective
      (portLane (-(3 / 8)) (3 / 4) ([] : List (TangleEnd κ)).length) :=
    fun i => i.elim0
  have hμm : μ < 1 - ε := hμc.trans hcm
  have hεμ : -1 + ε < μ := by simp only [μ]; linarith
  have hB := hA₁.sum hA₂₃ hinj₀ hεμ hμm
  have hBw : IsWordPicture (A₁.sum (A₂.sum A₃)).picture
      [(⟨[], .coupon f, []⟩ : SlicedTangle.Slice κ Coupon), ⟨[], .coupon g, []⟩] s
      (-1 + ε) (1 - ε) := by
    refine hA₁.isWordPicture_sum hA₂₃ hεμ hμm rfl hs₁ ?_
    refine hA₂.isWordPicture_sum hA₃ hμc hcm
      (by simp [SlicedTangle.Slice.tgt, SlicedTangle.Generator.tgt]) hs₂ ?_
    show IsVertical _ _ _ _
    have hr : IsStraightRow A₃.picture s x c (1 - ε) := by
      rw [hp₃]
      refine ⟨hxs, hxm, eq_empty_of_forall_notMem fun _ hq => hq.1, fun j y hy => ?_, ?_⟩
      · exact ⟨_, ⟨j, y, hy, 1, one_pos, rfl⟩, rfl⟩
      · rintro _ ⟨j, y, -, r, hr, rfl⟩ -
        refine ⟨j, by simp [RibbonPoint.framed, framedPoint],
          by simp [RibbonPoint.framed, framedPoint], ⟨?_, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_⟩
        · simp [coord, RibbonPoint.framed, framedPoint, lineFraming]
        · rcases (s.get j).2 <;>
            simp [coord, RibbonPoint.framed, RibbonPoint.direction, framedPoint, lineFraming, hr]
        all_goals rcases (s.get j).2 <;>
          simp [coord, RibbonPoint.direction, framedPoint, hr]
    have hsame : A₃.picture.restrict {z | z 1 ∈ Icc c (1 - ε)} =
        A₃.picture.restrict (columnBox c (1 - ε)) := by
      rw [RibbonPicture.restrict_eq_self (P := A₃.picture) (U := {z | z 1 ∈ Icc c (1 - ε)})
          (fun z hz => (hA₃.points_mem hz).2.1),
        RibbonPicture.restrict_eq_self (P := A₃.picture) (U := columnBox c (1 - ε))
          (fun z hz => ⟨(hA₃.points_mem hz).1.le, (hA₃.points_mem hz).2.2.le,
            (hA₃.points_mem hz).2.1⟩)]
    rw [hsame]
    exact hr.isVertical le_rfl le_rfl
  -- the tangle and its framing along the rows
  obtain ⟨G₀, hbox, hfree, hlow, hhigh, hmid, harcs, -⟩ :=
    exists_straight_tangle_of_span hxs hxm hxs hxm hB (c := 1 + δ) (k := 1) (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hword : IsWordPicture (RibbonPicture.ofGraph G₀)
      ((SlicedTangle.couponDiagram f).comp (SlicedTangle.couponDiagram g)).slices s (-1 + ε)
      (1 - ε) := by
    rw [← isWordPicture_restrict_iff le_rfl le_rfl, hmid, isWordPicture_restrict_iff le_rfl le_rfl]
    exact hBw
  obtain ⟨S₀, hS₀, -, hS₀e, hSW, hSW', hSmid, hScores, hScp⟩ :=
    exists_reframed_tangle ((SlicedTangle.couponDiagram f).comp (SlicedTangle.couponDiagram g))
      hδ hxs hxm hxs hxm W hW hW2 W hW hW2 hε hε1
      (fun j w hw => hW0 j w ⟨hw.1, by linarith [hw.2]⟩)
      (fun j w hw => hW0 j w ⟨by linarith [hw.1], hw.2⟩) hbox hfree hlow hhigh hword harcs
  -- what the tangle shows
  have hcores : (RibbonPicture.ofGraph G₀).cores =
      {q | ∃ j, ∃ y ∈ Icc (-(1 + δ)) a₁ ∪ Icc b₂ (1 + δ), ∃ r : ℝ, 0 < r ∧
        q = (!₂[x j, y, 0], ⟨!₂[x j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩, (s.get j).1)} := by
    have hdec : ∀ j y (r : ℝ), framedPoint !₂[x j, y, 0]
        ((bif (s.get j).2 then r else -r) • EuclideanSpace.single 1 1) =
          (⟨!₂[x j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩ : TangentBundle (𝓡 3) Space) := by
      intro j y r
      refine congrArg (framedPoint _) ?_
      ext k
      simp only [rowSign]
      generalize (s.get j).2 = o
      cases o <;> fin_cases k <;> simp
    have hline : ∀ (J : Set ℝ) (d : RibbonPoint κ (𝓡 3) Space), d ∈ lineRibbons s x J →
        ∃ j, ∃ y ∈ J, ∃ r : ℝ, 0 < r ∧ (d.framed.proj, d.direction, d.colour) =
          (!₂[x j, y, 0], (⟨!₂[x j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩ :
            TangentBundle (𝓡 3) Space), (s.get j).1) := by
      rintro J _ ⟨j, y, hy, r, hr, rfl⟩
      exact ⟨j, y, hy, r, hr, Prod.ext rfl (Prod.ext (hdec j y r) rfl)⟩
    have hnil : ∀ (u : Fin ([] : List (TangleEnd κ)).length → ℝ) (J : Set ℝ),
        lineRibbons ([] : List (TangleEnd κ)) u J = ∅ :=
      fun u J => eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
    have hBr : (A₁.sum (A₂.sum A₃)).picture.ribbons =
        lineRibbons s x (Icc (-1 + ε) a₁) ∪
          (lineRibbons s x (Icc b₂ c) ∪ lineRibbons s x (Icc c (1 - ε))) := by
      rw [RibbonArrangement.picture_sum, RibbonArrangement.picture_sum, hp₁, hp₂, hp₃]
      simp [RibbonPicture.union, RibbonPicture.ribbons, hnil]
    refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hd1, hd2⟩ := (hbox _ (.inl ⟨d, hd, rfl⟩)).2.1
      rcases le_or_gt (d.framed.proj 1) (-1 + ε) with h' | h'
      · obtain ⟨j, y, hy, r, hr, e⟩ := hline _ d
          ((congrArg RibbonPicture.ribbons hlow).subset ⟨hd, hd1, h'⟩)
        exact ⟨j, y, .inl ⟨hy.1, hy.2.trans hεa.le⟩, r, hr, e⟩
      rcases le_or_gt (1 - ε) (d.framed.proj 1) with h'' | h''
      · obtain ⟨j, y, hy, r, hr, e⟩ := hline _ d
          ((congrArg RibbonPicture.ribbons hhigh).subset ⟨hd, h'', hd2⟩)
        exact ⟨j, y, .inr ⟨hεb.le.trans hy.1, hy.2⟩, r, hr, e⟩
      have hdB := ((congrArg RibbonPicture.ribbons hmid).subset ⟨hd, h'.le, h''.le⟩).1
      rw [hBr] at hdB
      rcases hdB with hm | hm | hm <;> obtain ⟨j, y, hy, r, hr, e⟩ := hline _ d hm
      · exact ⟨j, y, .inl ⟨by linarith [hy.1], hy.2⟩, r, hr, e⟩
      · exact ⟨j, y, .inr ⟨hy.1, by linarith [hy.2]⟩, r, hr, e⟩
      · exact ⟨j, y, .inr ⟨by linarith [hy.1], by linarith [hy.2]⟩, r, hr, e⟩
    · rintro ⟨j, y, hy, r, hr, rfl⟩
      have hlow' := (congrArg RibbonPicture.ribbons hlow).symm.subset
      have hhigh' := (congrArg RibbonPicture.ribbons hhigh).symm.subset
      have hmid' : ∀ J : Set ℝ, J ⊆ Icc (-1 + ε) (1 - ε) →
          lineRibbons s x J ⊆ (A₁.sum (A₂.sum A₃)).picture.ribbons →
          lineRibbons s x J ⊆ (RibbonPicture.ofGraph G₀).ribbons := fun J hJ hs d hd => by
        obtain ⟨i, z, hz, q, hq, rfl⟩ := hd
        exact ((congrArg RibbonPicture.ribbons hmid).symm.subset
          ⟨hs ⟨i, z, hz, q, hq, rfl⟩, by simpa [RibbonPoint.framed] using hJ hz⟩).1
      have main : ∃ J : Set ℝ, y ∈ J ∧
          lineRibbons s x J ⊆ (RibbonPicture.ofGraph G₀).ribbons := by
        rcases hy with hy | hy
        · rcases le_or_gt y (-1 + ε) with h' | h'
          · exact ⟨Icc (-(1 + δ)) (-1 + ε), ⟨hy.1, h'⟩, fun d hd => (hlow' hd).1⟩
          · exact ⟨Icc (-1 + ε) a₁, ⟨h'.le, hy.2⟩, hmid' _ (Icc_subset_Icc le_rfl (by linarith))
              (hBr ▸ subset_union_left)⟩
        · rcases le_or_gt (1 - ε) y with h' | h'
          · exact ⟨Icc (1 - ε) (1 + δ), ⟨h', hy.2⟩, fun d hd => (hhigh' hd).1⟩
          rcases le_or_gt y c with h'' | h''
          · exact ⟨Icc b₂ c, ⟨hy.1, h''⟩, hmid' _ (Icc_subset_Icc (by linarith) (by linarith))
              (hBr ▸ subset_union_left.trans subset_union_right)⟩
          · exact ⟨Icc c (1 - ε), ⟨h''.le, h'.le⟩, hmid' _ (Icc_subset_Icc (by linarith) le_rfl)
              (hBr ▸ subset_union_right.trans subset_union_right)⟩
      obtain ⟨J, hyJ, hJ⟩ := main
      exact ⟨_, hJ ⟨j, y, hyJ, r, hr, rfl⟩, Prod.ext rfl (Prod.ext (hdec j y r) rfl)⟩
  have hcpns : (RibbonPicture.ofGraph G₀).coupons =
      {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₁, 0] (3 / 4) (b₁ - a₁) p,
          (⟨s, [], f⟩ : CouponLabel κ Coupon)),
        (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₂, 0] (3 / 4) (b₂ - a₂) p,
          ⟨[], s, g⟩)} := by
    have hBc : (A₁.sum (A₂.sum A₃)).picture.coupons =
        {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₁, 0] (3 / 4) (b₁ - a₁) p,
            (⟨s, [], f⟩ : CouponLabel κ Coupon)),
          (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₂, 0] (3 / 4) (b₂ - a₂) p,
            ⟨[], s, g⟩)} := by
      rw [RibbonArrangement.picture_sum, RibbonArrangement.picture_sum, hp₁, hp₂, hp₃]
      simp [RibbonPicture.union, RibbonPicture.coupons, pair_comm]
    refine Subset.antisymm (fun q hq => ?_) ?_
    · have hz : q.1 ⟨0, by simp⟩ ∈ (RibbonPicture.ofGraph G₀).points :=
        .inr (mem_iUnion₂.2 ⟨q, hq, _, rfl⟩)
      obtain ⟨hq1, hq2⟩ := (hbox _ hz).2.1
      rcases le_or_gt (q.1 ⟨0, by simp⟩ 1) (-1 + ε) with h' | h'
      · exact absurd ((congrArg RibbonPicture.coupons hlow).subset ⟨hq, _, hq1, h'⟩)
          (notMem_empty q)
      rcases le_or_gt (1 - ε) (q.1 ⟨0, by simp⟩ 1) with h'' | h''
      · exact absurd ((congrArg RibbonPicture.coupons hhigh).subset ⟨hq, _, h'', hq2⟩)
          (notMem_empty q)
      exact hBc ▸ ((congrArg RibbonPicture.coupons hmid).subset ⟨hq, _, h'.le, h''.le⟩).1
    · intro q hq
      have hq' := hBc.symm ▸ hq
      have hz : q.1 ⟨0, by simp⟩ ∈ (A₁.sum (A₂.sum A₃)).picture.points :=
        .inr (mem_iUnion₂.2 ⟨q, hq', _, rfl⟩)
      exact ((congrArg RibbonPicture.coupons hmid).symm.subset
        ⟨hq', _, (hB.points_mem hz).2.1⟩).1
  have hbox0 : ∀ z ∈ (RibbonPicture.ofGraph G₀).points, z 1 ∈ Icc (-1 : ℝ) 1 → z ∈ closedBox :=
    fun z hz hz1 k => by
      fin_cases k
      exacts [(hbox z hz).1.le, abs_le.2 hz1, (hbox z hz).2.2.le]
  refine ⟨S₀, hS₀, hS₀e, hSW, hSW', ?_, ?_⟩
  · refine Subset.antisymm (fun q hq => hcpns ▸ hScp ▸ hq.1) fun q hq => ?_
    have hq0 : q ∈ (RibbonPicture.ofGraph G₀).coupons := hcpns.symm ▸ hq
    refine ⟨hScp.symm ▸ hq0, ⟨0, by simp⟩, hbox0 _ (.inr (mem_iUnion₂.2 ⟨q, hq0, _, rfl⟩)) ?_⟩
    rcases hq with rfl | rfl <;>
      simp [RibbonExamples.flatCoupon_apply] <;> constructor <;> linarith
  · refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨d, ⟨hd, hdb⟩, rfl⟩
      obtain ⟨j, y, hy, r, hr, e⟩ := hcores.subset (hScores.subset ⟨d, hd, rfl⟩)
      refine ⟨j, y, ?_, r, hr, e⟩
      have h1 := abs_le.1 (hdb 1)
      rw [show d.framed.proj = !₂[x j, y, 0] from congrArg Prod.fst e] at h1
      simp at h1
      exact hy.imp (fun hy => ⟨h1.1, hy.2⟩) fun hy => ⟨hy.1, h1.2⟩
    · rintro ⟨j, y, hy, r, hr, rfl⟩
      obtain ⟨d, hd, e⟩ := hScores.symm.subset (hcores.symm.subset
        ⟨j, y, hy.imp (fun hy => ⟨by linarith [hy.1], hy.2⟩) (fun hy => ⟨hy.1, by linarith [hy.2]⟩),
          r, hr, rfl⟩)
      refine ⟨d, ⟨hd, fun k => ?_⟩, e⟩
      rw [show d.framed.proj = !₂[x j, y, 0] from congrArg Prod.fst e]
      fin_cases k
      · simpa using (hxm j).le
      · rcases hy with hy | hy <;> simp <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [hy.1, hy.2]
      · simp

/-- **Two flat coupons in a straight row.**  A closed graph that runs straight through the cube at
the lanes of the row `s` can be changed in the cube alone so that the row ends at a flat square
with the colour `f` at the heights from `a₁` to `b₁` and leaves again from one with the colour
`g` at the heights from `a₂` to `b₂`, both of width `3 / 4` and centred, with straight ribbons
framed to the left. -/
theorem exists_graph_couponPair_in_cube (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    {s : List (TangleEnd κ)} {δ : ℝ} (hδ : 0 < δ)
    (hrow : IsStraightRow (RibbonPicture.ofGraph T.1) s (Encircled.lane s.length)
      (-(1 + δ)) (1 + δ))
    (f : Coupon s []) (g : Coupon [] s) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : -1 < a₁) (h₁ : a₁ < b₁)
    (h : b₁ < a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 1) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      (RibbonPicture.ofGraph T'.1).restrict closedBoxᶜ =
        (RibbonPicture.ofGraph T.1).restrict closedBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph T'.1).restrict closedBox)
        ((SlicedTangle.couponDiagram f).comp (SlicedTangle.couponDiagram g)) ∧
      IsStraightRow (RibbonPicture.ofGraph T'.1) s (Encircled.lane s.length) (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph T'.1) s (Encircled.lane s.length) 1 (1 + δ) ∧
      ((RibbonPicture.ofGraph T'.1).restrict closedBox).coupons =
        {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₁, 0] (3 / 4) (b₁ - a₁) p,
            (⟨s, [], f⟩ : CouponLabel κ Coupon)),
          (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), a₂, 0] (3 / 4) (b₂ - a₂) p,
            ⟨[], s, g⟩)} ∧
      ((RibbonPicture.ofGraph T'.1).restrict closedBox).cores =
        {q | ∃ j, ∃ y ∈ Icc (-1) a₁ ∪ Icc b₂ 1, ∃ r : ℝ, 0 < r ∧
          q = (!₂[Encircled.lane s.length j, y, 0],
            ⟨!₂[Encircled.lane s.length j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩,
            (s.get j).1)} ∧
      ∀ d ∈ ((RibbonPicture.ofGraph T'.1).restrict closedBox).ribbons, IsFramedLeft d := by
  set x := Encircled.lane s.length with hxdef
  have hcol : closedBox ⊆ columnBox (-(1 + δ)) (1 + δ) := closedBox_subset_columnBox hδ.le
  have hlo : columnBox (-(1 + δ)) (-1) ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    columnBox_subset le_rfl (by linarith)
  have hhi : columnBox 1 (1 + δ) ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    columnBox_subset (by linarith) le_rfl
  have hend : ∀ i k m, T.1.endpoint (i, k) = Sum.inr m →
      T.1.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ id '' columnBox (-(1 + δ)) (1 + δ) :=
    fun i k m _ => (Fin.cast T.2 m).elim0
  set P := (RibbonPicture.ofGraph T.1).restrict (columnBox (-(1 + δ)) (1 + δ))
  have hProw : IsStraightRow P s x (-(1 + δ)) (1 + δ) :=
    hrow.restrict le_rfl le_rfl subset_rfl
  have hres : (RibbonPicture.ofGraph T.1).restrict (id '' columnBox (-(1 + δ)) (1 + δ)) =
      P.map id := by rw [image_id, RibbonPicture.map_id_self]
  have hshow : ShowsInCube id T.1 (SlicedTangle.id s) δ x x P := by
    refine ⟨hres, ?_, hProw.mono le_rfl (by linarith), hProw.mono (by linarith) le_rfl⟩
    rw [RibbonPicture.restrict_restrict _ hcol]
    obtain ⟨hc, he, hl, ha⟩ := (hrow.mono (by linarith) (by linarith)).cube
    exact (Encircled.isDrawing_linesPicture s).of_cores_eq hc he.symm hl ha
  obtain ⟨W, hW, hW2, hW0, hWP⟩ := hProw.exists_framing Closure.isPositiveEmbedding_identity hres
    subset_rfl hend (by linarith)
  have hx : x = portLane (-(3 / 8)) (3 / 4) s.length := funext fun j => by
    simp only [hxdef, Encircled.lane, lanePlace, portLane]
    ring
  obtain ⟨S₀, hS₀, hS₀e, hSW, hSW', hcpns, hcores⟩ :=
    exists_tangle_couponPair hδ hx hW hW2 hW0 f g ha₁ h₁ h h₂ hb₂
  obtain ⟨G', hG', hout, hfree'⟩ := hshow.exists_replace_of_tangle
    Closure.isPositiveEmbedding_identity hδ hend
    (fun j w hw p hp he => hWP j w ⟨hw.1, by linarith [hw.2]⟩ p hp he)
    (fun j w hw p hp he => hWP j w ⟨by linarith [hw.1], hw.2⟩ p hp he) hS₀ hS₀e hSW hSW'
  have hclosed : G'.numEnds = 0 := by
    by_contra h
    obtain ⟨i', k', m', -, -⟩ := hfree' _ _ ⟨0, Nat.pos_of_ne_zero h⟩
      (G'.endpoint.apply_symm_apply (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩))
    exact (Fin.cast T.2 m').elim0
  have he : (RibbonPicture.ofGraph G').restrict (columnBox (-(1 + δ)) (1 + δ)) =
      RibbonPicture.ofGraph S₀ := by
    simpa [RibbonPicture.map_id_self] using hG'.restrict_eq
  have hebox : (RibbonPicture.ofGraph G').restrict closedBox =
      (RibbonPicture.ofGraph S₀).restrict closedBox := by
    rw [← RibbonPicture.restrict_restrict _ hcol, he]
  refine ⟨⟨G', hclosed⟩, by simpa using hout, ?_, hG'.below.congr ?_, hG'.above.congr ?_,
    (congrArg RibbonPicture.coupons hebox).trans hcpns,
    (congrArg RibbonPicture.cores hebox).trans hcores, fun d hd => ?_⟩
  · rw [hebox]
    exact hG'.isDrawing
  · rw [← RibbonPicture.restrict_restrict _ hlo, he]
  · rw [← RibbonPicture.restrict_restrict _ hhi, he]
  · refine RibbonLevel.isFramedLeft_of_isWordPicture hG'.isDrawing.2.1 d ?_ (abs_le.1 (hd.2 1))
    rw [hebox] at hd
    exact hd

end Canon.Skein

namespace Lyubashenko.Bichrome

open Canon Canon.Skein Canon.Skein.RibbonLevel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {red : C → Prop} {I : ObjectProperty C}

/-- **Two coupons in a blue row keep a graph admissible.** -/
theorem IsAdmissibleGraph.of_couponPair {G G' : ClosedGraph C} (hG : IsAdmissibleGraph red I G)
    {s : List (TangleEnd C)} (hblue : ∀ a ∈ s, ¬ red a.1) {δ : ℝ} (hδ : 0 < δ)
    {x : Fin s.length → ℝ}
    (hrow : IsStraightRow (RibbonPicture.ofGraph G.1) s x (-(1 + δ)) (1 + δ))
    (hout : (RibbonPicture.ofGraph G'.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ)
    (habove : IsStraightRow (RibbonPicture.ofGraph G'.1) s x 1 (1 + δ))
    (hsides : ∀ c ∈ ((RibbonPicture.ofGraph G'.1).restrict closedBox).coupons,
      ∀ a ∈ c.2.bottom ++ c.2.top, a ∈ s) :
    IsAdmissibleGraph red I G' := by
  refine ⟨fun c a ha => ?_, ?_⟩
  · set q : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × CouponLabel C (CouponColour C) :=
      (fun p : Icc (0 : ℝ × ℝ) 1 => G'.1.coupon c p, G'.1.label c)
    have hq : q ∈ (RibbonPicture.ofGraph G'.1).coupons := ⟨c, rfl⟩
    by_cases hp : q.1 ⟨0, by simp⟩ ∈ closedBox
    · exact hblue a (hsides q ⟨hq, _, hp⟩ a ha)
    · obtain ⟨c', hc'⟩ := ((congrArg RibbonPicture.coupons hout).subset ⟨hq, _, hp⟩).1
      have hc : G.1.label c' = G'.1.label c := congrArg Prod.snd hc'
      exact hG.1 c' a (hc ▸ ha)
  obtain ⟨e, he, heI⟩ := hG.2
  suffices h : ∃ d ∈ (RibbonPicture.ofGraph G'.1).ribbons, d.colour = G.1.strandColour e by
    obtain ⟨d, ⟨e', u, -, r, -, rfl⟩, hd⟩ := h
    have hd' : G'.1.strandColour e' = G.1.strandColour e := hd
    exact ⟨e', hd' ▸ he, hd' ▸ heI⟩
  obtain ⟨u, hu⟩ : (G.1.domain e).Nonempty := by
    rcases e with i | i
    exacts [⟨0, mem_univ _⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩]
  set p : RibbonPoint C (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    (G.1.band e u, ⟨G.1.curve e u, (1 : ℝ) • G.1.velocity e u⟩, G.1.strandColour e)
  have hp : p ∈ (RibbonPicture.ofGraph G.1).ribbons := ⟨e, u, hu, 1, one_pos, rfl⟩
  by_cases hpb : p.framed.proj ∈ closedBox
  · obtain ⟨j, -, -, -, hj, -⟩ := hrow.straight p hp (closedBox_subset_columnBox hδ.le hpb)
    have hy : (1 : ℝ) + δ ∈ Icc 1 (1 + δ) := ⟨by linarith, le_rfl⟩
    obtain ⟨d, hd, hdz⟩ := habove.covered j _ hy
    exact ⟨d, hd, (habove.isEnd hy hd hdz).1.trans hj.1.symm⟩
  · exact ⟨p, ((congrArg RibbonPicture.ribbons hout).symm.subset ⟨hp, hpb⟩).1, rfl⟩

end Lyubashenko.Bichrome

end
