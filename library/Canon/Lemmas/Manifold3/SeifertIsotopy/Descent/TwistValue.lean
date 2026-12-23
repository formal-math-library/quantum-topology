/-
The values of the arcs of a blown-up strip under a twisted cocycle.
-/
import Canon.Lemmas.FundamentalGroup.CutCocycle
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandArcs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistLetters

/-!
# Twisted values of arcs

A cocycle on the level that takes four given values on segments of the band over the strip `k` and
the one before it is known on every segment between points of their edges: it is the step of the
potentials, corrected at each end by the value of the short segment up to the point from the
corner below it. That short segment is one path of the level for the two strips beside a side,
and for the two slits over the spots of one strip.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsTwistReading`: the four values.
* `Manifold3.SeifertIsotopy.LevelFrame.edgeValue`: the short segments.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsBandArc.cocycle_segment`: an arc has the segment's value.
* `Manifold3.SeifertIsotopy.LevelFrame.IsTwistReading.value_q`, `value_r`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The abscissa of an edge of the strip with index `k`. -/
def edgeX (k : ℤ) (right : Bool) : ℝ :=
  (sideSpot k right).re

theorem edgeX_false (k : ℤ) : edgeX k false = (k : ℝ) / 2 :=
  rfl

theorem edgeX_true (k : ℤ) : edgeX k true = ((k : ℝ) + 1) / 2 :=
  rfl

theorem edgeX_mem_band (k : ℤ) (right : Bool) (ψ : ℝ) : (edgeX k right, ψ) ∈ band k := by
  cases right <;> refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [edgeX_false, edgeX_true] <;> linarith

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {H : Type*} [Group H] {Ψ : ∀ a b : L, Path a b → H}
  {Q R : Subgroup H} {T : TwistTable Q R} {k d : ℤ}

omit [T2Space M] in
/-- A point of a gap is one for the two strips beside it. -/
theorem bandMap_eq_of_gap (j j' m i : ℤ) {ψ : ℝ} (hψ : ψ ∈ Ico (3 / 4 : ℝ) (5 / 4)) :
    F.bandMap j ((m : ℝ) / 2, ψ) = F.bandMap j' (((m + 2 * i : ℤ) : ℝ) / 2, ψ) := by
  rcases hψ.1.eq_or_lt with h | h
  · rw [← h, show (3 / 4 : ℝ) = ((0 : ℤ) : ℝ) + 3 / 4 by simp, F.bandMap_corner, F.bandMap_corner]
  have hns : ∀ x : ℝ, (x, ψ) ∉ Blowup.slits := fun x hs => by
    have hv := (Blowup.cos_nonpos_iff ψ).1 hs.2
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    rcases lt_or_ge ψ 1 with g | g
    · rw [Int.fract, Int.floor_eq_iff.2 (⟨by norm_num; linarith, by norm_num; linarith⟩ :
        ((0 : ℤ) : ℝ) ≤ ψ ∧ ψ < (0 : ℤ) + 1)] at h2
      norm_num at h2
      linarith
    · rw [Int.fract, Int.floor_eq_iff.2 (⟨by norm_num; linarith, by norm_num; linarith [hψ.2]⟩ :
        ((1 : ℤ) : ℝ) ≤ ψ ∧ ψ < (1 : ℤ) + 1)] at h1
      norm_num at h1
      linarith [hψ.2]
  rw [F.bandMap_of_notMem (hns _), F.bandMap_of_notMem (hns _),
    show ((m + 2 * i : ℤ) : ℝ) / 2 = (m : ℝ) / 2 + ((2 * i : ℤ) : ℝ) / 2 by push_cast; ring,
    Blowup.collapse_add_half]
  refine (F.chart_eq_iff _ (mt (Blowup.collapse_mem_spots_iff _ _).1 (hns _)) _ ?_).2
    ⟨i, 0, Complex.ext (by simp) (by simp)⟩
  have := mt (Blowup.collapse_mem_spots_iff ((m : ℝ) / 2 + ((2 * i : ℤ) : ℝ) / 2) ψ).1 (hns _)
  rwa [Blowup.collapse_add_half] at this

variable (F) in
/-- The value of the segment of an edge from the corner at the height `3/4`. -/
def edgeValue (Ψ : ∀ a b : L, Path a b → H) (j : ℤ) (right : Bool) (φ : ℝ) : H :=
  Ψ _ _ (F.bandPath j (edgeX j right, 3 / 4) (edgeX j right, φ))

omit [Group H] in
/-- Segments with the same image have one value. -/
theorem cocycle_bandPath_congr {j j' : ℤ} {a b a' b' : ℝ × ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, F.bandMap j (AffineMap.lineMap a b s) =
      F.bandMap j' (AffineMap.lineMap a' b' s))
    (ha : a ∈ band j) (hb : b ∈ band j) (ha' : a' ∈ band j') (hb' : b' ∈ band j') :
    Ψ _ _ (F.bandPath j a b) = Ψ _ _ (F.bandPath j' a' b') :=
  VanKampen.congr_of_forall_eq Ψ _ _ fun r => Subtype.ext <| by
    show (F.bandLift j (AffineMap.lineMap a b (r : ℝ)) : M) =
      F.bandLift j' (AffineMap.lineMap a' b' (r : ℝ))
    rw [F.bandLift_coe ((convex_band j).lineMap_mem ha hb r.2),
      F.bandLift_coe ((convex_band j').lineMap_mem ha' hb' r.2), h r r.2]

/-- On a vertical segment only the height varies. -/
theorem lineMap_edge (x φ φ' s : ℝ) :
    AffineMap.lineMap (x, φ) (x, φ') s = (x, AffineMap.lineMap φ φ' s) := by
  ext <;> simp [AffineMap.lineMap_apply_module]; ring

omit [Group H] in
/-- The short segment in a gap is one for the two strips beside it. -/
theorem edgeValue_gap {j j' : ℤ} {r r' : Bool} (i : ℤ)
    (hx : edgeX j' r' = edgeX j r + i) {φ : ℝ} (hφ : φ ∈ Ico (3 / 4 : ℝ) (5 / 4)) :
    F.edgeValue Ψ j r φ = F.edgeValue Ψ j' r' φ := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, edgeX j r = (m : ℝ) / 2 := by
    cases r
    exacts [⟨j, rfl⟩, ⟨j + 1, by simp [edgeX_true]⟩]
  refine cocycle_bandPath_congr (fun s hs => ?_) (edgeX_mem_band _ _ _) (edgeX_mem_band _ _ _)
    (edgeX_mem_band _ _ _) (edgeX_mem_band _ _ _)
  rw [lineMap_edge, lineMap_edge, hx, hm,
    show (m : ℝ) / 2 + i = ((m + 2 * i : ℤ) : ℝ) / 2 by push_cast; ring]
  exact bandMap_eq_of_gap j j' m i
    ((convex_Ico (3 / 4 : ℝ) (5 / 4)).lineMap_mem ⟨le_rfl, by norm_num⟩ hφ hs)

omit [Group H] in
/-- The short segment in a slit is one for the two edges of the strip. -/
theorem edgeValue_slit {j : ℤ} {r r' : Bool} {φ : ℝ} (hφ : φ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    F.edgeValue Ψ j r φ = F.edgeValue Ψ j r' φ := by
  refine cocycle_bandPath_congr (fun s hs => ?_) (edgeX_mem_band _ _ _) (edgeX_mem_band _ _ _)
    (edgeX_mem_band _ _ _) (edgeX_mem_band _ _ _)
  rw [lineMap_edge, lineMap_edge]
  have hψ := (convex_Icc (1 / 4 : ℝ) (3 / 4)).lineMap_mem
    (show (3 / 4 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num) hφ hs
  obtain ⟨θ, hθ, he⟩ := exists_bankHeight_eq
    (v := AffineMap.lineMap (3 / 4 : ℝ) φ s - 1 / 2) (abs_le.2 ⟨by linarith [hψ.1],
      by linarith [hψ.2]⟩)
  have hsin : ∀ r : Bool, Real.sin (2 * π * edgeX j r) = 0 := fun r => by
    cases r
    · rw [edgeX_false, show 2 * π * ((j : ℝ) / 2) = j * π by ring, Real.sin_int_mul_pi]
    · rw [edgeX_true, show 2 * π * (((j : ℝ) + 1) / 2) = ((j + 1 : ℤ) : ℝ) * π by push_cast; ring,
        Real.sin_int_mul_pi]
  have key : ∀ r : Bool, F.bandMap j (edgeX j r, AffineMap.lineMap (3 / 4 : ℝ) φ s) =
      F.bank (sideSpot j false) (Circle.exp θ) := fun r => by
    rw [← F.bandMap_slit (n := 0) (hsin r) hθ, he]
    norm_num
  rw [key, key]

variable (hΨ : VanKampen.IsCocycleOn univ Ψ)
include hΨ

/-- The values of segments of the band add. -/
theorem cocycle_bandPath_mul (j : ℤ) (a b c : ℝ × ℝ) :
    Ψ _ _ (F.bandPath j a b) * Ψ _ _ (F.bandPath j b c) = Ψ _ _ (F.bandPath j a c) :=
  (hΨ.map_trans (F.bandLift j) (fun _ => mem_univ _) _ _).symm.trans
    (hΨ.map_eq (F.bandLift j) (fun _ => mem_univ _) _ _)

theorem cocycle_bandPath_symm (j : ℤ) (a b : ℝ × ℝ) :
    Ψ _ _ (F.bandPath j b a) = (Ψ _ _ (F.bandPath j a b))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [cocycle_bandPath_mul hΨ]
  exact hΨ.of_forall_eq_const (mem_univ (F.bandLift j a)) _ fun t => by simp [bandPath]

omit hΨ [Group H] in
/-- The values have the vertical period. -/
theorem cocycle_bandPath_add_int {j : ℤ} {x x' : ℝ} (hx : (x, (0 : ℝ)) ∈ band j)
    (hx' : (x', (0 : ℝ)) ∈ band j) (y y' : ℝ) (n : ℤ) :
    Ψ _ _ (F.bandPath j (x, y + n) (x', y' + n)) = Ψ _ _ (F.bandPath j (x, y) (x', y')) := by
  have hm : ∀ {x z : ℝ}, (x, (0 : ℝ)) ∈ band j → (x, z) ∈ band j := fun h => ⟨h.1, trivial⟩
  refine cocycle_bandPath_congr (fun s _ => ?_) (hm hx) (hm hx') (hm hx) (hm hx')
  rw [← F.bandMap_add_int j (AffineMap.lineMap (x, y) (x', y') s) n]
  congr 1
  ext <;> simp [AffineMap.lineMap_apply_module]
  ring

omit hΨ [Group H] in
theorem edgeValue_eq_shift (j : ℤ) (right : Bool) (φ : ℝ) (n : ℤ) :
    Ψ _ _ (F.bandPath j (edgeX j right, (n : ℝ) + 3 / 4) (edgeX j right, n + φ)) =
      F.edgeValue Ψ j right φ := by
  rw [add_comm (n : ℝ), add_comm (n : ℝ),
    cocycle_bandPath_add_int (F := F) (Ψ := Ψ) (edgeX_mem_band _ _ _) (edgeX_mem_band _ _ _)]
  rfl

/-- Whole turns along an edge. -/
theorem cocycle_bandPath_turns (j : ℤ) (right : Bool) (n : ℤ) :
    Ψ _ _ (F.bandPath j (edgeX j right, 3 / 4) (edgeX j right, n + 3 / 4)) =
      Ψ _ _ (F.bandPath j (edgeX j right, 3 / 4) (edgeX j right, 1 + 3 / 4)) ^ n := by
  set f : ℤ → H := fun n =>
    Ψ _ _ (F.bandPath j (edgeX j right, 3 / 4) (edgeX j right, n + 3 / 4)) with hf
  have hadd : ∀ a b : ℤ, f (a + b) = f a * f b := fun a b => by
    simp only [hf]
    rw [← cocycle_bandPath_mul hΨ j _ (edgeX j right, (a : ℝ) + 3 / 4) _]
    congr 1
    rw [← cocycle_bandPath_add_int (F := F) (Ψ := Ψ) (j := j) (edgeX_mem_band j right _)
      (edgeX_mem_band j right _) (3 / 4) (b + 3 / 4) a]
    congr 2 <;> push_cast <;> ring_nf
  have h0 : f 0 = 1 := mul_eq_left.1 ((hadd 0 0).symm.trans (congrArg f (add_zero 0)))
  have key : f n = f 1 ^ n := by
    induction n with
    | zero => simpa using h0
    | succ i ih => rw [hadd, ih, zpow_add_one]
    | pred i ih =>
      have := hadd (-(i : ℤ) - 1) 1
      rw [sub_add_cancel, ih] at this
      rw [zpow_sub_one, this, mul_inv_cancel_right]
  simp only [hf] at key
  rw [Int.cast_one] at key
  exact key

omit hΨ in
variable (F) in
/-- The cocycle `Ψ` has the four values of the table, in the bands over the strip `k` and the one
before it. -/
structure IsTwistReading (T : TwistTable Q R) (k d : ℤ) (Ψ : ∀ a b : L, Path a b → H) : Prop where
  /-- It is a cocycle. -/
  isCocycleOn : VanKampen.IsCocycleOn univ Ψ
  /-- The turn and the crossing of the other strip commute. -/
  commute : Commute T.w T.rho
  /-- The crossing at the level `d`. -/
  crossing : Ψ _ _ (F.bandPath k (edgeX k false, 3 / 4) (edgeX k true, d + 3 / 4)) = T.C
  /-- The crossing at the level `d - 1`. -/
  crossing_below : Ψ _ _ (F.bandPath k (edgeX k false, 3 / 4)
    (edgeX k true, (d - 1 : ℤ) + 3 / 4)) = T.K⁻¹ * T.w⁻¹ * T.e
  /-- The crossing of the other strip. -/
  across : Ψ _ _ (F.bandPath (k - 1) (edgeX (k - 1) false, 3 / 4)
    (edgeX (k - 1) true, 3 / 4)) = T.e⁻¹ * T.rho
  /-- A turn along the side between them. -/
  turn_up : Ψ _ _ (F.bandPath (k - 1) (edgeX (k - 1) true, 3 / 4)
    (edgeX (k - 1) true, 1 + 3 / 4)) = T.w

omit hΨ
variable (hR : F.IsTwistReading T k d Ψ)
include hR

/-- The value from the corner of the left edge to a point of an edge of the strip of `q`. -/
theorem IsTwistReading.value_base_q (p : EdgePoint) (φ : ℝ) :
    Ψ _ _ (F.bandPath k (edgeX k false, 3 / 4) (edgeX k p.right, p.floor + φ)) =
      (if p.right then T.turn ^ (p.floor - d) * T.C else T.turn ^ p.floor) *
        F.edgeValue Ψ k p.right φ := by
  have hΨ := hR.isCocycleOn
  have hb : ∀ r, (edgeX k r, (0 : ℝ)) ∈ band k := fun r => edgeX_mem_band _ _ _
  have hturn : Ψ _ _ (F.bandPath k (edgeX k false, 3 / 4) (edgeX k false, 1 + 3 / 4)) =
      T.turn := by
    rw [← cocycle_bandPath_mul hΨ k _ (edgeX k true, d + 3 / 4), hR.crossing,
      cocycle_bandPath_symm hΨ k (edgeX k false, (1 : ℝ) + 3 / 4), TwistTable.turn,
      ← hR.crossing_below,
      ← cocycle_bandPath_add_int (F := F) (Ψ := Ψ) (hb false) (hb true) (3 / 4)
        ((d - 1 : ℤ) + 3 / 4) 1]
    congr 4 <;> push_cast <;> ring_nf
  have hleft : ∀ n : ℤ, Ψ _ _ (F.bandPath k (edgeX k false, 3 / 4) (edgeX k false, n + 3 / 4)) =
      T.turn ^ n := fun n => by rw [cocycle_bandPath_turns hΨ, hturn]
  rw [← cocycle_bandPath_mul hΨ k _ (edgeX k p.right, p.floor + 3 / 4),
    edgeValue_eq_shift (F := F) (Ψ := Ψ)]
  congr 1
  cases p.right
  · exact hleft p.floor
  · rw [if_pos rfl,
      ← cocycle_bandPath_mul hΨ k _ (edgeX k false, ((p.floor - d : ℤ) : ℝ) + 3 / 4),
      hleft, ← hR.crossing,
      ← cocycle_bandPath_add_int (F := F) (Ψ := Ψ) (hb false) (hb true) (3 / 4) (d + 3 / 4)
        (p.floor - d)]
    congr 3 <;> push_cast <;> ring_nf

/-- The value from the corner of the left edge to a point of an edge of the other strip. -/
theorem IsTwistReading.value_base_r (p : EdgePoint) (φ : ℝ) :
    Ψ _ _ (F.bandPath (k - 1) (edgeX (k - 1) false, 3 / 4) (edgeX (k - 1) p.right, p.floor + φ)) =
      (if p.right then T.e⁻¹ * T.rho * T.w ^ p.floor else T.e⁻¹ * T.w ^ p.floor * T.e) *
        F.edgeValue Ψ (k - 1) p.right φ := by
  have hΨ := hR.isCocycleOn
  have hb : ∀ r, (edgeX (k - 1) r, (0 : ℝ)) ∈ band (k - 1) := fun r => edgeX_mem_band _ _ _
  have hright : ∀ n : ℤ, Ψ _ _ (F.bandPath (k - 1) (edgeX (k - 1) false, 3 / 4)
      (edgeX (k - 1) true, n + 3 / 4)) = T.e⁻¹ * T.rho * T.w ^ n := fun n => by
    rw [← cocycle_bandPath_mul hΨ (k - 1) _ (edgeX (k - 1) true, 3 / 4), hR.across,
      cocycle_bandPath_turns hΨ, hR.turn_up]
  rw [← cocycle_bandPath_mul hΨ (k - 1) _ (edgeX (k - 1) p.right, p.floor + 3 / 4),
    edgeValue_eq_shift (F := F) (Ψ := Ψ)]
  congr 1
  cases p.right
  · rw [if_neg Bool.false_ne_true,
      ← cocycle_bandPath_mul hΨ (k - 1) _ (edgeX (k - 1) true, (p.floor : ℝ) + 3 / 4), hright,
      cocycle_bandPath_symm hΨ (k - 1) (edgeX (k - 1) false, (p.floor : ℝ) + 3 / 4),
      add_comm (p.floor : ℝ),
      cocycle_bandPath_add_int (F := F) (Ψ := Ψ) (hb false) (hb true), hR.across, mul_inv_rev,
      inv_inv, mul_assoc T.e⁻¹, ← (hR.commute.zpow_left p.floor).eq]
    group
  · exact hright p.floor

/-- **The value of a segment in the strip of `q`.** -/
theorem IsTwistReading.value_q (p p' : EdgePoint) (φ φ' : ℝ) :
    Ψ _ _ (F.bandPath k (edgeX k p.right, p.floor + φ) (edgeX k p'.right, p'.floor + φ')) =
      ((T.qGauge p)⁻¹ * F.edgeValue Ψ k p.right φ)⁻¹ * T.qStep d p p' *
        ((T.qGauge p')⁻¹ * F.edgeValue Ψ k p'.right φ') := by
  rw [← cocycle_bandPath_mul hR.isCocycleOn k _ (edgeX k false, 3 / 4),
    cocycle_bandPath_symm hR.isCocycleOn k (edgeX k false, (3 : ℝ) / 4), hR.value_base_q,
    hR.value_base_q, TwistTable.qStep, TwistTable.qPot, TwistTable.qPot]
  group

/-- **The value of a segment in the other strip.** -/
theorem IsTwistReading.value_r (p p' : EdgePoint) (φ φ' : ℝ) :
    Ψ _ _ (F.bandPath (k - 1) (edgeX (k - 1) p.right, p.floor + φ)
      (edgeX (k - 1) p'.right, p'.floor + φ')) =
      ((T.rGauge p)⁻¹ * F.edgeValue Ψ (k - 1) p.right φ)⁻¹ * T.rStep p p' *
        ((T.rGauge p')⁻¹ * F.edgeValue Ψ (k - 1) p'.right φ') := by
  rw [← cocycle_bandPath_mul hR.isCocycleOn (k - 1) _ (edgeX (k - 1) false, 3 / 4),
    cocycle_bandPath_symm hR.isCocycleOn (k - 1) (edgeX (k - 1) false, (3 : ℝ) / 4),
    hR.value_base_r, hR.value_base_r, TwistTable.rStep, TwistTable.rPot, TwistTable.rPot]
  group

omit hR

/-- **An arc has the value of the segment between its ends.** -/
theorem IsBandArc.cocycle_segment (hΨ : VanKampen.IsCocycleOn univ Ψ) {γ : C(ℝ, L)} {j : ℤ}
    {u w : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ} (h : F.IsBandArc γ j u w c e) :
    Ψ _ _ ((Path.segment u w).map γ.continuous) = Ψ _ _ (F.bandPath j (e u) (e w)) := by
  set e' : ℝ → ℝ × ℝ := IccExtend h.lt.le (fun t : Icc u w => e t) with he'
  have hc : Continuous e' :=
    (continuousOn_iff_continuous_domRestrict.1 h.continuousOn_arc).Icc_extend'
  have hval : ∀ t ∈ Icc u w, e' t = e t := fun t ht => IccExtend_of_mem _ _ ht
  rw [← hval u (left_mem_Icc.2 h.lt.le), ← hval w (right_mem_Icc.2 h.lt.le), bandPath,
    ← hΨ.map_eq (F.bandLift j) (fun _ => mem_univ _) ((Path.segment u w).map hc) _]
  refine VanKampen.congr_of_forall_eq Ψ _ _ fun r => Subtype.ext ?_
  have ht : AffineMap.lineMap u w (r : ℝ) ∈ Icc u w :=
    (convex_Icc u w).lineMap_mem (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) r.2
  show (γ (AffineMap.lineMap u w (r : ℝ)) : M) =
    F.bandLift j (e' (AffineMap.lineMap u w (r : ℝ)))
  rw [hval _ ht, F.bandLift_coe (h.mem_band ht), h.lift_band _ ht]

end LevelFrame

end Manifold3.SeifertIsotopy

end
