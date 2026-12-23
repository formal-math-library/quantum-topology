import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Arms
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Placed
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Tube

/-!
# The boxes of the tube

The arms of the tube round a lattice polygon are unions of two boxes of cells of the tube, cut at
the planes in the middle of the steps. So the boxes of the exterior miss the open arms, a square
between the exterior and the tube lies on the outside of one corner, and the meridian section of a
step is the common face of its two middle cells.

## Main results

* `Canon.IsLatticePolygon.isTubeData`
* `Canon.IsLatticePolygon.notMem_openArm`: the exterior misses the open arms.
* `Canon.IsLatticePolygon.cellBox_inter_subset_corner`
* `Canon.IsLatticePolygon.cellBox_inter_eq_meridianSection`
-/

noncomputable section

namespace Canon

open GridExterior GridPoint LatticePolygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {θ ε : ℝ} {L : List (ℤ × ℤ × ℤ)}

namespace GridPoint

/-- The planes about an integer. -/
theorem plane_about (θ ε : ℝ) (n : ℤ) : plane θ ε (3 * n) = n - ε ∧
    plane θ ε (3 * n + 1) = n + ε ∧ plane θ ε (3 * n + 2) = n + θ ∧
    plane θ ε (3 * n - 1) = n - 1 + θ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [plane]
  · rw [show 3 * n / 3 = n by omega, if_pos (by omega)]; ring
  · rw [show (3 * n + 1) / 3 = n by omega, if_neg (by omega), if_pos (by omega)]
  · rw [show (3 * n + 2) / 3 = n by omega, if_neg (by omega), if_neg (by omega)]
  · rw [show (3 * n - 1) / 3 = n - 1 by omega, if_neg (by omega), if_neg (by omega)]
    push_cast; ring

/-- An arm cut at the middle plane consists of the boxes of the cell about the point and of the
next cell along the step. -/
theorem cellBox_union_cellBox (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) (p : Fin 3 → ℤ)
    {d : Fin 3 → ℤ} (hd : IsUnitStep d) :
    cellBox θ ε (ofCoord fun i => 3 * p i) ∪ cellBox θ ε (ofCoord fun i => 3 * p i + d i) =
      arm ε (if ∃ i, d i = 1 then θ else 1 - θ) p d := by
  obtain ⟨a, ha, hne⟩ := hd
  have hex : (∃ i, d i = 1) ↔ d a = 1 :=
    ⟨fun ⟨i, hi⟩ => by_contra fun h => by
      rcases eq_or_ne i a with rfl | hia
      exacts [h hi, by simp [hne i hia] at hi], fun h => ⟨a, h⟩⟩
  ext y
  have off : ∀ i, i ≠ a → ((y i ∈ Set.Icc (plane θ ε (3 * p i + d i))
      (plane θ ε (3 * p i + d i + 1)) ↔ y i ∈ Set.Icc (plane θ ε (3 * p i))
      (plane θ ε (3 * p i + 1))) ∧ (y i - p i ∈ Set.Icc (armLower ε
      (if ∃ i, d i = 1 then θ else 1 - θ) d i) (armUpper ε (if ∃ i, d i = 1 then θ else 1 - θ) d i)
      ↔ y i ∈ Set.Icc (plane θ ε (3 * p i)) (plane θ ε (3 * p i + 1)))) := fun i hi => by
    obtain ⟨q₀, q₁, -, -⟩ := plane_about θ ε (p i)
    simp only [hne i hi, add_zero, armLower, armUpper, q₀, q₁, Set.mem_Icc, true_and]
    rw [if_neg (by omega), if_neg (by omega)]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  obtain ⟨q₀, q₁, q₂, q₃⟩ := plane_about θ ε (p a)
  simp only [Set.mem_union, cellBox, arm, Set.mem_ofPred_eq, coord_ofCoord]
  constructor
  · intro h i
    rcases eq_or_ne i a with rfl | hi
    · rcases ha with ha | ha <;> rcases h with h | h <;> have h' := h i <;>
        simp only [armLower, armUpper, hex, ha, Set.mem_Icc] at h' ⊢ <;> norm_num at h' ⊢
      · rw [q₀, q₁] at h'; constructor <;> linarith [h'.1, h'.2]
      · rw [show 3 * p i + 1 + 1 = 3 * p i + 2 by ring, q₁, q₂] at h'
        constructor <;> linarith [h'.1, h'.2]
      · rw [q₀, q₁] at h'; constructor <;> linarith [h'.1, h'.2]
      · rw [show 3 * p i + -1 = 3 * p i - 1 by ring, q₀, q₃] at h'
        constructor <;> linarith [h'.1, h'.2]
    · exact (off i hi).2.2 (h.elim (fun h => h i) fun h => (off i hi).1.1 (h i))
  · intro h
    have ha' := h a
    simp only [armLower, armUpper, hex, Set.mem_Icc] at ha'
    rcases ha with ha | ha <;> rw [ha] at ha' <;> norm_num at ha'
    · rcases le_total (y a - p a) ε with hy | hy
      · refine .inl fun i => ?_
        rcases eq_or_ne i a with rfl | hi
        exacts [⟨by rw [q₀]; linarith [ha'.1], by rw [q₁]; linarith⟩, (off i hi).2.1 (h i)]
      · refine .inr fun i => ?_
        rcases eq_or_ne i a with rfl | hi
        · rw [ha, show 3 * p i + 1 + 1 = 3 * p i + 2 by ring, q₁, q₂]
          exact ⟨by linarith, by linarith [ha'.2]⟩
        · exact (off i hi).1.2 ((off i hi).2.1 (h i))
    · rcases le_total (-ε) (y a - p a) with hy | hy
      · refine .inl fun i => ?_
        rcases eq_or_ne i a with rfl | hi
        exacts [⟨by rw [q₀]; linarith, by rw [q₁]; linarith [ha'.2]⟩, (off i hi).2.1 (h i)]
      · refine .inr fun i => ?_
        rcases eq_or_ne i a with rfl | hi
        · rw [ha, show 3 * p i + -1 + 1 = 3 * p i by ring,
            show 3 * p i + -1 = 3 * p i - 1 by ring, q₀, q₃]
          exact ⟨by linarith [ha'.1], by linarith⟩
        · exact (off i hi).1.2 ((off i hi).2.1 (h i))

/-- A box meets the interior of a union of two other boxes only if it is one of them. -/
theorem eq_or_eq_of_mem_interior (hmono : StrictMono (plane θ ε)) {c c₀ c₁ : GridPoint} {y : E}
    {l u : Fin 3 → ℝ} (hy : y ∈ cellBox θ ε c) (hyo : ∀ i, y i ∈ Set.Ioo (l i) (u i))
    (hsub : ∀ z : E, (∀ i, z i ∈ Set.Ioo (l i) (u i)) → z ∈ cellBox θ ε c₀ ∪ cellBox θ ε c₁) :
    c = c₀ ∨ c = c₁ := by
  have pick : ∀ i, ∃ t, t ∈ Set.Ioo (l i) (u i) ∧
      t ∈ Set.Ioo (plane θ ε (coord c i)) (plane θ ε (coord c i + 1)) := fun i => by
    have hlt := hmono (lt_add_one (coord c i))
    obtain ⟨hl, hu⟩ := hyo i
    obtain ⟨h₁, h₂⟩ := hy i
    obtain ⟨t, ht₁, ht₂⟩ := exists_between (show max (l i) (plane θ ε (coord c i)) <
      min (u i) (plane θ ε (coord c i + 1)) from
        max_lt (lt_min (hl.trans hu) (hl.trans_le h₂)) (lt_min (h₁.trans_lt hu) hlt))
    exact ⟨t, ⟨(le_max_left _ _).trans_lt ht₁, ht₂.trans_le (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans_lt ht₁, ht₂.trans_le (min_le_right _ _)⟩⟩
  choose t ht htc using pick
  have key : ∀ {c'}, (WithLp.toLp 2 t : E) ∈ cellBox θ ε c' → c = c' := fun {c'} h =>
    GridPoint.ext fun i => by
      obtain ⟨h₁, h₂⟩ := h i
      have a₁ := hmono.lt_iff_lt.1 (h₁.trans_lt (htc i).2)
      have a₂ := hmono.lt_iff_lt.1 ((htc i).1.trans_le h₂)
      omega
  exact (hsub (WithLp.toLp 2 t) ht).imp key key

end GridPoint

namespace LatticePolygon

/-- Where the middle plane cuts the `k`-th step, measured from the point where it begins. -/
def cut (L : List (ℤ × ℤ × ℤ)) (θ : ℝ) (k : ℕ) : ℝ :=
  if ∃ i, direction L k i = 1 then θ else 1 - θ

end LatticePolygon

namespace LatticePolygon

/-- The boxes of the cells of the big box hold every point within half a unit of the bound. -/
theorem exists_cellBox_of_abs_le (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {z : E}
    (hz : ∀ i, |z i| ≤ radius L + 1 / 2) : ∃ c ∈ boxCells L, z ∈ cellBox θ ε c := by
  have hmono := plane_strictMono h0 h1 h2
  have pick : ∀ i, ∃ m : ℤ, |m| ≤ 3 * (radius L : ℤ) + 2 ∧
      z i ∈ Set.Icc (plane θ ε m) (plane θ ε (m + 1)) := fun i => by
    have hlo : plane θ ε (-(3 * (radius L : ℤ) + 2)) ≤ z i := by
      rw [show -(3 * (radius L : ℤ) + 2) = 3 * (-(radius L : ℤ) - 1) + 1 by ring,
        (plane_about θ ε _).2.1]
      push_cast
      linarith [(abs_le.1 (hz i)).1]
    have hhi : z i < plane θ ε (3 * (radius L : ℤ) + 3) := by
      rw [show 3 * (radius L : ℤ) + 3 = 3 * ((radius L : ℤ) + 1) by ring, (plane_about θ ε _).1]
      push_cast
      linarith [(abs_le.1 (hz i)).2]
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => plane θ ε m ≤ z i)
      ⟨3 * (radius L : ℤ) + 3, fun m hm => (hmono.le_iff_le.1 (hm.trans hhi.le))⟩ ⟨_, hlo⟩
    have hm₁ := hmax _ hlo
    have hm₂ := hmono.lt_iff_lt.1 (hm.trans_lt hhi)
    refine ⟨m, abs_le.2 ⟨by omega, by omega⟩, hm, le_of_lt (not_le.1 fun hn => ?_)⟩
    have := hmax _ hn
    omega
  choose m hm hzm using pick
  exact ⟨ofCoord m, (mem_boxCells L).2 (by simpa using hm),
    fun i => by simpa using hzm i⟩

end LatticePolygon

namespace IsLatticePolygon

variable (h : IsLatticePolygon L)
include h

/-- A step is a unit step. -/
theorem isUnitStep_direction (k : ℕ) :
    IsUnitStep (coord (point L (k + 1)) - coord (point L k)) := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
  simp only [direction] at hd
  exact ⟨i, by simpa [hd] using (abs_eq zero_le_one).1 hs, fun l hl => by simp [hd, hl]⟩

/-- The data of the tube cut at the middle planes. -/
theorem isTubeData (h0 : 0 < ε) (h1 : 2 * ε < θ) (h2 : θ < 1 - 2 * ε) :
    IsTubeData L.length (fun k => coord (point L k)) ε (cut L θ) where
  three_le := by have := h.four_le; omega
  periodic k := congrArg coord (point_congr L (Nat.add_mod_right k _))
  injOn a ha b hb e :=
    Nat.ModEq.eq_of_lt_of_lt (h.modEq_of_point_eq (coord_injective e)) ha hb
  isUnitStep := h.isUnitStep_direction
  eps_pos := h0
  eps_lt := by linarith
  cut_mem k := by
    unfold LatticePolygon.cut
    split_ifs <;> constructor <;> linarith
  cut_periodic k := by
    have e : direction L (k + L.length) = direction L k := funext fun i => by
      rw [direction, direction, point_congr L (Nat.add_mod_right k L.length),
        show k + L.length + 1 = k + 1 + L.length by omega,
        point_congr L (Nat.add_mod_right (k + 1) L.length)]
    simp only [LatticePolygon.cut, e]

/-- The two arms at the point `k + 1` are the boxes of three cells of the tube. -/
theorem arms_eq (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) (k : ℕ) :
    arm ε (cut L θ (k + 1)) (coord (point L (k + 1)))
        (coord (point L (k + 2)) - coord (point L (k + 1))) =
      cellBox θ ε (tubeCell L (3 * k + 3)) ∪ cellBox θ ε (tubeCell L (3 * k + 4)) ∧
    arm ε (1 - cut L θ k) (coord (point L (k + 1)))
        (coord (point L k) - coord (point L (k + 1))) =
      cellBox θ ε (tubeCell L (3 * k + 3)) ∪ cellBox θ ε (tubeCell L (3 * k + 2)) := by
  have e₀ : tubeCell L (3 * k + 3) = ofCoord fun i => 3 * coord (point L (k + 1)) i :=
    GridPoint.ext fun i => by
      rw [coord_tubeCell, show (3 * k + 3) / 3 = k + 1 by omega,
        show (3 * k + 3) % 3 = 0 by omega]
      simp
  have hback : IsUnitStep (coord (point L k) - coord (point L (k + 1))) := by
    obtain ⟨a, ha, hne⟩ := h.isUnitStep_direction k
    simp only [Pi.sub_apply] at ha hne
    exact ⟨a, by simp only [Pi.sub_apply]; omega,
      fun i hi => by simp only [Pi.sub_apply]; have := hne i hi; omega⟩
  constructor
  · rw [e₀, show tubeCell L (3 * k + 4) = ofCoord fun i => 3 * coord (point L (k + 1)) i +
        (coord (point L (k + 2)) - coord (point L (k + 1))) i from GridPoint.ext fun i => by
      rw [coord_tubeCell, direction, show (3 * k + 4) / 3 = k + 1 by omega,
        show (3 * k + 4) % 3 = 1 by omega]
      simp, cellBox_union_cellBox h0 h1 h2 _ (h.isUnitStep_direction (k + 1))]
    rfl
  · rw [e₀, show tubeCell L (3 * k + 2) = ofCoord fun i => 3 * coord (point L (k + 1)) i +
        (coord (point L k) - coord (point L (k + 1))) i from GridPoint.ext fun i => by
      rw [coord_tubeCell, direction, show (3 * k + 2) / 3 = k by omega,
        show (3 * k + 2) % 3 = 2 by omega]
      simp; ring, cellBox_union_cellBox h0 h1 h2 _ hback]
    congr 1
    obtain ⟨a, ha, hne⟩ := h.isUnitStep_direction k
    simp only [Pi.sub_apply] at ha hne
    unfold LatticePolygon.cut
    have off : ∀ i, i ≠ a → direction L k i = 0 := hne
    have at' : ∀ i, (coord (point L k) - coord (point L (k + 1))) i = -direction L k i :=
      fun i => by
      simp [direction]
    rcases ha with ha | ha
    · rw [if_pos (⟨a, ha⟩ : ∃ i, direction L k i = 1), if_neg]
      rintro ⟨i, hi⟩
      rcases eq_or_ne i a with rfl | hia
      · simp [at', direction, ha] at hi
      · simp [at', off i hia] at hi
    · have pos : ∃ i, (coord (point L k) - coord (point L (k + 1))) i = 1 :=
        ⟨a, by simp [at', direction, ha]⟩
      rw [if_neg, if_pos pos]
      · ring
      rintro ⟨i, hi⟩
      rcases eq_or_ne i a with rfl | hia
      · simp [direction, ha] at hi
      · simp [off i hia] at hi

/-- The boxes of the exterior miss the open arms at every point of the polygon. -/
theorem notMem_openArm (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {c : GridPoint}
    (hc : c ∈ exteriorCells L) {y : E} (hy : y ∈ cellBox θ ε c) (k : ℕ) :
    y ∉ openArm ε (cut L θ (k + 1)) (coord (point L (k + 1)))
        (coord (point L (k + 2)) - coord (point L (k + 1))) ∧
      y ∉ openArm ε (1 - cut L θ k) (coord (point L (k + 1)))
        (coord (point L k) - coord (point L (k + 1))) := by
  have key : ∀ {τ : ℝ} {p d : Fin 3 → ℤ} {a b : ℕ},
      arm ε τ p d = cellBox θ ε (tubeCell L a) ∪ cellBox θ ε (tubeCell L b) →
      y ∉ openArm ε τ p d := by
    intro τ p d a b e ho
    have hT : ∀ m, tubeCell L m ∈ tubeCells L := fun m => tubeCell_mem L h.length_pos
    rcases eq_or_eq_of_mem_interior (plane_strictMono h0 h1 h2) hy
      (l := fun i => p i + armLower ε τ d i) (u := fun i => p i + armUpper ε τ d i)
      (fun i => ⟨by linarith [(ho i).1], by linarith [(ho i).2]⟩)
      (fun z hz => by
        have hz' : z ∈ arm ε τ p d :=
          fun i => ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
        rwa [e] at hz') with e' | e'
    exacts [(Finset.mem_sdiff.1 hc).2 (e' ▸ hT a), (Finset.mem_sdiff.1 hc).2 (e' ▸ hT b)]
  exact ⟨key (h.arms_eq h0 h1 h2 k).1, key (h.arms_eq h0 h1 h2 k).2⟩

/-- Where a box of the exterior meets a box of the tube it lies on the outside of the corner that
holds that cell. -/
theorem cellBox_inter_subset_corner (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {c : GridPoint}
    (hc : c ∈ exteriorCells L) {a k : ℕ} (ha : 3 * k + 2 ≤ a) (ha' : a ≤ 3 * k + 4) :
    cellBox θ ε c ∩ cellBox θ ε (tubeCell L a) ⊆
      corner (fun k => coord (point L k)) ε (cut L θ) k := by
  intro y hy
  obtain ⟨e₁, e₂⟩ := h.arms_eq h0 h1 h2 k
  obtain ⟨o₁, o₂⟩ := h.notMem_openArm h0 h1 h2 hc hy.1 k
  refine ⟨?_, fun ho => ho.elim o₁ o₂⟩
  rcases (by omega : a = 3 * k + 2 ∨ a = 3 * k + 3 ∨ a = 3 * k + 4) with rfl | rfl | rfl
  exacts [.inr (e₂ ▸ .inr hy.2), .inl (e₁ ▸ .inl hy.2), .inl (e₁ ▸ .inr hy.2)]

/-- The meridian section of a step is the common face of its two middle cells. -/
theorem cellBox_inter_eq_meridianSection (h1 : ε < θ) (h2 : θ < 1 - ε) (k : ℕ) :
    cellBox θ ε (tubeCell L (3 * k + 1)) ∩ cellBox θ ε (tubeCell L (3 * k + 2)) =
      meridianSection (fun k => coord (point L k)) ε (cut L θ) k := by
  obtain ⟨a, ha, hne⟩ := h.isUnitStep_direction k
  simp only [Pi.sub_apply] at ha hne
  have hcut : LatticePolygon.cut L θ k =
      if coord (point L (k + 1)) a - coord (point L k) a = 1 then θ else 1 - θ :=
    if_congr ⟨fun ⟨i, hi⟩ => by
      rcases eq_or_ne i a with rfl | hia
      exacts [hi, absurd hi (by rw [direction, hne i hia]; omega)], fun e => ⟨a, e⟩⟩ rfl rfl
  have c₁ : ∀ i, coord (tubeCell L (3 * k + 1)) i =
      3 * coord (point L k) i + (coord (point L (k + 1)) i - coord (point L k) i) := fun i => by
    rw [coord_tubeCell, direction, show (3 * k + 1) / 3 = k by omega,
      show (3 * k + 1) % 3 = 1 by omega]
    simp
  have c₂ : ∀ i, coord (tubeCell L (3 * k + 2)) i =
      3 * coord (point L k) i + 2 * (coord (point L (k + 1)) i - coord (point L k) i) := fun i => by
    rw [coord_tubeCell, direction, show (3 * k + 2) / 3 = k by omega,
      show (3 * k + 2) % 3 = 2 by omega]
    push_cast; ring
  ext y
  simp only [Set.mem_inter_iff, cellBox, meridianSection, stepSection, Set.mem_ofPred_eq,
    Pi.sub_apply, c₁, c₂, hcut, ← forall_and]
  refine forall_congr' fun i => ?_
  obtain ⟨q₀, q₁, q₂, q₃⟩ := plane_about θ ε (coord (point L k) i)
  rcases eq_or_ne i a with rfl | hia
  · rw [if_neg (show coord (point L (k + 1)) i - coord (point L k) i ≠ 0 by omega)]
    rcases ha with ha | ha <;> simp only [ha, Set.mem_Icc, abs_nonpos_iff, sub_eq_zero] <;>
      norm_num
    · rw [show 3 * coord (point L k) i + 1 + 1 = 3 * coord (point L k) i + 2 by ring,
        show 3 * coord (point L k) i + 2 + 1 = 3 * (coord (point L k) i + 1) by ring,
        (plane_about θ ε (coord (point L k) i + 1)).1, q₁, q₂]
      push_cast
      constructor
      · rintro ⟨⟨-, u⟩, v, -⟩; linarith
      · intro u; constructor <;> constructor <;> linarith
    · rw [show 3 * coord (point L k) i + -1 = 3 * coord (point L k) i - 1 by ring,
        show 3 * coord (point L k) i + -2 + 1 = 3 * coord (point L k) i - 1 by ring,
        show 3 * coord (point L k) i + -2 = 3 * (coord (point L k) i - 1) + 1 by ring,
        (plane_about θ ε (coord (point L k) i - 1)).2.1, q₀, q₃]
      push_cast
      constructor
      · rintro ⟨⟨u, -⟩, -, v⟩; linarith
      · intro u; constructor <;> constructor <;> linarith
  · simp only [hne i hia, mul_zero, add_zero, Int.cast_zero, Set.mem_Icc, q₀, q₁, abs_le,
      sub_zero, if_true]
    constructor
    · rintro ⟨⟨u, v⟩, -⟩; constructor <;> linarith
    · rintro ⟨u, v⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end IsLatticePolygon

end Canon
