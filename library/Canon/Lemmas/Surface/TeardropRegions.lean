import Canon.Lemmas.Surface.TeardropTrack
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The regions of the track with a loop

The complement of `TeardropTrack.carrier` consists of a region above the track, one below it and the
inside of the loop.  Their doubles are the plane without three, two and two points.

## Main result

* `TeardropTrack.eulerCharacteristic_component_neg`: every double has negative Euler characteristic.
-/

open Filter Set Topology Real

noncomputable section

namespace TeardropTrack

open AxisTrack BranchTrack Surface.TrackDouble

/-! ### The two outer regions -/

/-- The map of the plane that straightens the boundary of an outer region to the axis. -/
def corner (σ : ℝ) (q : Plane) : Plane :=
  !₂[q 0 - 4 + (q 1 - σ * bulge (q 0)), min (4 - q 0) (q 1 - σ * bulge (q 0))]

/-- The inverse of `corner`. -/
def uncorner (σ : ℝ) (q : Plane) : Plane :=
  !₂[4 - q 1 + min (q 0) 0, q 1 + max (q 0) 0 + σ * bulge (4 - q 1 + min (q 0) 0)]

theorem continuous_corner (σ : ℝ) : Continuous (corner σ) := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous
  have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
  have hb : Continuous fun q : Plane => q 1 - σ * bulge (q 0) :=
    h1.sub (continuous_const.mul (continuous_bulge.comp h0))
  exact continuous_vec₂ ((h0.sub continuous_const).add hb) ((continuous_const.sub h0).min hb)

theorem continuous_uncorner (σ : ℝ) : Continuous (uncorner σ) := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous
  have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
  have ha : Continuous fun q : Plane => 4 - q 1 + min (q 0) 0 :=
    (continuous_const.sub h1).add (h0.min continuous_const)
  exact continuous_vec₂ ha ((h1.add (h0.max continuous_const)).add
    (continuous_const.mul (continuous_bulge.comp ha)))

theorem uncorner_corner (σ : ℝ) (q : Plane) : uncorner σ (corner σ q) = q := by
  have h : 4 - (corner σ q) 1 + min ((corner σ q) 0) 0 = q 0 := by
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases le_total (4 - q 0) (q 1 - σ * bulge (q 0)) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]; ring
    · rw [min_eq_right h, min_eq_left (by linarith)]; ring
  ext i
  fin_cases i
  · exact h
  · show (corner σ q) 1 + max ((corner σ q) 0) 0 +
      σ * bulge (4 - (corner σ q) 1 + min ((corner σ q) 0) 0) = q 1
    rw [h]
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases le_total (4 - q 0) (q 1 - σ * bulge (q 0)) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem corner_uncorner (σ : ℝ) (q : Plane) : corner σ (uncorner σ q) = q := by
  have h1 : (uncorner σ q) 1 - σ * bulge ((uncorner σ q) 0) = q 1 + max (q 0) 0 :=
    add_sub_cancel_right _ _
  have h0 : (uncorner σ q) 0 = 4 - q 1 + min (q 0) 0 := rfl
  ext i
  fin_cases i
  · show (uncorner σ q) 0 - 4 + ((uncorner σ q) 1 - σ * bulge ((uncorner σ q) 0)) = q 0
    rw [h1, h0]
    linarith [min_add_max (q 0) 0]
  · show min (4 - (uncorner σ q) 0) ((uncorner σ q) 1 - σ * bulge ((uncorner σ q) 0)) = q 1
    rw [h1, h0]
    rcases le_total (q 0) 0 with h | h
    · rw [min_eq_left h, max_eq_right h, min_eq_right (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_left h, min_eq_left (by linarith)]; ring

/-- The two regions outside the loop: above it and to the left of the upward tail (`σ = 1`), and
below it or to the right of this tail (`σ = -1`). -/
def outer (σ : ℝ) : Set space := {x | 0 < σ * (corner σ x) 1}

theorem mem_outer_one {x : space} :
    x ∈ outer 1 ↔ (x : Plane) 0 < 4 ∧ bulge ((x : Plane) 0) < (x : Plane) 1 := by
  show 0 < 1 * min (4 - (x : Plane) 0) ((x : Plane) 1 - 1 * bulge ((x : Plane) 0)) ↔ _
  rw [one_mul, one_mul, lt_min_iff, sub_pos, sub_pos]

theorem mem_outer_neg {x : space} :
    x ∈ outer (-1) ↔ 4 < (x : Plane) 0 ∨ (x : Plane) 1 < -bulge ((x : Plane) 0) := by
  show 0 < -1 * min (4 - (x : Plane) 0) ((x : Plane) 1 - -1 * bulge ((x : Plane) 0)) ↔ _
  rw [neg_one_mul, neg_one_mul, neg_pos, min_lt_iff, sub_neg, sub_neg]

theorem mem_carrier_iff_corner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : space}
    (hx : 0 ≤ σ * (corner σ x) 1) : x ∈ carrier ↔ (corner σ x) 1 = 0 := by
  have hb := bulge_nonneg ((x : Plane) 0)
  have hc : (corner σ x) 1 =
    min (4 - (x : Plane) 0) ((x : Plane) 1 - σ * bulge ((x : Plane) 0)) := rfl
  constructor
  · rintro (⟨h4, h⟩ | ⟨h4, h⟩)
    · rcases hσ with rfl | rfl
      · rw [hc, one_mul] at hx
        rw [hc]
        have h1 := (le_min_iff.1 hx).2
        rw [one_mul] at h1 ⊢
        rw [← h, abs_of_nonneg (by linarith), sub_self, min_eq_right (by linarith)]
      · rw [hc] at hx ⊢
        refine le_antisymm (by linarith) (le_min (by linarith) ?_)
        rw [← h]; linarith [neg_abs_le ((x : Plane) 1)]
    · rw [hc, h4, bulge_of_le le_rfl, mul_zero, sub_zero, sub_self, min_eq_left h]
  · intro h
    rw [hc] at h
    rcases le_total (4 - (x : Plane) 0) ((x : Plane) 1 - σ * bulge ((x : Plane) 0)) with h' | h'
    · rw [min_eq_left h'] at h
      have h4 : (x : Plane) 0 = 4 := by linarith
      rw [h, h4, bulge_of_le le_rfl, mul_zero, sub_zero] at h'
      exact Or.inr ⟨h4, h'⟩
    · rw [min_eq_right h'] at h
      refine Or.inl ⟨by linarith, ?_⟩
      have h1 : (x : Plane) 1 = σ * bulge ((x : Plane) 0) := by linarith
      rw [h1, abs_mul, abs_of_nonneg hb]
      rcases hσ with rfl | rfl <;> simp

theorem isOpen_outer (σ : ℝ) : IsOpen (outer σ) :=
  isOpen_lt continuous_const (continuous_const.mul ((EuclideanSpace.proj
    (1 : Fin 2)).continuous.comp ((continuous_corner σ).comp continuous_subtype_val)))

theorem outer_subset_compl {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : outer σ ⊆ carrierᶜ := fun x hx h => by
  have hx' : 0 < σ * (corner σ x) 1 := hx
  rw [(mem_carrier_iff_corner hσ hx'.le).1 h, mul_zero] at hx'
  exact lt_irrefl _ hx'

theorem corner_pt {σ a : ℝ} (ha : a ≤ 0 ∨ a = 4) : corner σ (pt a) = pt (a - 4) := by
  have hb : bulge a = 0 := ha.elim bulge_of_nonpos fun h => bulge_of_le h.ge
  have h4 : a ≤ 4 := by rcases ha with h | h <;> linarith
  ext i; fin_cases i <;> simp [corner, pt, hb, h4]

theorem mem_space_of_corner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : Plane}
    (h : 0 ≤ σ * (corner σ q) 1)
    (h' : (corner σ q) 1 ≠ 0 ∨ ((corner σ q) 0 ≠ -6 ∧ (corner σ q) 0 ≠ -5)) : q ∈ space := by
  rintro ⟨a, ha, rfl⟩
  simp only [removed, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · rw [corner_pt (Or.inl (by norm_num))] at h'
    norm_num [pt] at h'
  · rw [corner_pt (Or.inl (by norm_num))] at h'
    norm_num [pt] at h'
  · have hb : 0 < bulge 1 := by
      rw [bulge, height_of_nonneg zero_le_one]
      exact mul_pos (by norm_num) (sqrt_pos.2 (by norm_num))
    have h1 : σ * min (4 - 1) (0 - σ * bulge 1) < 0 := by
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul, min_lt_iff]; exact Or.inr (by linarith)
      · rw [neg_one_mul, neg_one_mul, neg_lt_zero, lt_min_iff]
        exact ⟨by norm_num, by linarith⟩
    exact absurd h (not_le.2 h1)

theorem isPreconnected_outer {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsPreconnected (outer σ) := by
  refine isPreconnected_of_eq (continuous_uncorner σ) (convex_half (σ := σ)) ?_
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨corner σ x, hx, uncorner_corner σ _⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' : 0 < σ * (corner σ (uncorner σ p)) 1 := by rw [corner_uncorner]; exact hp
    exact ⟨⟨_, mem_space_of_corner hσ hp'.le (Or.inl (right_ne_zero_of_mul hp'.ne'))⟩, hp', rfl⟩

/-- The points of an outer region and of its smooth sides. -/
def shore (σ : ℝ) : Set space := {x | 0 ≤ σ * (corner σ x) 1 ∧ (σ = 1 → x ≠ tip)}

/-- No segment runs from the tip into the upper region, which has a cusp there. -/
theorem not_startsIn_tip (v : Plane) : ¬StartsIn (tip, v) (outer 1) := fun h => by
  have h' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 4 + t * v 0 < 4 ∧ bulge (4 + t * v 0) < t * v 1 := by
    filter_upwards [h, eventually_mem tip v, self_mem_nhdsWithin] with t ht hm h0
    rw [coe_ray tip v t hm, mem_outer_one] at ht
    simpa [tip, pt] using And.intro h0 ht
  obtain ⟨t, h0, h1, -⟩ := h'.exists
  have hv : v 0 < 0 := by nlinarith
  have hc1 : Continuous fun t : ℝ => t * v 1 ^ 2 + v 0 := by fun_prop
  have hc2 : Continuous fun t : ℝ => 4 + t * v 0 := by fun_prop
  obtain ⟨t, ⟨h0, h4, hb⟩, h1, h3⟩ := (h'.and
    (((hc1.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hv) |>.and
      (((hc2.tendsto' 0 4 (by simp)).mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (show (1 : ℝ) < 4 by norm_num))))).exists
  rw [bulge, height_of_nonneg (by linarith)] at hb
  have hs : √(4 - (4 + t * v 0)) < t * v 1 :=
    (le_mul_of_one_le_left (sqrt_nonneg _) (by nlinarith)).trans_lt hb
  have hs' := (sqrt_lt' ((sqrt_nonneg _).trans_lt hs)).1 hs
  nlinarith

/-- The half of the model that corresponds to the points of `shore`. -/
def model (σ : ℝ) : Set Plane := {q | q 1 ≠ 0 ∨ (q 0 ≠ -6 ∧ q 0 ≠ -5 ∧ (σ = 1 → q 0 ≠ 0))}

theorem sq_turn {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) : σ * (σ * a) = a := by
  rcases hσ with rfl | rfl <;> ring

/-- An outer region with its smooth sides is a closed half-plane without boundary points. -/
def shoreHomeomorph {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : shore σ ≃ₜ ↥(model σ ∩ {q | 0 ≤ q 1}) where
  toFun x := ⟨turn σ (corner σ x.1), by
    refine ⟨?_, x.2.1⟩
    by_cases h : (corner σ x.1) 1 = 0
    · have hx {a : ℝ} (ha : a ≤ 0 ∨ a = 4) (e : (corner σ x.1) 0 = a - 4) :
          (x.1 : Plane) = pt a := by
        rw [← uncorner_corner σ x.1, ← uncorner_corner σ (pt a), corner_pt ha]
        congr 1
        ext i; fin_cases i <;> simp [pt, e, h]
      refine Or.inr ⟨fun e => x.1.2 ⟨-2, by simp, ?_⟩, fun e => x.1.2 ⟨-1, by simp, ?_⟩,
        fun h1 e => x.2.2 h1 (Subtype.ext ?_)⟩
      · exact (hx (Or.inl (by norm_num)) (e.trans (by norm_num))).symm
      · exact (hx (Or.inl (by norm_num)) (e.trans (by norm_num))).symm
      · exact hx (Or.inr rfl) (e.trans (by norm_num))
    · exact Or.inl (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) h)⟩
  invFun q := ⟨⟨uncorner σ (turn σ q), by
      refine mem_space_of_corner hσ ?_ ?_ <;> rw [corner_uncorner]
      · exact q.2.2.trans (sq_turn hσ _).ge
      · exact q.2.1.imp (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num))
          fun h => ⟨h.1, h.2.1⟩⟩, by
    refine ⟨?_, ?_⟩
    · show 0 ≤ σ * (corner σ (uncorner σ (turn σ q))) 1
      rw [corner_uncorner]
      exact q.2.2.trans (sq_turn hσ _).ge
    · rintro rfl e
      have h := congrArg (fun x : space => corner 1 (x : Plane)) e
      dsimp only at h
      rw [corner_uncorner, show (tip : Plane) = pt 4 from rfl, corner_pt (Or.inr rfl)] at h
      have h0 : q.1 0 = 0 := by simpa [turn, pt] using congrArg (fun q : Plane => q 0) h
      have h1 : q.1 1 = 0 := by simpa [turn, pt] using congrArg (fun q : Plane => q 1) h
      exact q.2.1.elim (fun h => h h1) fun h => h.2.2 rfl h0⟩
  left_inv x := Subtype.ext (Subtype.ext (by
    show uncorner σ (turn σ (turn σ (corner σ x.1))) = x.1
    rw [turn_turn hσ, uncorner_corner]))
  right_inv q := Subtype.ext (by
    show turn σ (corner σ (uncorner σ (turn σ q.1))) = q.1
    rw [corner_uncorner, turn_turn hσ])
  continuous_toFun := by exact (continuous_turn.comp ((continuous_corner σ).comp
    (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by exact (((continuous_uncorner σ).comp
    (continuous_turn.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem exists_startsIn_outer {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : space} (hx : x ∈ shore σ) :
    ∃ v, StartsIn (x, v) (outer σ) ∧ (x ∈ outer σ ∨ x ∈ carrier ∧ IsTransverse carrier x v) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  rcases hx.1.lt_or_eq with h | h
  · exact ⟨0, (tendsto_ray_nhds (x, 0)).eventually ((isOpen_outer σ).mem_nhds h), Or.inl h⟩
  have hc : (corner σ x) 1 = 0 := (mul_eq_zero.1 h.symm).resolve_left hσ0
  have hxc := (mem_carrier_iff_corner hσ hx.1).2 hc
  have hc' : min (4 - (x : Plane) 0) ((x : Plane) 1 - σ * bulge ((x : Plane) 0)) = 0 := hc
  by_cases h4 : (x : Plane) 0 = 4
  · refine ⟨!₂[-σ, 0], startsIn_of_forall ?_, Or.inr ⟨hxc, isTransverse_of_mem hxc (fun e => hσ0 ?_)
      (by rw [if_pos h4]; simp)⟩⟩
    · rcases hσ with rfl | rfl
      · have h1 : 0 < (x : Plane) 1 := by
          have h1 : 0 ≤ (x : Plane) 1 := by
            rw [h4, bulge_of_le le_rfl, mul_zero, sub_zero] at hc'
            exact hc'.ge.trans (min_le_right _ _)
          refine lt_of_le_of_ne h1 fun e => hx.2 rfl (Subtype.ext ?_)
          ext i; fin_cases i <;> simp [tip, pt, h4, ← e]
        have hb : Tendsto (fun t : ℝ => bulge (4 - t)) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_bulge.comp (continuous_const.sub continuous_id)).tendsto' 0 0
            (by simp [bulge_of_le])).mono_left nhdsWithin_le_nhds
        filter_upwards [hb.eventually (gt_mem_nhds h1), self_mem_nhdsWithin] with t ht h0 y hy
        have h0' : (0 : ℝ) < t := h0
        rw [mem_outer_one, hy]
        simpa [h4, h0', ← sub_eq_add_neg] using ht
      · filter_upwards [self_mem_nhdsWithin] with t h0 y hy
        have h0' : (0 : ℝ) < t := h0
        rw [mem_outer_neg, hy]
        exact Or.inl (by simp [h4, h0'])
    · simpa using congrArg (fun q : Plane => q 0) e
  · refine ⟨!₂[0, σ], startsIn_of_forall ?_, Or.inr ⟨hxc, isTransverse_of_mem hxc (fun e => hσ0 ?_)
      (by rw [if_neg h4]; simp)⟩⟩
    · have h4' : 0 < 4 - (x : Plane) 0 :=
        lt_of_le_of_ne (hc'.ge.trans (min_le_left _ _)) fun e => h4 (by linarith)
      have h1 : (x : Plane) 1 - σ * bulge ((x : Plane) 0) = 0 := by
        rcases min_choice (4 - (x : Plane) 0) ((x : Plane) 1 - σ * bulge ((x : Plane) 0)) with e | e
        · rw [e] at hc'; exact absurd hc' h4'.ne'
        · rwa [e] at hc'
      filter_upwards [self_mem_nhdsWithin] with t h0 y hy
      have h0' : (0 : ℝ) < t := h0
      rcases hσ with rfl | rfl
      · rw [mem_outer_one, hy]
        simp
        constructor <;> linarith
      · rw [mem_outer_neg, hy]
        refine Or.inr ?_
        simp
        linarith
    · simpa using congrArg (fun q : Plane => q 1) e

theorem eulerCharacteristic_outer_neg {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    AlgebraicTopology.eulerCharacteristic (Double carrier (outer σ)) < 0 := by
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorphOfModel
    (τ := carrier) (R := outer σ) (Y := shore σ)
    (fun x _ W hW => exists_isPreconnected_inter (Φ := corner σ) (Ψ := uncorner σ) isOpen_univ
      (continuous_corner σ).continuousOn (continuous_uncorner σ) (convex_half (σ := σ))
      (fun q _ => uncorner_corner σ q) (fun q _ => corner_uncorner σ q) (fun _ _ => Iff.rfl)
      trivial hW)
    (fun p => ⟨mem_closed_of_startsIn (R := outer σ) (Y := {x | 0 ≤ σ * (corner σ x) 1})
      (isClosed_le continuous_const (continuous_const.mul ((EuclideanSpace.proj
        (1 : Fin 2)).continuous.comp ((continuous_corner σ).comp continuous_subtype_val))))
      (fun y (hy : 0 < σ * (corner σ y) 1) => hy.le) p.2.1, fun h e => not_startsIn_tip p.1.2 (by
        rw [← h, ← e]; exact p.2.1)⟩)
    (fun x => exists_startsIn_outer hσ x.2)
    (T := model σ) (fun q h => Or.inl h) (shoreHomeomorph hσ) (fun x => by
      rw [mem_carrier_iff_corner hσ x.2.1]
      show _ ↔ σ * (corner σ x.1) 1 = 0
      rw [mul_eq_zero, or_iff_right (by rcases hσ with rfl | rfl <;> norm_num)]))]
  rcases hσ with rfl | rfl
  · rw [eulerCharacteristic_thricePunctured (a := -6) (b := -5) (c := 0) (by norm_num) (by norm_num)
      fun q => by simp [model]]
    norm_num
  · rw [eulerCharacteristic_twicePunctured (a := -6) (b := -5) (by norm_num)
      fun q => by norm_num [model]]
    norm_num

/-! ### The inner region -/

theorem abs_lt_bulge_iff {q : Plane} (h : 0 < q 0) :
    |q 1| < bulge (q 0) ↔ param q ^ 2 < 4 - q 0 := by
  have hp : q 1 = param q * q 0 ^ 2 := by rw [param]; field_simp
  have h2 : 0 < q 0 ^ 2 := by positivity
  rw [bulge, height_of_nonneg h.le, ← sq_abs (param q), ← lt_sqrt (abs_nonneg _)]
  nth_rewrite 1 [hp]
  rw [abs_mul, abs_of_pos h2, mul_comm]
  exact mul_lt_mul_iff_right₀ h2

theorem sq_param_le {q : Plane} (h : 0 < q 0) (h4 : q 0 ≤ 4) (hq : |q 1| ≤ bulge (q 0)) :
    param q ^ 2 ≤ 4 - q 0 := by
  rcases hq.lt_or_eq with hq | hq
  · exact ((abs_lt_bulge_iff h).1 hq).le
  · have := (loop_param_eq_iff h).1 ((abs_eq_bulge_iff h).1 ⟨h4, hq⟩)
    linarith

/-- The region inside the loop. -/
def inner : Set space := {x | 0 < (x : Plane) 0 ∧ param x ^ 2 < 4 - (x : Plane) 0}

/-- The points inside the loop and on its smooth side. -/
def basin : Set space := {x | 0 < (x : Plane) 0 ∧ param x ^ 2 ≤ 4 - (x : Plane) 0}

/-- The map that opens the inside of the loop to a half-plane. -/
def unroll (q : Plane) : Plane := !₂[param q / q 0, (4 - q 0 - param q ^ 2) / q 0]

/-- The first coordinate of the inverse of `unroll`. -/
def width (q : Plane) : ℝ := 8 / (1 + q 1 + √((1 + q 1) ^ 2 + 16 * q 0 ^ 2))

/-- The inverse of `unroll`. -/
def roll (q : Plane) : Plane := !₂[width q, q 0 * width q ^ 3]

theorem width_pos {q : Plane} (h : 0 ≤ q 1) : 0 < width q := by
  have := sqrt_nonneg ((1 + q 1) ^ 2 + 16 * q 0 ^ 2)
  exact div_pos (by norm_num) (by linarith)

theorem roll_unroll {q : Plane} (h : 0 < q 0) : roll (unroll q) = q := by
  have hs : √((1 + (unroll q) 1) ^ 2 + 16 * (unroll q) 0 ^ 2) = (4 + param q ^ 2) / q 0 := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    simp [unroll]; field_simp; ring
  have hw : width (unroll q) = q 0 := by
    rw [width, hs]
    simp [unroll]; field_simp; ring
  ext i
  fin_cases i
  · exact hw
  · show (unroll q) 0 * width (unroll q) ^ 3 = q 1
    rw [hw]; simp [unroll, param]; field_simp

theorem width_eq {q : Plane} (h : 0 ≤ q 1) :
    q 0 ^ 2 * width q ^ 2 + (1 + q 1) * width q = 4 := by
  have hs := sq_sqrt (show 0 ≤ (1 + q 1) ^ 2 + 16 * q 0 ^ 2 by positivity)
  have h0 := sqrt_nonneg ((1 + q 1) ^ 2 + 16 * q 0 ^ 2)
  rw [width]
  generalize √((1 + q 1) ^ 2 + 16 * q 0 ^ 2) = s at hs h0 ⊢
  have hd : 1 + q 1 + s ≠ 0 := by linarith
  field_simp
  linarith

theorem param_roll {q : Plane} (h : 0 ≤ q 1) : param (roll q) = q 0 * width q := by
  have := width_pos h
  simp [param, roll]; field_simp

theorem unroll_roll {q : Plane} (h : 0 ≤ q 1) : unroll (roll q) = q := by
  have hw := width_pos h
  have he := width_eq h
  have h0 : (roll q) 0 = width q := rfl
  ext i
  fin_cases i
  · show param (roll q) / (roll q) 0 = q 0
    rw [param_roll h, h0]; field_simp
  · show (4 - (roll q) 0 - param (roll q) ^ 2) / (roll q) 0 = q 1
    rw [param_roll h, h0]; field_simp; linarith

theorem continuousOn_unroll : ContinuousOn unroll {q | 0 < q 0} := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous.continuousOn (s := {q | 0 < q 0})
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact continuousOn_param.div h0 fun q hq => ne_of_gt hq
  · exact ((continuousOn_const.sub h0).sub (continuousOn_param.pow 2)).div h0
      fun q hq => ne_of_gt hq

theorem continuousOn_roll : ContinuousOn roll {q | 0 ≤ q 1} := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous
  have h1 : Continuous fun q : Plane => 1 + q 1 :=
    continuous_const.add (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
  have hw : ContinuousOn width {q | 0 ≤ q 1} := by
    refine continuousOn_const.div (h1.add ((h1.pow 2).add
      (continuous_const.mul (h0.pow 2))).sqrt).continuousOn fun q (hq : 0 ≤ q 1) => ne_of_gt ?_
    have := sqrt_nonneg ((1 + q 1) ^ 2 + 16 * q 0 ^ 2)
    show 0 < 1 + q 1 + √((1 + q 1) ^ 2 + 16 * q 0 ^ 2)
    linarith
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact hw
  · exact h0.continuousOn.mul (hw.pow 3)

theorem unroll_one : unroll (pt 1) = !₂[0, 3] := by
  ext i; fin_cases i <;> norm_num [unroll, pt, param]

theorem roll_mem {q : Plane} (h : 0 ≤ q 1) (h3 : q ≠ !₂[0, 3]) : roll q ∈ space := by
  have hw := width_pos h
  refine mem_space_of_height ?_
  by_cases h1 : (roll q) 1 = 0
  · refine Or.inr ⟨(lt_trans (by norm_num) hw).ne', (lt_trans (by norm_num) hw).ne', fun e => h3 ?_⟩
    rw [← unroll_roll h]
    have e' : roll q = pt 1 := by ext i; fin_cases i <;> simp [pt, e, h1]
    rw [e', unroll_one]
  · exact Or.inl h1

theorem param_sq_roll {q : Plane} (h : 0 ≤ q 1) :
    4 - (roll q) 0 - param (roll q) ^ 2 = q 1 * width q := by
  rw [param_roll h]
  show 4 - width q - _ = _
  linarith [width_eq h]

theorem isOpen_inner : IsOpen inner := by
  have h : IsOpen ({q : Plane | 0 < q 0} ∩ (fun q => 4 - q 0 - param q ^ 2) ⁻¹' Ioi 0) :=
    ((continuous_const.sub (EuclideanSpace.proj (0 : Fin 2)).continuous).continuousOn.sub
      (continuousOn_param.pow 2)).isOpen_inter_preimage (isOpen_pos 0) isOpen_Ioi
  convert h.preimage continuous_subtype_val using 1
  ext x
  exact and_congr_right fun _ => sub_pos.symm

theorem isPreconnected_inner : IsPreconnected inner := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  let f : Plane → Plane := fun q => roll !₂[q 0, exp (q 1)]
  have hf : Continuous f := continuousOn_roll.comp_continuous
    (continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
      (continuous_exp.comp (EuclideanSpace.proj (1 : Fin 2)).continuous))
    fun q => (exp_pos _).le
  have h := ((isConnected_compl_singleton_of_one_lt_rank
    (by simp [← Module.finrank_eq_rank])
    (!₂[0, log 3] : Plane)).isPreconnected).image f hf.continuousOn
  convert h using 1
  ext q
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    have hb : 0 < (unroll x) 1 := div_pos (by linarith) h0
    refine ⟨!₂[(unroll x) 0, log ((unroll x) 1)], fun e => x.2 ⟨1, by simp, ?_⟩, ?_⟩
    · have e0 : (unroll x) 0 = 0 := by simpa using congrArg (fun q : Plane => q 0) e
      have e1 : (unroll x) 1 = 3 := log_injOn_pos hb (show (0 : ℝ) < 3 by norm_num)
        (by simpa using congrArg (fun q : Plane => q 1) e)
      rw [← roll_unroll h0, ← roll_unroll (q := pt 1) (by norm_num [pt]), unroll_one]
      congr 1
      ext i; fin_cases i <;> simp [e0, e1]
    · show roll !₂[(unroll x) 0, exp (log ((unroll x) 1))] = x
      rw [exp_log hb]
      refine Eq.trans (congrArg roll ?_) (roll_unroll h0)
      ext i; fin_cases i <;> rfl
  · rintro ⟨p, hp, rfl⟩
    have hb : 0 ≤ (!₂[p 0, exp (p 1)] : Plane) 1 := (exp_pos _).le
    refine ⟨⟨f p, roll_mem hb fun e => hp ?_⟩, ⟨width_pos hb, ?_⟩, rfl⟩
    · have e1 : exp (p 1) = 3 := by simpa using congrArg (fun q : Plane => q 1) e
      have e0 : p 0 = 0 := by simpa using congrArg (fun q : Plane => q 0) e
      refine mem_singleton_iff.2 ?_
      ext i; fin_cases i <;> simp [e0, ← e1]
    · have := param_sq_roll hb
      have h' := mul_pos (exp_pos (p 1)) (width_pos hb)
      show param (f p) ^ 2 < 4 - (f p) 0
      exact sub_pos.1 (h'.trans_eq this.symm)

theorem convex_epigraph : Convex ℝ {p : Plane | p 0 ^ 2 < p 1} := by
  intro p hp q hq a b ha hb hab
  have hp' : p 0 ^ 2 < p 1 := hp
  have hq' : q 0 ^ 2 < q 1 := hq
  show (a * p 0 + b * q 0) ^ 2 < a * p 1 + b * q 1
  obtain rfl : b = 1 - a := by linarith
  have h1 : 0 < a * (p 1 - p 0 ^ 2) + (1 - a) * (q 1 - q 0 ^ 2) := by
    rcases ha.eq_or_lt with rfl | ha
    · linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (sub_pos.2 hp'))
        (mul_nonneg hb (sub_pos.2 hq').le)
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 0 - q 0))]

theorem exists_isPreconnected_inner {x : space} (hx : 0 < (x : Plane) 0) {W : Set space}
    (hW : W ∈ 𝓝 x) : ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ inner) := by
  refine exists_isPreconnected_inter (O := {q | 0 < q 0}) (Φ := fun q => !₂[param q, 4 - q 0])
    (Ψ := fun p => !₂[4 - p 1, (4 - p 1) ^ 2 * p 0]) (isOpen_pos 0) ?_ ?_ convex_epigraph
    (fun q (hq : 0 < q 0) => ?_) (fun p (hp : 0 < 4 - p 1) => ?_) (fun y hy => ?_) hx hW
  · exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      exacts [continuousOn_param, (continuous_const.sub
        (EuclideanSpace.proj (0 : Fin 2)).continuous).continuousOn])
  · have h1 : Continuous fun p : Plane => 4 - p 1 :=
      continuous_const.sub (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact continuous_vec₂ h1 ((h1.pow 2).mul (EuclideanSpace.proj (0 : Fin 2)).continuous)
  · ext i; fin_cases i <;> simp [param]; field_simp
  · ext i; fin_cases i <;> simp [param]; field_simp
  · exact and_iff_right hy

theorem mem_carrier_of_nonpos {x : space} (h : (x : Plane) 0 ≤ 0) (h1 : (x : Plane) 1 = 0) :
    x ∈ carrier := Or.inl ⟨by linarith, by rw [h1, abs_zero, bulge_of_nonpos h]⟩

/-- No vector that crosses the track runs from the origin into the loop, which has a cusp there. -/
theorem not_startsIn_origin {v : Plane} (h : StartsIn (origin, v) inner)
    (hv : IsTransverse carrier origin v) : False := by
  have h' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 0 < t * v 0 ∧ |t * v 1| < bulge (t * v 0) := by
    filter_upwards [h, eventually_mem origin v, self_mem_nhdsWithin] with t ht hm h0
    rw [coe_ray origin v t hm] at ht
    have h1 := (abs_lt_bulge_iff ht.1).2 ht.2
    simpa [origin, pt] using And.intro h0 (And.intro ht.1 h1)
  obtain ⟨t, h0, ht, -⟩ := h'.exists
  have hv0 : 0 < v 0 := (mul_pos_iff_of_pos_left h0).1 ht
  have hv1 : v 1 = 0 := by
    by_contra hne
    have hc : Continuous fun t : ℝ => t * (2 * v 0 ^ 2) - |v 1| := by fun_prop
    obtain ⟨t, ⟨h0, ht, hb⟩, h1⟩ := (h'.and (((hc.tendsto' 0 (-|v 1|) (by simp)).mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (neg_neg_of_pos (abs_pos.2 hne))))).exists
    have hs : √(4 - t * v 0) ≤ 2 := (sqrt_le_left (by norm_num)).2 (by linarith)
    rw [bulge, height_of_nonneg ht.le, abs_mul, abs_of_pos h0] at hb
    have h2 : t * |v 1| < t * (t * (2 * v 0 ^ 2)) := by
      refine hb.trans_le ?_
      nlinarith [pow_pos ht 2]
    linarith [lt_of_mul_lt_mul_left h2 h0.le]
  obtain ⟨ε, hε, hav⟩ := hv
  obtain ⟨t, ht0, htε, htv⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t * v 0 < 1 :=
    ⟨min (ε / 2) (1 / (2 * v 0)), by positivity, (min_le_left _ _).trans_lt (half_lt_self hε), by
      calc _ ≤ 1 / (2 * v 0) * v 0 := mul_le_mul_of_nonneg_right (min_le_right _ _) hv0.le
        _ < 1 := by field_simp; norm_num⟩
  have hx0 : ((origin : Plane) + -t • v) 0 = -(t * v 0) := by simp [origin, pt]
  have hx1 : ((origin : Plane) + -t • v) 1 = 0 := by simp [origin, pt, hv1]
  have hpos := mul_pos ht0 hv0
  have hm : (origin : Plane) + -t • v ∈ space :=
    mem_space_of_height (Or.inr (by rw [hx0]; exact ⟨by linarith, by linarith, by linarith⟩))
  refine hav (-t) (neg_ne_zero.2 ht0.ne') (by rwa [abs_neg, abs_of_pos ht0]) v (by simpa) ?_
  rw [coe_ray origin v (-t) hm]
  exact mem_carrier_of_nonpos (by show ((origin : Plane) + -t • v) 0 ≤ 0; rw [hx0]; linarith) hx1

theorem mem_carrier_iff_basin {x : space} (hx : x ∈ basin) : x ∈ carrier ↔ (unroll x) 1 = 0 := by
  have h0 := hx.1
  have h1 : (unroll x) 1 = 0 ↔ (x : Plane) 0 = 4 - param x ^ 2 := by
    rw [show (unroll x) 1 = (4 - (x : Plane) 0 - param x ^ 2) / (x : Plane) 0 from rfl,
      div_eq_zero_iff, or_iff_left h0.ne']
    constructor <;> intro h <;> linarith
  rw [h1, ← loop_param_eq_iff h0, ← abs_eq_bulge_iff h0]
  refine ⟨fun h => h.elim id fun ⟨h4, _⟩ => ⟨h4.le, ?_⟩, Or.inl⟩
  have hp : param x ^ 2 ≤ 0 := by have := hx.2; rw [h4] at this; linarith
  have hp0 : (x : Plane) 1 / (x : Plane) 0 ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm hp (sq_nonneg _))
  rw [h4, bulge_of_le le_rfl, abs_eq_zero]
  exact (div_eq_zero_iff.1 hp0).resolve_right (by positivity)

theorem exists_startsIn_inner {x : space} (hx : x ∈ basin) :
    ∃ v, StartsIn (x, v) inner ∧ (x ∈ inner ∨ x ∈ carrier ∧ IsTransverse carrier x v) := by
  rcases hx.2.lt_or_eq with h | h
  · exact ⟨0, (tendsto_ray_nhds (x, 0)).eventually (isOpen_inner.mem_nhds ⟨hx.1, h⟩),
      Or.inl ⟨hx.1, h⟩⟩
  have h0 : 0 < (x : Plane) 0 := hx.1
  have hxl := (abs_eq_bulge_iff h0).2 ((loop_param_eq_iff h0).2 (by linarith))
  have hxc : x ∈ carrier := Or.inl hxl
  by_cases h4 : (x : Plane) 0 = 4
  · have h1 : (x : Plane) 1 = 0 := by simpa [h4, bulge_of_le] using hxl.2
    refine ⟨!₂[-1, 0], startsIn_of_forall ?_, Or.inr ⟨hxc, isTransverse_of_mem hxc (fun e => ?_)
      (by rw [if_pos h4]; simp)⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 by norm_num)] with t ht y hy
      have hy0 : (y : Plane) 0 = 4 - t := by rw [hy]; simp [h4, sub_eq_add_neg]
      have hy1 : (y : Plane) 1 = 0 := by rw [hy]; simp [h1]
      refine ⟨by rw [hy0]; linarith [ht.2], ?_⟩
      rw [param, hy1, hy0, zero_div]
      linarith [ht.1]
    · simpa using congrArg (fun q : Plane => q 0) e
  · have h1 : (x : Plane) 1 ≠ 0 := fun e => h4 (by
      have hp : param x = 0 := by rw [param, e, zero_div]
      rw [hp] at h; linarith)
    refine ⟨!₂[0, -(x : Plane) 1], startsIn_of_forall ?_, Or.inr ⟨hxc, isTransverse_of_mem hxc
      (fun e => h1 ?_) (by rw [if_neg h4]; simp)⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht y hy
      have hy0 : (y : Plane) 0 = (x : Plane) 0 := by rw [hy]; simp
      have hy1 : (y : Plane) 1 = (1 - t) * (x : Plane) 1 := by rw [hy]; simp; ring
      have hp : 0 < param x ^ 2 := sq_pos_iff.2 (div_ne_zero h1 (by positivity))
      refine ⟨hy0 ▸ h0, ?_⟩
      rw [param, hy1, hy0, mul_div_assoc, mul_pow, ← h]
      exact mul_lt_of_lt_one_left hp (by nlinarith [ht.1, ht.2])
    · simpa using congrArg (fun q : Plane => q 1) e

/-- The inside of the loop with its smooth side is a closed half-plane without an inner point. -/
def basinHomeomorph :
    basin ≃ₜ ↥({q : Plane | q ≠ !₂[0, 3] ∧ q ≠ !₂[0, -3]} ∩ {q | 0 ≤ q 1}) where
  toFun x := ⟨unroll x.1, by
    have h : 0 ≤ (unroll x.1) 1 := div_nonneg (by linarith [x.2.2]) x.2.1.le
    refine ⟨⟨fun e => x.1.2 ⟨1, by simp, ?_⟩, fun e => ?_⟩, h⟩
    · rw [← roll_unroll x.2.1, e, ← unroll_one, roll_unroll (by norm_num [pt])]
    · norm_num [e] at h⟩
  invFun q := ⟨⟨roll q, roll_mem q.2.2 q.2.1.1⟩, width_pos q.2.2, by
    have h := mul_nonneg q.2.2 (width_pos q.2.2).le
    rw [← param_sq_roll q.2.2] at h
    exact sub_nonneg.1 h⟩
  left_inv x := Subtype.ext (Subtype.ext (roll_unroll x.2.1))
  right_inv q := Subtype.ext (unroll_roll q.2.2)
  continuous_toFun := by exact (continuousOn_unroll.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2.1).subtype_mk _
  continuous_invFun := by exact ((continuousOn_roll.comp_continuous
    continuous_subtype_val fun q => q.2.2).subtype_mk _).subtype_mk _

/-- The plane with its coordinates exchanged. -/
def exchange (q : Plane) : Plane := !₂[q 1, q 0]

theorem exchange_exchange (q : Plane) : exchange (exchange q) = q := by
  ext i; fin_cases i <;> rfl

theorem continuous_exchange : Continuous exchange :=
  continuous_vec₂ (EuclideanSpace.proj (1 : Fin 2)).continuous
    (EuclideanSpace.proj (0 : Fin 2)).continuous

theorem eulerCharacteristic_inner_neg :
    AlgebraicTopology.eulerCharacteristic (Double carrier inner) < 0 := by
  let T : Set Plane := {q | q ≠ !₂[0, 3] ∧ q ≠ !₂[0, -3]}
  let T' : Set Plane := {q | q 1 ≠ 0 ∨ (q 0 ≠ -3 ∧ q 0 ≠ 3)}
  have hq (q : Plane) (a : ℝ) : q = !₂[0, a] ↔ q 0 = 0 ∧ q 1 = a :=
    ⟨fun h => by simp [h], fun h => by ext i; fin_cases i <;> simp [h]⟩
  have hT (q : Plane) : q ∈ T ↔ exchange q ∈ T' := by
    show q ≠ _ ∧ q ≠ _ ↔ q 0 ≠ 0 ∨ (q 1 ≠ -3 ∧ q 1 ≠ 3)
    rw [ne_eq, ne_eq, hq, hq]
    tauto
  let e : T ≃ₜ T' :=
    { toFun := fun q => ⟨exchange q, (hT q).1 q.2⟩
      invFun := fun q => ⟨exchange q, (hT _).2 (by rw [exchange_exchange]; exact q.2)⟩
      left_inv := fun q => Subtype.ext (exchange_exchange _)
      right_inv := fun q => Subtype.ext (exchange_exchange _)
      continuous_toFun := by exact (continuous_exchange.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by exact (continuous_exchange.comp continuous_subtype_val).subtype_mk _ }
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph ((doubleHomeomorphOfSymmetric
    (τ := carrier) (R := inner) (Y := basin) (T := T)
    (fun x hx W hW => exists_isPreconnected_inner hx.1 hW)
    (fun p => by
      obtain ⟨h0, h4, h1⟩ := mem_closed_of_startsIn (R := inner)
        (Y := {x | 0 ≤ (x : Plane) 0 ∧ (x : Plane) 0 ≤ 4 ∧
          |(x : Plane) 1| ≤ bulge ((x : Plane) 0)})
        ((isClosed_le continuous_const (continuous_coord 0)).inter
          ((isClosed_le (continuous_coord 0) continuous_const).inter
            (isClosed_le (continuous_coord 1).abs (continuous_bulge.comp (continuous_coord 0)))))
        (fun y hy => ⟨hy.1.le, by linarith [hy.2, sq_nonneg (param y)],
          ((abs_lt_bulge_iff hy.1).2 hy.2).le⟩) p.2.1
      rcases h0.eq_or_lt with h0 | h0
      · rw [← h0, bulge_of_nonpos le_rfl] at h1
        have e : p.1.1 = origin := Subtype.ext (by
          ext i; fin_cases i <;> simp [origin, pt, ← h0, abs_nonpos_iff.1 h1])
        obtain ⟨hs, hi | ⟨-, ht⟩⟩ := p.2
        · exact absurd hi.1 h0.symm.not_gt
        · rw [e] at ht
          exact (not_startsIn_origin (by rw [← e]; exact hs) ht).elim
      · exact ⟨h0, sq_param_le h0 h4 h1⟩)
    (fun x => exists_startsIn_inner x.2)
    (fun q h => by
      have hf : (flipDown true q) 1 = -q 1 := by simp [flipDown]
      refine ⟨fun e => h.2 ?_, fun e => h.1 ?_⟩ <;> obtain ⟨e0, e1⟩ := (hq _ _).1 e <;>
        exact (hq _ _).2 ⟨e0, by linarith⟩) basinHomeomorph
    (fun x => mem_carrier_iff_basin x.2)).trans e),
    eulerCharacteristic_twicePunctured (T := T') (a := -3) (b := 3) (by norm_num) fun q => Iff.rfl]
  norm_num

/-! ### The complement -/

theorem compl_subset {x : space} (hx : x ∉ carrier) :
    x ∈ outer 1 ∨ x ∈ outer (-1) ∨ x ∈ inner := by
  rw [mem_outer_one, mem_outer_neg]
  simp only [carrier, mem_ofPred_eq, not_or, not_and, not_le] at hx
  rcases lt_trichotomy ((x : Plane) 0) 4 with h4 | h4 | h4
  · rcases lt_or_gt_of_ne (hx.1 h4.le) with h | h
    · have h0 : 0 < (x : Plane) 0 := by
        by_contra h0
        rw [bulge_of_nonpos (not_lt.1 h0)] at h
        exact (abs_nonneg _).not_gt h
      exact Or.inr (Or.inr ⟨h0, (abs_lt_bulge_iff h0).1 h⟩)
    · rcases lt_abs.1 h with h | h
      · exact Or.inl ⟨h4, h⟩
      · exact Or.inr (Or.inl (Or.inr (by linarith)))
  · exact Or.inr (Or.inl (Or.inr (by rw [h4, bulge_of_le le_rfl, neg_zero]; exact hx.2 h4)))
  · exact Or.inr (Or.inl (Or.inl h4))

theorem disjoint_outer : Disjoint (outer 1) (outer (-1)) := Set.disjoint_left.2 fun x h h' => by
  rw [mem_outer_one] at h
  rw [mem_outer_neg] at h'
  have := bulge_nonneg ((x : Plane) 0)
  rcases h' with h' | h' <;> linarith [h.1, h.2]

theorem disjoint_inner_outer {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Disjoint inner (outer σ) :=
  Set.disjoint_left.2 fun x h h' => by
    have hb := abs_lt.1 ((abs_lt_bulge_iff h.1).2 h.2)
    have h4 : (x : Plane) 0 < 4 := by linarith [h.2, sq_nonneg (param x)]
    rcases hσ with rfl | rfl
    · exact (mem_outer_one.1 h').2.not_gt hb.2
    · exact (mem_outer_neg.1 h').elim h4.not_gt hb.1.not_gt

theorem inner_subset_compl : inner ⊆ carrierᶜ := fun x h hc => by
  have h4 : (x : Plane) 0 < 4 := by linarith [h.2, sq_nonneg (param x)]
  rcases hc with ⟨-, hc⟩ | ⟨hc, -⟩
  · exact ((abs_lt_bulge_iff h.1).2 h.2).ne hc
  · exact h4.ne hc

/-- The double of every component of the complement has negative Euler characteristic. -/
theorem eulerCharacteristic_component_neg {x : space} (hx : x ∉ carrier) :
    AlgebraicTopology.eulerCharacteristic
      (Double carrier (connectedComponentIn carrierᶜ x)) < 0 := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have h2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  rcases compl_subset hx with h | h | h
  · rw [component_eq (K := carrierᶜ) (isOpen_outer 1) ((isOpen_outer (-1)).union isOpen_inner)
      (disjoint_outer.union_right (disjoint_inner_outer h1).symm) (isPreconnected_outer h1)
      (outer_subset_compl h1) (fun y hy => compl_subset hy) h]
    exact eulerCharacteristic_outer_neg h1
  · rw [component_eq (K := carrierᶜ) (isOpen_outer (-1)) ((isOpen_outer 1).union isOpen_inner)
      (disjoint_outer.symm.union_right (disjoint_inner_outer h2).symm) (isPreconnected_outer h2)
      (outer_subset_compl h2) (fun y hy => or_left_comm.1 (compl_subset hy)) h]
    exact eulerCharacteristic_outer_neg h2
  · rw [component_eq (K := carrierᶜ) isOpen_inner ((isOpen_outer 1).union (isOpen_outer (-1)))
      ((disjoint_inner_outer h1).union_right (disjoint_inner_outer h2)) isPreconnected_inner
      inner_subset_compl (fun y hy => (or_assoc.2 (compl_subset hy)).symm) h]
    exact eulerCharacteristic_inner_neg

end TeardropTrack
