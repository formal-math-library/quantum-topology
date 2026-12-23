/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.LoneBandNormalForm

/-!
# Simple curves on the disc with crossed and lone bands

From the centre of the disc run a loop through each of the crossed bands, along radii and the outer
side of the band, and a radius to the small circle of each of the lone bands.  These curves are
simple, meet only in the centre, and touch the small circles only where the radii end.

## Main statements

* `Surface.eq_or_ends_of_radii`: loops that follow a line from the end of one radius to the end of
  another one are simple and meet only in the centre.
* `Surface.BandModel.exists_simpleCurves`: the curves on the model.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

/-- A path to the end of a line, along the line, and back from its other end, is on the first half
of the interval the first path, on the third quarter the line and on the last quarter the second
path backwards. -/
theorem trans_trans_symm_cases {X : Type*} [TopologicalSpace X] {y e e' : X} (ρ : Path y e)
    (m : Path e e') (ρ' : Path y e') (s : unitInterval) :
    (∃ u : unitInterval, (s : ℝ) = u / 2 ∧ ρ.trans (m.trans ρ'.symm) s = ρ u) ∨
      (∃ u : unitInterval, u ≠ 1 ∧ (s : ℝ) = 1 - u / 4 ∧ ρ.trans (m.trans ρ'.symm) s = ρ' u) ∨
      ∃ u : unitInterval, u ≠ 0 ∧ (s : ℝ) = (u + 2) / 4 ∧ ρ.trans (m.trans ρ'.symm) s = m u := by
  by_cases h : (s : ℝ) ≤ 1 / 2
  · exact Or.inl ⟨⟨2 * s, unitInterval.mul_pos_mem_iff two_pos |>.2 ⟨s.2.1, h⟩⟩, by simp, by
      rw [Path.trans_apply, dif_pos h]⟩
  refine Or.inr ?_
  have hs := s.2.2
  rw [Path.trans_apply, dif_neg h, Path.trans_apply]
  push Not at h
  split_ifs with h'
  · simp only at h'
    refine Or.inr ⟨⟨4 * s - 2, by linarith, by linarith⟩, fun h0 => ?_, by simp, ?_⟩
    · have := congrArg Subtype.val h0
      simp only [Icc.coe_zero] at this
      linarith
    · exact congrArg m (Subtype.ext (by ring))
  · simp only at h'
    refine Or.inl ⟨⟨4 - 4 * s, by linarith, by linarith⟩, fun h0 => ?_, by simp; ring, ?_⟩
    · have := congrArg Subtype.val h0
      simp only [Icc.coe_one] at this
      linarith
    · exact congrArg ρ' (Subtype.ext (by simp only [unitInterval.coe_symm_eq]; ring))

/-- **Loops along bands and arcs from the centre of a disc** are simple and meet only in the
centre, if the radii and the middle lines of the bands are simple and meet only where they are
joined. -/
theorem eq_or_ends_of_radii {X : Type*} [TopologicalSpace X] {κ ι : Type*} {y : X} {e e' : κ → X}
    {z : ι → X} (ρ : ∀ k, Path y (e k)) (m : ∀ k, Path (e k) (e' k)) (ρ' : ∀ k, Path y (e' k))
    (p : ∀ i, Path y (z i)) {σ : (κ ⊕ κ) ⊕ ι → unitInterval → X}
    (hσ : σ = Sum.elim (Sum.elim (fun k s => ρ k s) fun k s => ρ' k s) fun i s => p i s)
    (hρ : ∀ a b s t, σ a s = σ b t → a = b ∧ s = t ∨ s = 0 ∧ t = 0)
    (hm : ∀ k l s t, m k s = m l t → k = l ∧ s = t)
    (hmρ : ∀ k a s t, m k s = σ a t → s = 0 ∨ s = 1) {τ : κ ⊕ ι → unitInterval → X}
    (hτ : τ = Sum.elim (fun k s => (ρ k).trans ((m k).trans (ρ' k).symm) s) fun i s => p i s)
    (a b : κ ⊕ ι) (s t : unitInterval) (h : τ a s = τ b t) :
    a = b ∧ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  have hmid : ∀ k c u v, u ≠ 0 → m k u = σ c v → c = Sum.inl (Sum.inr k) ∧ v = 1 := by
    intro k c u v hu huv
    obtain rfl := (hmρ k c u v huv).resolve_left hu
    rcases hρ (Sum.inl (Sum.inr k)) c 1 v (by rw [← huv, hσ]; simp) with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1.symm, h2.symm⟩
    · exact absurd h1 one_ne_zero
  -- every point lies on a radius or on a middle line, which tell the curve and the parameter
  let r : (κ ⊕ κ) ⊕ ι → κ ⊕ ι := Sum.map (Sum.elim id id) id
  let f : (κ ⊕ κ) ⊕ ι → ℝ → ℝ :=
    Sum.elim (Sum.elim (fun _ u => u / 2) fun _ u => 1 - u / 4) fun _ u => u
  have hf : ∀ (c : (κ ⊕ κ) ⊕ ι) (s : unitInterval), (s : ℝ) = f c 0 → s = 0 ∨ s = 1 := by
    rintro ((c | c) | c) s hs
    · exact Or.inl (Subtype.ext (by simpa [f] using hs))
    · exact Or.inr (Subtype.ext (by simpa [f] using hs))
    · exact Or.inl (Subtype.ext (by simpa [f] using hs))
  have key : ∀ (a : κ ⊕ ι) (s : unitInterval),
      (∃ (c : (κ ⊕ κ) ⊕ ι) (u : unitInterval), τ a s = σ c u ∧ a = r c ∧ (s : ℝ) = f c u ∧
        ∀ k, c = Sum.inl (Sum.inr k) → u ≠ 1) ∨
      ∃ (k : κ) (u : unitInterval), τ a s = m k u ∧ a = Sum.inl k ∧ u ≠ 0 ∧
        (s : ℝ) = (u + 2) / 4 := by
    subst hσ hτ
    rintro (k | i) s
    · rcases trans_trans_symm_cases (ρ k) (m k) (ρ' k) s with
        ⟨u, hu, h⟩ | ⟨u, h1, hu, h⟩ | ⟨u, h0, hu, h⟩
      · exact Or.inl ⟨Sum.inl (Sum.inl k), u, h, rfl, hu, by simp⟩
      · exact Or.inl ⟨Sum.inl (Sum.inr k), u, h, rfl, hu, fun _ _ => h1⟩
      · exact Or.inr ⟨k, u, h, rfl, h0, hu⟩
    · exact Or.inl ⟨Sum.inr i, s, rfl, rfl, rfl, by simp⟩
  rcases key a s with ⟨c, u, h1, rfl, hs, hc⟩ | ⟨k, u, h1, rfl, hu, hs⟩ <;>
    rcases key b t with ⟨d, v, h2, rfl, ht, hd⟩ | ⟨l, v, h2, rfl, hv, ht⟩
  · rcases hρ c d u v (h1.symm.trans (h.trans h2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, Subtype.ext (hs.trans ht.symm)⟩
    · exact Or.inr ⟨hf c s hs, hf d t ht⟩
  · obtain ⟨h3, h4⟩ := hmid l c v u hv (h2.symm.trans (h.symm.trans h1))
    exact absurd h4 (hc l h3)
  · obtain ⟨h3, h4⟩ := hmid k d u v hu (h1.symm.trans (h.trans h2))
    exact absurd h4 (hd k h3)
  · obtain ⟨rfl, rfl⟩ := hm k l u v (h1.symm.trans (h.trans h2))
    exact Or.inl ⟨rfl, Subtype.ext (hs.trans ht.symm)⟩

namespace BandModel

variable {G : ℕ}

/-- Points of the unit circle less than one turn apart have different angles, counted in steps. -/
theorem eq_of_exp_step_mul_eq (hG : 0 < G) {a b : ℝ} (ha : a ∈ Ico 0 (8 * G : ℝ))
    (hb : b ∈ Ico 0 (8 * G : ℝ)) (h : Circle.exp (step G * a) = Circle.exp (step G * b)) :
    a = b := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  rw [two_pi_eq hG] at hn
  have h1 : a - b = 8 * G * n := mul_left_cancel₀ (step_pos hG).ne' (by linear_combination hn)
  have hG' : (0 : ℝ) < 8 * G := by positivity
  have h2 : |(n : ℝ)| < 1 := by
    have h3 : |8 * G * (n : ℝ)| < 8 * G := by
      rw [← h1, abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [abs_mul, abs_of_pos hG'] at h3
    exact (mul_lt_iff_lt_one_right hG').1 h3
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero, mul_zero] at h1
  exact sub_eq_zero.1 h1

/-- The small circle of a lone handle, as far as it lies on the disc, is the arc from the angle
`8 i + 1` to `8 i + 4`. -/
theorem mem_holeChain8 {i : Fin G} {z : ℂ × ℝ} (h : z ∈ ⋃ d ∈ holeChain8 G i, range d) :
    1 ≤ ‖z.1‖ ∧ ((∃ a ∈ Icc (8 * i + 1 : ℝ) (8 * i + 4),
      z = ((Circle.exp (step G * a) : ℂ), 0)) ∨ z ∈ range (bandH G i)) := by
  have harc : ∀ (k : ℕ) (s : unitInterval), arc G i k s =
      ((Circle.exp (step G * (8 * i + k + s)) : ℂ), 0) := fun k s => by
    show ((Circle.exp _ : ℂ), (0 : ℝ)) = _
    congr 3
    ring
  rw [iUnion_range_holeChain8] at h
  simp only [holeChain, List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
    iUnion_iUnion_eq_left, mem_union] at h
  have key : ∀ (k : ℕ) (s : unitInterval), 1 ≤ k → k ≤ 3 → 1 ≤ ‖(arc G i k s).1‖ ∧
      ((∃ a ∈ Icc (8 * i + 1 : ℝ) (8 * i + 4), arc G i k s = ((Circle.exp (step G * a) : ℂ), 0)) ∨
        arc G i k s ∈ range (bandH G i)) := fun k s hk hk' => by
    rw [harc]
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (k : ℝ) ≤ 3 := by exact_mod_cast hk'
    exact ⟨(Circle.norm_coe _).ge, Or.inl ⟨_, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, rfl⟩⟩
  rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact key 1 s le_rfl (by norm_num)
  · exact key 2 s (by norm_num) (by norm_num)
  · exact key 3 s (by norm_num) le_rfl
  · refine ⟨?_, Or.inr ⟨_, rfl⟩⟩
    show 1 ≤ ‖(bandH G i _).1‖
    rw [norm_bandH_fst]
    linarith [bandHeight_nonneg G (squareLeft s)]

/-- The ends of the outer sides of the bands `H` and `V` are points of the unit circle. -/
theorem outerSide_ends (i : Fin G) :
    bandH G i (1, 0) = ((Circle.exp (step G * (8 * i)) : ℂ), 0) ∧
      bandH G i (1, 1) = ((Circle.exp (step G * (8 * i + 5)) : ℂ), 0) ∧
      bandV G i (1, 0) = ((Circle.exp (step G * (8 * i + 2)) : ℂ), 0) ∧
      bandV G i (1, 1) = ((Circle.exp (step G * (8 * i + 7)) : ℂ), 0) := by
  have h0 : bandHeight G (1, 0) = 0 := by simp [bandHeight]
  have h1 : bandHeight G (1, 1) = 0 := by simp [bandHeight]
  have e0 : ∀ m, bandAngle G m (1, 0) = m - 5 / 2 * step G := fun m => by
    simp only [bandAngle, Icc.coe_one, Icc.coe_zero, mul_zero, Real.cos_zero]
    ring
  have e1 : ∀ m, bandAngle G m (1, 1) = m + 5 / 2 * step G := fun m => by
    simp only [bandAngle, Icc.coe_one, mul_one, Real.cos_pi]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (((1 + bandHeight G (1, 0) : ℝ) : ℂ) * Circle.exp (bandAngle G _ (1, 0)), (0 : ℝ)) = _
    rw [h0, e0, add_zero, Complex.ofReal_one, one_mul]
    congr 3
    ring
  · show (((1 + bandHeight G (1, 1) : ℝ) : ℂ) * Circle.exp (bandAngle G _ (1, 1)), (0 : ℝ)) = _
    rw [h1, e1, add_zero, Complex.ofReal_one, one_mul]
    congr 3
    ring
  · show ((Circle.exp (bandAngle G _ (1, 0)) : ℂ), bandHeight G (1, 0)) = _
    rw [h0, e0]
    congr 3
    ring
  · show ((Circle.exp (bandAngle G _ (1, 1)) : ℂ), bandHeight G (1, 1)) = _
    rw [h1, e1]
    congr 3
    ring

/-- **Simple curves on the disc with crossed and lone bands.**  From the centre of the disc run a
loop through the outer side of every crossed band and a radius to the middle `w k` of the arc of
every small circle, in such a way that they meet only in the centre, and the small circles only in
the points `w k`. -/
theorem exists_simpleCurves (g n : ℕ) (w : Fin n → ↥(loneCarrier g n))
    (hw : ∀ k : Fin n, (w k : ℂ × ℝ) =
      ((Circle.exp (step (g + n) * (8 * (g + k) + 5 / 2)) : ℂ), 0)) :
    ∃ (o : ↥(loneCarrier g n)) (e e' : Fin g ⊕ Fin g → ↥(loneCarrier g n))
      (ρ : ∀ k, Path o (e k)) (m : ∀ k, Path (e k) (e' k)) (ρ' : ∀ k, Path o (e' k))
      (p : ∀ k, Path o (w k)), (o : ℂ × ℝ) ∈ range disc ∧
      (∀ k t, (ρ k t : ℂ × ℝ) ∈ range disc) ∧ (∀ k t, (ρ' k t : ℂ × ℝ) ∈ range disc) ∧
      (∀ k t, (p k t : ℂ × ℝ) ∈ range disc) ∧
      (∀ i t, (m (Sum.inl i) t : ℂ × ℝ) = loneBand g n (Sum.inl (Sum.inr i)) (1, t)) ∧
      (∀ i t, (m (Sum.inr i) t : ℂ × ℝ) =
        loneBand g n (Sum.inl (Sum.inl i)) (1, unitInterval.symm t)) ∧
      ∀ τ : (Fin g ⊕ Fin g) ⊕ Fin n → unitInterval → ↥(loneCarrier g n),
        (τ = Sum.elim (fun k s => (ρ k).trans ((m k).trans (ρ' k).symm) s) fun i s => p i s) →
        (∀ a b s t, τ a s = τ b t → a = b ∧ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
        ∀ a s (k : Fin n), (τ a s : ℂ × ℝ) ∈ ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d →
          a.isRight ∧ s = 1 := by
  -- the radii
  have hrad : ∀ x ∈ range disc, ∀ s : unitInterval, (s : ℝ) • x ∈ range disc := fun x hx s => by
    have := convex_range_disc.smul_mem_of_zero_mem ⟨⟨0, by simp⟩, rfl⟩ hx s.2
    exact this
  let o : ↥(loneCarrier g n) := ⟨0, Or.inl ⟨⟨0, by simp⟩, rfl⟩⟩
  let R : ∀ {x : ↥(loneCarrier g n)}, (x : ℂ × ℝ) ∈ range disc → Path o x := fun {x} hx =>
    { toFun := fun s => ⟨(s : ℝ) • (x : ℂ × ℝ), Or.inl (hrad x hx s)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [o])
      target' := Subtype.ext (by simp) }
  -- the lines along the bands
  let v : Fin g ⊕ Fin g → C(unitInterval, unitInterval) :=
    Sum.elim (fun _ => .id _) fun _ => ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hv : ∀ k, Injective (v k) := by
    rintro (k | k)
    · exact injective_id
    · exact fun a b (h : unitInterval.symm a = unitInterval.symm b) => by
        rw [← unitInterval.symm_symm a, h, unitInterval.symm_symm]
  have hv01 : ∀ k t, v k t = 0 ∨ v k t = 1 → t = 0 ∨ t = 1 := by
    rintro (k | k) t
    · exact id
    · show unitInterval.symm t = 0 ∨ unitInterval.symm t = 1 → _
      rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one]
      exact Or.symm
  let L : Fin g ⊕ Fin g → unitInterval → ↥(loneCarrier g n) := fun k t =>
    ⟨loneBand g n (Sum.inl k.swap) (1, v k t), Or.inr (mem_iUnion.2 ⟨_, _, rfl⟩)⟩
  have hLc : ∀ k, Continuous (L k) := fun k => by fun_prop
  let m : ∀ k, Path (L k 0) (L k 1) := fun k => ⟨⟨L k, hLc k⟩, rfl, rfl⟩
  -- twice the angles, in steps, of the ends of the radii
  let A : ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) ⊕ Fin n → ℕ :=
    Sum.elim (Sum.elim (Sum.elim (fun i => 16 * i) fun i => 16 * i + 14)
      (Sum.elim (fun i => 16 * i + 10) fun i => 16 * i + 4)) fun k => 16 * (g + k) + 5
  have hA : Injective A := by
    rintro (((i | i) | (i | i)) | i) (((j | j) | (j | j)) | j) h <;>
      simp only [A, Sum.elim_inl, Sum.elim_inr] at h <;>
      first | omega | rw [show i = j from Fin.ext (by omega)]
  have hAlt : ∀ c, A c < 16 * (g + n) := by
    rintro (((i | i) | (i | i)) | i) <;> simp only [A, Sum.elim_inl, Sum.elim_inr] <;> omega
  have hAinl : ∀ c, A (Sum.inl c) < 16 * g := by
    rintro ((i | i) | (i | i)) <;> simp only [A, Sum.elim_inl, Sum.elim_inr] <;> omega
  let E : ℝ → ℂ × ℝ := fun a => ((Circle.exp (step (g + n) * a) : ℂ), 0)
  have hE : ∀ a, E a ∈ range disc := fun a =>
    ⟨⟨Circle.exp (step (g + n) * a), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, rfl⟩
  have hL0 : ∀ k, (L k 0 : ℂ × ℝ) = E ((A (Sum.inl (Sum.inl k)) : ℝ) / 2) := by
    rintro (i | i)
    · show bandH (g + n) (Fin.castAdd n i) (1, 0) = _
      rw [(outerSide_ends _).1]
      simp only [E, A, Sum.elim_inl, Fin.val_castAdd]
      congr 3
      push_cast
      ring
    · show bandV (g + n) (Fin.castAdd n i) (1, unitInterval.symm 0) = _
      rw [unitInterval.symm_zero, (outerSide_ends _).2.2.2]
      simp only [E, A, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd]
      congr 3
      push_cast
      ring
  have hL1 : ∀ k, (L k 1 : ℂ × ℝ) = E ((A (Sum.inl (Sum.inr k)) : ℝ) / 2) := by
    rintro (i | i)
    · show bandH (g + n) (Fin.castAdd n i) (1, 1) = _
      rw [(outerSide_ends _).2.1]
      simp only [E, A, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd]
      congr 3
      push_cast
      ring
    · show bandV (g + n) (Fin.castAdd n i) (1, unitInterval.symm 1) = _
      rw [unitInterval.symm_one, (outerSide_ends _).2.2.1]
      simp only [E, A, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd]
      congr 3
      push_cast
      ring
  have hw' : ∀ k, (w k : ℂ × ℝ) = E ((A (Sum.inr k) : ℝ) / 2) := fun k => by
    rw [hw]
    simp only [E, A, Sum.elim_inr]
    congr 3
    push_cast
    ring
  have hd0 : ∀ k, (L k 0 : ℂ × ℝ) ∈ range disc := fun k => hL0 k ▸ hE _
  have hd1 : ∀ k, (L k 1 : ℂ × ℝ) ∈ range disc := fun k => hL1 k ▸ hE _
  have hdw : ∀ k, (w k : ℂ × ℝ) ∈ range disc := fun k => hw' k ▸ hE _
  refine ⟨o, fun k => L k 0, fun k => L k 1, fun k => R (hd0 k), m, fun k => R (hd1 k),
    fun k => R (hdw k), ⟨⟨0, by simp⟩, rfl⟩, fun k => hrad _ (hd0 k), fun k => hrad _ (hd1 k),
    fun k => hrad _ (hdw k), fun i t => rfl, fun i t => rfl, fun τ hτ => ?_⟩
  let σ : ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) ⊕ Fin n → unitInterval → ↥(loneCarrier g n) :=
    Sum.elim (Sum.elim (fun k s => R (hd0 k) s) fun k s => R (hd1 k) s) fun i s => R (hdw i) s
  have hσ : ∀ c s, (σ c s : ℂ × ℝ) = (s : ℝ) • E ((A c : ℝ) / 2) := by
    rintro ((k | k) | k) s
    · exact congrArg (fun x : ℂ × ℝ => (s : ℝ) • x) (hL0 k)
    · exact congrArg (fun x : ℂ × ℝ => (s : ℝ) • x) (hL1 k)
    · exact congrArg (fun x : ℂ × ℝ => (s : ℝ) • x) (hw' k)
  have hnorm : ∀ c (s : unitInterval), ‖(σ c s : ℂ × ℝ).1‖ = s := fun c s => by
    rw [hσ, Prod.smul_fst, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg s.2.1]
  have hσd : ∀ c s, (σ c s : ℂ × ℝ) ∈ range disc := fun c s => hσ c s ▸ hrad _ (hE _) s
  -- a line along a band meets the disc in its ends only
  have hmd : ∀ k t, (L k t : ℂ × ℝ) ∈ range disc → t = 0 ∨ t = 1 := fun k t ht => by
    have h1 : (L k t : ℂ × ℝ) ∈ range (loneBand g n (Sum.inl k.swap)) ∩ range disc :=
      ⟨⟨_, rfl⟩, ht⟩
    rw [range_loneBand_inter_range_disc] at h1
    obtain ⟨q, hq, hqt⟩ := h1
    rw [injective_loneBand g n _ hqt] at hq
    exact hv01 k t hq
  -- it does not meet the small circles
  have hmc : ∀ k t (j : Fin n), (L k t : ℂ × ℝ) ∉
      ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g j), range d := fun k t j ht => by
    rcases (mem_holeChain8 ht).2 with ⟨a, ha, hat⟩ | h1
    · rw [Fin.val_natAdd, Nat.cast_add] at ha
      have key : ∀ c, (L k t : ℂ × ℝ) ≠ E ((A (Sum.inl c) : ℝ) / 2) := fun c hc => by
        have h1 : (A (Sum.inl c) : ℝ) < 16 * g := by exact_mod_cast hAinl c
        have h2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
        have h0 : (0 : ℝ) ≤ A (Sum.inl c) := Nat.cast_nonneg _
        have h3 := eq_of_exp_step_mul_eq (Nat.add_pos_right g j.pos)
          ⟨by positivity, by push_cast; linarith⟩
          ⟨by linarith [ha.1], by push_cast; linarith [ha.2]⟩
          (Circle.ext (congrArg Prod.fst (hc.symm.trans hat)))
        linarith [ha.1]
      rcases hmd k t (hat ▸ hE a) with rfl | rfl
      exacts [key _ (hL0 k), key _ (hL1 k)]
    · exact disjoint_left.1 (disjoint_range_loneBand g n (x := Sum.inl k.swap) (y := Sum.inr j)
        (by simp)) ⟨_, rfl⟩ h1
  refine ⟨eq_or_ends_of_radii (fun k => R (hd0 k)) m (fun k => R (hd1 k)) (fun k => R (hdw k))
    (σ := σ) rfl (fun a b s t h => ?_) (fun k l s t h => ?_)
    (fun k a s t h => hmd k s (h.symm ▸ hσd a t : (m k s : ℂ × ℝ) ∈ range disc)) hτ,
    fun a s k h => ?_⟩
  · have h1 : s = t := Subtype.ext (by rw [← hnorm a s, ← hnorm b t, h])
    subst h1
    rcases eq_or_ne s 0 with h0 | h0
    · exact Or.inr ⟨h0, h0⟩
    have h2 : (s : ℝ) • E ((A a : ℝ) / 2) = (s : ℝ) • E ((A b : ℝ) / 2) := by rw [← hσ, ← hσ, h]
    have h3 := smul_right_injective _ (fun h => h0 (Subtype.ext h) : (s : ℝ) ≠ 0) h2
    have hI : ∀ c, (A c : ℝ) / 2 ∈ Ico (0 : ℝ) (8 * (g + n : ℕ)) := fun c => by
      have : (A c : ℝ) < 16 * (g + n : ℕ) := by exact_mod_cast hAlt c
      exact ⟨by positivity, by linarith⟩
    have hG : 0 < g + n := by
      have := hAlt a
      omega
    have h4 := eq_of_exp_step_mul_eq hG (hI a) (hI b) (Circle.ext (congrArg Prod.fst h3))
    exact Or.inl ⟨hA (by exact_mod_cast (div_left_inj' two_ne_zero).1 h4), rfl⟩
  · have h1 : loneBand g n (Sum.inl k.swap) (1, v k s) = loneBand g n (Sum.inl l.swap) (1, v l t) :=
      congrArg Subtype.val h
    by_cases hkl : k = l
    · subst hkl
      exact ⟨rfl, hv k (congrArg Prod.snd (injective_loneBand g n _ h1))⟩
    · exact absurd h1 (fun h1 => disjoint_left.1 (disjoint_range_loneBand g n
        fun h2 => hkl (Sum.swap_leftInverse.injective (Sum.inl_injective h2))) ⟨_, h1⟩ ⟨_, rfl⟩)
  · have hone : ∀ c (u : unitInterval), (σ c u : ℂ × ℝ) ∈
        ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d → u = 1 := fun c u hu =>
      Subtype.ext (le_antisymm u.2.2 ((mem_holeChain8 hu).1.trans (hnorm c u).le))
    subst hτ
    rcases a with x | x
    · exfalso
      rcases trans_trans_symm_cases (R (hd0 x)) (m x) (R (hd1 x)) s with
        ⟨u, -, hu⟩ | ⟨u, -, -, hu⟩ | ⟨u, -, -, hu⟩
      · have h1 : (R (hd0 x) u : ℂ × ℝ) ∈ ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d :=
          hu ▸ h
        rw [hone (Sum.inl (Sum.inl x)) u h1, Path.target] at h1
        exact hmc x 0 k h1
      · have h1 : (R (hd1 x) u : ℂ × ℝ) ∈ ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d :=
          hu ▸ h
        rw [hone (Sum.inl (Sum.inr x)) u h1, Path.target] at h1
        exact hmc x 1 k h1
      · have h1 : (m x u : ℂ × ℝ) ∈ ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d := hu ▸ h
        exact hmc x u k h1
    · exact ⟨rfl, hone (Sum.inr x) s h⟩

end BandModel

end Surface
