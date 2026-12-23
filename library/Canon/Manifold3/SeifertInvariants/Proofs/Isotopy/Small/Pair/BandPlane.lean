/-
The plane less two adjacent holes repeated along a lattice, cut along the ellipses about them.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.RowLoop
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair

/-!
# Two adjacent holes and their ellipses

When the two marked squares of a lattice are side by side, a translation moves them to the first
two squares of the first row.  The ellipses about the two holes and their translates are disjoint;
inside one, each half less its hole is connected, and the points of an open upright strip outside
all of them are joined to each other.

## Main definitions

* `Manifold3.SeifertIsotopy.bandData`: the lattice with the holes in the first two squares.
* `Manifold3.SeifertIsotopy.bandInner`, `Manifold3.SeifertIsotopy.bandOuter`: inside and outside
  the ellipses.

## Main results

* `Manifold3.SeifertIsotopy.exists_band_normal_position`
* `Manifold3.SeifertIsotopy.isPreconnected_bandHalf`
* `Manifold3.SeifertIsotopy.isPreconnected_bandStrip`
-/

open Set Function Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- An integral vector as a real one. -/
abbrev intShift (v : ℤ × ℤ) : ℝ × ℝ :=
  ((v.1 : ℝ), (v.2 : ℝ))

theorem sub_intShift_zero (z : ℝ × ℝ) : z - intShift 0 = z := by
  ext <;> simp [intShift]

/-- A lattice with the holes in the first two squares of the first row. -/
abbrev bandData (Λ : AddSubgroup (ℤ × ℤ)) : GridData where
  lattice := Λ
  fst := (0, 0)
  snd := (1, 0)

/-- Adjacent holes are moved to the first two squares of the first row by a translation. -/
theorem exists_band_normal_position {M : Type*} [TopologicalSpace M] {L F c₁ c₂ : Set M}
    {g : GridData} {Ψ : ℝ × ℝ → M} (hΨ : GridPosition L F c₁ c₂ g Ψ) (hs : g.IsSideBySide) :
    ∃ Λ Φ, GridPosition L F c₁ c₂ (bandData Λ) Φ := by
  obtain ⟨v, hv, hvv⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a : ℤ × ℤ, ∀ z : ℝ × ℝ,
      z ∈ (bandData g.lattice).holes ↔ z + intShift a ∈ g.holes := by
    have hC : ∀ p q : ℤ × ℤ, squareCentre (p + q) = squareCentre p + intShift q := fun p q => by
      ext <;> simp [squareCentre, intShift] <;> ring
    have key : ∀ a b w, w ∈ g.lattice → b = a + (1, 0) + w → ∀ z : ℝ × ℝ,
        z ∈ (bandData g.lattice).holes ↔
          ∃ u ∈ g.lattice, z + intShift a = squareCentre (a + u) ∨
            z + intShift a = squareCentre (b + u) := by
      have h00 : ((0, 0) : ℤ × ℤ) = 0 := rfl
      rintro a b w hw rfl z
      constructor
      · rintro ⟨u, hu, rfl | rfl⟩
        · exact ⟨u, hu, Or.inl (by rw [← hC]; congr 1; simp only [h00]; abel)⟩
        · exact ⟨u - w, g.lattice.sub_mem hu hw, Or.inr (by rw [← hC]; congr 1; abel)⟩
      · rintro ⟨u, hu, h | h⟩
        · refine ⟨u, hu, Or.inl (add_right_cancel (b := intShift a) ?_)⟩
          rw [h, ← hC]; congr 1; simp only [h00]; abel
        · refine ⟨u + w, g.lattice.add_mem hu hw, Or.inr (add_right_cancel (b := intShift a) ?_)⟩
          rw [h, ← hC]; congr 1; abel
    rcases hvv with h | h
    · refine ⟨g.fst, fun z => ?_⟩
      rw [key g.fst g.snd (-v) (g.lattice.neg_mem hv) (by rw [← h]; abel) z]
      rfl
    · refine ⟨g.snd, fun z => ?_⟩
      rw [key g.snd g.fst (-v) (g.lattice.neg_mem hv) (by rw [← h]; abel) z]
      simp only [GridData.holes, mem_ofPred_eq, or_comm]
  set t := intShift a
  have himg : ∀ s : Set (ℝ × ℝ), (fun z => Ψ (z + t)) '' s = Ψ '' ((fun z => z - t) ⁻¹' s) := by
    intro s
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => ⟨z + t, by simpa using hz, e⟩,
      fun ⟨z, hz, e⟩ => ⟨z - t, hz, by simpa using e⟩⟩
  have hpre : (fun z => z - t) ⁻¹' (bandData g.lattice).holesᶜ = g.holesᶜ := by
    ext z
    simp [ha]
  refine ⟨g.lattice, fun z => Ψ (z + t), ⟨fun h => ?_, ?_, ?_, fun z w hz hw => ?_,
    fun U hU hUo => ?_, fun r hr => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · refine hΨ.snd_sub_fst ?_
    have h10 : ((1, 0) : ℤ × ℤ) ∈ g.lattice := by simpa using h
    rcases hvv with e | e
    · rw [show g.snd - g.fst = (1, 0) - v by rw [eq_sub_of_add_eq e]; abel]
      exact g.lattice.sub_mem h10 hv
    · rw [show g.snd - g.fst = v - (1, 0) by rw [eq_sub_of_add_eq e]; abel]
      exact g.lattice.sub_mem hv h10
  · exact hΨ.continuousOn.comp (by fun_prop) fun z hz h => hz ((ha z).2 h)
  · rw [himg, hpre, hΨ.image_eq]
  · rw [hΨ.apply_eq_iff _ _ (fun h => hz ((ha z).2 h)) (fun h => hw ((ha w).2 h))]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    rw [add_right_comm, add_left_inj]
  · rw [himg]
    exact hΨ.isOpen_image _ (fun z hz h => hU hz ((ha _).2 (by simpa using h)))
      (hUo.preimage (by fun_prop))
  · rw [himg]
    convert hΨ.isCompact_image r hr using 2
    ext z
    simp only [mem_preimage, mem_ofPred_eq]
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · simpa using h (x - t) ((ha _).2 (by simpa using hx))
    · rw [← dist_add_right _ _ t, sub_add_cancel]
      exact h _ ((ha x).1 hx)
  · rw [hΨ.preimage_level _ fun h => hz ((ha z).2 h)]
    refine ⟨fun ⟨n, hn⟩ => ⟨n - a.2, ?_⟩, fun ⟨n, hn⟩ => ⟨n + a.2, ?_⟩⟩ <;>
      simp [t, intShift] at hn ⊢ <;> linarith
  · rw [hΨ.preimage_upright _ fun h => hz ((ha z).2 h)]
    refine ⟨fun ⟨n, hn⟩ => ⟨n - a.1, ?_⟩, fun ⟨n, hn⟩ => ⟨n + a.1, ?_⟩⟩ <;>
      simp [t, intShift] at hn ⊢ <;> linarith

/-- Every point off the holes is a positive distance from all of them. -/
theorem exists_two_mul_le_dist_holes (g : GridData) {z : ℝ × ℝ} (hz : z ∉ g.holes) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ ∀ h ∈ g.holes, 2 * r ≤ dist z h := by
  set c := squareCentre (⌊z.1⌋, ⌊z.2⌋)
  by_cases hc : c = z
  · refine ⟨1 / 8, by norm_num, le_rfl, fun h hh => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, h = squareCentre k := by
      obtain ⟨v, -, e | e⟩ := hh <;> exact ⟨_, e⟩
    by_contra! hlt
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, squareCentre, abs_lt] at hlt
    refine hz ?_
    have e1 : k.1 = ⌊z.1⌋ := (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
    have e2 : k.2 = ⌊z.2⌋ := (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
    rw [show k = (⌊z.1⌋, ⌊z.2⌋) from Prod.ext e1 e2] at hh
    exact hc ▸ hh
  · have hd : 0 < dist z c := dist_pos.2 (Ne.symm hc)
    refine ⟨min (1 / 8) (dist z c / 2), by positivity, min_le_left _ _, fun h hh => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, h = squareCentre k := by
      obtain ⟨v, -, e | e⟩ := hh <;> exact ⟨_, e⟩
    rcases eq_or_ne k (⌊z.1⌋, ⌊z.2⌋) with rfl | hk
    · linarith [min_le_right (1 / 8 : ℝ) (dist z c / 2)]
    · refine le_trans (show _ ≤ (1 / 4 : ℝ) by
        linarith [min_le_left (1 / 8 : ℝ) (dist z c / 2)]) ?_
      by_contra! hlt
      simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, squareCentre, abs_lt] at hlt
      exact hk (Prod.ext (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
        (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm)

/-- The points off the holes form an open set. -/
theorem isOpen_compl_holes (g : GridData) : IsOpen g.holesᶜ :=
  Metric.isOpen_iff.2 fun z hz => by
    obtain ⟨r, hr, -, hrz⟩ := exists_two_mul_le_dist_holes g hz
    exact ⟨r, hr, fun w hw hwH => by linarith [hrz w hwH, mem_ball'.1 hw]⟩

variable {Λ : AddSubgroup (ℤ × ℤ)}

theorem mem_holes_bandData {z : ℝ × ℝ} :
    z ∈ (bandData Λ).holes ↔ ∃ v ∈ Λ, z = ((v.1 : ℝ) + 1 / 2, (v.2 : ℝ) + 1 / 2) ∨
      z = ((v.1 : ℝ) + 3 / 2, (v.2 : ℝ) + 1 / 2) := by
  have e2 : ∀ v : ℤ × ℤ, squareCentre ((1, 0) + v) = ((v.1 : ℝ) + 3 / 2, (v.2 : ℝ) + 1 / 2) :=
    fun v => by ext <;> simp [squareCentre]; ring
  have e1 : ∀ v : ℤ × ℤ, squareCentre ((0, 0) + v) = ((v.1 : ℝ) + 1 / 2, (v.2 : ℝ) + 1 / 2) :=
    fun v => by ext <;> simp [squareCentre]
  exact exists_congr fun v => and_congr_right fun _ => by rw [e1, e2]

/-- No hole lies on a line of the grid. -/
theorem notMem_holes_of_line {g : GridData} {z : ℝ × ℝ} (k : ℤ) (hk : z.1 = k ∨ z.2 = k) :
    z ∉ g.holes := by
  rintro ⟨v, -, rfl | rfl⟩ <;> rcases hk with h | h <;>
  · simp only [squareCentre] at h
    have := congrArg (fun x : ℝ => 2 * x) h
    rw [mul_add, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at this
    norm_cast at this
    omega

theorem add_intShift_notMem_holes {z : ℝ × ℝ} {v : ℤ × ℤ} (hv : v ∈ Λ)
    (hz : z ∉ (bandData Λ).holes) : z + intShift v ∉ (bandData Λ).holes := fun h => hz <| by
  obtain ⟨w, hw, e | e⟩ := mem_holes_bandData.1 h <;>
    refine mem_holes_bandData.2 ⟨w - v, Λ.sub_mem hw hv, ?_⟩
  · exact Or.inl (by rw [eq_sub_of_add_eq e]; ext <;> simp <;> ring)
  · exact Or.inr (by rw [eq_sub_of_add_eq e]; ext <;> simp <;> ring)

/-- Each hole lies deep inside a translate of the ellipse. -/
theorem exists_bandGauge_lt {z : ℝ × ℝ} (hz : z ∈ (bandData Λ).holes) :
    ∃ v ∈ Λ, bandGauge (z - intShift v) < 1 / 2 := by
  obtain ⟨v, hv, rfl | rfl⟩ := mem_holes_bandData.1 hz <;>
    exact ⟨v, hv, by simp [bandGauge]; norm_num⟩

/-- The translates of the closed ellipse are disjoint. -/
theorem eq_of_bandGauge_le (h10 : ((1, 0) : ℤ × ℤ) ∉ Λ) {z : ℝ × ℝ} {v w : ℤ × ℤ} (hv : v ∈ Λ)
    (hw : w ∈ Λ) (h1 : bandGauge (z - intShift v) ≤ 1) (h2 : bandGauge (z - intShift w) ≤ 1) :
    v = w := by
  have a := abs_le_of_bandGauge_le h1
  have b := abs_le_of_bandGauge_le h2
  simp only [Prod.fst_sub, Prod.snd_sub, intShift, abs_le] at a b
  have e2 : w.2 = v.2 := by
    have h' : |(((w.2 - v.2 : ℤ)) : ℝ)| < 1 := by
      push_cast; rw [abs_lt]; constructor <;> linarith
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h'))
  have e1 : w.1 - v.1 = 0 ∨ w.1 - v.1 = 1 ∨ w.1 - v.1 = -1 := by
    have h' : |(((w.1 - v.1 : ℤ)) : ℝ)| < 2 := by
      push_cast; rw [abs_lt]; constructor <;> linarith
    have h'' : |w.1 - v.1| < 2 := by exact_mod_cast h'
    rw [abs_lt] at h''
    omega
  rcases e1 with h | h | h
  · exact Prod.ext (sub_eq_zero.1 h).symm e2.symm
  · exact absurd (show ((1, 0) : ℤ × ℤ) = w - v by ext <;> simp [h, e2]) fun e =>
      h10 (e ▸ Λ.sub_mem hw hv)
  · exact absurd (show ((1, 0) : ℤ × ℤ) = v - w by ext <;> simp [e2]; omega) fun e =>
      h10 (e ▸ Λ.sub_mem hv hw)

/-- The insides of the ellipses, less the holes. -/
def bandInner (Λ : AddSubgroup (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  {z | ∃ v ∈ Λ, bandGauge (z - intShift v) < 1} \ (bandData Λ).holes

/-- The outside of all the ellipses. -/
def bandOuter (Λ : AddSubgroup (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  {z | ∀ v ∈ Λ, 1 < bandGauge (z - intShift v)}

theorem isOpen_bandInner : IsOpen (bandInner Λ) := by
  have : bandInner Λ =
      (⋃ v ∈ Λ, {z | bandGauge (z - intShift v) < 1}) ∩ (bandData Λ).holesᶜ := by
    ext z; simp [bandInner]
  rw [this]
  exact (isOpen_biUnion fun v _ => isOpen_lt
    (continuous_bandGauge.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_compl_holes _)

theorem isOpen_bandOuter : IsOpen (bandOuter Λ) := isOpen_iff_mem_nhds.2 fun z hz => by
  set N : Set (ℤ × ℤ) := {v | v ∈ Λ ∧ v.1 ∈ Icc (⌊z.1⌋ - 3) (⌊z.1⌋ + 3) ∧
    v.2 ∈ Icc (⌊z.2⌋ - 3) (⌊z.2⌋ + 3)}
  have hN : N.Finite := ((finite_Icc _ _).prod (finite_Icc _ _)).subset fun v hv => hv.2
  have h1 : ∀ᶠ w in 𝓝 z, ∀ v ∈ N, 1 < bandGauge (w - intShift v) :=
    (Filter.eventually_all_finite hN).2 fun v hv =>
      ((continuous_bandGauge.comp (continuous_id.sub continuous_const)).tendsto z).eventually
        (lt_mem_nhds (hz v hv.1))
  filter_upwards [h1, ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 8)] with w hw hb v hv
  by_contra! hle
  have a := abs_le_of_bandGauge_le hle
  simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hb
  simp only [Prod.fst_sub, Prod.snd_sub, intShift, abs_le] at a
  have := Int.floor_le z.1; have := Int.lt_floor_add_one z.1
  have := Int.floor_le z.2; have := Int.lt_floor_add_one z.2
  refine (hw v ⟨hv, ⟨?_, ?_⟩, ?_, ?_⟩).not_ge hle <;> rw [← Int.cast_le (R := ℝ)] <;>
    push_cast <;> linarith

theorem bandOuter_subset_compl_holes : bandOuter Λ ⊆ (bandData Λ).holesᶜ := fun z hz hzH => by
  obtain ⟨v, hv, hlt⟩ := exists_bandGauge_lt hzH
  linarith [hz v hv]

theorem bandInner_subset_compl_holes : bandInner Λ ⊆ (bandData Λ).holesᶜ := fun _ hz => hz.2

/-- The level lines are outside. -/
theorem mem_bandOuter_of_level {z : ℝ × ℝ} (k : ℤ) (hk : z.2 = k) : z ∈ bandOuter Λ := fun v _ => by
  have : (((k - v.2) : ℤ) : ℝ) ≤ 0 ∨ 1 ≤ (((k - v.2) : ℤ) : ℝ) := by
    rcases le_or_gt (k - v.2) 0 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  push_cast at this
  simp only [bandGauge, Prod.fst_sub, Prod.snd_sub, intShift, hk]
  rcases this with h | h <;> nlinarith

/-- A point of the ellipse itself is no hole. -/
theorem notMem_holes_of_bandGauge_eq (h10 : ((1, 0) : ℤ × ℤ) ∉ Λ) {z : ℝ × ℝ}
    (hz : bandGauge z = 1) : z ∉ (bandData Λ).holes := fun hzH => by
  obtain ⟨v, hv, hlt⟩ := exists_bandGauge_lt hzH
  have h0 : v = 0 := eq_of_bandGauge_le h10 (z := z) hv Λ.zero_mem (by linarith)
    (by rw [sub_intShift_zero]; exact hz.le)
  rw [h0, sub_intShift_zero] at hlt
  linarith

/-- Half the ellipse about the first two squares, less the hole `(c, 1/2)`. -/
def bandHalf (c : ℝ) : Set (ℝ × ℝ) :=
  {z | bandGauge z < 1 ∧ |z.1 - c| < 1 / 2} \ {(c, (1 / 2 : ℝ))}

/-- A half less its hole is connected. -/
theorem isPreconnected_bandHalf {c : ℝ} (hc : c = 1 / 2 ∨ c = 3 / 2) :
    IsPreconnected (bandHalf c) := by
  set S := {z : ℝ × ℝ | bandGauge z < 1 ∧ |z.1 - c| < 1 / 2} with hSdef
  have hS : Convex ℝ S := by
    intro x hx y hy s r hs hr hsr
    obtain rfl : r = 1 - s := by linarith
    simp only [S, mem_ofPred_eq, bandGauge, abs_lt] at hx hy ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · have e1 : s * (4 / 3 * (x.1 - 1)) ^ 2 + (1 - s) * (4 / 3 * (y.1 - 1)) ^ 2 -
          (4 / 3 * (s * x.1 + (1 - s) * y.1 - 1)) ^ 2 =
          16 / 9 * (s * (1 - s) * (x.1 - y.1) ^ 2) := by ring
      have e2 : s * (4 * (x.2 - 1 / 2)) ^ 2 + (1 - s) * (4 * (y.2 - 1 / 2)) ^ 2 -
          (4 * (s * x.2 + (1 - s) * y.2 - 1 / 2)) ^ 2 =
          16 * (s * (1 - s) * (x.2 - y.2) ^ 2) := by ring
      have := mul_nonneg (mul_nonneg hs hr) (sq_nonneg (x.1 - y.1))
      have := mul_nonneg (mul_nonneg hs hr) (sq_nonneg (x.2 - y.2))
      rcases hs.eq_or_lt with rfl | hs'
      · linarith [hy.1]
      · nlinarith [mul_lt_mul_of_pos_left hx.1 hs', mul_le_mul_of_nonneg_left hy.1.le hr]
    · rcases hs.eq_or_lt with rfl | hs'
      · linarith [hy.2.1]
      · nlinarith [hx.2.1, hy.2.1]
    · rcases hs.eq_or_lt with rfl | hs'
      · linarith [hy.2.2]
      · nlinarith [hx.2.2, hy.2.2]
  have hmem : ∀ a b : ℝ, |a| = 1 / 8 → |b| = 1 / 8 → (c + a, 1 / 2 + b) ∈ S := fun a b ha hb => by
    have ha2 : a ^ 2 = 1 / 64 := by rw [← sq_abs, ha]; norm_num
    have hb2 : b ^ 2 = 1 / 64 := by rw [← sq_abs, hb]; norm_num
    simp only [S, mem_ofPred_eq, bandGauge, add_sub_cancel_left, ha]
    refine ⟨?_, by norm_num⟩
    rcases hc with rfl | rfl <;> nlinarith [abs_le.1 ha.le]
  have hp : ∀ {P : Set (ℝ × ℝ)}, Convex ℝ P → IsPreconnected (S ∩ P) := fun hP =>
    (hS.inter hP).isPreconnected
  have hA := hp (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear c)
  have hB := hp (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear (1 / 2))
  have hC := hp (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear c)
  have hD := hp (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (1 / 2))
  have h18 : |(1 / 8 : ℝ)| = 1 / 8 := by norm_num
  have h18' : |(-(1 / 8) : ℝ)| = 1 / 8 := by norm_num
  have hAB := IsPreconnected.union (c + -(1 / 8), (1 / 2 : ℝ) + 1 / 8)
    (mem_inter (hmem _ _ h18' h18) (by simp)) (mem_inter (hmem _ _ h18' h18) (by simp)) hA hB
  have hABC := IsPreconnected.union (c + 1 / 8, (1 / 2 : ℝ) + 1 / 8)
    (Or.inr (mem_inter (hmem _ _ h18 h18) (by simp))) (mem_inter (hmem _ _ h18 h18) (by simp))
    hAB hC
  have hABCD := IsPreconnected.union (c + 1 / 8, (1 / 2 : ℝ) + -(1 / 8))
    (Or.inr (mem_inter (hmem _ _ h18 h18') (by simp))) (mem_inter (hmem _ _ h18 h18') (by simp))
    hABC hD
  convert hABCD using 1
  ext z
  simp only [bandHalf, mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
    LinearMap.fst_apply, LinearMap.snd_apply]
  constructor
  · rintro ⟨hz, hne⟩
    rcases lt_trichotomy z.1 c with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h⟩))
    · rcases lt_trichotomy z.2 (1 / 2) with h' | h' | h'
      · exact Or.inr ⟨hz, h'⟩
      · exact absurd (Prod.ext h h') hne
      · exact Or.inl (Or.inl (Or.inr ⟨hz, h'⟩))
    · exact Or.inl (Or.inr ⟨hz, h⟩)
  · rintro (((⟨hz, h⟩ | ⟨hz, h⟩) | ⟨hz, h⟩) | ⟨hz, h⟩) <;>
      exact ⟨hz, fun e => by rw [e] at h; exact lt_irrefl _ h⟩

/-- A half lies inside the ellipses and contains no hole. -/
theorem bandHalf_subset (h10 : ((1, 0) : ℤ × ℤ) ∉ Λ) {c : ℝ} (hc : c = 1 / 2 ∨ c = 3 / 2) :
    bandHalf c ⊆ bandInner Λ := by
  rintro z ⟨⟨h1, h2⟩, hne⟩
  refine ⟨⟨0, Λ.zero_mem, by rw [sub_intShift_zero]; exact h1⟩, fun hzH => ?_⟩
  obtain ⟨w, hw, e1⟩ := mem_holes_bandData.1 hzH
  have hw0 : w = 0 := eq_of_bandGauge_le h10 (z := z) hw Λ.zero_mem
    (by rcases e1 with rfl | rfl <;> simp [bandGauge] <;> norm_num)
    (by rw [sub_intShift_zero]; exact h1.le)
  subst hw0
  rcases hc with rfl | rfl <;> rcases e1 with rfl | rfl <;>
    solve
      | norm_num [abs_lt] at h2
      | exact hne (by simp)

/-- The points of an upright strip outside the ellipses are connected. -/
theorem isPreconnected_bandStrip (h10 : ((1, 0) : ℤ × ℤ) ∉ Λ) :
    IsPreconnected (bandOuter Λ ∩ {z | z.1 ∈ Ioo (0 : ℝ) 1}) := by
  set S : Set (ℝ × ℝ) := bandOuter Λ ∩ {z | z.1 ∈ Ioo (0 : ℝ) 1}
  have hJ : ∀ {p q}, segment ℝ p q ⊆ S → JoinedIn S p q := fun {p q} h =>
    JoinedIn.of_segment_subset h
  have hrow : ∀ (x y : ℝ) (k : ℤ), x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 →
      JoinedIn S (x, (k : ℝ)) (y, (k : ℝ)) := fun x y k hx hy => hJ <| by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨mem_bandOuter_of_level k (by simp [← add_mul, hab]), ?_⟩
    show (_ : ℝ) ∈ Ioo (0 : ℝ) 1
    simpa using convex_Ioo (0 : ℝ) 1 hx hy ha hb hab
  have hcol : ∀ (x : ℝ) (r : ℤ), x ∈ Ioo (0 : ℝ) 1 →
      (∀ v ∈ Λ, v.2 = r → 3 / 4 < |x - v.1 - 1|) →
      JoinedIn S (x, (r : ℝ)) (x, (r : ℝ) + 1) := fun x r hx hv => hJ <| by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have e1 : a • (x, (r : ℝ)) + b • (x, (r : ℝ) + 1) = (x, (r : ℝ) + b) := by
      obtain rfl : a = 1 - b := by linarith
      ext <;> simp <;> ring
    rw [e1]
    refine ⟨fun v hvΛ => ?_, hx⟩
    simp only [bandGauge, Prod.fst_sub, Prod.snd_sub, intShift]
    rcases lt_trichotomy v.2 r with h | h | h
    · have : (v.2 : ℝ) + 1 ≤ r := by exact_mod_cast h
      nlinarith
    · rcases abs_cases (x - v.1 - 1) with ⟨he', -⟩ | ⟨he', -⟩ <;>
        nlinarith [hv v hvΛ h]
    · have : (r : ℝ) + 1 ≤ v.2 := by exact_mod_cast h
      nlinarith
  have hstep : ∀ k : ℤ, JoinedIn S ((1 / 2 : ℝ), (k : ℝ)) ((1 / 2 : ℝ), ((k + 1 : ℤ) : ℝ)) := by
    intro k
    rw [Int.cast_add, Int.cast_one]
    by_cases h0 : ((0, k) : ℤ × ℤ) ∈ Λ
    · refine (hrow _ (1 / 8) k (by norm_num) (by norm_num)).trans
        ((hcol _ k (by norm_num) fun v hv hvk => ?_).trans ?_)
      · rcases lt_trichotomy v.1 (-1) with h | h | h
        · have : (v.1 : ℝ) + 2 ≤ 0 := by exact_mod_cast (show v.1 + 2 ≤ 0 by omega)
          rw [lt_abs]; left; linarith
        · refine absurd ?_ h10
          convert Λ.sub_mem h0 hv using 1
          ext <;> simp [h, hvk]
        · have : (0 : ℝ) ≤ v.1 := by exact_mod_cast (show (0 : ℤ) ≤ v.1 by omega)
          rw [lt_abs]; right; linarith
      · have := hrow (1 / 8) (1 / 2) (k + 1) (by norm_num) (by norm_num)
        push_cast at this; exact this
    · refine (hrow _ (7 / 8) k (by norm_num) (by norm_num)).trans
        ((hcol _ k (by norm_num) fun v hv hvk => ?_).trans ?_)
      · rcases lt_trichotomy v.1 0 with h | h | h
        · have : (v.1 : ℝ) + 1 ≤ 0 := by exact_mod_cast h
          rw [lt_abs]; left; linarith
        · exact absurd (show ((0, k) : ℤ × ℤ) = v from Prod.ext h.symm hvk.symm)
            fun e1 => h0 (e1 ▸ hv)
        · have : (1 : ℝ) ≤ v.1 := by exact_mod_cast h
          rw [lt_abs]; right; linarith
      · have := hrow (7 / 8) (1 / 2) (k + 1) (by norm_num) (by norm_num)
        push_cast at this; exact this
  have hb : ∀ k : ℤ, JoinedIn S ((1 / 2 : ℝ), (0 : ℝ)) ((1 / 2 : ℝ), (k : ℝ)) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hrow (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)
    | succ i hi => exact hi.trans (hstep i)
    | pred i hi =>
      refine hi.trans ?_
      simpa using (hstep (-(i : ℤ) - 1)).symm
  have hbase : ((1 / 2 : ℝ), (0 : ℝ)) ∈ S :=
    ⟨mem_bandOuter_of_level 0 (by simp), by norm_num⟩
  refine (IsPathConnected.isConnected ⟨_, hbase, fun {z} hz => ?_⟩).isPreconnected
  obtain ⟨k, hk⟩ : ∃ k : ℤ, segment ℝ (z.1, (k : ℝ)) z ⊆ S := by
    obtain ⟨hzF, hz01⟩ := hz
    have hfl := Int.floor_le z.2
    have hfl' := Int.lt_floor_add_one z.2
    set r := ⌊z.2⌋
    -- the edge of the row of `z` on its side of the middle
    refine ⟨if z.2 ≤ r + 1 / 2 then r else r + 1, ?_⟩
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : a = 1 - b := by linarith
    refine ⟨fun v hv => ?_, ?_⟩
    · have h1 := hzF v hv
      simp only [bandGauge, Prod.fst_sub, Prod.snd_sub, intShift, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 ⊢
      rw [show (1 - b) * z.1 + b * z.1 = z.1 by ring]
      have hb1 : b ≤ 1 := by linarith
      -- the height moves away from the middle of its row
      have hmove : ∀ y : ℝ, |z.2 - v.2 - 1 / 2| ≤ |y - v.2 - 1 / 2| →
          1 < (4 / 3 * (z.1 - v.1 - 1)) ^ 2 + (4 * (y - v.2 - 1 / 2)) ^ 2 := fun y hy => by
        have := sq_le_sq.2 hy
        nlinarith
      rcases lt_trichotomy v.2 r with h | h | h
      · have : (v.2 : ℝ) + 1 ≤ r := by exact_mod_cast h
        have key : ∀ k : ℝ, (r : ℝ) ≤ k →
            1 / 2 ≤ (1 - b) * k + b * z.2 - v.2 - 1 / 2 := fun k hk => by
          nlinarith [mul_le_mul_of_nonneg_left hk ha, mul_le_mul_of_nonneg_left hfl hb]
        split_ifs <;> push_cast
        · nlinarith [key r le_rfl, sq_nonneg (4 / 3 * (z.1 - v.1 - 1))]
        · nlinarith [key (r + 1) (by linarith), sq_nonneg (4 / 3 * (z.1 - v.1 - 1))]
      · refine hmove _ ?_
        rw [h]
        split_ifs with hle <;> push_cast
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]
          nlinarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
          nlinarith
      · have : (r : ℝ) + 1 ≤ v.2 := by exact_mod_cast h
        have key : ∀ k : ℝ, k ≤ r + 1 →
            (1 - b) * k + b * z.2 - v.2 - 1 / 2 ≤ -1 / 2 := fun k hk => by
          nlinarith [mul_le_mul_of_nonneg_left hk ha, mul_le_mul_of_nonneg_left hfl'.le hb]
        split_ifs <;> push_cast
        · nlinarith [key r (by linarith), sq_nonneg (4 / 3 * (z.1 - v.1 - 1))]
        · nlinarith [key (r + 1) le_rfl, sq_nonneg (4 / 3 * (z.1 - v.1 - 1))]
    · show _ ∈ Ioo (0 : ℝ) 1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [show (1 - b) * z.1 + b * z.1 = z.1 by ring]
      exact hz01
  exact (hb k).trans ((hrow _ _ k (by norm_num) hz.2).trans (hJ hk))

end Manifold3.SeifertIsotopy

end
