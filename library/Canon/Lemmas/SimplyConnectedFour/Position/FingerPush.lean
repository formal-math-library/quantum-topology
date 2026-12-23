/-
A finger does not add loops.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.FingerModel

/-!
# A finger does not add loops

The complement of the pushed planes is the outside of the box with four pieces added, the two
sides of `z = 0` and, near `z = 0`, the two sides of the graph.  Each piece moves along segments
into what is there before, so every loop comes from the outside.

## Main results

* `SimplyConnectedFour.Finger.IsProfile.isPathConnected_sideX`
* `SimplyConnectedFour.Finger.IsProfile.surjective_offBox`
-/

open Set Topology FundamentalGroup

noncomputable section

namespace SimplyConnectedFour.Finger

/-- The side `σ z > 0` of the hyperplane, off the first plane. -/
def sideZ (σ : ℝ) : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ 0 < σ * q.2.re}

/-- The side `σ (x - k) > 0` of the graph near the hyperplane, off the first plane. -/
def sideX (k : ℝ → ℝ → ℝ) (σ : ℝ) : Set (ℂ × ℂ) :=
  {q | q.1 ≠ 0 ∧ |q.2.re| < 1 ∧ 0 < σ * (q.1.re - k q.1.im q.2.im)}

variable {k : ℝ → ℝ → ℝ} {σ : ℝ}

/-- A side of the hyperplane is open. -/
theorem isOpen_sideZ : IsOpen (sideZ σ) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_const ((Complex.continuous_re.comp continuous_snd).const_smul σ))

/-- A side of the graph is open. -/
theorem IsProfile.isOpen_sideX (hk : IsProfile k) : IsOpen (sideX k σ) := by
  have hc : Continuous fun q : ℂ × ℂ => k q.1.im q.2.im :=
    hk.continuous.comp ((Complex.continuous_im.comp continuous_fst).prodMk
      (Complex.continuous_im.comp continuous_snd))
  exact (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul
        ((Complex.continuous_re.comp continuous_fst).sub hc))))

/-- A point at height `z = c` with `|c| = 5` is outside. -/
theorem mem_offBox_of_abs {u : ℂ} (hu : u ≠ 0) {c w : ℝ} (hc : |c| = 5) :
    ((u, ⟨c, w⟩) : ℂ × ℂ) ∈ offBox :=
  ⟨⟨hu, fun h => by simp_all⟩, fun hb => by
    have : |c| ≤ 4 := hb.2.2.1
    linarith⟩

/-- A point far out in the first coordinate is outside. -/
theorem mem_offBox_of_far {x : ℝ} (hx : 50 < |x|) (y z w : ℝ) : pt x y z w ∈ offBox :=
  ⟨⟨fun h => by
      have hre : x = 0 := congrArg Complex.re h
      rw [hre, abs_zero] at hx
      linarith, fun _ (he : x = 1) => by rw [he] at hx; norm_num at hx⟩,
    fun hb => absurd hb.1 (not_le.2 hx)⟩

/-- Between `z` and `5σ` one stays on the side and no nearer to the hyperplane. -/
theorem side_move (hσ : σ = 1 ∨ σ = -1) {z s : ℝ} (hz : 0 < σ * z) (hs : s ∈ uIcc z (5 * σ)) :
    0 < σ * s ∧ (4 < |z| → 4 < |s|) := by
  rw [mem_uIcc] at hs
  rcases hσ with rfl | rfl
  · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;>
    · refine ⟨by linarith, fun h => ?_⟩
      rw [abs_of_pos (by linarith : (0 : ℝ) < z)] at h
      rw [abs_of_pos (by linarith : (0 : ℝ) < s)]
      linarith
  · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;>
    · refine ⟨by linarith, fun h => ?_⟩
      rw [abs_of_neg (by linarith : z < 0)] at h
      rw [abs_of_neg (by linarith : s < 0)]
      linarith

/-- A side of the hyperplane, and the part of it outside, are path connected. -/
theorem isPathConnected_sideZ (hσ : σ = 1 ∨ σ = -1) :
    IsPathConnected (sideZ σ) ∧ IsPathConnected (offBox ∩ sideZ σ) := by
  have h5 : |5 * σ| = 5 := by rcases hσ with rfl | rfl <;> norm_num
  have hpos : 0 < σ * (5 * σ) := by rcases hσ with rfl | rfl <;> norm_num
  have hb : pt (1 / 2) 5 (5 * σ) 5 ∈ offBox ∩ sideZ σ :=
    ⟨mem_offBox_of_abs (by simp [Complex.ext_iff]) h5, by simp [pt, Complex.ext_iff], hpos⟩
  have key : ∀ S : Set (ℂ × ℂ), S ⊆ sideZ σ →
      (∀ u : ℂ, u ≠ 0 → ∀ w : ℝ, ((u, ⟨5 * σ, w⟩) : ℂ × ℂ) ∈ S) →
      (∀ q ∈ S, ∀ s ∈ uIcc q.2.re (5 * σ), setZ q s ∈ S) →
      pt (1 / 2) 5 (5 * σ) 5 ∈ S → IsPathConnected S := by
    refine fun S hS hlev hmove hbS => ⟨_, hbS, fun {q} hq => JoinedIn.symm ?_⟩
    refine (joinedIn_setZ q (5 * σ) (hmove q hq)).trans ?_
    refine (joinedIn_setW (setZ q (5 * σ)) 5 fun s _ => hlev _ (hS hq).1 s).trans ?_
    exact joinedIn_height (fun u hu => hlev u hu 5) (hS hq).1 _ _ (Or.inl (by norm_num))
  refine ⟨key _ subset_rfl (fun u hu w => ⟨hu, hpos⟩)
    (fun q hq s hs => ⟨hq.1, (side_move hσ hq.2 hs).1⟩) hb.2,
    key _ inter_subset_right (fun u hu w => ⟨mem_offBox_of_abs hu h5, hu, hpos⟩)
      (fun q hq s hs => ?_) hb⟩
  obtain ⟨hs0, hs4⟩ := side_move hσ hq.2.2 hs
  refine ⟨⟨⟨hq.1.1.1, fun h => absurd (show s = 0 from h) fun h' => by simp [h'] at hs0⟩,
    fun hb => hq.1.2 ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩⟩, hq.2.1, hs0⟩
  by_contra! hz
  exact absurd hb.2.2.1 (not_le.2 (hs4 hz))

/-- A side of the graph is path connected, also after removing the part of the hyperplane in the
box. -/
theorem IsProfile.isPathConnected_sideX (hk : IsProfile k) (hσ : σ = 1 ∨ σ = -1)
    {S : Set (ℂ × ℂ)} (hS : S ⊆ sideX k σ)
    (hS' : ∀ q ∈ sideX k σ, q.2.re ≠ 0 ∨ q ∉ box → q ∈ S) : IsPathConnected S := by
  have hkb := fun y w => _root_.abs_le.1 (hk.abs_le y w)
  have hfar : ∀ y z w : ℝ, |z| < 1 → pt (100 * σ) y z w ∈ S := fun y z w hz => by
    have hx : 50 < |100 * σ| := by rcases hσ with rfl | rfl <;> norm_num
    refine hS' _ ⟨(mem_offBox_of_far hx y z w).1.1, hz, ?_⟩ (Or.inr (mem_offBox_of_far hx y z w).2)
    show 0 < σ * (100 * σ - k y w)
    rcases hσ with rfl | rfl <;> nlinarith [hkb y w]
  refine ⟨pt (100 * σ) 5 (1 / 2) 5, hfar 5 _ 5 (by norm_num), fun {q} hq => JoinedIn.symm ?_⟩
  obtain ⟨hq1, hqz, hqx⟩ := hS hq
  set c : ℝ := if 0 ≤ q.2.re then 1 / 2 else -(1 / 2)
  have hc : |c| = 1 / 2 := by simp only [c]; split_ifs <;> norm_num
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  -- leave the hyperplane
  have hz : ∀ s ∈ uIcc q.2.re c, |s| < 1 ∧ (s = 0 → q.2.re = 0) := by
    intro s hs
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hqz
    rw [mem_uIcc] at hs
    simp only [c] at hs
    split_ifs at hs with h0
    · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;>
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun h => by linarith⟩
    · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;>
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun h => by linarith⟩
  refine (joinedIn_setZ q c fun s hs => ?_).trans ?_
  · by_cases h : s = 0
    · rw [h, ← (hz s hs).2 h, show setZ q q.2.re = q from rfl]
      exact hq
    · exact hS' _ ⟨hq1, (hz s hs).1, hqx⟩ (Or.inl h)
  have hat : ∀ u : ℂ, ∀ w : ℝ, u ≠ 0 → 0 < σ * (u.re - k u.im w) → ((u, ⟨c, w⟩) : ℂ × ℂ) ∈ S :=
    fun u w hu hx => hS' _ ⟨hu, by rw [hc]; norm_num, hx⟩ (Or.inl hc0)
  -- leave the line of the first plane
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, y ≠ 0 ∧
      ∀ s ∈ uIcc q.1.im y, setY (setZ q c) s ∈ S := by
    by_cases hy : q.1.im = 0
    · have hx0 : q.1.re ≠ 0 := fun h => hq1 (Complex.ext h hy)
      have hopen : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < σ * (q.1.re - k y q.2.im) := by
        refine ((continuous_const.mul (continuous_const.sub (hk.continuous.comp
          (continuous_id.prodMk continuous_const)))).tendsto 0).eventually (lt_mem_nhds ?_)
        simpa [Function.uncurry, hy] using hqx
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hopen
      refine ⟨δ / 2, by positivity, fun s hs => hat _ _ (fun h => hx0 (congrArg Complex.re h))
        (hball ?_)⟩
      rw [hy, uIcc_of_le (by positivity)] at hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2]
    · refine ⟨q.1.im, hy, fun s hs => ?_⟩
      rw [uIcc_self, mem_singleton_iff] at hs
      subst hs
      exact hat _ _ hq1 hqx
  refine (joinedIn_setY (setZ q c) y hy).trans ?_
  have hy' := hS (hy y right_mem_uIcc)
  have hxk : 0 < σ * (q.1.re - k y q.2.im) := hy'.2.2
  refine (joinedIn_setX (setY (setZ q c) y) (100 * σ) fun s hs => hat _ _
    (fun h => hy0 (congrArg Complex.im h)) ?_).trans ?_
  · show 0 < σ * (s - k y q.2.im)
    have hs' : s ∈ uIcc q.1.re (100 * σ) := hs
    rw [mem_uIcc] at hs'
    rcases hσ with rfl | rfl <;> rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith [hkb y q.2.im]
  refine (joinedIn_setY (setX (setY (setZ q c) y) (100 * σ)) 5
    fun s _ => hfar s c q.2.im (by rw [hc]; norm_num)).trans ?_
  refine (joinedIn_setW (setY (setX (setY (setZ q c) y) (100 * σ)) 5) 5
    fun s _ => hfar 5 c s (by rw [hc]; norm_num)).trans ?_
  refine joinedIn_setZ (pt (100 * σ) 5 c 5) (1 / 2) fun s hs => hfar 5 s 5 ?_
  have hs' : s ∈ uIcc c (1 / 2) := hs
  obtain ⟨h1, h2⟩ := abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hc |>.elim
    (fun h => (⟨le_of_eq h, by linarith⟩ : c ≤ 1 / 2 ∧ -(1 / 2) ≤ c))
    (fun h => ⟨by linarith, by linarith⟩)
  rw [mem_uIcc] at hs'
  rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Loops of a larger set still come from the outside after adding one piece. -/
theorem surjective_offBox_union {W A : Set (ℂ × ℂ)} (hWo : IsOpen W) (hAo : IsOpen A)
    (hWA : IsPathConnected (W ∩ A)) (hA : IsPathConnected A) (hW : IsPathConnected W)
    (hoW : offBox ⊆ W) {b : ℂ × ℂ} (hb : b ∈ offBox) (hbA : b ∈ A)
    (hbase : pt (1 / 2) 5 5 5 ∈ offBox)
    (hs : Function.Surjective (map (ContinuousMap.inclusion hoW) ⟨_, hbase⟩))
    (hA' : Function.Surjective (map (ContinuousMap.inclusion (inter_subset_right (s := W) (t := A)))
      ⟨b, hoW hb, hbA⟩)) :
    IsPathConnected (W ∪ A) ∧ Function.Surjective
      (map (ContinuousMap.inclusion (hoW.trans (subset_union_left (t := A)))) ⟨_, hbase⟩) := by
  refine ⟨hW.union hA ⟨b, hoW hb, hbA⟩, ?_⟩
  have h1 := surjective_inclusion_union hWo hAo hW hA hWA (hoW hb) hbA hA'
  have h2 := SkeinStructure.surjective_map_of_path
    (ContinuousMap.inclusion (subset_union_left (s := W) (t := A)))
    (((isPathConnected_offBox.joinedIn b hb _ hbase).mono hoW).joined_subtype.somePath) h1
  intro g
  obtain ⟨g', rfl⟩ := h2 g
  obtain ⟨g'', rfl⟩ := hs g'
  exact ⟨g'', map_comp_apply (ContinuousMap.inclusion subset_union_left)
    (ContinuousMap.inclusion hoW) _ g''⟩

/-- **Every loop of the complement of the pushed planes comes from the outside**, and that
complement is path connected. -/
theorem IsProfile.surjective_offBox (hk : IsProfile k) (hbase : pt (1 / 2) 5 5 5 ∈ offBox) :
    IsPathConnected (offPlanes k) ∧
      Function.Surjective (map (ContinuousMap.inclusion hk.offBox_subset) ⟨_, hbase⟩) := by
  have h0 : Function.Surjective
      (map (ContinuousMap.inclusion (subset_refl offBox)) ⟨_, hbase⟩) :=
    fun g => ⟨g, map_id_apply _ g⟩
  have h51 : |(5 : ℝ) * 1| = 5 := by norm_num
  have h5m : |(5 : ℝ) * -1| = 5 := by norm_num
  have hu : (⟨1 / 2, 5⟩ : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  have move : ∀ (W : Set (ℂ × ℂ)) (σ : ℝ), (σ = 1 ∨ σ = -1) → offBox ⊆ W →
      ∀ (hb : pt (1 / 2) 5 (5 * σ) 5 ∈ W ∩ sideZ σ), Function.Surjective
        (map (ContinuousMap.inclusion (inter_subset_right (s := W) (t := sideZ σ))) ⟨_, hb⟩) := by
    intro W σ hσ hoW hb
    refine surjective_inclusion_of_segments (A := sideZ σ) (B := W ∩ sideZ σ) inter_subset_right
      (r := fun q => setZ q (5 * σ))
      (continuous_fst.prodMk (continuous_mk continuous_const
        (Complex.continuous_im.comp continuous_snd))) (fun q hq => ⟨hoW (mem_offBox_of_abs hq.1
        (by rcases hσ with rfl | rfl <;> norm_num)), hq.1, ?_⟩)
      (fun q hq => segment_setZ_subset fun s hs => ⟨hq.1, (side_move hσ hq.2 hs).1⟩) _ rfl
    show 0 < σ * (5 * σ)
    rcases hσ with rfl | rfl <;> norm_num
  -- the upper side
  obtain ⟨hW1, hs1⟩ := surjective_offBox_union isOpen_offBox (isOpen_sideZ (σ := 1))
    (isPathConnected_sideZ (Or.inl rfl)).2 (isPathConnected_sideZ (Or.inl rfl)).1
    isPathConnected_offBox subset_rfl (b := pt (1 / 2) 5 (5 * 1) 5)
    (mem_offBox_of_abs hu h51) ⟨hu, by norm_num [pt]⟩ hbase h0
    (move _ 1 (Or.inl rfl) subset_rfl _)
  -- the lower side
  have hmeet : (offBox ∪ sideZ 1) ∩ sideZ (-1) = offBox ∩ sideZ (-1) := by
    refine Set.ext fun q => and_congr_left fun hq => or_iff_left fun h => ?_
    have h1 : 0 < 1 * q.2.re := h.2
    have h2 : 0 < -1 * q.2.re := hq.2
    linarith
  obtain ⟨hW2, hs2⟩ := surjective_offBox_union (isOpen_offBox.union (isOpen_sideZ (σ := 1)))
    (isOpen_sideZ (σ := -1))
    (hmeet ▸ (isPathConnected_sideZ (Or.inr rfl)).2) (isPathConnected_sideZ (Or.inr rfl)).1
    hW1 subset_union_left (b := pt (1 / 2) 5 (5 * -1) 5)
    (mem_offBox_of_abs hu h5m) ⟨hu, by norm_num [pt]⟩ hbase hs1
    (move _ (-1) (Or.inr rfl) subset_union_left _)
  set W₂ := (offBox ∪ sideZ 1) ∪ sideZ (-1)
  have hW2o : IsOpen W₂ := (isOpen_offBox.union isOpen_sideZ).union isOpen_sideZ
  have hz : ∀ q : ℂ × ℂ, q.1 ≠ 0 → q.2.re ≠ 0 → q ∈ W₂ := fun q h1 h2 => by
    rcases h2.lt_or_gt with h | h
    · exact Or.inr ⟨h1, by linarith⟩
    · exact Or.inl (Or.inr ⟨h1, by linarith⟩)
  have hX : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → ∀ q ∈ sideX k σ,
      q.2.re ≠ 0 ∨ q ∉ box → q ∈ W₂ := by
    intro σ hσ q hq hor
    rcases hor with h | h
    · exact hz q hq.1 h
    refine Or.inl (Or.inl (hk.offPlanes_diff_box ▸ ⟨⟨hq.1, fun _ he => ?_⟩, h⟩))
    have := hq.2.2
    rw [he, sub_self, mul_zero] at this
    exact lt_irrefl 0 this
  have hfar : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → 50 < |100 * σ| := by
    rintro σ (rfl | rfl) <;> norm_num
  have hmem : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → pt (100 * σ) 5 (1 / 2) 5 ∈ sideX k σ := fun {σ} hσ => by
    have := _root_.abs_le.1 (hk.abs_le 5 5)
    refine ⟨(mem_offBox_of_far (hfar hσ) 5 (1 / 2) 5).1.1, by norm_num [pt], ?_⟩
    show 0 < σ * (100 * σ - k 5 5)
    rcases hσ with rfl | rfl <;> linarith
  have moveX : ∀ (W : Set (ℂ × ℂ)) (σ : ℝ), W₂ ⊆ W →
      ∀ (hb : pt (100 * σ) 5 (1 / 2) 5 ∈ W ∩ sideX k σ), Function.Surjective
        (map (ContinuousMap.inclusion (inter_subset_right (s := W) (t := sideX k σ))) ⟨_, hb⟩) := by
    intro W σ hW2W hb
    refine surjective_inclusion_of_segments (A := sideX k σ) (B := W ∩ sideX k σ) inter_subset_right
      (r := fun q => setZ q (1 / 2))
      (continuous_fst.prodMk (continuous_mk continuous_const
        (Complex.continuous_im.comp continuous_snd)))
      (fun q hq => ⟨hW2W (hz _ hq.1 (by norm_num [setZ])), hq.1, by norm_num [setZ], hq.2.2⟩)
      (fun q hq => segment_setZ_subset fun s hs => ⟨hq.1, ?_, hq.2.2⟩) _ rfl
    obtain ⟨h1, h2⟩ := abs_lt.1 hq.2.1
    rw [mem_uIcc] at hs
    show |s| < 1
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
  -- the two sides of the graph
  have hsub : offBox ⊆ W₂ := subset_union_left.trans subset_union_left
  obtain ⟨hW3, hs3⟩ := surjective_offBox_union hW2o (hk.isOpen_sideX (σ := 1))
    (hk.isPathConnected_sideX (Or.inl rfl) inter_subset_right
      fun q hq hor => ⟨hX (Or.inl rfl) q hq hor, hq⟩)
    (hk.isPathConnected_sideX (Or.inl rfl) subset_rfl fun q hq _ => hq) hW2 hsub
    (mem_offBox_of_far (hfar (Or.inl rfl)) 5 (1 / 2) 5) (hmem (Or.inl rfl)) hbase hs2
    (moveX _ 1 subset_rfl _)
  have hmeet' : (W₂ ∪ sideX k 1) ∩ sideX k (-1) = W₂ ∩ sideX k (-1) := by
    refine Set.ext fun q => and_congr_left fun hq => or_iff_left fun h => ?_
    linarith [h.2.2, hq.2.2]
  obtain ⟨hW4, hs4⟩ := surjective_offBox_union (hW2o.union (hk.isOpen_sideX (σ := 1)))
    (hk.isOpen_sideX (σ := -1))
    (hmeet' ▸ hk.isPathConnected_sideX (Or.inr rfl) inter_subset_right
      fun q hq hor => ⟨hX (Or.inr rfl) q hq hor, hq⟩)
    (hk.isPathConnected_sideX (Or.inr rfl) subset_rfl fun q hq _ => hq) hW3
    (hsub.trans subset_union_left) (mem_offBox_of_far (hfar (Or.inr rfl)) 5 (1 / 2) 5)
    (hmem (Or.inr rfl)) hbase hs3 (moveX _ (-1) subset_union_left _)
  have heq : (W₂ ∪ sideX k 1) ∪ sideX k (-1) = offPlanes k := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro q ((((h | h) | h) | h) | h)
      · exact hk.offBox_subset h
      · exact ⟨h.1, fun h0 => absurd h.2 (by simp [h0])⟩
      · exact ⟨h.1, fun h0 => absurd h.2 (by simp [h0])⟩
      · exact ⟨h.1, fun _ he => absurd h.2.2 (by simp [he])⟩
      · exact ⟨h.1, fun _ he => absurd h.2.2 (by simp [he])⟩
    · by_cases h0 : q.2.re = 0
      · rcases (hq.2 h0).lt_or_gt with h | h
        · exact Or.inr ⟨hq.1, by simp [h0], by linarith⟩
        · exact Or.inl (Or.inr ⟨hq.1, by simp [h0], by linarith⟩)
      · exact Or.inl (Or.inl (hz q hq.1 h0))
  have final : ∀ (T : Set (ℂ × ℂ)) (hT : offBox ⊆ T), T = offPlanes k →
      Function.Surjective (map (ContinuousMap.inclusion hT) ⟨_, hbase⟩) →
      Function.Surjective (map (ContinuousMap.inclusion hk.offBox_subset) ⟨_, hbase⟩) := by
    rintro T hT rfl h
    exact h
  exact ⟨heq ▸ hW4, final _ _ heq hs4⟩

end SimplyConnectedFour.Finger
