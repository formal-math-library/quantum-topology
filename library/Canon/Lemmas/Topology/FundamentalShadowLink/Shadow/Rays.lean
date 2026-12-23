/-
The surface points of the polyhedron of a fundamental shadow link lie on rays from the link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Cells
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.CommonQuotient
import Canon.Lemmas.Topology.FundamentalShadowLink.StateSum

/-!
# Rays from the link

From each point of an edge of the tetrahedron a ray runs into the polyhedron, on which the two
coordinates that vanish grow together, until a third coordinate is as small as they are.  The rays
agree with the gluings.  So the points at which exactly two coordinates are least form the product
of the link with a half-open interval.

## Main results

* `FundamentalShadowLink.exists_rays`: the homeomorphism.
-/

noncomputable section

open Set Topology Filter SimplePolyhedron

namespace FundamentalShadowLink

/-- The largest coordinate. -/
def top (b : Fin 4 → ℝ) : ℝ := max (max (b 0) (b 1)) (max (b 2) (b 3))

/-- The length of the ray at `b`. -/
def reach (b : Fin 4 → ℝ) : ℝ := (1 - top b) / (6 * top b - 1)

/-- The point at the place `u` of the ray at `b`. -/
def ray (b : Fin 4 → ℝ) (u : ℝ) (k : Fin 4) : ℝ :=
  max (b k * (1 + 6 * (u * reach b)) - 4 * (u * reach b)) (u * reach b)

/-- The points of the edge between the corners `i` and `j`. -/
structure IsOnStrand (i j : Fin 4) (b : Fin 4 → ℝ) : Prop where
  ne : i ≠ j
  sum : b i + b j = 1
  le_left : b i ≤ 2 / 3
  le_right : b j ≤ 2 / 3
  eq_zero : ∀ k, k ≠ i → k ≠ j → b k = 0

variable {i j : Fin 4} {b : Fin 4 → ℝ} {u : ℝ}

theorem IsOnStrand.symm (h : IsOnStrand i j b) : IsOnStrand j i b :=
  ⟨h.ne.symm, (add_comm _ _).trans h.sum, h.le_right, h.le_left, fun k h1 h2 => h.eq_zero k h2 h1⟩

theorem le_top (b : Fin 4 → ℝ) (k : Fin 4) : b k ≤ top b := by
  unfold top
  fin_cases k <;> simp

theorem exists_eq_top (b : Fin 4 → ℝ) : ∃ k, b k = top b := by
  unfold top
  rcases max_choice (max (b 0) (b 1)) (max (b 2) (b 3)) with h | h <;> rw [h]
  · rcases max_choice (b 0) (b 1) with h | h <;> exact ⟨_, h.symm⟩
  · rcases max_choice (b 2) (b 3) with h | h <;> exact ⟨_, h.symm⟩

theorem IsOnStrand.top_eq (h : IsOnStrand i j b) : top b = max (b i) (b j) := by
  refine le_antisymm ?_ (max_le (le_top b i) (le_top b j))
  obtain ⟨k, hk⟩ := exists_eq_top b
  rw [← hk]
  by_cases hi : k = i
  · exact hi ▸ le_max_left _ _
  by_cases hj : k = j
  · exact hj ▸ le_max_right _ _
  · have := h.sum; have := h.le_left
    exact (h.eq_zero k hi hj).trans_le (le_max_of_le_right (by linarith))

/-- The coordinates of the points of a ray. -/
theorem IsOnStrand.ray_spec (h : IsOnStrand i j b) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ u * reach b ∧ (∀ k, k ≠ i → k ≠ j → ray b u k = u * reach b) ∧
      ray b u i = b i * (1 + 6 * (u * reach b)) - 4 * (u * reach b) ∧
      u * reach b ≤ ray b u i ∧ (u < 1 → u * reach b < ray b u i) := by
  have h1 := h.sum
  have h2 := h.le_left
  have h3 := h.le_right
  have ht := h.top_eq
  have hi : b i ≤ top b := le_top b i
  have hj : b j ≤ top b := le_top b j
  have ht2 : top b ≤ 2 / 3 := ht ▸ max_le h2 h3
  have hpos : 0 < 6 * top b - 1 := by linarith
  have hr : 0 < reach b := div_pos (by linarith) hpos
  have hm : 0 ≤ u * reach b := mul_nonneg hu.1 hr.le
  have hreach : reach b * (5 - 6 * b i) ≤ b i := by
    rw [reach, div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  have key : u * reach b ≤ b i * (1 + 6 * (u * reach b)) - 4 * (u * reach b) := by
    have : u * reach b * (5 - 6 * b i) ≤ b i := by
      have := mul_le_mul_of_nonneg_right hu.2 (mul_nonneg hr.le (by linarith : 0 ≤ 5 - 6 * b i))
      linarith
    linarith
  refine ⟨hm, fun k hki hkj => ?_, max_eq_left key, le_max_right _ _, fun hu1 => ?_⟩
  · rw [ray, h.eq_zero k hki hkj]
    exact max_eq_right (by linarith)
  · have : u * reach b * (5 - 6 * b i) < b i := by
      have := mul_lt_mul_of_pos_right hu1 (mul_pos hr (by linarith : 0 < 5 - 6 * b i))
      linarith
    exact lt_max_of_lt_left (by linarith)

theorem IsOnStrand.reach_pos (h : IsOnStrand i j b) : 0 < reach b := by
  have h1 := h.sum
  have h2 := h.le_left
  have h3 := h.le_right
  have hi : b i ≤ top b := le_top b i
  have hj : b j ≤ top b := le_top b j
  have ht2 : top b ≤ 2 / 3 := h.top_eq ▸ max_le h2 h3
  exact div_pos (by linarith) (by linarith)

/-- At the end of the ray a third coordinate is as small as the two least ones. -/
theorem IsOnStrand.ray_one (h : IsOnStrand i j b) :
    ray b 1 i = reach b ∨ ray b 1 j = reach b := by
  wlog hij : b j ≤ b i generalizing i j
  · exact (this h.symm (le_of_not_ge hij)).symm
  right
  have ht : top b = b i := h.top_eq.trans (max_eq_left hij)
  have hs := h.sum
  have h0 := h.le_left
  have h1 : reach b * (6 * b i - 1) = b j := by
    rw [reach, ht, div_mul_cancel₀ _ (by linarith)]
    linarith
  rw [(h.symm.ray_spec ⟨zero_le_one, le_rfl⟩).2.2.1]
  have h2 : b i = 1 - b j := by linarith
  rw [h2] at h1
  linarith

/-- There are two more corners. -/
theorem exists_other_corners (hij : i ≠ j) : ∃ k l, k ≠ l ∧ (k ≠ i ∧ k ≠ j) ∧ (l ≠ i ∧ l ≠ j) ∧
    ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by
  revert i j
  decide

theorem IsOnStrand.sum_ray (h : IsOnStrand i j b) (hu : u ∈ Icc (0 : ℝ) 1) :
    ray b u i + ray b u j + 2 * (u * reach b) = 1 := by
  rw [(h.ray_spec hu).2.2.1, (h.symm.ray_spec hu).2.2.1]
  linear_combination (1 + 6 * (u * reach b)) * h.sum

theorem IsOnStrand.ray_mem (h : IsOnStrand i j b) (hu : u ∈ Icc (0 : ℝ) 1) : ray b u ∈ spread := by
  obtain ⟨k, l, hkl, ⟨hki, hkj⟩, ⟨hli, hlj⟩, hall⟩ := exists_other_corners h.ne
  obtain ⟨h0, hother, hi, hmi, -⟩ := h.ray_spec hu
  obtain ⟨-, -, hj, hmj, -⟩ := h.symm.ray_spec hu
  have hsum := h.sum_ray hu
  have hk := hother k hki hkj
  have hl := hother l hli hlj
  have hle : ∀ m, u * reach b ≤ ray b u m := fun m => by
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hmi, hmj, hk.ge, hl.ge]
  have h2i : ray b u i ≤ 2 / 3 := by
    rw [hi]
    nlinarith [h.le_left]
  have h2j : ray b u j ≤ 2 / 3 := by
    rw [hj]
    nlinarith [h.le_right]
  refine ⟨⟨fun m => ⟨h0.trans (hle m), ?_⟩, ?_⟩, k, l, hkl, hk.trans hl.symm, fun m => hk ▸ hle m⟩
  · rcases hall m with rfl | rfl | rfl | rfl
    exacts [h2i, h2j, by linarith, by linarith]
  · have : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
      ext m
      simpa using hall m
    rw [this, Finset.sum_insert (by simp [h.ne, hki.symm, hli.symm]),
      Finset.sum_insert (by simp [hkj.symm, hlj.symm]), Finset.sum_pair hkl, hk, hl]
    linarith

/-- **The rays do not meet** before their ends. -/
theorem ray_injective {i' j' : Fin 4} {b' : Fin 4 → ℝ} {u' : ℝ} (h : IsOnStrand i j b)
    (h' : IsOnStrand i' j' b') (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Ico (0 : ℝ) 1)
    (heq : ray b u = ray b' u') : b = b' ∧ u = u' := by
  have hu'1 : u' ∈ Icc (0 : ℝ) 1 := ⟨hu'.1, hu'.2.le⟩
  obtain ⟨h0, ho, hi, hmi, hlti⟩ := h.ray_spec hu
  obtain ⟨-, -, hj, hmj, hltj⟩ := h.symm.ray_spec hu
  obtain ⟨h0', ho', hi', -, hlti'⟩ := h'.ray_spec hu'1
  obtain ⟨-, -, hj', -, hltj'⟩ := h'.symm.ray_spec hu'1
  replace hlti' := hlti' hu'.2
  replace hltj' := hltj' hu'.2
  have hle : ∀ m, u * reach b ≤ ray b u m := fun m => by
    by_cases h1 : m = i
    · exact h1 ▸ hmi
    by_cases h2 : m = j
    · exact h2 ▸ hmj
    exact (ho m h1 h2).ge
  have hle' : ∀ m, u' * reach b' ≤ ray b' u' m := fun m => by
    by_cases h1 : m = i'
    · exact h1 ▸ hlti'.le
    by_cases h2 : m = j'
    · exact h2 ▸ hltj'.le
    exact (ho' m h1 h2).ge
  obtain ⟨k, l, hkl, ⟨hki, hkj⟩, ⟨hli, hlj⟩, hall⟩ := exists_other_corners h.ne
  obtain ⟨k', -, -, ⟨hki', hkj'⟩, -, -⟩ := exists_other_corners h'.ne
  have hm : u * reach b = u' * reach b' := by
    refine le_antisymm ?_ ?_
    · rw [← ho' k' hki' hkj', ← heq]
      exact hle k'
    · rw [← ho k hki hkj, heq]
      exact hle' k
  -- the coordinates above the least one are those of the strand
  have hset : ∀ m, u * reach b < ray b u m ↔ m = i' ∨ m = j' := fun m => by
    rw [heq, hm]
    refine ⟨fun hlt => ?_, ?_⟩
    · by_contra hn
      push Not at hn
      exact hlt.ne' (ho' m hn.1 hn.2)
    · rintro (rfl | rfl) <;> assumption
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne hu.2 fun h1 => ?_
    subst h1
    have hne : ∀ m, (m = i' ∨ m = j') → m = i ∨ m = j := fun m hm' => by
      by_contra hn
      push Not at hn
      exact ((hset m).2 hm').ne' (ho m hn.1 hn.2)
    rcases h.ray_one with h1 | h1
    · have h2 : ∀ m, (m = i' ∨ m = j') → m = j := fun m hm' => (hne m hm').resolve_left fun e =>
        ((hset m).2 hm').ne' (by rw [e, h1, one_mul])
      exact h'.ne ((h2 i' (Or.inl rfl)).trans (h2 j' (Or.inr rfl)).symm)
    · have h2 : ∀ m, (m = i' ∨ m = j') → m = i := fun m hm' => (hne m hm').resolve_right fun e =>
        ((hset m).2 hm').ne' (by rw [e, h1, one_mul])
      exact h'.ne ((h2 i' (Or.inl rfl)).trans (h2 j' (Or.inr rfl)).symm)
  have hset' : ∀ m, (m = i ∨ m = j) ↔ m = i' ∨ m = j' := fun m => by
    rw [← hset]
    refine ⟨?_, fun hlt => ?_⟩
    · rintro (rfl | rfl)
      exacts [hlti hu1, hltj hu1]
    · by_contra hn
      push Not at hn
      exact hlt.ne' (ho m hn.1 hn.2)
  have hval : ∀ m, (m = i ∨ m = j) →
      ray b u m = b m * (1 + 6 * (u * reach b)) - 4 * (u * reach b) := by
    rintro m (rfl | rfl) <;> assumption
  have hval' : ∀ m, (m = i' ∨ m = j') →
      ray b' u' m = b' m * (1 + 6 * (u' * reach b')) - 4 * (u' * reach b') := by
    rintro m (rfl | rfl) <;> assumption
  have hb : b = b' := by
    funext m
    by_cases hmem : m = i ∨ m = j
    · have h1 := hval m hmem
      rw [heq, hval' m ((hset' m).1 hmem), ← hm] at h1
      have h2 : (b m - b' m) * (1 + 6 * (u * reach b)) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
    · have hmem' : ¬(m = i' ∨ m = j') := fun hn => hmem ((hset' m).2 hn)
      push Not at hmem hmem'
      rw [h.eq_zero m hmem.1 hmem.2, h'.eq_zero m hmem'.1 hmem'.2]
  subst hb
  exact ⟨rfl, mul_right_cancel₀ h.reach_pos.ne' hm⟩

/-- The rays are compatible with the permutations of the corners. -/
theorem ray_comp (b : Fin 4 → ℝ) (u : ℝ) (σ : Equiv.Perm (Fin 4)) :
    ray (b ∘ σ) u = ray b u ∘ σ := by
  have h : top (b ∘ σ) = top b := by
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := exists_eq_top (b ∘ σ)
      exact hk ▸ le_top b (σ k)
    · obtain ⟨k, hk⟩ := exists_eq_top b
      rw [← hk, ← σ.apply_symm_apply k]
      exact le_top (b ∘ σ) _
  funext k
  simp only [ray, reach, h, Function.comp_apply]

/-- A ray that starts on a truncation triangle stays there, and no other ray comes there. -/
theorem IsOnStrand.ray_eq_two_thirds_iff (h : IsOnStrand i j b) (hu : u ∈ Icc (0 : ℝ) 1)
    (k : Fin 4) : ray b u k = 2 / 3 ↔ b k = 2 / 3 := by
  obtain ⟨h0, ho, hi, hmi, -⟩ := h.ray_spec hu
  obtain ⟨-, -, hj, hmj, -⟩ := h.symm.ray_spec hu
  have hsum := h.sum_ray hu
  have key : ∀ x : ℝ, x * (1 + 6 * (u * reach b)) - 4 * (u * reach b) = 2 / 3 ↔ x = 2 / 3 := by
    intro x
    refine ⟨fun hx => ?_, fun hx => by rw [hx]; ring⟩
    have h2 : (x - 2 / 3) * (1 + 6 * (u * reach b)) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  by_cases hki : k = i
  · rw [hki, hi, key]
  by_cases hkj : k = j
  · rw [hkj, hj, key]
  rw [ho k hki hkj, h.eq_zero k hki hkj]
  constructor <;> intro h1 <;> linarith

/-- **The points with two least coordinates lie on the rays.** -/
theorem exists_ray {p : Fin 4 → ℝ} (hp : p ∈ spread) (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → p k < p i ∧ p k < p j) :
    ∃ b, IsOnStrand i j b ∧ ∃ u ∈ Ico (0 : ℝ) 1, ray b u = p := by
  obtain ⟨k, l, hkl, ⟨hki, hkj⟩, ⟨hli, hlj⟩, hall⟩ := exists_other_corners hij
  obtain ⟨⟨hp0, hsum⟩, a, c, hac, hpac, hmin⟩ := hp
  set m := p a with hm
  have hai : a ≠ i ∧ a ≠ j :=
    ⟨fun e => (hmin k).not_gt (by rw [hm, e]; exact (h k hki hkj).1),
      fun e => (hmin k).not_gt (by rw [hm, e]; exact (h k hki hkj).2)⟩
  have hci : c ≠ i ∧ c ≠ j :=
    ⟨fun e => (hmin k).not_gt (by rw [hpac, e]; exact (h k hki hkj).1),
      fun e => (hmin k).not_gt (by rw [hpac, e]; exact (h k hki hkj).2)⟩
  have ho : ∀ n, n ≠ i → n ≠ j → p n = m := fun n hni hnj => by
    rcases eq_or_eq_of_four i j a c n hij hac hai.1 hai.2 hci.1 hci.2 hni hnj with rfl | rfl
    exacts [rfl, hpac.symm]
  have hs : p i + p j + 2 * m = 1 := by
    have : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
      ext n
      simpa using hall n
    rw [this, Finset.sum_insert (by simp [hij, hki.symm, hli.symm]),
      Finset.sum_insert (by simp [hkj.symm, hlj.symm]), Finset.sum_pair hkl, ho k hki hkj,
      ho l hli hlj] at hsum
    linarith
  have hm0 : 0 ≤ m := (hp0 a).1
  have hd : 0 < 1 + 6 * m := by linarith
  have hmi : m < p i := ho k hki hkj ▸ (h k hki hkj).1
  have hmj : m < p j := ho k hki hkj ▸ (h k hki hkj).2
  let b : Fin 4 → ℝ := fun n => if n = i then (p i + 4 * m) / (1 + 6 * m) else
    if n = j then (p j + 4 * m) / (1 + 6 * m) else 0
  have hbi : b i = (p i + 4 * m) / (1 + 6 * m) := if_pos rfl
  have hbj : b j = (p j + 4 * m) / (1 + 6 * m) := by simp only [b, if_neg hij.symm, if_true]
  have hb : IsOnStrand i j b := by
    refine ⟨hij, ?_, ?_, ?_, fun n hni hnj => by simp only [b, if_neg hni, if_neg hnj]⟩
    · rw [hbi, hbj, ← add_div, div_eq_one_iff_eq hd.ne']
      linarith
    · rw [hbi, div_le_iff₀ hd]
      linarith [(hp0 i).2]
    · rw [hbj, div_le_iff₀ hd]
      linarith [(hp0 j).2]
  have hi' : b i * (1 + 6 * m) = p i + 4 * m := by rw [hbi, div_mul_cancel₀ _ hd.ne']
  have hj' : b j * (1 + 6 * m) = p j + 4 * m := by rw [hbj, div_mul_cancel₀ _ hd.ne']
  have hlt : m < reach b := by
    have hsum := hb.sum
    have h2 := hb.le_left
    have h3 := hb.le_right
    rw [reach, hb.top_eq]
    rcases le_total (b i) (b j) with h4 | h4
    · rw [max_eq_right h4, lt_div_iff₀ (by linarith)]
      have : b j = 1 - b i := by linarith
      rw [this]
      linarith
    · rw [max_eq_left h4, lt_div_iff₀ (by linarith)]
      have : b i = 1 - b j := by linarith
      rw [this]
      linarith
  have hr := hb.reach_pos
  refine ⟨b, hb, m / reach b, ⟨div_nonneg hm0 hr.le, (div_lt_one hr).2 hlt⟩, ?_⟩
  funext n
  simp only [ray, div_mul_cancel₀ _ hr.ne']
  by_cases hni : n = i
  · rw [hni, hi', add_sub_cancel_right, max_eq_left hmi.le]
  by_cases hnj : n = j
  · rw [hnj, hj', add_sub_cancel_right, max_eq_left hmj.le]
  rw [hb.eq_zero n hni hnj, ho n hni hnj]
  exact max_eq_right (by linarith)

/-- The points of the edges of the tetrahedron. -/
def strands : Set (Fin 4 → ℝ) := {b | ∃ i j, IsOnStrand i j b}

theorem IsOnStrand.nonneg (h : IsOnStrand i j b) (k : Fin 4) : 0 ≤ b k := by
  have := h.sum; have := h.le_left; have := h.le_right
  by_cases hki : k = i
  · rw [hki]
    linarith
  by_cases hkj : k = j
  · rw [hkj]
    linarith
  exact (h.eq_zero k hki hkj).ge

theorem IsOnStrand.ray_zero (h : IsOnStrand i j b) : ray b 0 = b := by
  funext k
  simp [ray, h.nonneg k]

theorem IsOnStrand.block (h : IsOnStrand i j b) : (∀ k, 0 ≤ b k ∧ b k ≤ 2 / 3) ∧ ∑ k, b k = 1 := by
  have := (h.ray_mem (u := 0) ⟨le_rfl, zero_le_one⟩).1
  rwa [h.ray_zero] at this

theorem IsOnStrand.comp (h : IsOnStrand i j b) (σ : Equiv.Perm (Fin 4)) :
    IsOnStrand (σ i) (σ j) (b ∘ σ.symm) := by
  refine ⟨σ.injective.ne h.ne, ?_, ?_, ?_, fun k h1 h2 =>
    h.eq_zero _ (fun e => h1 ?_) fun e => h2 ?_⟩
  · simpa using h.sum
  · simpa using h.le_left
  · simpa using h.le_right
  · rw [← e, Equiv.apply_symm_apply]
  · rw [← e, Equiv.apply_symm_apply]

instance : CompactSpace strands := by
  have h : IsClosed strands := by
    have : strands = ⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j), {b : Fin 4 → ℝ | b i + b j = 1} ∩
        {b | b i ≤ 2 / 3} ∩ {b | b j ≤ 2 / 3} ∩
          ⋂ (k : Fin 4) (_ : k ≠ i) (_ : k ≠ j), {b | b k = 0} := by
      ext b
      simp only [mem_iUnion, mem_inter_iff, mem_iInter, exists_prop, mem_ofPred_eq]
      exact ⟨fun ⟨i, j, h⟩ => ⟨i, j, h.ne, ⟨⟨h.sum, h.le_left⟩, h.le_right⟩, h.eq_zero⟩,
        fun ⟨i, j, h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩ => ⟨i, j, h1, h2, h3, h4, h5⟩⟩
    rw [this]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => ?_
    refine (((isClosed_eq ((continuous_apply i).add (continuous_apply j)) continuous_const).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
        (isClosed_le (continuous_apply j) continuous_const)).inter ?_
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) continuous_const
  exact isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ : Fin 4 =>
    isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).of_isClosed_subset h
      fun _ ⟨_, _, hb⟩ k _ => hb.block.1 k)

/-- The rays depend continuously on their starting points. -/
theorem continuous_ray : Continuous fun x : strands × ℝ => ray x.1 x.2 := by
  have h1 : ∀ k : Fin 4, Continuous fun x : strands × ℝ => (x.1 : Fin 4 → ℝ) k := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun x : strands × ℝ => top x.1 :=
    ((h1 0).max (h1 1)).max ((h1 2).max (h1 3))
  have h3 : Continuous fun x : strands × ℝ => reach x.1 := by
    refine (continuous_const.sub h2).div₀ ((continuous_const.mul h2).sub continuous_const) ?_
    rintro ⟨⟨b, i, j, h⟩, u⟩
    have := h.sum
    have hi : b i ≤ top b := le_top b i
    have hj : b j ≤ top b := le_top b j
    show 6 * top b - 1 ≠ 0
    linarith
  have h4 : Continuous fun x : strands × ℝ => x.2 * reach x.1 := continuous_snd.mul h3
  exact continuous_pi fun k => (((h1 k).mul (continuous_const.add (continuous_const.mul h4))).sub
    (continuous_const.mul h4)).max h4

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The point of the link with the coordinates `b` in the tetrahedron over `v`. -/
def linkPoint (v : Fin g) (b : strands) : D.link :=
  ⟨Quot.mk D.Glued (v, ⟨b, b.2.choose_spec.choose_spec.block⟩, false), by
    have h := b.2.choose_spec.choose_spec
    obtain ⟨k, l, hkl, ⟨hki, hkj⟩, ⟨hli, hlj⟩, -⟩ := exists_other_corners h.ne
    exact ⟨_, ⟨k, l, hkl, h.eq_zero k hki hkj, h.eq_zero l hli hlj⟩, rfl⟩⟩

theorem continuous_linkPoint : Continuous fun x : Fin g × strands => D.linkPoint x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_quot_mk.comp (continuous_fst.prodMk
    (Continuous.prodMk ?_ continuous_const))) _
  exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _

/-- Every point of the link has coordinates. -/
theorem exists_linkPoint (n : D.link) : ∃ v b, D.linkPoint v b = n := by
  obtain ⟨_, ⟨v, q, c⟩, ⟨k, l, hkl, hk, hl⟩, rfl⟩ := n
  obtain ⟨i, j, hij, -, -, hz⟩ := exists_corners hkl hk hl
  have hs : q.1 i + q.1 j = 1 := by
    rw [← Finset.sum_pair hij, Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_, q.2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hz m hm.1 hm.2
  refine ⟨v, ⟨q.1, i, j, hij, hs, (q.2.1 i).2, (q.2.1 j).2, hz⟩, Subtype.ext ?_⟩
  exact D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, Or.inr ⟨k, hk⟩⟩)

variable {D} {v w : Fin g}

/-- **Equal points of the link.** -/
theorem linkPoint_eq_iff {b b' : strands} : D.linkPoint v b = D.linkPoint w b' ↔
    (v = w ∧ b.1 = b'.1) ∨ ∃ i, b.1 i = 2 / 3 ∧ (D.partner (v, i)).1 = w ∧
      b.1 ∘ (D.gluing (v, i)).symm = b'.1 := by
  have hz : ∃ k, b.1 k = 0 := by
    obtain ⟨i, j, h⟩ := b.2
    obtain ⟨k, -, -, ⟨hki, hkj⟩, -, -⟩ := exists_other_corners h.ne
    exact ⟨k, h.eq_zero k hki hkj⟩
  rw [← Subtype.val_inj]
  refine D.mk_eq_mk_iff.trans (or_congr ?_ (exists_congr fun i => and_congr Iff.rfl ?_))
  · exact ⟨fun h => ⟨h.1, congrArg (fun q : Block => q.1) h.2.1⟩,
      fun h => ⟨h.1, Subtype.ext h.2, Or.inl rfl⟩⟩
  · refine ⟨fun h => ⟨h.1, congrArg Subtype.val h.2.1⟩, fun h => ⟨h.1, Subtype.ext h.2, Or.inr ?_⟩⟩
    obtain ⟨k, hk⟩ := hz
    exact ⟨D.gluing (v, i) k, by simpa [acrossTriangle, permBlock] using hk⟩

/-- **Points of rays** are equal if they lie at the same place of the same ray. -/
theorem cell_ray_eq_iff {b b' : strands} {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) : D.cell v (ray b u) = D.cell w (ray b' u') ↔
      D.linkPoint v b = D.linkPoint w b' ∧ u = u' := by
  obtain ⟨b, i, j, h⟩ := b
  obtain ⟨b', i', j', h'⟩ := b'
  rw [cell_eq_cell_iff (h.ray_mem hu) (h'.ray_mem ⟨hu'.1, hu'.2.le⟩), linkPoint_eq_iff]
  constructor
  · rintro (⟨rfl, hr⟩ | ⟨k, hk, hw, hr⟩)
    · obtain ⟨rfl, rfl⟩ := ray_injective h h' hu hu' hr
      exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    · rw [← ray_comp] at hr
      obtain ⟨rfl, rfl⟩ := ray_injective (h.comp _) h' hu hu' hr
      exact ⟨Or.inr ⟨k, (h.ray_eq_two_thirds_iff hu k).1 hk, hw, rfl⟩, rfl⟩
  · rintro ⟨⟨rfl, hb⟩ | ⟨k, hk, hw, hb⟩, rfl⟩
    · exact Or.inl ⟨rfl, congrArg (ray · u) hb⟩
    · refine Or.inr ⟨k, (h.ray_eq_two_thirds_iff hu k).2 hk, hw, ?_⟩
      rw [← ray_comp]
      exact congrArg (ray · u) hb

variable (D)

/-- The points of the rays at the places in `J`. -/
def rays (J : Set ℝ) : Set D.polyhedron := {x | ∃ v, ∃ b ∈ strands, ∃ u ∈ J, D.cell v (ray b u) = x}

/-- **The rays**: up to their ends they form the product of the link with an interval. -/
theorem exists_rays {J : Set ℝ} (hJ : J ⊆ Ico 0 1) : ∃ h : D.link × J ≃ₜ D.rays J,
    ∀ v (b : strands) (u : J), (h (D.linkPoint v b, u) : D.polyhedron) = D.cell v (ray b u) := by
  have := D.t2Space_space
  have hJ' : J ⊆ Icc 0 1 := fun u hu => ⟨(hJ hu).1, (hJ hu).2.le⟩
  let π : Fin g × strands × Icc (0 : ℝ) 1 → D.link × ℝ := fun k => (D.linkPoint k.1 k.2.1, k.2.2)
  let ρ : Fin g × strands × Icc (0 : ℝ) 1 → D.polyhedron := fun k => D.cell k.1 (ray k.2.1 k.2.2)
  have hπ : Continuous π := (D.continuous_linkPoint.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hρ : Continuous ρ := by
    have hr : Continuous fun k : Fin g × strands × Icc (0 : ℝ) 1 =>
        (k.1, (⟨ray k.2.1 k.2.2, k.2.1.2.choose_spec.choose_spec.ray_mem k.2.2.2⟩ : spread)) :=
      continuous_fst.prodMk (Continuous.subtype_mk (continuous_ray.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))) _)
    exact (continuous_cellOf.comp hr).congr fun k => (cell_of_mem _).symm
  have key := exists_homeomorph_of_fibres (A' := univ ×ˢ J) (B' := D.rays J) hπ hρ ?_ ?_ ?_ ?_
  · obtain ⟨h, hh⟩ := key
    refine ⟨((Homeomorph.Set.prod univ J).trans
      ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))).symm.trans h, fun v b u => ?_⟩
    exact hh (v, b, ⟨u, hJ' u.2⟩) ⟨mem_univ _, u.2⟩
  · rintro ⟨n, u⟩ ⟨-, hu⟩
    obtain ⟨v, b, rfl⟩ := D.exists_linkPoint n
    exact ⟨(v, b, ⟨u, hJ' hu⟩), rfl⟩
  · rintro _ ⟨v, b, hb, u, hu, rfl⟩
    exact ⟨(v, ⟨b, hb⟩, ⟨u, hJ' hu⟩), rfl⟩
  · rintro ⟨v, b, u⟩
    constructor
    · rintro ⟨-, hu⟩
      exact ⟨v, b, b.2, u, hu, rfl⟩
    · rintro ⟨w, b', hb', u', hu', h⟩
      have := ((cell_ray_eq_iff (b' := ⟨b', hb'⟩) u.2 (hJ hu')).1 h.symm).2
      exact ⟨mem_univ _, by simpa only [π, this] using hu'⟩
  · rintro ⟨v, b, u⟩ ⟨w, b', u'⟩ ⟨-, hu⟩ ⟨-, hu'⟩
    exact Prod.ext_iff.trans (cell_ray_eq_iff u.2 (hJ hu')).symm

end FundamentalShadowLink
