/-
Sliding a strand of a normal curve across a vertex: the cycle of the corners, the new corner
numbers and the block of the strand before the slide.
-/
import Canon.Lemmas.Surface.VertexSlide.Defs

/-!
# Slides across a vertex: the old block

The arithmetic of a slide of a run of corner numbers across a vertex
(`Surface.IsSlideRun`), first part.

## Main results

* `Surface.slideShift_apply`: the shifts of the two edge ends next to a corner differ only at
  the two corners which bound the run.
* `Surface.IsSlideRun.exists_cornerNumbers`: the numbers of points on the sides after the slide
  come from corner numbers.
* `Surface.IsSlideRun.isItineraryStep_slideOld`: before the slide, the strand of the run passes
  through the states `Surface.slideOld` and leaves at `Surface.slideOut`.
-/

noncomputable section

namespace Surface

open IdealRealization Function

variable {F E : Type*}

/-! ### The three vertices of a triangle -/

/-- A vertex of a triangle is not the next one. -/
theorem ne_add_one_fin_three (k : Fin 3) : k ≠ k + 1 := by decide +revert

/-- A vertex of a triangle is not the one before it. -/
theorem ne_add_two_fin_three (k : Fin 3) : k ≠ k + 2 := by decide +revert

/-- The two vertices of a triangle other than a given one are different. -/
theorem add_one_ne_add_two_fin_three (k : Fin 3) : k + 1 ≠ k + 2 := by decide +revert

/-! ### The cycle of a corner and the shift -/

section Shift

variable (σ : Equiv.Perm (F × Fin 3)) (c : F × Fin 3) (m : ℕ)

/-- The corner `c` returns to itself after as many steps as its vertex has corners. -/
theorem pow_minimalPeriod_apply : (σ ^ minimalPeriod σ c) c = c := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact isPeriodicPt_minimalPeriod σ c

variable {σ c}

/-- The corners `σ^i c`, for `i` less than the number of corners at the vertex, are distinct. -/
theorem eq_of_pow_apply_eq {i j : ℕ} (hi : i < minimalPeriod σ c) (hj : j < minimalPeriod σ c)
    (h : (σ ^ i) c = (σ ^ j) c) : i = j := by
  rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

/-- The corner before `c` is the last corner of its cycle. -/
theorem inv_apply_eq_pow (hd : 0 < minimalPeriod σ c) :
    σ⁻¹ c = (σ ^ (minimalPeriod σ c - 1)) c := by
  rw [Equiv.Perm.inv_eq_iff_eq, ← Equiv.Perm.mul_apply, ← pow_succ',
    Nat.sub_add_cancel hd, pow_minimalPeriod_apply]

/-- A corner of the cycle of `c` is one of the corners `σ^i c`, with `i` less than the number of
corners at the vertex. -/
theorem sameCycle_iff_exists_pow_lt (hd : 0 < minimalPeriod σ c) {q : F × Fin 3} :
    σ.SameCycle c q ↔ ∃ i < minimalPeriod σ c, (σ ^ i) c = q := by
  constructor
  · rintro ⟨z, rfl⟩
    have hd' : ((minimalPeriod σ c : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    refine ⟨(z % (minimalPeriod σ c : ℤ)).toNat, ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos z (by exact_mod_cast hd : (0 : ℤ) < (minimalPeriod σ c : ℤ))
      have h2 := Int.emod_nonneg z hd'
      omega
    · have h2 := Int.emod_nonneg z hd'
      have h3 : (σ ^ ((minimalPeriod σ c : ℤ) * (z / (minimalPeriod σ c : ℤ)))) c = c := by
        rw [zpow_mul, zpow_natCast]
        exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod_apply σ c) _
      conv_rhs => rw [← Int.emod_add_mul_ediv z (minimalPeriod σ c : ℤ), zpow_add,
        Equiv.Perm.mul_apply, h3]
      rw [← zpow_natCast, Int.toNat_of_nonneg h2]
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by rw [zpow_natCast]⟩

/-- The shift is `-1` on the edge ends of the run. -/
theorem slideShift_pow_of_le {i : ℕ} (hi : i ≤ m) : slideShift σ c m ((σ ^ i) c) = -1 := by
  unfold slideShift
  rw [if_pos ⟨i, hi, rfl⟩]

/-- The shift is `1` on the edge ends at the vertex which are not on the run. -/
theorem slideShift_pow_of_lt {i : ℕ} (hmi : m < i) (hi : i < minimalPeriod σ c) :
    slideShift σ c m ((σ ^ i) c) = 1 := by
  unfold slideShift
  rw [if_neg, if_pos ⟨i, by rw [zpow_natCast]⟩]
  rintro ⟨j, hj, h⟩
  have := eq_of_pow_apply_eq (by omega) hi h
  omega

variable {m}

/-- The shift is `-1` exactly on the edge ends of the run. -/
theorem slideShift_eq_neg_one_iff {q : F × Fin 3} :
    slideShift σ c m q = -1 ↔ ∃ i ≤ m, (σ ^ i) c = q := by
  unfold slideShift
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

/-- The shift is at least `-1`. -/
theorem neg_one_le_slideShift (q : F × Fin 3) : -1 ≤ slideShift σ c m q := by
  unfold slideShift
  split_ifs <;> norm_num

/-- The shift is at most `1`. -/
theorem slideShift_le_one (q : F × Fin 3) : slideShift σ c m q ≤ 1 := by
  unfold slideShift
  split_ifs <;> norm_num

open Classical in
/-- The jump of the shift at a corner `q`, half the difference of the shifts of the edge ends
after and before `q`: `1` at the corner `σ^m c` after the run, `-1` at the corner `σ⁻¹ c` before
the run, `0` at the other corners. -/
def slideJump (σ : Equiv.Perm (F × Fin 3)) (c : F × Fin 3) (m : ℕ) (q : F × Fin 3) : ℤ :=
  if q = (σ ^ m) c then 1 else if q = σ⁻¹ c then -1 else 0

/-- The jump is at least `-1`. -/
theorem neg_one_le_slideJump (q : F × Fin 3) : -1 ≤ slideJump σ c m q := by
  unfold slideJump
  split_ifs <;> norm_num

/-- The jump is at most `1`. -/
theorem slideJump_le_one (q : F × Fin 3) : slideJump σ c m q ≤ 1 := by
  unfold slideJump
  split_ifs <;> norm_num

/-- The jump is `1` exactly at the corner after the run. -/
theorem slideJump_eq_one_iff {q : F × Fin 3} : slideJump σ c m q = 1 ↔ q = (σ ^ m) c := by
  unfold slideJump
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

/-- The jump is `-1` exactly at the corner before the run. -/
theorem slideJump_eq_neg_one_iff (hle : m + 2 ≤ minimalPeriod σ c) {q : F × Fin 3} :
    slideJump σ c m q = -1 ↔ q = σ⁻¹ c := by
  have hne : (σ ^ m) c ≠ σ⁻¹ c := by
    rw [inv_apply_eq_pow (by omega)]
    intro h
    have := eq_of_pow_apply_eq (by omega) (by omega) h
    omega
  unfold slideJump
  split_ifs with h1 h2
  · subst h1
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hne⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by norm_num), fun h => absurd h h2⟩

/-- **The shifts of the two edge ends next to a corner.**  The edge end after a corner `q` has
the shift of the edge end before it, except at the corner `σ^m c` after the run, where the
shift goes up from `-1` to `1`, and at the corner `σ⁻¹ c` before the run, where it goes down from
`1` to `-1`. -/
theorem slideShift_apply (hle : m + 2 ≤ minimalPeriod σ c) (q : F × Fin 3) :
    slideShift σ c m (σ q) = slideShift σ c m q + 2 * slideJump σ c m q := by
  have hd : 0 < minimalPeriod σ c := by omega
  unfold slideJump
  by_cases hq : σ.SameCycle c q
  · obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_pow_lt hd).1 hq
    have hσ : σ ((σ ^ i) c) = (σ ^ (i + 1)) c := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hσ, inv_apply_eq_pow hd]
    rcases Nat.lt_or_ge i m with h1 | h1
    · rw [slideShift_pow_of_le m (by omega), slideShift_pow_of_le m h1.le,
        if_neg (fun h => by have := eq_of_pow_apply_eq hi (by omega) h; omega),
        if_neg (fun h => by have := eq_of_pow_apply_eq hi (by omega) h; omega)]
      norm_num
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · rw [slideShift_pow_of_lt m (by omega) (by omega), slideShift_pow_of_le m le_rfl,
        if_pos rfl]
      norm_num
    rcases Nat.lt_or_ge (i + 1) (minimalPeriod σ c) with h3 | h3
    · rw [slideShift_pow_of_lt m (by omega) h3, slideShift_pow_of_lt m h2 hi,
        if_neg (fun h => by have := eq_of_pow_apply_eq hi (by omega) h; omega),
        if_neg (fun h => by have := eq_of_pow_apply_eq hi (by omega) h; omega)]
      norm_num
    · have h4 : i + 1 = minimalPeriod σ c := by omega
      have h5 : i = minimalPeriod σ c - 1 := by omega
      rw [h4, pow_minimalPeriod_apply, ← h5, slideShift_pow_of_lt m h2 hi,
        if_neg (fun h => by have := eq_of_pow_apply_eq hi (by omega) h; omega), if_pos rfl]
      have := slideShift_pow_of_le (σ := σ) (c := c) m (Nat.zero_le m)
      rw [pow_zero, Equiv.Perm.one_apply] at this
      rw [this]
      norm_num
  · have hq' : ¬ σ.SameCycle c (σ q) := fun h => hq (Equiv.Perm.sameCycle_apply_right.1 h)
    have h1 : ∀ p : F × Fin 3, ¬ σ.SameCycle c p → slideShift σ c m p = 0 := by
      intro p hp
      unfold slideShift
      rw [if_neg, if_neg hp]
      rintro ⟨j, -, rfl⟩
      exact hp ⟨j, by rw [zpow_natCast]⟩
    rw [h1 _ hq, h1 _ hq', if_neg, if_neg]
    · norm_num
    · rintro rfl
      exact hq ⟨-1, by rw [zpow_neg_one]⟩
    · rintro rfl
      exact hq ⟨m, by rw [zpow_natCast]⟩

/-- At the corner after the run the shift of the edge end before the corner is `-1`. -/
theorem slideShift_of_slideJump_eq_one {q : F × Fin 3} (h : slideJump σ c m q = 1) :
    slideShift σ c m q = -1 := by
  rw [slideJump_eq_one_iff.1 h]
  exact slideShift_pow_of_le m le_rfl

/-- At the corner before the run the shift of the edge end before the corner is `1`. -/
theorem slideShift_of_slideJump_eq_neg_one (hle : m + 2 ≤ minimalPeriod σ c) {q : F × Fin 3}
    (h : slideJump σ c m q = -1) : slideShift σ c m q = 1 := by
  rw [(slideJump_eq_neg_one_iff hle).1 h, inv_apply_eq_pow (by omega)]
  exact slideShift_pow_of_lt m (by omega) (by omega)

/-- The shift jumps up at one corner of a face at most. -/
theorem not_slideJump_eq_one {f : F} {k k' : Fin 3} (hk : k ≠ k') :
    ¬ (slideJump σ c m (f, k) = 1 ∧ slideJump σ c m (f, k') = 1) := by
  rintro ⟨h1, h2⟩
  rw [slideJump_eq_one_iff] at h1 h2
  exact hk (Prod.ext_iff.1 (h1.trans h2.symm)).2

/-- The shift jumps down at one corner of a face at most. -/
theorem not_slideJump_eq_neg_one (hle : m + 2 ≤ minimalPeriod σ c) {f : F} {k k' : Fin 3}
    (hk : k ≠ k') : ¬ (slideJump σ c m (f, k) = -1 ∧ slideJump σ c m (f, k') = -1) := by
  rintro ⟨h1, h2⟩
  rw [slideJump_eq_neg_one_iff hle] at h1 h2
  exact hk (Prod.ext_iff.1 (h1.trans h2.symm)).2

/-- The corner before a corner of the cycle of `c`. -/
theorem inv_pow_succ_apply (i : ℕ) : σ⁻¹ ((σ ^ (i + 1)) c) = (σ ^ i) c := by
  rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, inv_mul_cancel,
    Equiv.Perm.one_apply]

variable (σ c) in
/-- The first state of the old block: the entry into the face of the corner before the run. -/
theorem slideOld_zero (x : F → Fin 3 → ℕ) :
    slideOld σ x c 0 = ((σ⁻¹ c).1, (σ⁻¹ c).2 + 1, x (σ⁻¹ c).1 ((σ⁻¹ c).2 + 1)) :=
  if_pos rfl

variable (σ c) in
/-- The later states of the old block: the entries into the faces of the corners of the run and
of the corner after it, at the rank `0`. -/
theorem slideOld_succ (x : F → Fin 3 → ℕ) (i : ℕ) :
    slideOld σ x c (i + 1) = (((σ ^ i) c).1, ((σ ^ i) c).2, 0) := by
  unfold slideOld
  rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]

end Shift

/-! ### Runs -/

section Run

variable {σ : Equiv.Perm (F × Fin 3)} {x : F → Fin 3 → ℕ} {c : F × Fin 3} {m : ℕ}
  (hrun : IsSlideRun σ x c m)

include hrun

/-- The corner numbers vanish at the two corners where the shift jumps. -/
theorem IsSlideRun.eq_zero_of_slideJump_ne_zero {q : F × Fin 3} (h : slideJump σ c m q ≠ 0) :
    x q.1 q.2 = 0 := by
  unfold slideJump at h
  split_ifs at h with h1 h2
  · rw [h1]
    exact hrun.zero_right
  · rw [h2]
    exact hrun.zero_left
  · exact absurd rfl h

/-- The corner after the run and the corner before the run do not lie in one face in such a
way that the strand enters and leaves the run through one and the same arc. -/
theorem IsSlideRun.not_slideJump_add_two (q : F × Fin 3) :
    ¬ (slideJump σ c m q = 1 ∧ slideJump σ c m (q.1, q.2 + 2) = -1) := by
  rintro ⟨h1, h2⟩
  rw [slideJump_eq_one_iff] at h1
  rw [slideJump_eq_neg_one_iff hrun.le] at h2
  apply hrun.ne
  rw [← h1, ← h2]
  exact Prod.ext rfl (add_two_add_one q.2).symm

/-- An edge end with the shift `-1` whose corner is not the corner after the run starts at a
corner of the run. -/
theorem IsSlideRun.exists_pow_eq_of_slideShift {q : F × Fin 3} (h1 : slideShift σ c m q = -1)
    (h2 : slideJump σ c m q = 0) : ∃ i < m, (σ ^ i) c = q := by
  obtain ⟨i, hi, rfl⟩ := slideShift_eq_neg_one_iff.1 h1
  refine ⟨i, lt_of_le_of_ne hi ?_, rfl⟩
  rintro rfl
  rw [slideJump_eq_one_iff.2 rfl] at h2
  exact absurd h2 one_ne_zero

end Run

/-! ### The corners of a glued family of triangles -/

section Corner

variable {side : F → Fin 3 → E} (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)

/-- The partner of the side `k` of the face `f` starts at the corner which follows the corner
`(f, k + 1)` around its vertex. -/
theorem cornerPerm_add_one (f : F) (k : Fin 3) :
    cornerPerm hs hb (f, k + 1) = partner side f k := by
  rw [cornerPerm_apply]
  change partner side f (k + 1 + 2) = partner side f k
  rw [add_one_add_two]

/-- The corner before a corner `q` around its vertex lies at the end of the partner of the side
which starts at `q`. -/
theorem cornerPerm_inv_apply (q : F × Fin 3) :
    (cornerPerm hs hb)⁻¹ q = ((partner side q.1 q.2).1, (partner side q.1 q.2).2 + 1) :=
  rfl

/-- The side which arrives at the vertex of the corner before `c` is the partner of the side
which starts at `c`. -/
theorem partner_cornerPerm_inv (c : F × Fin 3) :
    partner side ((cornerPerm hs hb)⁻¹ c).1 (((cornerPerm hs hb)⁻¹ c).2 + 2) = c :=
  (cornerPerm_apply hs hb ((cornerPerm hs hb)⁻¹ c)).symm.trans
    ((cornerPerm hs hb).apply_symm_apply c)

variable {x : F → Fin 3 → ℕ}
  (hx : ∀ f j, x f j + x f (j + 1) =
    x (partner side f j).1 (partner side f j).2 + x (partner side f j).1 ((partner side f j).2 + 1))
  {c : F × Fin 3} {m : ℕ} (hrun : IsSlideRun (cornerPerm hs hb) x c m)

include hx hrun in
/-- If the corner around which the strand enters the run is itself a corner of the run, it
carries at least two arcs. -/
theorem IsSlideRun.two_le_enter {i : ℕ} (hi : i < m)
    (h : ((cornerPerm hs hb) ^ i) c =
      (((cornerPerm hs hb)⁻¹ c).1, ((cornerPerm hs hb)⁻¹ c).2 + 2)) :
    2 ≤ x ((cornerPerm hs hb)⁻¹ c).1 (((cornerPerm hs hb)⁻¹ c).2 + 2) := by
  have hp := partner_cornerPerm_inv hs hb c
  have h1 := hx ((cornerPerm hs hb)⁻¹ c).1 (((cornerPerm hs hb)⁻¹ c).2 + 2)
  rw [hp, add_two_add_one] at h1
  have h0 := hrun.zero_left
  have hc := hrun.pos 0 (by omega)
  rw [pow_zero, Equiv.Perm.one_apply] at hc
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero, Equiv.Perm.one_apply] at h
    exact (partner_spec (hb ((cornerPerm hs hb)⁻¹ c).1 (((cornerPerm hs hb)⁻¹ c).2 + 2))).1
      (hp.trans h)
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have h2 : ((cornerPerm hs hb) ^ i') c = (c.1, c.2 + 1) := by
    rw [← inv_pow_succ_apply, h, cornerPerm_inv_apply]
    simp only [hp]
  have h3 := hrun.pos i' (by omega)
  rw [h2] at h3
  dsimp only at h3
  omega

include hx hrun in
/-- If the corner around which the strand leaves the run is itself a corner of the run, it
carries at least two arcs. -/
theorem IsSlideRun.two_le_exit {i : ℕ} (hi : i < m)
    (h : ((cornerPerm hs hb) ^ i) c =
      ((((cornerPerm hs hb) ^ m) c).1, (((cornerPerm hs hb) ^ m) c).2 + 1)) :
    2 ≤ x (((cornerPerm hs hb) ^ m) c).1 ((((cornerPerm hs hb) ^ m) c).2 + 1) := by
  have hp : partner side (((cornerPerm hs hb) ^ m) c).1 (((cornerPerm hs hb) ^ m) c).2 =
      ((cornerPerm hs hb) ^ (i + 1)) c := by
    rw [← cornerPerm_add_one hs hb, ← h, pow_succ', Equiv.Perm.mul_apply]
  have h1 := hx (((cornerPerm hs hb) ^ m) c).1 (((cornerPerm hs hb) ^ m) c).2
  have h0 := hrun.zero_right
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h2 : ((cornerPerm hs hb) ^ m') c =
      ((partner side (((cornerPerm hs hb) ^ (m' + 1)) c).1
        (((cornerPerm hs hb) ^ (m' + 1)) c).2).1,
      (partner side (((cornerPerm hs hb) ^ (m' + 1)) c).1
        (((cornerPerm hs hb) ^ (m' + 1)) c).2).2 + 1) := by
    rw [← inv_pow_succ_apply, cornerPerm_inv_apply]
  have h3 := hrun.pos m' (by omega)
  rw [h2] at h3
  dsimp only at h3
  have h4 : i + 1 < m' + 1 := by
    rcases Nat.lt_or_ge (i + 1) (m' + 1) with h4 | h4
    · exact h4
    · have h5 : i + 1 = m' + 1 := by omega
      rw [h5] at hp
      exact absurd hp (partner_spec (hb _ _)).1
  have h5 := hrun.pos (i + 1) h4
  rw [← hp] at h5
  omega

include hx hrun in
/-- The side which starts at the corner after the run carries a point. -/
theorem IsSlideRun.one_le_exit :
    1 ≤ x (((cornerPerm hs hb) ^ m) c).1 ((((cornerPerm hs hb) ^ m) c).2 + 1) := by
  have h1 := hx (((cornerPerm hs hb) ^ m) c).1 (((cornerPerm hs hb) ^ m) c).2
  have h0 := hrun.zero_right
  have h2 := cornerPerm_inv_apply hs hb (((cornerPerm hs hb) ^ m) c)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, Equiv.Perm.one_apply] at h1 h0 h2 ⊢
    have h3 := hrun.pos_enter
    rw [h2] at h3
    simp only [add_one_add_two] at h3
    omega
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [inv_pow_succ_apply] at h2
    have h3 := hrun.pos m' (by omega)
    rw [h2] at h3
    dsimp only at h3
    omega

include hrun in
/-- The corner at the start of the side through which the strand enters the run carries an
arc. -/
theorem IsSlideRun.one_le_of_slideJump_add_one {f : F} {k : Fin 3}
    (h : slideJump (cornerPerm hs hb) c m (f, k + 1) = -1) : 1 ≤ x f k := by
  rw [slideJump_eq_neg_one_iff hrun.le] at h
  have h1 := hrun.pos_enter
  rw [← h] at h1
  dsimp only at h1
  rwa [add_one_add_two] at h1

include hx hrun in
/-- The corner at the end of the side through which the strand leaves the run carries an
arc. -/
theorem IsSlideRun.one_le_of_slideJump_add_two {f : F} {k : Fin 3}
    (h : slideJump (cornerPerm hs hb) c m (f, k + 2) = 1) : 1 ≤ x f k := by
  rw [slideJump_eq_one_iff] at h
  have h1 := hrun.one_le_exit hs hb hx
  rw [← h] at h1
  dsimp only at h1
  rwa [add_two_add_one] at h1

include hx hrun in
/-- A corner of the run around which the strand enters the run carries two arcs. -/
theorem IsSlideRun.two_le_of_slideJump_add_one {f : F} {k : Fin 3}
    (hsh : slideShift (cornerPerm hs hb) c m (f, k) = -1)
    (h0 : slideJump (cornerPerm hs hb) c m (f, k) = 0)
    (h : slideJump (cornerPerm hs hb) c m (f, k + 1) = -1) : 2 ≤ x f k := by
  obtain ⟨i, hi, hq⟩ := hrun.exists_pow_eq_of_slideShift hsh h0
  rw [slideJump_eq_neg_one_iff hrun.le] at h
  have h1 := hrun.two_le_enter hs hb hx hi (by
    rw [hq, ← h]
    exact Prod.ext rfl (add_one_add_two k).symm)
  rw [← h] at h1
  dsimp only at h1
  rwa [add_one_add_two] at h1

include hx hrun in
/-- A corner of the run around which the strand leaves the run carries two arcs. -/
theorem IsSlideRun.two_le_of_slideJump_add_two {f : F} {k : Fin 3}
    (hsh : slideShift (cornerPerm hs hb) c m (f, k) = -1)
    (h0 : slideJump (cornerPerm hs hb) c m (f, k) = 0)
    (h : slideJump (cornerPerm hs hb) c m (f, k + 2) = 1) : 2 ≤ x f k := by
  obtain ⟨i, hi, hq⟩ := hrun.exists_pow_eq_of_slideShift hsh h0
  rw [slideJump_eq_one_iff] at h
  have h1 := hrun.two_le_exit hs hb hx hi (by
    rw [hq, ← h]
    exact Prod.ext rfl (add_two_add_one k).symm)
  rw [← h] at h1
  dsimp only at h1
  rwa [add_two_add_one] at h1

include hx hrun in
/-- The corner numbers after the slide are non-negative. -/
theorem IsSlideRun.cornerNumber_nonneg (f : F) (k : Fin 3) :
    0 ≤ (x f k : ℤ) + slideShift (cornerPerm hs hb) c m (f, k) +
      slideJump (cornerPerm hs hb) c m (f, k) + slideJump (cornerPerm hs hb) c m (f, k + 1) -
      slideJump (cornerPerm hs hb) c m (f, k + 2) := by
  have a1 := neg_one_le_slideShift (σ := cornerPerm hs hb) (c := c) (m := m) (f, k)
  have a2 := slideShift_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (f, k)
  have b1 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (f, k)
  have b2 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (f, k)
  have b3 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (f, k + 1)
  have b4 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (f, k + 1)
  have b5 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (f, k + 2)
  have b6 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (f, k + 2)
  have c0 := hrun.eq_zero_of_slideJump_ne_zero (q := (f, k))
  have d1 := slideShift_of_slideJump_eq_one (σ := cornerPerm hs hb) (c := c) (m := m) (q := (f, k))
  have d2 := slideShift_of_slideJump_eq_neg_one hrun.le (q := (f, k))
  have e1 := hrun.not_slideJump_add_two (f, k + 2)
  dsimp only at c0 e1
  rw [add_two_add_two] at e1
  have g1 := not_slideJump_eq_one (σ := cornerPerm hs hb) (c := c) (m := m) (f := f)
    (ne_add_one_fin_three k)
  have g2 := not_slideJump_eq_one (σ := cornerPerm hs hb) (c := c) (m := m) (f := f)
    (ne_add_two_fin_three k)
  have g3 := not_slideJump_eq_neg_one hrun.le (f := f) (ne_add_one_fin_three k)
  have g4 := not_slideJump_eq_neg_one hrun.le (f := f) (ne_add_two_fin_three k)
  have h1 := hrun.one_le_of_slideJump_add_one hs hb (f := f) (k := k)
  have h2 := hrun.one_le_of_slideJump_add_two hs hb hx (f := f) (k := k)
  have h3 := hrun.two_le_of_slideJump_add_one hs hb hx (f := f) (k := k)
  have h4 := hrun.two_le_of_slideJump_add_two hs hb hx (f := f) (k := k)
  have h5 : slideShift (cornerPerm hs hb) c m (f, k) = -1 →
      slideJump (cornerPerm hs hb) c m (f, k) = 0 → 1 ≤ x f k := by
    intro h5 h6
    obtain ⟨i, hi, hq⟩ := hrun.exists_pow_eq_of_slideShift h5 h6
    have := hrun.pos i hi
    rw [hq] at this
    exact this
  omega

include hx hrun in
/-- **The corner numbers after a slide.**  The numbers of points on the sides after the slide of
a run across its vertex, the old numbers changed by the shifts of the two ends of each side,
are again the numbers of points of a system of corner numbers. -/
theorem IsSlideRun.exists_cornerNumbers :
    ∃ x' : F → Fin 3 → ℕ, ∀ f k, ((x' f k + x' f (k + 1) : ℕ) : ℤ) =
      (x f k + x f (k + 1) : ℕ) + slideShift (cornerPerm hs hb) c m (f, k) +
        slideShift (cornerPerm hs hb) c m (partner side f k) := by
  refine ⟨fun f k => ((x f k : ℤ) + slideShift (cornerPerm hs hb) c m (f, k) +
      slideJump (cornerPerm hs hb) c m (f, k) + slideJump (cornerPerm hs hb) c m (f, k + 1) -
      slideJump (cornerPerm hs hb) c m (f, k + 2)).toNat, fun f k => ?_⟩
  have h1 := hrun.cornerNumber_nonneg hs hb hx f k
  have h2 := hrun.cornerNumber_nonneg hs hb hx f (k + 1)
  have h3 := slideShift_apply hrun.le (f, k + 1)
  rw [cornerPerm_add_one] at h3
  rw [add_one_add_one, add_one_add_two] at h2
  dsimp only
  rw [add_one_add_one, add_one_add_two]
  push_cast
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, h3]
  ring

include hx hrun in
/-- **The old block.**  Before the slide, the strand of the run enters the face of the corner
before the run at the state `slideOld 0`, passes through the states `slideOld 1`, …,
`slideOld (m + 1)` at the edge ends of the run, and leaves the face of the corner after the run
to the state `slideOut`. -/
theorem IsSlideRun.isItineraryStep_slideOld :
    (∀ i ≤ m, IsItineraryStep side (fun f k => x f k + x f (k + 1))
      (slideOld (cornerPerm hs hb) x c i) (slideOld (cornerPerm hs hb) x c (i + 1))) ∧
    IsItineraryStep side (fun f k => x f k + x f (k + 1))
      (slideOld (cornerPerm hs hb) x c (m + 1)) (slideOut side (cornerPerm hs hb) x c m) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [slideOld_zero, slideOld_succ, pow_zero, Equiv.Perm.one_apply]
      have hp := partner_cornerPerm_inv hs hb c
      have hsp := partner_spec (hb ((cornerPerm hs hb)⁻¹ c).1 (((cornerPerm hs hb)⁻¹ c).2 + 2))
      rw [hp] at hsp
      have h0 := hrun.zero_left
      have h1 := hrun.pos_enter
      refine ⟨((cornerPerm hs hb)⁻¹ c).2 + 2,
        x ((cornerPerm hs hb)⁻¹ c).1 (((cornerPerm hs hb)⁻¹ c).2 + 2) - 1, Or.inl ⟨?_, ?_, ?_⟩,
        hsp.1, hsp.2, ?_⟩
      · exact (add_one_add_one _).symm
      · dsimp only
        rw [add_one_add_one]
        omega
      · dsimp only
        rw [add_one_add_one, add_one_add_two, add_two_add_one]
        omega
      · dsimp only
        rw [add_two_add_one]
        omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [slideOld_succ, slideOld_succ]
      have h1 := hrun.pos i' (by omega)
      have hσ : ((cornerPerm hs hb) ^ (i' + 1)) c =
          partner side (((cornerPerm hs hb) ^ i') c).1 ((((cornerPerm hs hb) ^ i') c).2 + 2) := by
        rw [pow_succ', Equiv.Perm.mul_apply, cornerPerm_apply]
      have hsp := partner_spec
        (hb (((cornerPerm hs hb) ^ i') c).1 ((((cornerPerm hs hb) ^ i') c).2 + 2))
      rw [← hσ] at hsp
      refine ⟨(((cornerPerm hs hb) ^ i') c).2 + 2,
        x (((cornerPerm hs hb) ^ i') c).1 ((((cornerPerm hs hb) ^ i') c).2 + 2) +
          x (((cornerPerm hs hb) ^ i') c).1 (((cornerPerm hs hb) ^ i') c).2 - 1,
        Or.inr ⟨rfl, ?_, ?_⟩, hsp.1, hsp.2, ?_⟩
      · dsimp only
        rw [add_two_add_one]
        omega
      · dsimp only
        rw [add_one_add_one, add_two_add_one]
        omega
      · dsimp only
        rw [add_two_add_one]
        omega
  · rw [slideOld_succ]
    have h0 := hrun.zero_right
    have h1 := hrun.one_le_exit hs hb hx
    have hsp := partner_spec
      (hb (((cornerPerm hs hb) ^ m) c).1 ((((cornerPerm hs hb) ^ m) c).2 + 1))
    refine ⟨(((cornerPerm hs hb) ^ m) c).2 + 1,
      x (((cornerPerm hs hb) ^ m) c).1 ((((cornerPerm hs hb) ^ m) c).2 + 1) - 1,
      Or.inl ⟨rfl, ?_, ?_⟩, hsp.1, hsp.2, ?_⟩
    · dsimp only
      omega
    · dsimp only
      rw [add_one_add_one, add_two_add_one]
      omega
    · unfold slideOut
      dsimp only
      rw [add_one_add_one]
      omega

end Corner

end Surface
