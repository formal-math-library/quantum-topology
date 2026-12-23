/-
Exchanging at an interior point whose chords lead to two other points only.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.BlockSwap
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.ContractNest

/-!
# Exchange at a point with two partners

All chords at an interior point `x` lead to `y` or to `z`, the three in different gaps, which follow
one another in the order `y`, `z`, `x`.  On each level the interval from `z` to `x` or the one from
`x` to `y` is closed, so the two may be exchanged.  Then the points before `x` in its gap that are
joined at one level to the gap of `y` have their chords inside one gap, and contracting these
lowers the weight by twice their number.

## Main definitions

* `LowDimensionalTopology.Matching.exchangeCuts`: the three cuts.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_exchange`: the exchange with the drop of the weight.
-/

namespace LowDimensionalTopology.Matching

open Equiv

variable {n : ℕ}

/-- Read from the first cut a side keeps its change. -/
theorem BlockCuts.rot_side (C : BlockCuts n) (R : Rim n) (u v q : Point n) :
    (decide (C.rot (R.key u) < C.rot (R.key q)) != decide (C.rot (R.key v) < C.rot (R.key q))) =
      (R.side u v q != (C.isBefore (R.key u) != C.isBefore (R.key v))) := by
  rw [C.decide_rot_lt (R.key_bounds u) (R.key_bounds q),
    C.decide_rot_lt (R.key_bounds v) (R.key_bounds q), bne_bne_shift]
  rfl

/-- The cuts at the three points of an exchange: at `y`, at `z`, and just after `x`. -/
def exchangeCuts (x y z : Fin n × ℤ)
    (h : (((z.1 : ℕ) : ℤ) - y.1) % n < (((x.1 : ℕ) : ℤ) - y.1) % n) : BlockCuts n where
  j := y.1 + 1
  a := ((((z.1 : ℕ) : ℤ) - y.1) % n).toNat
  b := ((((x.1 : ℕ) : ℤ) - y.1) % n).toNat
  i := y.2
  i₁ := z.2
  i₂ := x.2 + 1
  one_le := Nat.le_add_left 1 _
  j_le := y.1.isLt
  a_le := Int.toNat_le_toNat h.le
  b_le := by
    have := x.1.isLt
    have := Int.emod_lt_of_pos (((x.1 : ℕ) : ℤ) - y.1) (b := (n : ℤ)) (by omega)
    omega

/-- The residue of a difference of two numbers below `n`. -/
theorem sub_emod_eq {a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a : ℤ) - b) % n = if b ≤ a then (a : ℤ) - b else a + n - b := by
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    ring

namespace Sheet

variable {R : Rim n} (S : Sheet R)

section

variable {C : BlockCuts n} {k : ZMod n} {u v : Point n}

/-- The interval of two ends of a chord is closed on its level. -/
theorem inFirst_closed (hu : u ∈ R.levelPts S.pts k) (huv : S.mate k u = v)
    (h : ∀ p, p ≠ u → p ≠ v → C.inFirst (R.key p) =
      (decide (C.rot (R.key u) < C.rot (R.key p)) != decide (C.rot (R.key v) < C.rot (R.key p))))
    (huu : C.inFirst (R.key u) = C.inFirst (R.key v)) : S.IsClosedAt k C.inFirst := by
  intro p hp
  by_cases h₁ : p = u
  · rw [h₁, huv, huu]
  by_cases h₂ : p = v
  · rw [h₂, ← huv, S.mate_mate k u hu, huv, huu]
  have h₃ : S.mate k p ≠ u := fun e => h₂ (by rw [← huv, ← e, S.mate_mate k p hp])
  have h₄ : S.mate k p ≠ v := fun e =>
    h₁ (by rw [← S.mate_mate k p hp, e, ← huv, S.mate_mate k u hu])
  rw [h p h₁ h₂, h _ h₃ h₄, C.rot_side, C.rot_side]
  have := S.side_mate hu hp h₁ (huv.symm ▸ h₂)
  rw [huv] at this
  rw [this]

/-- The interval after a chord from the first place is closed on its level. -/
theorem inSecond_closed (hu : u ∈ R.levelPts S.pts k) (huv : S.mate k u = v)
    (h : ∀ p, p ≠ u → p ≠ v → C.inSecond (R.key p) =
      decide (C.rot (R.key u) < C.rot (R.key p)))
    (hv : ∀ p, p ≠ v → C.rot (R.key v) < C.rot (R.key p))
    (huu : C.inSecond (R.key u) = C.inSecond (R.key v)) : S.IsClosedAt k C.inSecond := by
  intro p hp
  by_cases h₁ : p = u
  · rw [h₁, huv, huu]
  by_cases h₂ : p = v
  · rw [h₂, ← huv, S.mate_mate k u hu, huv, huu]
  have h₃ : S.mate k p ≠ u := fun e => h₂ (by rw [← huv, ← e, S.mate_mate k p hp])
  have h₄ : S.mate k p ≠ v := fun e =>
    h₁ (by rw [← S.mate_mate k p hp, e, ← huv, S.mate_mate k u hu])
  have hs := S.side_mate hu hp h₁ (huv.symm ▸ h₂)
  rw [huv] at hs
  have e₁ := C.rot_side R u v (S.mate k p)
  have e₂ := C.rot_side R u v p
  rw [hs, ← e₂, decide_eq_true (hv p h₂), decide_eq_true (hv _ h₄)] at e₁
  rw [h p h₁ h₂, h _ h₃ h₄]
  simpa using e₁

end

/-- **Exchange at a point with two partners.**  Exchanging the two intervals at `x` gives a sheet
on the relabelled rim that is lighter by twice the number of the points `P` up to `x` in its gap
with a chord at the level `k₀` to the gap of `y`.  On every level one interval is closed. -/
theorem exists_exchange [NeZero n] (hS : S.IsSpherical) {x y z : Fin n × ℤ} (hx : x ∈ S.pts)
    (hyx : y.1 ≠ x.1) (hzx : z.1 ≠ x.1) (hzy : z.1 ≠ y.1)
    (hcyc : (((z.1 : ℕ) : ℤ) - y.1) % n < (((x.1 : ℕ) : ℤ) - y.1) % n)
    (hall : ∀ k, S.mate k (.inl x) = .inl y ∨ S.mate k (.inl x) = .inl z)
    {k₀ : ZMod n} (hk₀ : S.mate k₀ (.inl x) = .inl y) (P : Finset ℤ)
    (hP : ∀ i ∈ P, (x.1, i) ∈ S.pts ∧ i ≤ x.2 ∧
      ∃ j, S.mate k₀ (.inl (x.1, i)) = .inl (y.1, j)) :
    (∀ k, (S.mate k (.inl x) = .inl y → S.IsClosedAt k (exchangeCuts x y z hcyc).inSecond) ∧
      (S.mate k (.inl x) = .inl z → S.IsClosedAt k (exchangeCuts x y z hcyc).inFirst)) ∧
    ∃ S' : Sheet (R.relabel (exchangeCuts x y z hcyc).vertexPerm),
      S'.IsSpherical ∧ S'.weight + 2 * P.card ≤ S.weight := by
  set C := exchangeCuts x y z hcyc with hC
  have hCj : (C.j : ℤ) = y.1 + 1 := Nat.cast_succ (y.1 : ℕ)
  have hCi : C.i = y.2 := rfl
  have hC₁ : C.i₁ = z.2 := rfl
  have hC₂ : C.i₂ = x.2 + 1 := rfl
  have ey := y.1.isLt
  have ez := z.1.isLt
  have ex := x.1.isLt
  have nyx : (y.1 : ℕ) ≠ x.1 := fun e => hyx (Fin.ext e)
  have nzx : (z.1 : ℕ) ≠ x.1 := fun e => hzx (Fin.ext e)
  have nzy : (z.1 : ℕ) ≠ y.1 := fun e => hzy (Fin.ext e)
  have ha : (C.a : ℤ) = if (y.1 : ℕ) ≤ z.1 then (z.1 : ℤ) - y.1 else z.1 + n - y.1 := by
    simp only [hC, exchangeCuts]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), sub_emod_eq ez ey]
  have hb : (C.b : ℤ) = if (y.1 : ℕ) ≤ x.1 then (x.1 : ℤ) - y.1 else x.1 + n - y.1 := by
    simp only [hC, exchangeCuts]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), sub_emod_eq ex ey]
  have hab : (C.a : ℤ) < C.b := by
    simp only [hC, exchangeCuts]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact hcyc
  -- the three points read from the first cut
  have hsite : ∀ g : Fin n, g ≠ y.1 → ∀ i, C.site (R.key (.inl (g, i))) =
      2 * (g : ℤ) + 1 + if (g : ℕ) < y.1 then 2 * (n : ℤ) else 0 := by
    intro g hg i
    have : (g : ℕ) ≠ y.1 := fun e => hg (Fin.ext e)
    simp only [BlockCuts.site, BlockCuts.isBefore, hCj, hCi, Rim.key, ofLex_toLex,
      decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
    split_ifs <;> omega
  have hsy : ∀ i, C.site (R.key (.inl (y.1, i))) =
      2 * (y.1 : ℤ) + 1 + if i < y.2 then 2 * (n : ℤ) else 0 := by
    intro i
    simp only [BlockCuts.site, BlockCuts.isBefore, hCj, hCi, Rim.key, ofLex_toLex,
      decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
    split_ifs <;> omega
  have hrot : ∀ p, C.rot (R.key p) = toLex (C.site (R.key p), (ofLex (R.key p)).2) := fun p => rfl
  have hrx : C.rot (R.key (.inl x)) = toLex (2 * ((C.j : ℤ) + C.b) - 1, x.2) := by
    rw [hrot, hsite x.1 hyx.symm]
    simp only [hCj, Rim.key, ofLex_toLex] at ha hb ⊢
    rw [hb]
    congr 2
    split_ifs <;> omega
  have hrz : C.rot (R.key (.inl z)) = toLex (2 * ((C.j : ℤ) + C.a) - 1, z.2) := by
    rw [hrot, hsite z.1 hzy]
    simp only [hCj, Rim.key, ofLex_toLex] at ha hb ⊢
    rw [ha]
    congr 2
    split_ifs <;> omega
  have hry : C.rot (R.key (.inl y)) = toLex (2 * (C.j : ℤ) - 1, C.i) := by
    rw [hrot, hsy, if_neg (lt_irrefl _)]
    simp only [hCj, hCi, Rim.key, ofLex_toLex]
    congr 2
    omega
  have hmin : ∀ p, C.rot (R.key (.inl y)) ≤ C.rot (R.key p) := fun p => by
    rw [hry, hrot, Prod.Lex.toLex_le_toLex]
    have hb := C.site_bounds (R.key_bounds p)
    have hr := R.key_bounds p
    revert hb hr
    generalize R.key p = u
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := toLex.surjective u
    simp only [BlockCuts.site, BlockCuts.isBefore, ofLex_toLex, decide_eq_true_eq,
      Prod.Lex.toLex_lt_toLex]
    intro hb hr
    split_ifs at hb ⊢ <;> omega
  have hF : ∀ p, C.inFirst (R.key p) = true ↔ C.rot (R.key (.inl z)) ≤ C.rot (R.key p) ∧
      C.rot (R.key p) ≤ C.rot (R.key (.inl x)) := fun p => by
    rw [C.inFirst_iff, hrz, hrx, hrot]
    simp only [Prod.Lex.toLex_le_toLex, hC₁, hC₂]
    omega
  have hG : ∀ p, C.inSecond (R.key p) = true ↔ C.rot (R.key (.inl x)) < C.rot (R.key p) :=
    fun p => by
      rw [C.inSecond_iff, hrx, hrot]
      simp only [Prod.Lex.toLex_lt_toLex, hC₂] at hab ⊢
      omega
  have hinj : ∀ {p q : Point n}, C.rot (R.key p) = C.rot (R.key q) → p = q := fun {p q} e => by
    by_contra hne
    have h₁ := C.decide_rot_lt (R.key_bounds p) (R.key_bounds q)
    have h₂ := C.decide_rot_lt (R.key_bounds q) (R.key_bounds p)
    rcases (R.key_injective.ne hne).lt_or_gt with h | h <;>
      simp [e, h, h.not_gt] at h₁ h₂ <;>
      revert h₁ h₂ <;> cases C.isBefore (R.key p) <;> cases C.isBefore (R.key q) <;> simp
  have hzx' : C.rot (R.key (.inl z)) < C.rot (R.key (.inl x)) := by
    rw [hrz, hrx, Prod.Lex.toLex_lt_toLex]; omega
  have hcl₁ : ∀ k, S.mate k (.inl x) = .inl z → S.IsClosedAt k C.inFirst := fun k hk => by
    refine S.inFirst_closed ((R.inl_mem_levelPts S.pts k).2 hx) hk (fun p h₁ h₂ => ?_) ?_
    · rw [Bool.eq_iff_iff, hF]
      rcases lt_or_gt_of_ne (fun e => h₁ (hinj e)) with a | a <;>
        rcases lt_or_gt_of_ne (fun e => h₂ (hinj e)) with b | b <;>
        simp [a, b, a.not_gt, b.not_gt, a.le, b.le, a.not_ge, b.not_ge]
      exact absurd (hzx'.trans a) b.not_gt
    · rw [Bool.eq_iff_iff, hF, hF]
      simp [hzx'.le]
  have hcl₂ : ∀ k, S.mate k (.inl x) = .inl y → S.IsClosedAt k C.inSecond := fun k hk => by
    refine S.inSecond_closed ((R.inl_mem_levelPts S.pts k).2 hx) hk (fun p _ _ => ?_)
      (fun p hp => lt_of_le_of_ne (hmin p) fun e => hp (hinj e).symm) ?_
    · rw [Bool.eq_iff_iff, hG, decide_eq_true_eq]
    · rw [Bool.eq_iff_iff, hG, hG]
      simp [(hmin (.inl x)).not_gt]
  refine ⟨fun k => ⟨hcl₂ k, hcl₁ k⟩, ?_⟩
  obtain ⟨π, hπ, hgap⟩ := S.exists_blockSwap C fun k =>
    (hall k).symm.imp (hcl₁ k) (hcl₂ k)
  have hy : y ∈ S.pts := (R.inl_mem_levelPts S.pts k₀).1
    (hk₀ ▸ S.mate_mem k₀ _ ((R.inl_mem_levelPts S.pts k₀).2 hx))
  -- where the ends of the chords of `P` go
  have hnew : ∀ i ∈ P, ∃ j, i ∈ P ∧ (y.1, j) ∈ S.pts ∧
      S.mate k₀ (.inl (x.1, i)) = .inl (y.1, j) ∧ (π (x.1, i)).1 = (π (y.1, j)).1 ∧
      (π (x.1, i)).1 = (π y).1 ∧ (π (x.1, i)).2 < (π (y.1, j)).2 := by
    intro i hi
    obtain ⟨hiS, hix, j, hj⟩ := hP i hi
    have hjS : (y.1, j) ∈ S.pts := (R.inl_mem_levelPts S.pts k₀).1
      (hj ▸ S.mate_mem k₀ _ ((R.inl_mem_levelPts S.pts k₀).2 hiS))
    have sx : C.site (R.key (.inl (x.1, i))) = 2 * ((C.j : ℤ) + C.b) - 1 := by
      have := congrArg (fun u => (ofLex u).1) hrx
      simp only [hrot, ofLex_toLex] at this
      rwa [hsite x.1 hyx.symm] at this ⊢
    have iW : C.inFirst (R.key (.inl (x.1, i))) = true := by
      rw [hF, hrot (.inl (x.1, i)), sx, hrz, hrx]
      simp only [Prod.Lex.toLex_le_toLex, Rim.key, ofLex_toLex, true_and]
      omega
    have iY : C.inSecond (R.key (.inl (x.1, i))) = false := C.inSecond_of_inFirst iW
    have jY : C.inSecond (R.key (.inl (y.1, j))) = false := by
      rw [← hj, hcl₂ k₀ hk₀ _ ((R.inl_mem_levelPts S.pts k₀).2 hiS), iY]
    have jy : y.2 ≤ j := by
      by_contra hlt
      refine Bool.eq_false_iff.1 jY ?_
      rw [hG, hrx, hrot, hsy, if_pos (by omega)]
      simp only [Prod.Lex.toLex_lt_toLex, Rim.key, ofLex_toLex, hCj] at hb ⊢
      rw [hb]
      split_ifs <;> omega
    have jF : C.inFirst (R.key (.inl (y.1, j))) = false := by
      rw [Bool.eq_false_iff, Ne, hF, hrot (.inl (y.1, j)), hsy, if_neg (by omega), hrz]
      simp only [Prod.Lex.toLex_le_toLex, hCj] at ha ⊢
      rw [ha]
      split_ifs <;> omega
    have yW : C.inFirst (R.key (.inl y)) = false := by
      rw [Bool.eq_false_iff, Ne, hF, hry, hrz]
      simp only [Prod.Lex.toLex_le_toLex]
      intro h
      rcases h.1 with h' | h'
      · omega
      · have : (0 : ℤ) < C.a := by rw [ha]; split_ifs <;> omega
        omega
    have yY : C.inSecond (R.key (.inl y)) = false := by
      rw [Bool.eq_false_iff, Ne, hG]; exact (hmin _).not_gt
    have nx : C.newSite (R.key (.inl (x.1, i))) = 2 * ((C.j : ℤ) + n) - 1 := by
      simp only [BlockCuts.newSite, iW, if_true, sx]; ring
    have wx : C.isWrapped (R.key (.inl (x.1, i))) = true := by
      simp only [BlockCuts.isWrapped, nx, decide_eq_true_eq]; omega
    have nj : C.newSite (R.key (.inl (y.1, j))) = 2 * (C.j : ℤ) - 1 := by
      simp only [BlockCuts.newSite, jF, jY, hsy, if_neg (not_lt.2 jy), Bool.false_eq_true,
        if_false, hCj]; ring
    have ny : C.newSite (R.key (.inl y)) = 2 * (C.j : ℤ) - 1 := by
      simp only [BlockCuts.newSite, yW, yY, Bool.false_eq_true, if_false, add_zero]
      rw [hsy, if_neg (lt_irrefl _)]
      rw [hCj]; ring
    have wj : C.isWrapped (R.key (.inl (y.1, j))) = false := by
      simp only [BlockCuts.isWrapped, nj, decide_eq_false_iff_not]; omega
    have wy : C.isWrapped (R.key (.inl y)) = false := by
      simp only [BlockCuts.isWrapped, ny, decide_eq_false_iff_not]; omega
    obtain ⟨g₁, ord⟩ := hgap _ hiS
    obtain ⟨g₂, -⟩ := hgap _ hjS
    obtain ⟨g₃, -⟩ := hgap _ hy
    simp only [BlockCuts.orderSite, nx, nj, ny, wx, wj, wy, if_true, Bool.false_eq_true,
      if_false] at g₁ g₂ g₃
    have e₂ : (π (x.1, i)).1 = (π (y.1, j)).1 := Fin.ext (by omega)
    refine ⟨j, hi, hjS, hj, e₂, Fin.ext (by omega), (ord _ hjS e₂).2 ?_⟩
    simp only [BlockCuts.order, BlockCuts.orderSite, BlockCuts.rank, BlockCuts.blockRank, nx, nj,
      wx, wj, iW, jF, jY, Prod.Lex.toLex_lt_toLex, if_true, Bool.false_eq_true, if_false]
    omega
  let T := S.relabel hπ
  obtain ⟨S', hS', hw⟩ := exists_weight_add_two_mul_le (S.isSpherical_relabel hπ hS) (k := k₀)
    (g := (π y).1) (P.image fun i => (π (x.1, i)).2) fun l hl => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨j, -, hjS, hj, e₁, e₂, e₃⟩ := hnew i hi
      have hii : ((π y).1, (π (x.1, i)).2) = π (x.1, i) := Prod.ext e₂.symm rfl
      refine ⟨?_, (π (y.1, j)).2, e₃, ?_⟩
      · rw [hii]; simpa using (hP i hi).1
      · rw [hii, ← relabelPt_inl C.vertexPerm π, relabel_mate, hj, relabelPt_inl]
        exact congrArg Sum.inl (Prod.ext (e₁.symm.trans e₂) rfl)
  refine ⟨S', hS', ?_⟩
  rw [Finset.card_image_of_injOn fun i hi i' hi' e => ?_, S.weight_relabel] at hw
  · exact hw
  · obtain ⟨j, -, -, -, -, a₁, -⟩ := hnew i hi
    obtain ⟨j', -, -, -, -, a₂, -⟩ := hnew i' hi'
    exact congrArg Prod.snd (π.injective (Prod.ext (a₁.trans a₂.symm) e) :
      ((x.1, i) : Fin n × ℤ) = (x.1, i'))

end Sheet

end LowDimensionalTopology.Matching
