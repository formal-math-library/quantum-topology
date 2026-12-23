/-
Two neighbouring legs standing in a sub-box at the wall.
-/
import Canon.Lemmas.Skein.SLnCut.WallPictures

/-!
# Two neighbouring legs in a sub-box

Two legs `i`, `j` follow, inside a thin sub-box at the wall, two strands of a wall picture, which
end at the heights of their wall positions; the other legs pass outside its heights.

## Main definitions

* `Skein.WallTangle.pairTangle`: the tangle.

## Main results

* `Skein.WallTangle.frames_pairTangle_inter`, `frames_pairTangle_diff`: inside and outside.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n k : ℕ}

/-- The thin sub-box at the height `h₀`. -/
def thinBox (h₀ ν : ℝ) (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) : SubBox where
  lam := 1 / 4
  mu := 1
  nu := ν
  y₀ := 0
  h₀ := h₀
  lam_pos := by norm_num
  mu_pos := one_pos
  nu_pos := hν
  lam_lt := by norm_num
  mu_le := by norm_num
  nu_le := hb

/-- The position along the wall of a strand from `a` to `c` of the thin sub-box. -/
def pairY (a c x : ℝ) : ℝ :=
  a + (c - a) * smoothTransition (4 * x - 1)

/-- The height of a strand ending at the height `a` of the thin sub-box at `h₀`. -/
def pairG (h₀ ν a x : ℝ) : ℝ :=
  h₀ + ν * (a * smoothTransition (5 / 2 - 4 * x))

/-- The position of a strand of the pair is smooth. -/
theorem contDiff_pairY (a c : ℝ) : ContDiff ℝ ∞ (pairY a c) :=
  contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The height of a strand of the pair is smooth. -/
theorem contDiff_pairG (h₀ ν a : ℝ) : ContDiff ℝ ∞ (pairG h₀ ν a) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))))

/-- From `1 / 2` on a strand of the pair has its end position. -/
theorem pairY_of_ge {a c x : ℝ} (hx : 1 / 2 ≤ x) : pairY a c x = c := by
  simp [pairY, smoothTransition.one_of_one_le (show 1 ≤ 4 * x - 1 by linarith)]

/-- From `5 / 8` on a strand of the pair has the height of the box. -/
theorem pairG_of_ge {h₀ ν a x : ℝ} (hx : 5 / 8 ≤ x) : pairG h₀ ν a x = h₀ := by
  simp [pairG, smoothTransition.zero_of_nonpos (show 5 / 2 - 4 * x ≤ 0 by linarith)]

/-- In the sub-box a leg of the pair is the strand of the picture. -/
theorem stagePoint_pair {h₀ ν : ℝ} (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) {a c l t : ℝ}
    (ht : t ≤ 4) :
    stagePoint (pairY a c) (pairG h₀ ν a) l (t / 4) =
      (thinBox h₀ ν hν hb).toModel (wallStrandPoint a c a t) := by
  rw [stagePoint, stageY_of_le (by linarith), stageH_of_le (by linarith)]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · show t / 4 = 1 / 4 * t
      ring
    · show pairY a c (t / 4) = 0 + 1 * (a + (c - a) * smoothTransition (t - 1))
      rw [pairY, show 4 * (t / 4) - 1 = t - 1 by ring]
      ring
  · show pairG h₀ ν a (t / 4) = h₀ + ν * (a * smoothTransition (5 / 2 - t))
    rw [pairG, show 4 * (t / 4) = t by ring]

/-- In the sub-box the velocity of a leg of the pair is that of the strand of the picture, scaled by
`4`. -/
theorem stageVelocity_pair {h₀ ν : ℝ} (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) {a c l t : ℝ}
    (ht : t < 4) :
    (1 / 4 : ℝ) • stageVelocity (pairY a c) (pairG h₀ ν a) l (t / 4) =
      (thinBox h₀ ν hν hb).linear (deriv (wallStrandPoint a c a) t) := by
  have h1 : HasDerivAt (fun u => stagePoint (pairY a c) (pairG h₀ ν a) l (u / 4))
      ((1 / 4 : ℝ) • stageVelocity (pairY a c) (pairG h₀ ν a) l (t / 4)) t :=
    (hasDerivAt_stagePoint (contDiff_pairY a c) (contDiff_pairG h₀ ν a) l _).scomp t
      ((hasDerivAt_id t).div_const 4)
  set B := thinBox h₀ ν hν hb
  have h2 : HasDerivAt (fun u => B.toModel (wallStrandPoint a c a u))
      (B.linear (deriv (wallStrandPoint a c a) t)) t := by
    rw [← B.fderiv_toModel (wallStrandPoint a c a t)]
    have hB : DifferentiableAt ℝ B.toModel (wallStrandPoint a c a t) :=
      ((B.contDiff_toPlane.differentiable (by simp) _).comp _ differentiableAt_fst).prodMk
        ((differentiableAt_snd.const_mul B.nu).const_add B.h₀)
    exact hB.hasFDerivAt.comp_hasDerivAt t
      ((contDiff_wallStrandPoint a c a).differentiable (by simp) t).hasDerivAt
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht)
    fun u hu => stagePoint_pair hν hb (le_of_lt hu)))

/-- The position along the wall and the height of the legs of a pair tangle: the legs `i`, `j`
follow strands from `a`, `a'` to `-1/2`, `1/2`, the others are level. -/
def pairLegY (i j : Fin k) (a a' : ℝ) (l : Fin k) : ℝ → ℝ :=
  if l = i then pairY a (-1 / 2) else if l = j then pairY a' (1 / 2) else fun _ => 0

/-- The heights of the legs of a pair tangle, with the pair in the thin box at `h₀`. -/
def pairLegG (h : Fin k → ℝ) (h₀ ν : ℝ) (i j : Fin k) (a a' : ℝ) (l : Fin k) : ℝ → ℝ :=
  if l = i then pairG h₀ ν a else if l = j then pairG h₀ ν a' else fun _ => h l

/-- The tangle of a pair of legs in the thin sub-box. -/
def pairTangle (side : Fin k → Bool) (line h : Fin k → ℝ) (h₀ ν : ℝ) (i j : Fin k) (a a' : ℝ)
    (st : Fin k → Fin n) : Data n k 0 :=
  stagedTangle side line (pairLegY i j a a') (pairLegG h h₀ ν i j a a') st

/-- The positions of the legs of a pair tangle are smooth. -/
theorem contDiff_pairLegY (i j : Fin k) (a a' : ℝ) (l : Fin k) :
    ContDiff ℝ ∞ (pairLegY i j a a' l) := by
  unfold pairLegY
  split_ifs
  exacts [contDiff_pairY _ _, contDiff_pairY _ _, contDiff_const]

/-- The heights of the legs of a pair tangle are smooth. -/
theorem contDiff_pairLegG (h : Fin k → ℝ) (h₀ ν : ℝ) (i j : Fin k) (a a' : ℝ) (l : Fin k) :
    ContDiff ℝ ∞ (pairLegG h h₀ ν i j a a' l) := by
  unfold pairLegG
  split_ifs
  exacts [contDiff_pairG _ _ _, contDiff_pairG _ _ _, contDiff_const]

variable {side : Fin k → Bool} {line h : Fin k → ℝ} {h₀ ν : ℝ} {i j : Fin k} {a a' : ℝ}
  {st : Fin k → Fin n}

/-- A leg inside the thin box has depth at most `3 / 4` and height within `3 ν` of the box. -/
theorem stagePoint_mem_thinBox (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) {Y G : ℝ → ℝ} {l x : ℝ}
    (hx : 0 ≤ x)
    (h : modelPoint (stagePoint Y G l x) ∈ (thinBox h₀ ν hν hb).map '' standardHalfBall) :
    x ≤ 3 / 4 ∧ |G x - h₀| ≤ 3 * ν := by
  obtain ⟨q, ⟨-, hql, hqh⟩, hq⟩ := ((thinBox h₀ ν hν hb).modelPoint_mem_iff
    (p := stagePoint Y G l x) hx).1 h
  have h0 : 1 / 4 * q.1 0 = x := congrArg (fun p : ModelVec => p.1 0) hq
  have h2 : h₀ + ν * q.2 = stageH G x := congrArg Prod.snd hq
  have hx34 : x ≤ 3 / 4 := by linarith [le_of_abs_le (hql 0)]
  refine ⟨hx34, ?_⟩
  rw [stageH_of_le (by linarith)] at h2
  rw [← h2, add_sub_cancel_left, abs_mul, abs_of_pos hν]
  nlinarith

/-- Inside the thin box the pair tangle shows the two strands of the picture. -/
theorem frames_pairTangle_inter (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) (hij : i ≠ j)
    (hsi : side j = side i) (ha : |a| ≤ 3) (ha' : |a'| ≤ 3)
    (hout : ∀ l, l ≠ i → l ≠ j → 3 * ν < |h l - h₀|) :
    frames (pairTangle side line h h₀ ν i j a a' st) ∩
        pairsOver ((thinBox h₀ ν hν hb).map '' standardHalfBall) =
      tangentPairMap (thinBox h₀ ν hν hb).map '' (oriented (!side i)
        (wallStrand a (-1 / 2) a ∪ wallStrand a' (1 / 2) a') ∩ pairsOver standardHalfBall) := by
  set B := thinBox h₀ ν hν hb
  have hor : oriented (!side i) (wallStrand a (-1 / 2) a ∪ wallStrand a' (1 / 2) a') =
      oriented (!side i) (wallStrand a (-1 / 2) a) ∪
        oriented (!side i) (wallStrand a' (1 / 2) a') := by
    cases side i <;> rfl
  have hleg : ∀ a c lin : ℝ, |a| ≤ 3 → |c| ≤ 3 →
      (⋃ x ∈ Icc (0 : ℝ) 4, upPairs (stagePoint (pairY a c) (pairG h₀ ν a) lin x)
        ((bif side i then (-1 : ℝ) else 1) • stageVelocity (pairY a c) (pairG h₀ ν a) lin x)) ∩
          pairsOver (B.map '' standardHalfBall) =
        tangentPairMap B.map ''
          (oriented (!side i) (wallStrand a c a) ∩ pairsOver standardHalfBall) := by
    intro a c lin ha hc
    have hp : ∀ t, t < 4 → upPairs (stagePoint (pairY a c) (pairG h₀ ν a) lin (t / 4))
        ((bif side i then (-1 : ℝ) else 1) •
          stageVelocity (pairY a c) (pairG h₀ ν a) lin (t / 4)) =
        upPairs (B.toModel (wallStrandPoint a c a t))
          ((bif !side i then (1 : ℝ) else -1) • B.linear (deriv (wallStrandPoint a c a) t)) := by
      intro t ht
      rw [← stageVelocity_pair hν hb (l := lin) ht, stagePoint_pair hν hb ht.le, smul_comm,
        upPairs_smul _ _ (by norm_num : (0 : ℝ) < 1 / 4)]
      cases side i <;> rfl
    rw [B.image_oriented_wallStrand ha hc ha]
    refine subset_antisymm ?_ (iUnion₂_subset fun t ht => ?_)
    · rintro y ⟨hy, hyK⟩
      obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
      change y.1 ∈ B.map '' standardHalfBall at hyK
      rw [fst_of_mem_upPairs hy] at hyK
      obtain ⟨hx', -⟩ := stagePoint_mem_thinBox hν hb hx.1 hyK
      refine mem_iUnion₂.2 ⟨4 * x, ⟨by linarith [hx.1], by linarith⟩, ?_⟩
      rw [← hp _ (by linarith), show 4 * x / 4 = x by ring]
      exact hy
    · rw [← hp t (by linarith [ht.2])]
      refine fun y hy => ⟨mem_iUnion₂.2 ⟨t / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩, ?_⟩
      show y.1 ∈ B.map '' standardHalfBall
      rw [fst_of_mem_upPairs hy, stagePoint_pair hν hb (by linarith [ht.2]),
        B.modelPoint_mem_iff (B.toModel_nonneg (q := wallStrandPoint a c a t) ht.1)]
      exact ⟨_, SubBox.wallStrandPoint_mem_box ha hc ha ht, rfl⟩
  rw [hor, union_inter_distrib_right, image_union,
    ← hleg a (-1 / 2) (line i) ha (by norm_num [abs_le]),
    ← hleg a' (1 / 2) (line j) ha' (by norm_num [abs_le]), pairTangle,
    frames_staged (contDiff_pairLegY i j a a') (contDiff_pairLegG h h₀ ν i j a a')]
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hy, hyK⟩
    obtain ⟨l, hy⟩ := mem_iUnion.1 hy
    by_cases hli : l = i
    · subst hli
      exact .inl ⟨by simpa [pairLegY, pairLegG] using hy, hyK⟩
    by_cases hlj : l = j
    · subst hlj
      exact .inr ⟨by simpa [pairLegY, pairLegG, hli, hsi] using hy, hyK⟩
    exfalso
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    change y.1 ∈ B.map '' standardHalfBall at hyK
    rw [fst_of_mem_upPairs hy] at hyK
    obtain ⟨-, hG⟩ := stagePoint_mem_thinBox hν hb hx.1 hyK
    rw [pairLegG, if_neg hli, if_neg hlj] at hG
    exact absurd hG (not_le.2 (hout l hli hlj))
  · rintro y (⟨hy, hyK⟩ | ⟨hy, hyK⟩)
    · exact ⟨mem_iUnion.2 ⟨i, by simpa [pairLegY, pairLegG] using hy⟩, hyK⟩
    · exact ⟨mem_iUnion.2 ⟨j, by simpa [pairLegY, pairLegG, hij.symm, hsi] using hy⟩, hyK⟩

/-- Outside the sub-box the pair tangles are the same. -/
theorem frames_pairTangle_diff (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) (ha : |a| ≤ 3) (ha' : |a'| ≤ 3)
    (b b' : ℝ) (st' : Fin k → Fin n) :
    frames (pairTangle side line h h₀ ν i j a a' st) \
        pairsOver ((thinBox h₀ ν hν hb).map '' standardHalfBall) ⊆
      frames (pairTangle side line h h₀ ν i j b b' st') := by
  set B := thinBox h₀ ν hν hb
  simp only [pairTangle,
    frames_staged (contDiff_pairLegY i j _ _) (contDiff_pairLegG h h₀ ν i j _ _)]
  rintro y ⟨hy, hyK⟩
  obtain ⟨l, hy⟩ := mem_iUnion.1 hy
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
  refine mem_iUnion.2 ⟨l, mem_iUnion₂.2 ⟨x, hx, ?_⟩⟩
  have hfar : ∀ a c b : ℝ, |a| ≤ 3 → |c| ≤ 3 →
      y ∈ upPairs (stagePoint (pairY a c) (pairG h₀ ν a) (line l) x)
        ((bif side l then (-1 : ℝ) else 1) •
          stageVelocity (pairY a c) (pairG h₀ ν a) (line l) x) →
      y ∈ upPairs (stagePoint (pairY b c) (pairG h₀ ν b) (line l) x)
        ((bif side l then (-1 : ℝ) else 1) •
          stageVelocity (pairY b c) (pairG h₀ ν b) (line l) x) := by
    intro a c b ha hc hy
    have hx' : 5 / 8 < x := by
      by_contra hle
      refine hyK ?_
      show y.1 ∈ B.map '' standardHalfBall
      rw [fst_of_mem_upPairs hy, show x = 4 * x / 4 by ring,
        stagePoint_pair hν hb (by linarith), B.modelPoint_mem_iff
          (B.toModel_nonneg (q := wallStrandPoint a c a (4 * x))
            (show 0 ≤ 4 * x by linarith [hx.1]))]
      exact ⟨_, SubBox.wallStrandPoint_mem_box (t := 4 * x) ha hc ha
        ⟨by linarith [hx.1], by linarith⟩, rfl⟩
    have hY : pairY a c =ᶠ[𝓝 x] pairY b c := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx')
      fun u hu => by
        rw [pairY_of_ge (le_of_lt (lt_trans (by norm_num) hu)),
          pairY_of_ge (le_of_lt (lt_trans (by norm_num) hu))]
    have hG : pairG h₀ ν a =ᶠ[𝓝 x] pairG h₀ ν b := Filter.eventuallyEq_of_mem
      (Ioi_mem_nhds hx') fun u hu => by rw [pairG_of_ge (le_of_lt hu), pairG_of_ge (le_of_lt hu)]
    have h1 : stageY (pairY a c) (line l) =ᶠ[𝓝 x] stageY (pairY b c) (line l) := by
      filter_upwards [hY] with u hu
      simp [stageY, hu]
    have h2 : stageH (pairG h₀ ν a) =ᶠ[𝓝 x] stageH (pairG h₀ ν b) := by
      filter_upwards [hG] with u hu
      simp [stageH, hu]
    simpa only [stagePoint, stageVelocity, h1.eq_of_nhds, h2.eq_of_nhds, h1.deriv_eq,
      h2.deriv_eq] using hy
  by_cases hli : l = i
  · simp only [pairLegY, pairLegG, hli, if_true] at hy ⊢
    subst hli
    exact hfar _ _ _ ha (by norm_num [abs_le]) hy
  by_cases hlj : l = j
  · simp only [pairLegY, pairLegG, hlj, if_true] at hy ⊢
    subst hlj
    simp only [hli, if_false] at hy ⊢
    exact hfar _ _ _ ha' (by norm_num [abs_le]) hy
  simp only [pairLegY, pairLegG, hli, hlj, if_false] at hy ⊢
  exact hy

/-- The pair tangle is a tangle. -/
theorem isTangle_pairTangle (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) (hl : ∀ l, |line l| ≤ 3)
    (hline : Function.Injective line) (hlt : line i < line j) (hh : ∀ l, |h l| ≤ 3)
    (hinj : Function.Injective h) (hout : ∀ l, l ≠ i → l ≠ j → 3 * ν < |h l - h₀|)
    (haa : |a| ≤ 1 / 2) (ha'a : |a'| ≤ 1 / 2) (hne : a ≠ a') :
    IsTangle side line (pairTangle side line h h₀ ν i j a a' st) := by
  have hin : ∀ a x : ℝ, |a| ≤ 1 / 2 → |pairG h₀ ν a x - h₀| ≤ ν / 2 := fun a x ha => by
    rw [pairG, add_sub_cancel_left, abs_mul, abs_of_pos hν, abs_mul,
      abs_of_nonneg (smoothTransition.nonneg _)]
    nlinarith [mul_le_mul ha (smoothTransition.le_one (5 / 2 - 4 * x))
      (smoothTransition.nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hG : ∀ l x, (l = i ∨ l = j → |pairLegG h h₀ ν i j a a' l x - h₀| ≤ ν / 2) ∧
      (l ≠ i → l ≠ j → pairLegG h h₀ ν i j a a' l x = h l) := by
    intro l x
    refine ⟨fun hl => ?_, fun h1 h2 => by simp [pairLegG, h1, h2]⟩
    unfold pairLegG
    rcases hl with rfl | rfl
    · rw [if_pos rfl]
      exact hin a x haa
    · split_ifs
      · exact hin a x haa
      · exact hin a' x ha'a
      · contradiction
  have hsep : ∀ l l', l ≠ l' → ∀ x : ℝ, 0 ≤ x →
      pairLegG h h₀ ν i j a a' l x ≠ pairLegG h h₀ ν i j a a' l' x ∨
        (5 / 8 ≤ x ∧ ({l, l'} : Set (Fin k)) = {i, j}) := by
    intro l l' hll x _
    by_cases h1 : l = i ∨ l = j <;> by_cases h2 : l' = i ∨ l' = j
    · by_cases hx : 5 / 8 ≤ x
      · refine .inr ⟨hx, ?_⟩
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          first | exact absurd rfl hll | rfl | exact Set.pair_comm _ _
      · refine .inl fun he => hne ?_
        have hs : 0 < smoothTransition (5 / 2 - 4 * x) :=
          smoothTransition.pos_of_pos (by linarith)
        have hji : j ≠ i := fun h => hlt.ne' (congrArg line h)
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          first
          | exact absurd rfl hll
          | (simp [pairLegG, pairG, hji, hν.ne', hs.ne'] at he; first | exact he | exact he.symm)
    · simp only [not_or] at h2
      refine .inl fun he => absurd ((hG l x).1 h1) ?_
      rw [he, (hG l' x).2 h2.1 h2.2]
      linarith [hout l' h2.1 h2.2]
    · simp only [not_or] at h1
      refine .inl fun he => absurd ((hG l' x).1 h2) ?_
      rw [← he, (hG l x).2 h1.1 h1.2]
      linarith [hout l h1.1 h1.2]
    · simp only [not_or] at h1 h2
      refine .inl ?_
      rw [(hG l x).2 h1.1 h1.2, (hG l' x).2 h2.1 h2.2]
      exact hinj.ne hll
  refine isTangle_staged (contDiff_pairLegY i j a a') (contDiff_pairLegG h h₀ ν i j a a') hl
    (fun l x _ => ?_) (fun l x _ => ?_) hline (fun l l' he => ?_) fun l l' hll x hx => ?_
  · have hY : ∀ a c : ℝ, |a| ≤ 3 → |c| ≤ 3 → |pairY a c x| ≤ 3 := fun a c ha hc => by
      rw [abs_le] at *
      constructor <;> simp only [pairY] <;>
        nlinarith [smoothTransition.nonneg (4 * x - 1), smoothTransition.le_one (4 * x - 1)]
    unfold pairLegY
    split_ifs
    exacts [hY _ _ (haa.trans (by norm_num)) (by norm_num [abs_le]),
      hY _ _ (ha'a.trans (by norm_num)) (by norm_num [abs_le]), by norm_num]
  · by_cases hl' : l = i ∨ l = j
    · have h1 := abs_le.1 ((hG l x).1 hl')
      rw [abs_le]
      constructor <;> linarith [le_abs_self h₀, neg_abs_le h₀]
    · simp only [not_or] at hl'
      rw [(hG l x).2 hl'.1 hl'.2]
      exact hh l
  · by_contra hll
    rcases hsep l l' hll 0 le_rfl with h' | ⟨h', -⟩
    · exact h' he
    · norm_num at h'
  · refine (hsep l l' hll x hx.1).imp_right fun ⟨hx', hset⟩ => ?_
    have hji : j ≠ i := fun h => hlt.ne' (congrArg line h)
    rcases (Set.pair_eq_pair_iff.1 hset) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [pairLegY, hji, pairY_of_ge (show (1 : ℝ) / 2 ≤ x by linarith)] <;> nlinarith

/-- Inside the thin box the stated ends of the pair tangle are those of the picture. -/
theorem states_pairTangle_inter (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) (hij : i ≠ j)
    (hout : ∀ l, l ≠ i → l ≠ j → 3 * ν < |h l - h₀|) (ha : |a| ≤ 3) (ha' : |a'| ≤ 3) (q : Fin n) :
    states side (pairTangle side line h h₀ ν i j a a' st) q ∩
        (thinBox h₀ ν hν hb).map '' standardHalfBall =
      (thinBox h₀ ν hν hb).map ''
        ({p | (st i = q ∧ p = wallPoint a) ∨ (st j = q ∧ p = wallPoint a')} ∩
          standardHalfBall) := by
  set B := thinBox h₀ ν hν hb
  have hw : ∀ a : ℝ, |a| ≤ 3 → wallPoint a ∈ standardHalfBall ∧
      B.map (wallPoint a) = modelPoint (!₂[0, a], h₀ + ν * a) := by
    intro a ha
    have hwp : wallPoint a = modelPoint (!₂[0, a], a) := rfl
    have h0 : (0 : ℝ) ≤ ((!₂[0, a] : EuclideanSpace ℝ (Fin 2)), a).1 0 := le_rfl
    refine ⟨⟨fun l => ?_, abs_le.1 ha⟩, ?_⟩
    · rw [hwp, show (modelPoint (!₂[0, a], a)).1.1 = !₂[0, a] from
        congrArg Prod.fst (coe_modelPoint h0)]
      fin_cases l <;> simp [ha]
    · rw [hwp, B.map_modelPoint h0]
      simp [B, thinBox, SubBox.toModel]
  have hY0 : ∀ a c : ℝ, pairY a c 0 = a := fun a c => by
    rw [pairY, smoothTransition.zero_of_nonpos (show (4 : ℝ) * 0 - 1 ≤ 0 by norm_num)]
    ring
  have hG0 : ∀ a : ℝ, pairG h₀ ν a 0 = h₀ + ν * a := fun a => by
    rw [pairG, smoothTransition.one_of_one_le (show 1 ≤ (5 : ℝ) / 2 - 4 * 0 by norm_num), mul_one]
  rw [pairTangle, states_staged]
  refine subset_antisymm ?_ ?_
  · rintro p ⟨⟨l, hl, rfl⟩, hpK⟩
    by_cases hli : l = i
    · subst hli
      refine ⟨wallPoint a, ⟨.inl ⟨hl, rfl⟩, (hw a ha).1⟩, ?_⟩
      simp [pairLegY, pairLegG, hY0, hG0, (hw a ha).2]
    by_cases hlj : l = j
    · subst hlj
      refine ⟨wallPoint a', ⟨.inr ⟨hl, rfl⟩, (hw a' ha').1⟩, ?_⟩
      simp [pairLegY, pairLegG, hli, hY0, hG0, (hw a' ha').2]
    exfalso
    rw [← stageY_of_le (Y := pairLegY i j a a' l) (l := line l) (x := 0) zero_le_one,
      ← stageH_of_le (H := pairLegG h h₀ ν i j a a' l) (x := 0) (by norm_num)] at hpK
    obtain ⟨-, hG⟩ := stagePoint_mem_thinBox (l := line l) hν hb le_rfl hpK
    rw [pairLegG, if_neg hli, if_neg hlj] at hG
    exact absurd hG (not_le.2 (hout l hli hlj))
  · rintro _ ⟨p, ⟨⟨hst, rfl⟩ | ⟨hst, rfl⟩, hp⟩, rfl⟩
    · exact ⟨⟨i, hst, by simp [pairLegY, pairLegG, hY0, hG0, (hw a ha).2]⟩, _, hp, rfl⟩
    · exact ⟨⟨j, hst, by simp [pairLegY, pairLegG, hij.symm, hY0, hG0, (hw a' ha').2]⟩, _, hp, rfl⟩

/-- The wall ends of the pair are in the sub-box. -/
theorem pairLeg_zero_mem (hν : 0 < ν) (hb : |h₀| + 3 * ν ≤ 3) (hij : i ≠ j) (ha : |a| ≤ 3)
    (ha' : |a'| ≤ 3) {l : Fin k} (hl : l = i ∨ l = j) :
    modelPoint (!₂[0, pairLegY i j a a' l 0], pairLegG h h₀ ν i j a a' l 0) ∈
      (thinBox h₀ ν hν hb).map '' standardHalfBall := by
  have key : ∀ a c : ℝ, |a| ≤ 3 → modelPoint (!₂[0, pairY a c 0], pairG h₀ ν a 0) ∈
      (thinBox h₀ ν hν hb).map '' standardHalfBall := by
    intro a c ha
    rw [pairY, smoothTransition.zero_of_nonpos (show (4 : ℝ) * 0 - 1 ≤ 0 by norm_num), pairG,
      smoothTransition.one_of_one_le (show 1 ≤ (5 : ℝ) / 2 - 4 * 0 by norm_num)]
    refine ((thinBox h₀ ν hν hb).modelPoint_mem_iff (show (0 : ℝ) ≤ 0 from le_rfl)).2
      ⟨(!₂[0, a], a), ⟨le_rfl, fun t => ?_, ha⟩, ?_⟩
    · fin_cases t <;> simp [ha]
    · simp [thinBox, SubBox.toModel]
  rcases hl with rfl | rfl
  · simpa [pairLegY, pairLegG] using key _ _ ha
  · simpa [pairLegY, pairLegG, hij.symm] using key _ _ ha'

end WallTangle

end Skein
