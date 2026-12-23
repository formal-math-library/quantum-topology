/-
The levels of the ends of a boundary tangle of the strip on a boundary line.
-/
import Canon.Lemmas.Skein.BigonCollarEnds
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.Wall.HeightInterpolation

/-!
# The levels of the ends on a boundary line of the strip

The ends of a boundary tangle of the strip `[0, 1] × ℝ` on one boundary line have pairwise
disjoint intervals of heights.  Numbering them in the order of their heights gives the level of
each end, and the rank function of the increasing sequence of the end points of these intervals
gives an increasing diffeomorphism `g` of the line of heights onto its image which carries the
heights of the end of level `k` onto `[k - 1/4, k + 1/4]`.  A sum of bumps around the levels
gives a smooth function `τ` of the height which on the end of level `k` over the point `(w, y)`
of the line is the constant `k - y`.

## Main definitions and results

* `Skein.Bigon.levelBump`: a smooth bump, `1` on `[-1/4, 1/4]` and `0` outside `(-1/2, 1/2)`.
* `Skein.Bigon.IsTangleParam.end_height_ne`: two ends on one boundary line have no common
  height.
* `Skein.Bigon.exists_wallLevels`: the levels, the change of heights and the shift.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bigon

/-- A smooth function which is `1` on `[-1/4, 1/4]` and `0` outside `(-1/2, 1/2)`. -/
def levelBump (z : ℝ) : ℝ :=
  Real.smoothTransition (4 * z + 2) * (1 - Real.smoothTransition (4 * z - 1))

theorem contDiff_levelBump : ContDiff ℝ ∞ levelBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem levelBump_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 4) : levelBump z = 1 := by
  rw [abs_le] at hz
  rw [levelBump, Real.smoothTransition.one_of_one_le (by linarith [hz.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hz.2])]
  norm_num

theorem levelBump_of_le_abs {z : ℝ} (hz : 1 / 2 ≤ |z|) : levelBump z = 0 := by
  rw [levelBump]
  rcases le_abs'.1 hz with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [show Real.smoothTransition (4 * z - 1) = 1 from
      Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

/-- The elements of a finite type can be numbered in the increasing order of the values of an
injective real function. -/
theorem exists_equiv_fin_strictMono {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : Injective f) :
    ∃ (N : ℕ) (σ : Fin N ≃ ι), ∀ k l, k < l → f (σ k) < f (σ l) := by
  let _ : LinearOrder ι := LinearOrder.lift' f hf
  exact ⟨Fintype.card ι, (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv, fun k l hkl =>
    (Fintype.orderIsoFinOfCardEq ι rfl).strictMono hkl⟩

section Levels

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The heights along an end of a boundary tangle are continuous. -/
theorem IsTangleParam.continuousOn_end_height
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (e : Fin m × Bool) :
    ContinuousOn (fun s => (a e.1 (endParam e.2, s)).2) (Icc (-1 : ℝ) 1) :=
  continuous_snd.comp_continuousOn ((h.1.2.1 e.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hs => endParam_mem_bandRect e.2 hs)

/-- The heights of two distinct ends of a boundary tangle of the strip on the same boundary
line do not meet. -/
theorem IsTangleParam.end_height_ne
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {e e' : Fin m × Bool}
    (hx : ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = (a e'.1 (endParam e'.2, 0)).1.1)
    {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (hz : (a e.1 (endParam e.2, s)).2 = (a e'.1 (endParam e'.2, s')).2) : e = e' := by
  have hp := h.endSegment_subset e ⟨s, hs, rfl⟩
  have hp' := h.endSegment_subset e' ⟨s', hs', rfl⟩
  have h1 := h.2.1 e.1 _ (endParam_mem e.2) s hs
  have h1' := h.2.1 e'.1 _ (endParam_mem e'.2) s' hs'
  have hcomp : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (a e.1 (endParam e.2, s)).1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a e'.1 (endParam e'.2, s')).1 := by
    rw [connectedComponentIn_boundary_strip h1.1, connectedComponentIn_boundary_strip h1'.1,
      h1.2, h1'.2, hx]
  have heq := h.2.2.2 _ hp.1 _ hp'.1 hp.2 hp'.2 hcomp hz
  exact h.eq_of_mem_endSegment (p := a e.1 (endParam e.2, s)) ⟨s, hs, rfl⟩
    ⟨s', hs', heq.symm⟩

/-- **The levels of the ends on a boundary line.**  For a boundary tangle of the strip and a
boundary line `x = w` there are a number `N`, a numbering `κ` of the ends on this line by the
levels `0, …, N - 1` in the order of their heights, an increasing diffeomorphism `g` of the line
of heights onto its image which carries the heights of the end of level `k` onto
`[k - 1/4, k + 1/4]`, and a smooth function `τ` of the height which on the end of level `k`
over the point `(w, y)` is the constant `k - y`. -/
theorem exists_wallLevels
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (w : ℝ) :
    ∃ (N : ℕ) (g τ : ℝ → ℝ) (κ : Fin m × Bool → ℕ), ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧
      ContDiff ℝ ∞ τ ∧
      (∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
        κ e < N ∧ ∀ p ∈ endSegment a e, p.1.2 + τ p.2 = κ e ∧ |g p.2 - κ e| ≤ 1 / 4) ∧
      ∀ k < N, ∀ z : ℝ, |z - k| ≤ 1 / 4 → ∃ e : Fin m × Bool,
        ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w ∧ κ e = k ∧ ∃ p ∈ endSegment a e, g p.2 = z := by
  classical
  -- the ends on the line, their lowest and highest heights
  let ι : Type := {e : Fin m × Bool // ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w}
  let ht : Fin m × Bool → ℝ → ℝ := fun e s => (a e.1 (endParam e.2, s)).2
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hmono : ∀ e : Fin m × Bool, StrictMonoOn (ht e) (Icc (-1 : ℝ) 1) := fun e =>
    h.2.2.1 e.1 _ (endParam_mem e.2)
  have hlohi : ∀ e : Fin m × Bool, ht e (-1) < ht e 1 := fun e =>
    hmono e hm1 hp1 (by norm_num)
  have hrange : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      ht e s ∈ Icc (ht e (-1)) (ht e 1) := fun e s hs =>
    ⟨(hmono e).monotoneOn hm1 hs hs.1, (hmono e).monotoneOn hs hp1 hs.2⟩
  have hivt : ∀ (e : Fin m × Bool) (z : ℝ), z ∈ Icc (ht e (-1)) (ht e 1) →
      ∃ s ∈ Icc (-1 : ℝ) 1, ht e s = z := fun e z hz =>
    intermediate_value_Icc (by norm_num) (IsTangleParam.continuousOn_end_height h e) hz
  -- two ends on the line with a common height are equal
  have hdisj : ∀ e e' : ι, ∀ z : ℝ, z ∈ Icc (ht e.1 (-1)) (ht e.1 1) →
      z ∈ Icc (ht e'.1 (-1)) (ht e'.1 1) → e = e' := by
    intro e e' z hz hz'
    obtain ⟨s, hs, rfl⟩ := hivt e.1 z hz
    obtain ⟨s', hs', hss'⟩ := hivt e'.1 _ hz'
    exact Subtype.ext (IsTangleParam.end_height_ne h (e.2.trans e'.2.symm) hs hs' hss'.symm)
  have hloinj : Injective fun e : ι => ht e.1 (-1) := by
    intro e e' he
    have he' : ht e.1 (-1) = ht e'.1 (-1) := he
    exact hdisj e e' (ht e.1 (-1)) ⟨le_rfl, (hlohi e.1).le⟩
      ⟨he'.ge, he'.le.trans (hlohi e'.1).le⟩
  -- the ends in the order of their heights
  obtain ⟨N, σ, hσ⟩ := exists_equiv_fin_strictMono (fun e : ι => ht e.1 (-1)) hloinj
  have hgap : ∀ k l : Fin N, k < l → ht (σ k).1 1 < ht (σ l).1 (-1) := by
    intro k l hkl
    by_contra hcon
    have := hdisj (σ k) (σ l) (ht (σ l).1 (-1)) ⟨(hσ k l hkl).le, not_lt.1 hcon⟩
      ⟨le_rfl, (hlohi _).le⟩
    exact hkl.ne (σ.injective this)
  -- the increasing sequence of the lowest and highest heights
  let bnd : ℝ := ∑ e : ι, |ht e.1 1|
  have hbnd : ∀ e : ι, ht e.1 1 ≤ bnd := fun e =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun e : ι => |ht e.1 1|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  let lo' : ℕ → ℝ := fun k => if hk : k < N then ht (σ ⟨k, hk⟩).1 (-1) else bnd + 2 * k
  let hi' : ℕ → ℝ := fun k => if hk : k < N then ht (σ ⟨k, hk⟩).1 1 else bnd + 2 * k + 1
  let P : ℕ → ℝ := fun j => if j % 2 = 0 then lo' (j / 2) else hi' (j / 2)
  have hP0 : ∀ k, P (2 * k) = lo' k := by
    intro k
    have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : (2 * k) / 2 = k := by omega
    show (if (2 * k) % 2 = 0 then lo' ((2 * k) / 2) else hi' ((2 * k) / 2)) = lo' k
    rw [if_pos h1, h2]
  have hP1 : ∀ k, P (2 * k + 1) = hi' k := by
    intro k
    have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    show (if (2 * k + 1) % 2 = 0 then lo' ((2 * k + 1) / 2) else hi' ((2 * k + 1) / 2)) = hi' k
    rw [if_neg h1, h2]
  have hlo' : ∀ (k : ℕ) (hk : k < N), lo' k = ht (σ ⟨k, hk⟩).1 (-1) := fun k hk => dif_pos hk
  have hhi' : ∀ (k : ℕ) (hk : k < N), hi' k = ht (σ ⟨k, hk⟩).1 1 := fun k hk => dif_pos hk
  have hlo'' : ∀ k : ℕ, ¬ k < N → lo' k = bnd + 2 * k := fun k hk => dif_neg hk
  have hhi'' : ∀ k : ℕ, ¬ k < N → hi' k = bnd + 2 * k + 1 := fun k hk => dif_neg hk
  have hP : ∀ j, P j < P (j + 1) := by
    intro j
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [hP0, hP1]
      by_cases hk : k < N
      · rw [hlo' k hk, hhi' k hk]
        exact hlohi _
      · rw [hlo'' k hk, hhi'' k hk]
        linarith
    · rw [hP1, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hP0]
      by_cases hk1 : k + 1 < N
      · rw [hhi' k (by omega), hlo' (k + 1) hk1]
        exact hgap _ _ (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
      · rw [hlo'' (k + 1) hk1]
        by_cases hk : k < N
        · rw [hhi' k hk]
          have := hbnd (σ ⟨k, hk⟩)
          push_cast
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        · rw [hhi'' k hk]
          push_cast
          linarith
  -- the change of heights
  let g : ℝ → ℝ := fun z => KRel.rankFun (2 * N) P z / 2 - 1 / 4
  have hrank : ContDiff ℝ ∞ (KRel.rankFun (2 * N) P) :=
    (KRel.contDiff_rankFun (2 * N) (P := fun k _ => P k) (fun _ => contDiff_const)
      fun k _ => hP k).comp (contDiff_prodMk_right (0 : ℝ))
  have hg : ContDiff ℝ ∞ g := (hrank.div_const 2).sub contDiff_const
  have hgd : ∀ z, 0 < deriv g z := by
    intro z
    have hd : HasDerivAt (KRel.rankFun (2 * N) P) (deriv (KRel.rankFun (2 * N) P) z) z :=
      (hrank.differentiable (by simp) z).hasDerivAt
    have hd' : HasDerivAt g (deriv (KRel.rankFun (2 * N) P) z / 2) z :=
      (hd.div_const 2).sub_const (1 / 4)
    rw [hd'.deriv]
    exact div_pos (KRel.deriv_rankFun_pos hP z) two_pos
  have hgmono : StrictMono g := strictMono_of_deriv_pos hgd
  have hglo : ∀ k : Fin N, g (ht (σ k).1 (-1)) = (k : ℕ) - 1 / 4 := by
    intro k
    have h1 := KRel.rankFun_apply hP (N := 2 * N) (j := 2 * k) (by omega)
    rw [hP0, hlo' k k.2] at h1
    show KRel.rankFun (2 * N) P (ht (σ k).1 (-1)) / 2 - 1 / 4 = _
    rw [h1]
    push_cast
    ring
  have hghi : ∀ k : Fin N, g (ht (σ k).1 1) = (k : ℕ) + 1 / 4 := by
    intro k
    have h1 := KRel.rankFun_apply hP (N := 2 * N) (j := 2 * k + 1) (by omega)
    rw [hP1, hhi' k k.2] at h1
    show KRel.rankFun (2 * N) P (ht (σ k).1 1) / 2 - 1 / 4 = _
    rw [h1]
    push_cast
    ring
  -- the shift along the line
  let τ : ℝ → ℝ := fun z => ∑ k : Fin N,
    (((k : ℕ) : ℝ) - (a (σ k).1.1 (endParam (σ k).1.2, 0)).1.2) * levelBump (g z - (k : ℕ))
  have hτ : ContDiff ℝ ∞ τ :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_levelBump.comp (hg.sub contDiff_const))
  -- the levels
  let κ : Fin m × Bool → ℕ := fun e =>
    if he : ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w then (σ.symm ⟨e, he⟩ : ℕ) else 0
  have hκ : ∀ k : Fin N, κ (σ k).1 = k := by
    intro k
    show (if he : ((a (σ k).1.1 (endParam (σ k).1.2, 0)).1.1 : ℝ) = w then
      (σ.symm ⟨(σ k).1, he⟩ : ℕ) else 0) = k
    rw [dif_pos (σ k).2]
    simp
  refine ⟨N, g, τ, κ, hg, hgd, hτ, fun e he => ?_, fun k hk z hz => ?_⟩
  · -- the end `e` is the end of level `k₀`
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin N, σ k₀ = ⟨e, he⟩ := ⟨σ.symm ⟨e, he⟩, σ.apply_symm_apply _⟩
    have he' : e = (σ k₀).1 := by rw [hk₀]
    have hκe : κ e = k₀ := by rw [he', hκ]
    refine ⟨by rw [hκe]; exact k₀.2, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hr := hrange e s hs
    have hgr : |g (ht e s) - (k₀ : ℕ)| ≤ 1 / 4 := by
      have h1 : g (ht e (-1)) ≤ g (ht e s) := hgmono.monotone hr.1
      have h2 : g (ht e s) ≤ g (ht e 1) := hgmono.monotone hr.2
      rw [he', hglo k₀] at h1
      rw [he', hghi k₀] at h2
      rw [abs_le]
      rw [he']
      constructor <;> linarith
    have hy : (a e.1 (endParam e.2, s)).1.2 = (a e.1 (endParam e.2, 0)).1.2 := by
      rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs).2]
    refine ⟨?_, by rw [hκe]; exact hgr⟩
    show (a e.1 (endParam e.2, s)).1.2 + τ (ht e s) = κ e
    have hsum : τ (ht e s) = ((k₀ : ℕ) : ℝ) - (a (σ k₀).1.1 (endParam (σ k₀).1.2, 0)).1.2 := by
      show ∑ k : Fin N, (((k : ℕ) : ℝ) - (a (σ k).1.1 (endParam (σ k).1.2, 0)).1.2) *
        levelBump (g (ht e s) - (k : ℕ)) = _
      rw [Finset.sum_eq_single k₀]
      · rw [levelBump_of_abs_le hgr, mul_one]
      · intro k _ hk
        have hkk : (1 : ℝ) ≤ |((k₀ : ℕ) : ℝ) - (k : ℕ)| := by
          have h1 : ((k₀ : ℕ) : ℤ) - (k : ℕ) ≠ 0 :=
            sub_ne_zero.2 fun h' => hk (Fin.ext (by exact_mod_cast h'.symm))
          have h2 : (1 : ℤ) ≤ |((k₀ : ℕ) : ℤ) - (k : ℕ)| := Int.one_le_abs h1
          exact_mod_cast h2
        have h3 : |((k₀ : ℕ) : ℝ) - (k : ℕ)| ≤
            |((k₀ : ℕ) : ℝ) - g (ht e s)| + |g (ht e s) - (k : ℕ)| := abs_sub_le _ _ _
        rw [abs_sub_comm ((k₀ : ℕ) : ℝ) (g (ht e s))] at h3
        rw [levelBump_of_le_abs (by linarith), mul_zero]
      · intro hne
        exact absurd (Finset.mem_univ _) hne
    rw [hsum, hy, hκe, he']
    ring
  · -- the end of level `k`
    refine ⟨(σ ⟨k, hk⟩).1, (σ ⟨k, hk⟩).2, hκ ⟨k, hk⟩, ?_⟩
    rw [abs_le] at hz
    have hcont : ContinuousOn (fun s => g (ht (σ ⟨k, hk⟩).1 s)) (Icc (-1 : ℝ) 1) :=
      hg.continuous.comp_continuousOn (IsTangleParam.continuousOn_end_height h _)
    obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
      (show z ∈ Icc (g (ht (σ ⟨k, hk⟩).1 (-1))) (g (ht (σ ⟨k, hk⟩).1 1)) by
        rw [hglo ⟨k, hk⟩, hghi ⟨k, hk⟩]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact ⟨_, ⟨s, hs, rfl⟩, hsz⟩

end Levels

end Bigon

end Skein
