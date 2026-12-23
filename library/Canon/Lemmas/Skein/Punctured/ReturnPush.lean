/-
Pushing an innermost returning arc across its wall.
-/
import Canon.Lemmas.Skein.Punctured.ReturnBox
import Canon.Lemmas.Skein.Punctured.Squeeze
import Canon.Lemmas.Skein.Punctured.Splice
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Pushing an innermost returning arc across its wall

Let an arc of a lifted simple closed curve `c` of the once-punctured torus leave the vertical
wall `x = m` to the right and return to it, with no point of `c` or of its lattice translates on
the wall strictly between its end points.  The arc and two short collars are squeezed into a thin
box to the left of the wall by a smooth injective map of the plane which is the identity further
to the left.  The new curve is again a lifted simple closed curve, it is transverse to the walls,
it has fewer wall points, and it is reached from `c` by a straight move
(`Skein.Punctured.isPushable_of_innermost`).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Skein.Punctured

variable {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- A real number strictly between two consecutive integers is not an integer. -/
theorem ne_intCast_of_lt_of_lt {x : ℝ} {k : ℤ} (h1 : (k : ℝ) < x) (h2 : x < k + 1) (j : ℤ) :
    x ≠ j := by
  rintro rfl
  have h3 : k < j := by exact_mod_cast h1
  have h4 : j < k + 1 := by exact_mod_cast h2
  omega

/-- An integer of absolute value less than one is zero. -/
theorem eq_zero_of_intCast_abs_lt_one {x : ℝ} {j : ℤ} (hx : x = j) (h : |x| < 1) : x = 0 := by
  subst hx
  have h1 : |j| < 1 := by exact_mod_cast h
  have h2 : j = 0 := Int.abs_lt_one_iff.1 h1
  simp [h2]

/-- **Pushing a returning arc across its wall.**  Let the arc of the lifted simple closed curve
`c` between `a` and `b` be a returning arc to the right of the wall `x = m`, with no point of the
curve or of its lattice translates on the wall strictly between its end points.  Then a straight
move carries `c` to a curve transverse to the walls with fewer wall points: the arc and two short
collars are squeezed into a thin box to the left of the wall. -/
theorem isPushable_of_innermost (hc : IsPLoop c w) (ht : IsTransverse c) {a b : ℝ} {m : ℤ}
    (hr : IsRightReturn c a b m)
    (hin : ∀ s, ∀ v ∈ lattice, c s + v ∉ openSegment ℝ (c a) (c b)) : IsPushable c w := by
  obtain ⟨n, M, sA, sB, η, ρ, hsAa, hbsB, hsBA, hη, hηρ, hM, hW, hWm, hpq, hxA, hxB, hcolA, hcolB,
    hfree⟩ := hr.exists_window hc ht hin
  have hab : a < b := hr.1
  have hAB : sA < sB := by linarith
  have haW : a ∈ Icc sA sB := ⟨hsAa.le, by linarith⟩
  have hbW : b ∈ Icc sA sB := ⟨by linarith, hbsB.le⟩
  have hmM : (m : ℝ) ≤ M := by
    have := (hW a haW).2.1
    rwa [hr.2.1] at this
  -- the squeeze
  obtain ⟨T, hTsm, hTinj, hTd, hTid, hTx, hTy, hTy'⟩ :=
    exists_squeeze (m : ℝ) (((c a).2 + (c b).2) / 2) hη
      (half_pos (abs_pos.2 (sub_ne_zero.2 hpq.symm)))
  set μ : ℝ := ((c a).2 + (c b).2) / 2 with hμ
  set u : ℝ × ℝ := ((w.1 : ℝ), (w.2 : ℝ)) with hu
  have hper : ∀ s, c (s + 1) = c s + u := hc.2.1
  have hcont : Continuous c := hc.1.continuous
  have hμn : (n : ℝ) < μ ∧ μ < n + 1 := by
    have h1 := (hW a haW).2.2
    have h2 := (hW b hbW).2.2
    exact ⟨by rw [hμ]; linarith [h1.1, h2.1], by rw [hμ]; linarith [h1.2, h2.2]⟩
  -- the image of the window under the squeeze lies in one open unit square
  have hTW : ∀ σ ∈ Icc sA sB, M - 1 < (T (c σ)).1 ∧ (T (c σ)).1 < m ∧ (n : ℝ) < (T (c σ)).2 ∧
      (T (c σ)).2 < n + 1 := by
    intro σ hσ
    obtain ⟨h1, h2, h3, h4⟩ := hW σ hσ
    have hy := hTy (c σ)
    rw [mem_uIcc] at hy
    have hyn : (n : ℝ) < (T (c σ)).2 ∧ (T (c σ)).2 < n + 1 := by
      rcases hy with hy | hy
      · exact ⟨by linarith [hy.1, hμn.1], by linarith [hy.2]⟩
      · exact ⟨by linarith [hy.1], by linarith [hy.2, hμn.2]⟩
    rcases le_or_gt (c σ).1 (m - η) with hle | hgt
    · rw [hTid _ hle]
      exact ⟨h1, by linarith, h3, h4⟩
    · obtain ⟨h5, h6⟩ := hTx (c σ) hgt.le (by linarith)
      have := (hW sA (left_mem_Icc.2 hAB.le)).1
      exact ⟨by linarith, h6, hyn⟩
  have hminmax : min (c a).2 (c b).2 = μ - |(c b).2 - (c a).2| / 2 ∧
      max (c a).2 (c b).2 = μ + |(c b).2 - (c a).2| / 2 := by
    rcases le_total (c a).2 (c b).2 with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.2 h), hμ]
      constructor <;> ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.2 h), hμ]
      constructor <;> ring
  -- the new curve
  have hA1 : (T ∘ c) =ᶠ[𝓝 sA] c := by
    have h1 : ∀ᶠ s in 𝓝 sA, (c s).1 < m - η :=
      (continuous_fst.comp hcont).continuousAt.eventually_lt continuousAt_const hxA
    filter_upwards [h1] with s hs using hTid _ hs.le
  have hB1 : (T ∘ c) =ᶠ[𝓝 sB] c := by
    have h1 : ∀ᶠ s in 𝓝 sB, (c s).1 < m - η :=
      (continuous_fst.comp hcont).continuousAt.eventually_lt continuousAt_const hxB
    filter_upwards [h1] with s hs using hTid _ hs.le
  set c' : ℝ → ℝ × ℝ := splice c (T ∘ c) sA sB u with hc'def
  have hc'per : ∀ (s : ℝ) (k : ℤ), c' (s + k) = c' s + (k : ℝ) • u := fun s k =>
    splice_add_intCast hper s k
  have hc'W : ∀ σ ∈ Icc sA sB, c' =ᶠ[𝓝 σ] (T ∘ c) := fun σ hσ =>
    eventuallyEq_splice_of_mem hAB hsBA hA1 hB1 hσ
  have hc'O : ∀ s : ℝ, (∀ k : ℤ, s - k ∉ Icc sA sB) → c' =ᶠ[𝓝 s] c := fun s hs =>
    eventuallyEq_splice_of_forall_notMem hAB hsBA hs
  have hc'sm : ContDiff ℝ ∞ c' := contDiff_splice hc.1 (hTsm.comp hc.1) hper hAB hsBA hA1 hB1
  have hc'd : ∀ (s : ℝ) (k : ℤ), deriv c' (s + k) = deriv c' s := by
    intro s k
    have h1 : (fun x => c' (x + k)) = fun x => c' x + (k : ℝ) • u := funext fun x => hc'per x k
    rw [← deriv_comp_add_const, h1, deriv_add_const]
  have hlat : ∀ k : ℤ, (k : ℝ) • u ∈ lattice := fun k => intCast_smul_mem_lattice k w
  have hval : ∀ σ ∈ Icc sA sB, ∀ k : ℤ, c' (σ + k) = T (c σ) + (k : ℝ) • u := by
    intro σ hσ k
    rw [hc'per, (hc'W σ hσ).eq_of_nhds]
    rfl
  have hcval : ∀ (σ : ℝ) (k : ℤ), c (σ + k) = c σ + (k : ℝ) • u := fun σ k =>
    hc.apply_add_intCast σ k
  -- every parameter is a translate of one of the window or is off the window
  have hcases : ∀ s : ℝ, (∃ σ ∈ Icc sA sB, ∃ k : ℤ, s = σ + k) ∨
      ∀ k : ℤ, s - k ∉ Icc sA sB := by
    intro s
    by_cases h : ∃ k : ℤ, s - k ∈ Icc sA sB
    · obtain ⟨k, hk⟩ := h
      exact Or.inl ⟨s - k, hk, k, by ring⟩
    · exact Or.inr (not_exists.1 h)
  -- the new curve has no wall point over the window
  have hnotwall : ∀ σ ∈ Icc sA sB, ∀ k : ℤ, ¬ IsWall c' (σ + k) := by
    intro σ hσ k hwall
    obtain ⟨h1, h2, h3, h4⟩ := hTW σ hσ
    rw [IsWall, hval σ hσ k] at hwall
    rcases hwall with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h5 : (T (c σ)).1 = ((j - k * w.1 : ℤ) : ℝ) := by
        have h6 : (T (c σ) + (k : ℝ) • u).1 = (T (c σ)).1 + k * w.1 := by simp [hu]
        push_cast
        linarith
      exact ne_intCast_of_lt_of_lt (k := m - 1) (by push_cast; linarith) (by push_cast; linarith)
        _ h5
    · have h5 : (T (c σ)).2 = ((j - k * w.2 : ℤ) : ℝ) := by
        have h6 : (T (c σ) + (k : ℝ) • u).2 = (T (c σ)).2 + k * w.2 := by simp [hu]
        push_cast
        linarith
      exact ne_intCast_of_lt_of_lt h3 h4 _ h5
  -- the squeezed window misses the rest of the curve and its lattice translates
  have hkey : ∀ σ ∈ Icc sA sB, ∀ s' : ℝ, (∀ k : ℤ, s' - k ∉ Icc sA sB) → ∀ v ∈ lattice,
      T (c σ) ≠ c s' + v := by
    intro σ hσ s' hs' v hv heq
    set j : ℤ := ⌊s' - sA⌋ with hj
    have hj1 : sA ≤ s' - j := by
      have := Int.floor_le (s' - sA)
      linarith
    have hj2 : s' - j < sA + 1 := by
      have := Int.lt_floor_add_one (s' - sA)
      linarith
    have hj3 : sB < s' - j := by
      by_contra hcon
      exact hs' j ⟨hj1, not_lt.1 hcon⟩
    have hcs' : c s' = c (s' - j) + (j : ℝ) • u := by
      have := hcval (s' - j) j
      rwa [sub_add_cancel] at this
    have hv' : (j : ℝ) • u + v ∈ lattice := lattice.add_mem (hlat j) hv
    have heq' : T (c σ) = c (s' - j) + ((j : ℝ) • u + v) := by rw [heq, hcs', add_assoc]
    rcases le_or_gt (c σ).1 (m - η) with hle | hgt
    · rw [hTid _ hle] at heq'
      have hmem : c σ - c (s' - j) ∈ lattice := by
        rw [heq', add_sub_cancel_left]
        exact hv'
      obtain ⟨i, hi⟩ := hc.2.2.2.2 σ (s' - j) hmem
      refine hs' (i + j) ?_
      have h1 : s' - ((i + j : ℤ) : ℝ) = σ := by
        push_cast
        linarith
      rw [h1]
      exact hσ
    · obtain ⟨h1, h2, h3, h4⟩ := hW σ hσ
      obtain ⟨h5, h6⟩ := hTx (c σ) hgt.le (by linarith)
      have hρ : 0 < ρ := hη.trans hηρ
      have hy := hTy (c σ)
      rw [mem_uIcc] at hy
      have hybd : min (c a).2 (c b).2 - ρ < (T (c σ)).2 ∧
          (T (c σ)).2 < max (c a).2 (c b).2 + ρ := by
        by_cases hm : (m : ℝ) ≤ (c σ).1
        · have h7 := hTy' (c σ) hm
          have h8 : |(c σ).2 - μ| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [hμn.1, hμn.2]
          have h9 : |(T (c σ)).2 - μ| ≤ |(c b).2 - (c a).2| / 2 := by
            refine h7.trans ?_
            have := mul_le_mul_of_nonneg_left h8 (half_pos (abs_pos.2 (sub_ne_zero.2 hpq.symm))).le
            linarith
          rw [abs_le] at h9
          rw [hminmax.1, hminmax.2]
          constructor <;> linarith [h9.1, h9.2]
        · have hσab : σ ∉ Icc a b := fun h => hm (hr.le h)
          have hmin1 : min (c a).2 (c b).2 ≤ μ := by
            rw [hminmax.1]
            linarith [abs_nonneg ((c b).2 - (c a).2)]
          have hmax1 : μ ≤ max (c a).2 (c b).2 := by
            rw [hminmax.2]
            linarith [abs_nonneg ((c b).2 - (c a).2)]
          have hcol : ∃ y₀, min (c a).2 (c b).2 ≤ y₀ ∧ y₀ ≤ max (c a).2 (c b).2 ∧
              |(c σ).2 - y₀| < ρ := by
            rcases lt_or_ge σ a with hlt | hge
            · exact ⟨(c a).2, min_le_left _ _, le_max_left _ _, hcolA σ ⟨hσ.1, hlt.le⟩ hgt.le⟩
            · have hbσ : b < σ := by
                by_contra hcon
                exact hσab ⟨hge, not_lt.1 hcon⟩
              exact ⟨(c b).2, min_le_right _ _, le_max_right _ _, hcolB σ ⟨hbσ.le, hσ.2⟩ hgt.le⟩
          obtain ⟨y₀, hy1, hy2, hy3⟩ := hcol
          rw [abs_lt] at hy3
          rcases hy with hy | hy
          · exact ⟨by linarith [hy.1], by linarith [hy.2, hy3.2]⟩
          · exact ⟨by linarith [hy.1, hy3.1], by linarith [hy.2]⟩
      refine hfree (T (c σ)) ?_ hybd.1 hybd.2 (s' - j) ⟨hj3.le, hj2.le⟩ _ hv' heq'
      rw [abs_lt]
      constructor <;> linarith
  -- the new curve is a lifted simple closed curve
  have hloop : IsPLoop c' w := by
    refine ⟨hc'sm, fun s => ?_, fun s => ?_, fun s => ?_, fun s s' hss' => ?_⟩
    · have := hc'per s 1
      simpa using this
    · rcases hcases s with ⟨σ, hσ, k, rfl⟩ | hs
      · rw [hc'd, (hc'W σ hσ).deriv_eq]
        have hcd : HasDerivAt c (deriv c σ) σ :=
          (hc.1.differentiable (by simp)).differentiableAt.hasDerivAt
        have hTd' : HasFDerivAt T (fderiv ℝ T (c σ)) (c σ) :=
          (hTsm.differentiable (by simp)).differentiableAt.hasFDerivAt
        rw [(hTd'.comp_hasDerivAt σ hcd).deriv]
        exact hTd _ _ (hc.2.2.1 σ)
      · rw [(hc'O s hs).deriv_eq]
        exact hc.2.2.1 s
    · rcases hcases s with ⟨σ, hσ, k, rfl⟩ | hs
      · exact fun hmem => hnotwall σ hσ k (Or.inl (mem_lattice_iff_exists_int.1 hmem).1)
      · rw [(hc'O s hs).eq_of_nhds]
        exact hc.2.2.2.1 s
    · rcases hcases s with ⟨σ, hσ, k, rfl⟩ | hs <;>
        rcases hcases s' with ⟨σ', hσ', k', rfl⟩ | hs'
      · rw [hval σ hσ k, hval σ' hσ' k'] at hss'
        have hmem : T (c σ) - T (c σ') ∈ lattice := by
          have h1 : T (c σ) - T (c σ') =
              (T (c σ) + (k : ℝ) • u - (T (c σ') + (k' : ℝ) • u)) - (k : ℝ) • u +
                (k' : ℝ) • u := by abel
          rw [h1]
          exact lattice.add_mem (lattice.sub_mem hss' (hlat k)) (hlat k')
        obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := mem_lattice_iff_exists_int.1 hmem
        obtain ⟨h1, h2, h3, h4⟩ := hTW σ hσ
        obtain ⟨h1', h2', h3', h4'⟩ := hTW σ' hσ'
        have e1 : (T (c σ) - T (c σ')).1 = 0 := eq_zero_of_intCast_abs_lt_one hj₁ (by
          rw [Prod.fst_sub, abs_lt]
          constructor <;> linarith)
        have e2 : (T (c σ) - T (c σ')).2 = 0 := eq_zero_of_intCast_abs_lt_one hj₂ (by
          rw [Prod.snd_sub, abs_lt]
          constructor <;> linarith)
        have hceq : c σ = c σ' := hTinj (sub_eq_zero.1 (Prod.ext e1 e2))
        obtain ⟨i, hi⟩ := hc.2.2.2.2 σ σ' (by
          rw [hceq, sub_self]
          exact lattice.zero_mem)
        have hi0 : (i : ℝ) = 0 := eq_zero_of_intCast_abs_lt_one rfl (by
          have h5 : (i : ℝ) = σ' - σ := by linarith
          rw [h5, abs_lt]
          constructor <;> linarith [hσ.1, hσ.2, hσ'.1, hσ'.2])
        refine ⟨k' - k, ?_⟩
        push_cast
        linarith
      · exfalso
        rw [hval σ hσ k, (hc'O s' hs').eq_of_nhds] at hss'
        exact hkey σ hσ s' hs' (T (c σ) + (k : ℝ) • u - c s' - (k : ℝ) • u)
          (lattice.sub_mem hss' (hlat k)) (by abel)
      · exfalso
        rw [(hc'O s hs).eq_of_nhds, hval σ' hσ' k'] at hss'
        exact hkey σ' hσ' s hs (-(c s - (T (c σ') + (k' : ℝ) • u)) - (k' : ℝ) • u)
          (lattice.sub_mem (lattice.neg_mem hss') (hlat k')) (by abel)
      · rw [(hc'O s hs).eq_of_nhds, (hc'O s' hs').eq_of_nhds] at hss'
        exact hc.2.2.2.2 s s' hss'
  -- the new curve is transverse to the walls
  have htrans : IsTransverse c' := by
    intro s
    rcases hcases s with ⟨σ, hσ, k, rfl⟩ | hs
    · exact ⟨fun h => absurd (Or.inl h) (hnotwall σ hσ k),
        fun h => absurd (Or.inr h) (hnotwall σ hσ k)⟩
    · rw [(hc'O s hs).eq_of_nhds, (hc'O s hs).deriv_eq]
      exact ht s
  -- the new curve has fewer wall points
  have hcount : wallCount c' < wallCount c := by
    refine hc.wallCount_lt ht (fun s hs => ?_) (Or.inl ⟨m, hr.2.1⟩ : IsWall c a)
      fun k => hnotwall a haW k
    rcases hcases s with ⟨σ, hσ, k, rfl⟩ | hs'
    · exact absurd hs (hnotwall σ hσ k)
    · rwa [IsWall, (hc'O s hs').eq_of_nhds] at hs
  -- the anchor: a parameter shortly before the window
  obtain ⟨s₀, hs₀1, hs₀2, hs₀3, hs₀4⟩ : ∃ s₀, sB - 1 < s₀ ∧ s₀ < sA ∧ M - 1 < (c s₀).1 ∧
      (c s₀).1 < m - η := by
    have hcx : ContinuousAt (fun s => (c s).1) sA := (continuous_fst.comp hcont).continuousAt
    have h1 : ∀ᶠ s in 𝓝 sA, M - 1 < (c s).1 ∧ (c s).1 < m - η :=
      (continuousAt_const.eventually_lt hcx (hW sA (left_mem_Icc.2 hAB.le)).1).and
        (hcx.eventually_lt continuousAt_const hxA)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    have hd : 0 < min ε (sA + 1 - sB) := lt_min hε (by linarith)
    have h2 := hball (y := sA - min ε (sA + 1 - sB) / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hd)]
      linarith [min_le_left ε (sA + 1 - sB)])
    exact ⟨_, by linarith [min_le_right ε (sA + 1 - sB)], by linarith, h2.1, h2.2⟩
  have hs₀off : ∀ k : ℤ, s₀ - k ∉ Icc sA sB := by
    intro k hk
    have h1 : (k : ℝ) < 0 := by linarith [hk.1]
    have h2 : k ≤ -1 := by
      have : k < 0 := by exact_mod_cast h1
      omega
    have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast h2
    linarith [hk.2]
  let ν : ℝ × ℝ →L[ℝ] ℝ := (deriv c s₀).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (deriv c s₀).2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hν : 0 < ν (deriv c s₀) := by
    have h : ν (deriv c s₀) =
        (deriv c s₀).1 * (deriv c s₀).1 + (deriv c s₀).2 * (deriv c s₀).2 := rfl
    rw [h]
    have h1 : (deriv c s₀).1 ≠ 0 ∨ (deriv c s₀).2 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hc.2.2.1 s₀ (Prod.ext hcon.1 hcon.2)
    rcases h1 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h1) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h1)
  have hline : ∀ (x y d : ℝ × ℝ) (t : ℝ), AffineMap.lineMap (k := ℝ) (x + d) (y + d) t =
      AffineMap.lineMap (k := ℝ) x y t + d := by
    intro x y d t
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add,
      vadd_eq_add, add_sub_add_right_eq_sub, add_assoc]
  have hl1 : ∀ (x y : ℝ × ℝ) (t : ℝ),
      (AffineMap.lineMap (k := ℝ) x y t).1 = x.1 + t * (y.1 - x.1) := by
    intro x y t
    simp [AffineMap.lineMap_apply]
    ring
  have hl2 : ∀ (x y : ℝ × ℝ) (t : ℝ),
      (AffineMap.lineMap (k := ℝ) x y t).2 = x.2 + t * (y.2 - x.2) := by
    intro x y t
    simp [AffineMap.lineMap_apply]
    ring
  refine ⟨c', hloop, htrans, hcount, w, s₀, ν, hc, hloop, fun t ht s => ?_, hν, ?_,
    fun t ht s h => ?_⟩
  · -- the straight-line homotopy avoids the lattice
    rcases hcases s with ⟨σ, hσ, k, rfl⟩ | hs
    · rw [hval σ hσ k, hcval σ k, hline]
      intro hmem
      have hmem' : AffineMap.lineMap (k := ℝ) (c σ) (T (c σ)) t ∈ lattice := by
        have := lattice.sub_mem hmem (hlat k)
        rwa [add_sub_cancel_right] at this
      obtain ⟨j, hj⟩ := (mem_lattice_iff_exists_int.1 hmem').2
      rw [hl2] at hj
      obtain ⟨-, -, h3, h4⟩ := hW σ hσ
      obtain ⟨-, -, h3', h4'⟩ := hTW σ hσ
      have h5 := (convex_Ioo (n : ℝ) (n + 1)).add_smul_sub_mem (x := (c σ).2)
        (y := (T (c σ)).2) ⟨h3, h4⟩ ⟨h3', h4'⟩ ht
      exact ne_intCast_of_lt_of_lt h5.1 h5.2 j hj
    · rw [(hc'O s hs).eq_of_nhds, AffineMap.lineMap_same_apply]
      exact hc.2.2.2.1 s
  · rw [(hc'O s₀ hs₀off).deriv_eq]
    exact hν
  · -- the anchor is met by no other point during the homotopy
    rw [(hc'O s₀ hs₀off).eq_of_nhds, AffineMap.lineMap_same_apply] at h
    rcases hcases s with ⟨σ, hσ, k, rfl⟩ | hs
    · exfalso
      rw [hval σ hσ k, hcval σ k, hline] at h
      have hmem : AffineMap.lineMap (k := ℝ) (c σ) (T (c σ)) t - c s₀ ∈ lattice := by
        have h1 : AffineMap.lineMap (k := ℝ) (c σ) (T (c σ)) t - c s₀ =
            AffineMap.lineMap (k := ℝ) (c σ) (T (c σ)) t + (k : ℝ) • u - c s₀ - (k : ℝ) • u := by
          abel
        rw [h1]
        exact lattice.sub_mem h (hlat k)
      rcases le_or_gt (c σ).1 (m - η) with hle | hgt
      · rw [hTid _ hle, AffineMap.lineMap_same_apply] at hmem
        obtain ⟨i, hi⟩ := hc.2.2.2.2 σ s₀ hmem
        refine hs₀off i ?_
        have h1 : s₀ - (i : ℝ) = σ := by linarith
        rw [h1]
        exact hσ
      · obtain ⟨j, hj⟩ := (mem_lattice_iff_exists_int.1 hmem).1
        rw [Prod.fst_sub, hl1] at hj
        obtain ⟨h1, h2, -, -⟩ := hW σ hσ
        obtain ⟨h5, h6⟩ := hTx (c σ) hgt.le (by linarith)
        have h7 := (convex_Icc (m - η : ℝ) M).add_smul_sub_mem (x := (c σ).1)
          (y := (T (c σ)).1) ⟨hgt.le, h2⟩ ⟨h5, by linarith⟩ ht
        rw [smul_eq_mul] at h7
        exact ne_intCast_of_lt_of_lt (k := 0) (x := (c σ).1 + t * ((T (c σ)).1 - (c σ).1) -
          (c s₀).1) (by push_cast; linarith [h7.1]) (by push_cast; linarith [h7.2]) j hj
    · rw [(hc'O s hs).eq_of_nhds, AffineMap.lineMap_same_apply] at h
      obtain ⟨i, hi⟩ := hc.2.2.2.2 s s₀ h
      exact ⟨-i, by push_cast; linarith⟩

end Skein.Punctured
