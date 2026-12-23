/-
A comb with infinitely many teeth.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A comb with infinitely many teeth

A segment with teeth over the points `1 / (n + 1)` and over their limit is a compact subset of
three-space that a smooth function cuts out without other critical points.  It is not locally
connected, so no homeomorphism of space carries it onto the polyhedron of a finite complex.

## Main definitions

* `Manifold3.Comb.comb`: the comb.

## Main results

* `Manifold3.Comb.not_exists_polyhedron`: it is not triangulable.
* `Manifold3.Comb.exists_smooth_function`: the smooth function.
-/

open Set Metric Geometry Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.Comb

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The positions of the teeth: the numbers `1 / (n + 1)` and their limit `0`. -/
def teeth : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

/-- The comb in the plane `z = 0`: the segment `[0, 1]` of the first axis and a vertical segment of
length one over each point of `teeth`. -/
def comb : Set E3 :=
  {x | x 2 = 0 ∧ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 ∧ (x 1 = 0 ∨ x 0 ∈ teeth)}

/-- The positions of the teeth form a closed set. -/
theorem isClosed_teeth : IsClosed teeth :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed

/-- The teeth stand over the unit interval. -/
theorem teeth_subset : teeth ⊆ Icc 0 1 := by
  rintro _ (rfl | ⟨n, rfl⟩)
  · simp
  · exact ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩

/-- Between two neighbouring teeth there is a number that is none. -/
theorem exists_notMem_teeth (n : ℕ) : ∃ t ∈ Ioo (0 : ℝ) (1 / (n + 1)), t ∉ teeth := by
  refine ⟨2 / (2 * n + 3), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rintro (h | ⟨k, hk⟩)
    · exact absurd h (by positivity)
    · have h1 : (2 * n + 3 : ℝ) = 2 * (k + 1) := by
        have := (div_eq_div_iff (by positivity) (by positivity)).1 hk
        linarith
      have h2 : 2 * n + 3 = 2 * (k + 1) := by exact_mod_cast h1
      omega

/-- **The comb is not triangulable.**  No homeomorphism carries it onto the polyhedron of a finite
simplicial complex: it is not locally connected at the top of the limit tooth. -/
theorem not_exists_polyhedron : ¬ ∃ (h : E3 ≃ₜ E3) (K : SimplicialComplex ℝ E3),
    K.faces.Finite ∧ h '' comb = K.space := by
  rintro ⟨h, K, hK, hKC⟩
  set q : E3 := !₂[0, 1, 0] with hq
  have hqC : q ∈ comb := ⟨by simp [hq], by simp [hq], by simp [hq], .inr (by simp [hq, teeth])⟩
  -- the simplices that miss the image of `q`
  set F := {s ∈ K.faces | h q ∉ convexHull ℝ (s : Set E3)}
  have hF : F.Finite := hK.subset fun s hs => hs.1
  have hFc : IsClosed (⋃ s ∈ F, convexHull ℝ (s : Set E3)) :=
    hF.isClosed_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hO : IsOpen (h '' {x | 1 / 2 < x 1} ∩ (⋃ s ∈ F, convexHull ℝ (s : Set E3))ᶜ) :=
    (h.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).inter hFc.isOpen_compl
  have hqO : h q ∈ h '' {x | 1 / 2 < x 1} ∩ (⋃ s ∈ F, convexHull ℝ (s : Set E3))ᶜ := by
    refine ⟨⟨q, by norm_num [hq], rfl⟩, fun hm => ?_⟩
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 hm
    exact hs.2 hqs
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hqO
  -- the part of the polyhedron near the image of `q` is connected
  have hV : IsPreconnected (K.space ∩ ball (h q) r) := by
    refine isPreconnected_of_forall (h q) fun x hx => ?_
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx.1
    have hqs : h q ∈ convexHull ℝ (s : Set E3) := by
      by_contra hn
      exact (hrO hx.2).2 (mem_iUnion₂.2 ⟨s, ⟨hs, hn⟩, hxs⟩)
    exact ⟨convexHull ℝ (s : Set E3) ∩ ball (h q) r,
      inter_subset_inter_left _ (K.convexHull_subset_space hs), ⟨hqs, mem_ball_self hr⟩,
      ⟨hxs, hx.2⟩, ((convex_convexHull ℝ _).inter (convex_ball _ _)).isPreconnected⟩
  -- so is the part of the comb near `q`, and it lies in the teeth
  have hW : IsPreconnected ((fun x : E3 => x 0) '' (h.symm '' (K.space ∩ ball (h q) r))) :=
    (hV.image _ h.symm.continuous.continuousOn).image _ (by fun_prop)
  have hWt : (fun x : E3 => x 0) '' (h.symm '' (K.space ∩ ball (h q) r)) ⊆ teeth := by
    rintro _ ⟨_, ⟨y, ⟨hy, hyr⟩, rfl⟩, rfl⟩
    rw [← hKC] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', he⟩ := (hrO hyr).1
    obtain rfl := h.injective he
    rw [h.symm_apply_apply]
    refine hx.2.2.2.resolve_left fun h0 => ?_
    have : 1 / 2 < x' 1 := hx'
    rw [h0] at this
    norm_num at this
  have hmem : ∀ x ∈ comb, h x ∈ ball (h q) r →
      x 0 ∈ (fun x : E3 => x 0) '' (h.symm '' (K.space ∩ ball (h q) r)) := fun x hx hxr =>
    ⟨x, ⟨h x, ⟨hKC ▸ mem_image_of_mem h hx, hxr⟩, h.symm_apply_apply x⟩, rfl⟩
  -- a tooth near the limit tooth
  have hlim : Tendsto (fun n : ℕ => h (!₂[1 / ((n : ℝ) + 1), 1, 0] : E3)) atTop (𝓝 (h q)) := by
    have h1 : Continuous fun t : ℝ => h (!₂[t, 1, 0] : E3) := h.continuous.comp (by fun_prop)
    exact (h1.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨n, hn⟩ := (hlim.eventually (ball_mem_nhds _ hr)).exists
  obtain ⟨t, ht, htt⟩ := exists_notMem_teeth n
  refine htt (hWt (hW.ordConnected.out (hmem q hqC (mem_ball_self hr)) (hmem _ ?_ hn) ?_))
  · exact ⟨by simp, teeth_subset (.inr ⟨n, by simp⟩), by simp, .inr (.inr ⟨n, by simp⟩)⟩
  · exact ⟨by simpa [hq] using ht.1.le, by simpa using ht.2.le⟩

/-- The derivative of `exp (-1 / t)` is positive for `t > 0`. -/
theorem deriv_expNegInvGlue_pos {t : ℝ} (ht : 0 < t) : 0 < deriv expNegInvGlue t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    simpa using (hasDerivAt_inv ht.ne').neg.exp
  have h2 : expNegInvGlue =ᶠ[𝓝 t] fun t : ℝ => Real.exp (-t⁻¹) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [expNegInvGlue, hs.not_ge]
  rw [(h1.congr_of_eventuallyEq h2).deriv]
  positivity

/-- The derivative of this function vanishes for `t ≤ 0`. -/
theorem deriv_expNegInvGlue_of_nonpos {t : ℝ} (ht : t ≤ 0) : deriv expNegInvGlue t = 0 := by
  have h : IsLocalMin expNegInvGlue t := Eventually.of_forall fun s => by
    rw [expNegInvGlue.zero_of_nonpos ht]
    exact expNegInvGlue.nonneg s
  exact h.deriv_eq_zero

/-- **The comb is cut out by a smooth function.**  It vanishes on the comb alone, has no critical
point outside the comb, and one of its sublevel sets is compact. -/
theorem exists_smooth_function : ∃ (ρ : E3 → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    (∀ x, ρ x = 0 ↔ x ∈ comb) ∧ IsCompact {x | ρ x ≤ ε} ∧ ∀ x ∉ comb, fderiv ℝ ρ x ≠ 0 := by
  obtain ⟨σ, hσs, hσ, hσr⟩ := isClosed_teeth.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hσ0 : ∀ t, σ t = 0 ↔ t ∈ teeth := fun t => by
    rw [← notMem_compl_iff, ← hσs, Function.notMem_support]
  have hσn : ∀ t, 0 ≤ σ t := fun t => (hσr ⟨t, rfl⟩).1
  set g := expNegInvGlue with hgdef
  have hg : ContDiff ℝ ∞ g := expNegInvGlue.contDiff
  have hg0 : ∀ t, 0 ≤ g t := expNegInvGlue.nonneg
  have hgz : ∀ t, g t = 0 ↔ t ≤ 0 := fun t => expNegInvGlue.zero_iff_nonpos
  have hg1 : ∀ t, g t ≤ g 1 → t ≤ 1 := fun t ht => by
    by_contra! h
    have h1 : Real.exp (-t⁻¹) ≤ Real.exp (-1⁻¹) := by
      simpa [hgdef, expNegInvGlue, (one_pos.trans h).not_ge, one_pos.not_ge] using ht
    have h2 := inv_lt_one_of_one_lt₀ h
    rw [Real.exp_le_exp] at h1
    norm_num at h1
    linarith
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    ((hg.differentiable (by simp)) t).hasDerivAt
  let ρ : E3 → ℝ := fun x =>
    x 2 ^ 2 + g (x 1) * σ (x 0) + g (x 1 - 1) + g (-x 1) + g (x 0 - 1) + g (-x 0)
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : E3 => x i := fun i => by fun_prop
  have hρs : ContDiff ℝ ∞ ρ := (((((hc 2).pow 2).add ((hg.comp (hc 1)).mul (hσ.comp (hc 0)))).add
    (hg.comp ((hc 1).sub contDiff_const))).add (hg.comp (hc 1).neg)).add
      (hg.comp ((hc 0).sub contDiff_const)) |>.add (hg.comp (hc 0).neg)
  have hterms : ∀ x : E3, 0 ≤ x 2 ^ 2 ∧ 0 ≤ g (x 1) * σ (x 0) ∧ 0 ≤ g (x 1 - 1) ∧ 0 ≤ g (-x 1) ∧
      0 ≤ g (x 0 - 1) ∧ 0 ≤ g (-x 0) := fun x =>
    ⟨sq_nonneg _, mul_nonneg (hg0 _) (hσn _), hg0 _, hg0 _, hg0 _, hg0 _⟩
  refine ⟨ρ, g 1, expNegInvGlue.pos_of_pos one_pos, hρs, fun x => ?_, fun x => ⟨fun h => ?_,
    fun h => ?_⟩, ?_, fun x hx h => hx ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hterms x
    positivity
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hterms x
    have h : x 2 ^ 2 + g (x 1) * σ (x 0) + g (x 1 - 1) + g (-x 1) + g (x 0 - 1) + g (-x 0) = 0 := h
    have e3 := (hgz _).1 (show g (x 1 - 1) = 0 by linarith)
    have e4 := (hgz _).1 (show g (-x 1) = 0 by linarith)
    have e5 := (hgz _).1 (show g (x 0 - 1) = 0 by linarith)
    have e6 := (hgz _).1 (show g (-x 0) = 0 by linarith)
    refine ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ?_⟩
    rcases mul_eq_zero.1 (show g (x 1) * σ (x 0) = 0 by linarith) with e | e
    · exact .inl (le_antisymm ((hgz _).1 e) (by linarith))
    · exact .inr ((hσ0 _).1 e)
  · obtain ⟨h2, h0, h1, h⟩ := h
    have e : g (x 1) * σ (x 0) = 0 := by
      rcases h with h | h
      · rw [(hgz _).2 h.le, zero_mul]
      · rw [(hσ0 _).2 h, mul_zero]
    show x 2 ^ 2 + g (x 1) * σ (x 0) + g (x 1 - 1) + g (-x 1) + g (x 0 - 1) + g (-x 0) = 0
    rw [e, h2, (hgz _).2 (sub_nonpos.2 h1.2), (hgz _).2 (neg_nonpos.2 h1.1),
      (hgz _).2 (sub_nonpos.2 h0.2), (hgz _).2 (neg_nonpos.2 h0.1)]
    norm_num
  · refine (isCompact_closedBall (0 : E3) 4).of_isClosed_subset
      (isClosed_le hρs.continuous continuous_const) fun x hx => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hterms x
    have h : x 2 ^ 2 + g (x 1) * σ (x 0) + g (x 1 - 1) + g (-x 1) + g (x 0 - 1) + g (-x 0) ≤ g 1 :=
      hx
    have e3 := hg1 (x 1 - 1) (by linarith)
    have e4 := hg1 (-x 1) (by linarith)
    have e5 := hg1 (x 0 - 1) (by linarith)
    have e6 := hg1 (-x 0) (by linarith)
    have e2 : g 1 ≤ 1 := by
      simp [hgdef, expNegInvGlue, one_pos.not_ge]
    rw [mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  · -- the derivatives along the axes
    have hl : ∀ i j : Fin 3, HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) j)
        (if j = i then 1 else 0) 0 := fun i j => by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const
        ((EuclideanSpace.single i (1 : ℝ) : E3) j)).const_add (x j)
      simpa [Pi.single_apply] using this
    have hd : ∀ i, HasDerivAt (fun t : ℝ => ρ (x + t • EuclideanSpace.single i (1 : ℝ))) 0 0 :=
      fun i => by
        have := (hρs.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
          (EuclideanSpace.single i (1 : ℝ))
        rwa [h] at this
    have key := fun i => (((((((hl i 2).fun_pow 2).fun_add (((hgd _).comp_of_eq 0 (hl i 1)
      rfl).fun_mul ((hσ.differentiable (by simp) _).hasDerivAt.comp_of_eq 0 (hl i 0) rfl))).fun_add
        ((hgd _).comp_of_eq 0 ((hl i 1).sub_const 1) rfl)).fun_add
          ((hgd _).comp_of_eq 0 (hl i 1).fun_neg rfl)).fun_add
            ((hgd _).comp_of_eq 0 ((hl i 0).sub_const 1) rfl)).fun_add
              ((hgd _).comp_of_eq 0 (hl i 0).fun_neg rfl)).unique (hd i)
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp at k0 k1 k2
    have hpos : ∀ t, 0 < t → 0 < deriv g t := fun t => deriv_expNegInvGlue_pos
    have hnon : ∀ t, t ≤ 0 → deriv g t = 0 := fun t => deriv_expNegInvGlue_of_nonpos
    have hnn : ∀ t, 0 ≤ deriv g t := fun t =>
      (lt_or_ge 0 t).elim (fun h => (hpos t h).le) fun h => (hnon t h).ge
    rcases lt_trichotomy (x 1) 0 with h1 | h1 | h1
    · rw [hnon _ h1.le, hnon (x 1 - 1) (by linarith)] at k1
      linarith [hpos _ (neg_pos.2 h1)]
    · rw [h1, (hgz 0).2 le_rfl] at k0
      refine ⟨k2, ⟨?_, ?_⟩, by simp [h1], .inl h1⟩
      · by_contra! h0
        rw [hnon (x 0 - 1) (by linarith)] at k0
        linarith [hpos _ (neg_pos.2 h0)]
      · by_contra! h0
        rw [hnon (-x 0) (by linarith)] at k0
        linarith [hpos _ (sub_pos.2 h0)]
    · have e := mul_nonneg (hnn (x 1)) (hσn (x 0))
      rw [hnon (-x 1) (by linarith)] at k1
      have e0 := (hσ0 _).1 ((mul_eq_zero.1 (show deriv g (x 1) * σ (x 0) = 0 by
        linarith [hnn (x 1 - 1)])).resolve_left (hpos _ h1).ne')
      refine ⟨k2, teeth_subset e0, ⟨h1.le, ?_⟩, .inr e0⟩
      by_contra! h2
      linarith [hpos _ (sub_pos.2 h2)]

end Manifold3.Comb
