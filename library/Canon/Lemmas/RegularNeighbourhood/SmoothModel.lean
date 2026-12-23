/-
A smooth function around a full subpolyhedron.
-/
import Canon.Lemmas.RegularNeighbourhood.SmoothJoin
import Canon.Lemmas.RegularNeighbourhood.SmoothSeries
import Canon.Lemmas.RegularNeighbourhood.Superlevel
import Canon.Manifold3.WaldhausenSphere
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A smooth function around a full subpolyhedron

Around a full subpolyhedron `X` of a simplicial complex there is a smooth function with zero set `X`
that increases along the join lines.  It is a series of flat functions of smooth approximations of
the join coordinate, each of which vanishes near `X`.  Its sublevel sets are smooth regular
neighbourhoods of `X`, star-shaped along the join lines and so isotopic to the set of the points
with weight at least one half.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.exists_smooth_function`
* `ComparisonTheorems.RegularNeighbourhood.exists_isSmoothRegularNeighbourhood`
-/

open Filter Geometry Metric Set Topology
open scoped ContDiff

namespace ComparisonTheorems.RegularNeighbourhood

/-- A smooth function that is constant off a compact set has bounded derivatives. -/
theorem exists_bound_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {b : ℝ} (hc : HasCompactSupport fun x => f x - b) (k : ℕ) :
    ∃ B, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  have hs : ContDiff ℝ ∞ fun x => f x - b := hf.sub contDiff_const
  obtain ⟨B, hB⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hs.continuous_iteratedFDeriv (mod_cast le_top))
  refine ⟨B + |b|, fun x => ?_⟩
  have h1 : f = (fun x => f x - b) + fun _ => b := by
    ext x
    simp
  rw [h1, iteratedFDeriv_add_apply (hs.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const]
  refine (norm_add_le _ _).trans (add_le_add (hB x) ?_)
  cases k with
  | zero => simp
  | succ k =>
    rw [iteratedFDeriv_succ_const]
    simp

/-- The derivative of the flat function is positive where the function is. -/
theorem exists_hasDerivAt_expNegInvGlue {t : ℝ} (ht : 0 < t) :
    ∃ d, 0 < d ∧ HasDerivAt expNegInvGlue d t := by
  refine ⟨Real.exp (-t⁻¹) * (t ^ 2)⁻¹, by positivity, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    simpa using ((hasDerivAt_inv ht.ne').neg).exp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [expNegInvGlue, if_neg (not_le.2 hs)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {X : Set E}

/-- **A smooth function that increases along the join lines.**  Its zero set is `X`, small values
are taken at points of weight more than one quarter only, and there it decreases towards `X` along
the join lines. -/
theorem IsFullNeighbourhood.exists_smooth_function (h : IsFullNeighbourhood K X) :
    ∃ (ρ : E → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ X) ∧
      (∀ x, ρ x ≤ ε → 1 / 4 < weight K X x) ∧
      ∀ x, 1 / 4 ≤ weight K X x → x ∉ X →
        fderiv ℝ ρ x (part K X x - weight K X x • x) < 0 := by
  set a : ℕ → ℝ := fun j => 1 / 4 * (1 / 2) ^ j with ha
  have ha0 : ∀ j, 0 < a j := fun j => by positivity
  have ha1 : Tendsto a atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (1 / 4)
    rwa [mul_zero] at this
  have hC : ∀ j, IsCompact {x | 1 / 4 ≤ weight K X x ∧ weight K X x ≤ 1 - a j / 2} := fun j => by
    refine (h.finite.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset
      ((isClosed_le continuous_const h.continuous_weight).inter
        (isClosed_le h.continuous_weight continuous_const)) fun x hx => ?_
    by_contra hxK
    have h1 := hx.1
    rw [weight_of_notMem hxK] at h1
    norm_num at h1
  choose g hg hgc hgw hgD using fun j => h.exists_smooth_weight (hC j)
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, ha0 j]⟩) (half_pos (ha0 j))
  set θ : ℕ → E → ℝ := fun j x => expNegInvGlue (1 - g j x - a j)
  have hθ : ∀ j x, θ j x = expNegInvGlue (1 - g j x - a j) := fun _ _ => rfl
  have hθs : ∀ j, ContDiff ℝ ∞ (θ j) := fun j =>
    expNegInvGlue.contDiff.comp ((contDiff_const.sub (hg j)).sub contDiff_const)
  have hθb : ∀ j k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k (θ j) x‖ ≤ B := fun j k =>
    exists_bound_iteratedFDeriv (hθs j) (b := expNegInvGlue (1 - a j)) ((hgc j).comp_left
      (g := fun t => expNegInvGlue (1 - t - a j) - expNegInvGlue (1 - a j)) (by simp)) k
  obtain ⟨c, hc, hρ, hsum, hderiv⟩ := exists_smooth_series hθs hθb
  have hθ0 : ∀ j x, 0 ≤ c j * θ j x := fun j x => mul_nonneg (hc j).le (expNegInvGlue.nonneg _)
  have hle : ∀ j x, c j * θ j x ≤ ∑' j, c j * θ j x := fun j x =>
    (hsum x).le_tsum j fun i _ => hθ0 i x
  -- a term is positive at some points only
  have hpos : ∀ j x, 0 < 1 - g j x - a j → weight K X x ≤ 1 - a j / 2 := fun j x hx => by
    linarith [(abs_le.1 (hgw j x)).1]
  have hex : ∀ x, x ∉ X → ∃ j, 0 < 1 - g j x - a j := fun x hx => by
    have h1 : weight K X x < 1 :=
      (weight_le_one K X x).lt_of_ne fun h1 => hx (h.weight_eq_one_iff.1 h1)
    obtain ⟨j, hj⟩ := (ha1.eventually_lt_const (half_pos (sub_pos.2 h1))).exists
    exact ⟨j, by linarith [(abs_le.1 (hgw j x)).2, ha0 j]⟩
  have he : 0 < c 0 * expNegInvGlue (1 / 4) :=
    mul_pos (hc 0) (expNegInvGlue.pos_of_pos (by norm_num))
  refine ⟨fun x => ∑' j, c j * θ j x, c 0 * expNegInvGlue (1 / 4) / 2, half_pos he, hρ,
    fun x => tsum_nonneg fun j => hθ0 j x, fun x => ?_, fun x hx => ?_, fun x hx hxX => ?_⟩
  · constructor
    · intro h0
      by_contra hxX
      obtain ⟨j, hj⟩ := hex x hxX
      exact ((hle j x).trans_eq h0).not_gt (mul_pos (hc j) (expNegInvGlue.pos_of_pos hj))
    · intro hxX
      have h1 := h.weight_eq_one_iff.2 hxX
      refine (tsum_congr fun j => ?_).trans tsum_zero
      rw [hθ, expNegInvGlue.zero_of_nonpos, mul_zero]
      have := abs_le.1 (hgw j x)
      rw [h1] at this
      linarith [this.1, ha0 j]
  · by_contra hw
    rw [not_lt] at hw
    have h1 : 1 / 4 ≤ 1 - g 0 x - a 0 := by
      have h2 := (abs_le.1 (hgw 0 x)).2
      have h3 : a 0 = 1 / 4 := by simp [ha]
      rw [h3] at h2 ⊢
      linarith
    have h2 := (hle 0 x).trans hx
    have h3 := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone h1) (hc 0).le
    rw [hθ] at h2
    linarith
  · -- each term decreases towards `X`, and one of them strictly
    have hterm : ∀ j, c j * fderiv ℝ (θ j) x (part K X x - weight K X x • x) ≤ 0 ∧
        (0 < 1 - g j x - a j →
          c j * fderiv ℝ (θ j) x (part K X x - weight K X x • x) < 0) := fun j => by
      rcases lt_or_ge 0 (1 - g j x - a j) with hj | hj
      · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_expNegInvGlue hj
        have h1 : HasFDerivAt (fun x => 1 - g j x - a j) (-fderiv ℝ (g j) x) x :=
          (((hg j).differentiable (by simp) x).hasFDerivAt.const_sub 1).sub_const (a j)
        have h2 := (hd'.comp_hasFDerivAt x h1).fderiv
        have h3 := hgD j x ⟨hx, hpos j x hj⟩
        have h4 : fderiv ℝ (θ j) x (part K X x - weight K X x • x) =
            d * -fderiv ℝ (g j) x (part K X x - weight K X x • x) := by
          rw [show θ j = expNegInvGlue ∘ fun x => 1 - g j x - a j from rfl, h2]
          rfl
        have h5 : c j * fderiv ℝ (θ j) x (part K X x - weight K X x • x) < 0 := by
          rw [h4]
          exact mul_neg_of_pos_of_neg (hc j) (mul_neg_of_pos_of_neg hd (neg_lt_zero.2 h3))
        exact ⟨h5.le, fun _ => h5⟩
      · have h1 : IsLocalMin (θ j) x := Eventually.of_forall fun y => by
          rw [hθ, hθ, expNegInvGlue.zero_of_nonpos hj]
          exact expNegInvGlue.nonneg _
        rw [h1.fderiv_eq_zero]
        simp [hj.not_gt]
    obtain ⟨j, hj⟩ := hex x hxX
    exact hasSum_lt (fun j => (hterm j).1) ((hterm j).2 hj) (hderiv x _) hasSum_zero

omit [FiniteDimensional ℝ E] in
/-- The velocity of a point that slides along its join line. -/
theorem hasDerivAt_slide {m : ℝ} (hm : 0 < m) (x : E) : HasDerivAt (fun m => slide K X m x)
    (-m⁻¹ • (part K X (slide K X m x) - weight K X (slide K X m x) • slide K X m x)) m := by
  have hW := (weight_add_pos K X x hm).ne'
  have h1 : HasDerivAt (fun m => weight K X x + m * (1 - weight K X x)) (1 - weight K X x) m := by
    simpa using ((hasDerivAt_id m).mul_const (1 - weight K X x)).const_add (weight K X x)
  have h2 : HasDerivAt (fun m => part K X x + m • (x - part K X x)) (x - part K X x) m := by
    simpa using ((hasDerivAt_id m).smul_const (x - part K X x)).const_add (part K X x)
  refine ((h1.fun_inv hW).fun_smul h2).congr_deriv ?_
  rw [(weight_part_slide hm x).1, (weight_part_slide hm x).2, slide]
  match_scalars <;> field_simp <;> ring

/-- **The smooth model.**  Around a full subpolyhedron there is a smooth regular neighbourhood that
is isotopic to the set of the points with weight at least one half. -/
theorem exists_isSmoothRegularNeighbourhood
    {K L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (h : IsFullNeighbourhood K L.space)
    (hL : L.faces.Finite) : ∃ N, Manifold3.IsSmoothRegularNeighbourhood L.space N ∧
      Surface.IsotopicWithCompactSupport N {x | 1 / 2 ≤ weight K L.space x} := by
  generalize hX : L.space = X at h ⊢
  obtain ⟨ρ, ε, hε, hρ, hρ0, hρX, hρw, hρD⟩ := h.exists_smooth_function
  have hN : IsCompact {x | ρ x ≤ ε} :=
    (h.finite.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset
      (isClosed_le hρ.continuous continuous_const) fun x hx => by
        by_contra hxK
        have h1 := hρw x hx
        rw [weight_of_notMem hxK] at h1
        norm_num at h1
  have hint : ∀ x, ρ x < ε → x ∈ interior {x | ρ x ≤ ε} := fun x hx =>
    interior_maximal (fun y hy => show ρ y ≤ ε from le_of_lt hy)
      (isOpen_lt hρ.continuous continuous_const) hx
  refine ⟨{x | ρ x ≤ ε}, ⟨⟨.refl _, L, hL, (image_id _).trans hX.symm⟩, hN, ρ, ε, hε, hρ, hρ0, hρX,
    rfl, fun x hx hxX h0 => ?_⟩, h.isotopic_of_starShaped hN ?_
      (fun x hx => by linarith [hρw x hx]) fun x hx hx1 m hm => hint _ ?_⟩
  · have h1 := hρD x (hρw x hx).le hxX
    rw [h0] at h1
    exact lt_irrefl _ h1
  · exact subset_interior_iff_mem_nhdsSet.1 fun x hx => hint x ((hρX x).2 hx ▸ hε)
  · -- the function increases when the point slides away from `X`
    have hw := hρw x hx
    have hpos : ∀ t ∈ Icc m 1, 0 < t := fun t ht => hm.1.trans_le ht.1
    have hderiv : ∀ t ∈ Icc m 1, HasDerivAt (fun t => ρ (slide K X t x)) (fderiv ℝ ρ (slide K X t x)
        (-t⁻¹ • (part K X (slide K X t x) - weight K X (slide K X t x) • slide K X t x))) t :=
      fun t ht => (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_slide (hpos t ht) x)
    have hmono : StrictMonoOn (fun t => ρ (slide K X t x)) (Icc m 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc m 1)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      have ht' := Ioo_subset_Icc_self ht
      have hWpos := weight_add_pos K X x (hpos t ht')
      have hG := (weight_slide_mem_Ioo_iff (hpos t ht')).2 (⟨by linarith, hx1⟩ : _ ∈ Ioo (0 : ℝ) 1)
      rw [(hderiv t ht').deriv, map_smul, smul_eq_mul]
      refine mul_pos_of_neg_of_neg (neg_lt_zero.2 (inv_pos.2 (hpos t ht')))
        (hρD _ ?_ fun hX => hG.2.ne (h.weight_eq_one_iff.2 hX))
      rw [(weight_part_slide (hpos t ht') x).1, inv_mul_eq_div, le_div_iff₀ hWpos]
      nlinarith [ht.2]
    have h1 := hmono (left_mem_Icc.2 hm.2.le) (right_mem_Icc.2 hm.2.le) hm.2
    simp only [slide_one] at h1
    exact h1.trans_le hx

end ComparisonTheorems.RegularNeighbourhood
