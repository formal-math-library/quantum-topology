/-
Sides of a based three-manifold below the tube of a knot.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSteps
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.ScaledFunction

/-!
# Sides below a tube

A side lies below the closed tube of a knot when some Morse function with this side rises to the
edge of the tube as the level function does.  The function can then be changed in the tube, so all
such sides are joined by steps off the tube.

## Main definition

* `RefinedNotions.IsTubeSide`: sides below a tube.

## Main results

* `RefinedNotions.IsTubeSide.exists_isOrdered`: a side as the sublevel of a function with a given germ.
* `RefinedNotions.IsTubeSide.eqvGen_isTubeStep`: the chain.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon HandleCalculus FloerAnalysis GaugeAnalysis.KnotExterior FurtherTheory.FloerNaturality
  FurtherProofs FurtherProofs.ContactClass FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {U V : BasedSide X}

/-- The side lies below the closed tube, for a function that rises to the edge of the tube as the
level function does. -/
def IsTubeSide (T : Knot.Tube K) (V : BasedSide X) : Prop :=
  ∃ f : X.carrier → ℝ, (∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y) ∧
    V.IsBelow f T.closedTube

namespace IsTubeSide

variable (hw : X.basepoint ∉ T.closedTube) {q : X.carrier → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
  (hq0 : ∀ x, levelFn T x = 0 → q =ᶠ[𝓝 x] fun y => levelFn T y - 1)
  (hqT : ∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
    IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x))

include hw hq hq0 hqT

/-- **Sides below a tube** are sublevels of ordered functions with any given germ in the tube. -/
theorem exists_isOrdered (hV : IsTubeSide T V) : ∃ f Y, IsOrdered f Y ∧
    V.carrier = {x | f x < 0} ∧ ∀ x ∈ T.closedTube, f =ᶠ[𝓝 x] fun y => -q y := by
  obtain ⟨e, he, k, hk, hke, ⟨Y, κ, hs, hκ⟩, hVT⟩ := hV
  obtain ⟨f, hf, hfκ, -⟩ := exists_isOrdered_eventuallyEq hk hs
  have hl := contMDiff_levelFn T
  have hfV : ∀ x, f x < 0 ↔ x ∈ V.carrier := fun x => (hfκ x).trans (Set.ext_iff.1 hκ x)
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hf.splitting.pseudoGradient.contMDiff_field
  have hfT : ∀ x, levelFn T x ≤ 0 → 0 < f x := fun x hx => by
    have h1 := (mem_closedTube_iff_levelFn x).2 hx
    refine not_le.1 fun h => hVT x h1 (fun h => hw (h ▸ h1)) ?_
    rw [← show {x | f x < 0} = V.carrier from Set.ext hfV]
    exact mem_closure_of_cut hf.splitting.cut hφ h
  -- about the edge of the tube both functions increase along the field
  have hY := hs.pseudoGradient.contMDiff_field
  obtain ⟨ε, hε, hεO⟩ := exists_forall_abs_le hl.continuous
    (((isOpen_lt continuous_const (continuous_differential_apply hY hk.1)).inter
      (isOpen_lt continuous_const hf.morse.1.continuous)).inter
        (isOpen_setOfPred_eventually_nhds (p := fun y => k y = 1 - levelFn T y))) fun x hx => by
    have h1 : k =ᶠ[𝓝 x] fun y => 1 - levelFn T y :=
      (hke x ((mem_closedTube_iff_levelFn x).2 hx.le)).trans (he x hx)
    refine ⟨⟨hs.pseudoGradient.pos x fun hc => ?_, hfT x hx.le⟩, h1⟩
    obtain ⟨v, hv⟩ := surjective_mfderiv_levelFn T hx (1 : ℝ)
    have h2 := (isCriticalPoint_neg_iff.1 ((isCritical_congr_const_add (c := 1) hl.neg
      (h1.mono fun y hy => hy.trans (sub_eq_add_neg _ _))).2.1.1 hc)).2
    rw [h2] at hv
    exact zero_ne_one (α := ℝ) hv
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ 1 / 4 :=
    ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hband : ∀ x, 0 < levelFn T x → levelFn T x ≤ δ → (0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x (Y x) ∧
      0 < f x) ∧ k =ᶠ[𝓝 x] fun y => 1 - levelFn T y := fun x h1 h2 =>
    hεO x (by rw [abs_of_pos h1]; exact h2.trans hδε)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.morse.1.continuous.continuousOn
  obtain ⟨c, hc0, hcf⟩ : ∃ c > 0, ∀ x, |c * f x| < 1 / 2 := by
    refine ⟨(2 * (|C| + 1))⁻¹, by positivity, fun x => ?_⟩
    have h1 := hC x trivial
    rw [Real.norm_eq_abs] at h1
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_lt_iff₀ (by positivity)]
    linarith [le_abs_self C]
  -- the function of the side is continued to the edge
  obtain ⟨J, hJ, hJf, hJl, hJm⟩ := exists_join hl.neg (f := fun x => c * f x)
    (contMDiff_const.mul hf.morse.1)
    ((contMDiff_const (c := (1 : ℝ))).sub hl) (α := -δ) (β := -(δ / 2)) (by linarith)
    (fun x h1 _ => by
      have h2 := (abs_lt.1 (hcf x)).2
      have h3 : levelFn T x ≤ δ := neg_le_neg_iff.1 h1
      change c * f x ≤ 1 - levelFn T x
      linarith)
  have hrise : ∀ x, 0 < levelFn T x → levelFn T x ≤ δ → ¬IsCriticalPoint (𝓡 3) J x ∧ 0 < J x :=
      fun x h1 h2 => by
    obtain ⟨⟨hk1, hf1⟩, hk2⟩ := hband x h1 h2
    rcases lt_or_ge (levelFn T x) (δ / 2) with h3 | h3
    · have h4 : J =ᶠ[𝓝 x] k := by
        filter_upwards [hl.continuous.continuousAt.eventually_lt_const h3, hk2] with y h4 h5
        rw [h5]
        exact hJl y (neg_le_neg h4.le)
      refine ⟨fun hc => hk1.ne' (DFunLike.congr_fun
        ((isCriticalPoint_iff_of_eventuallyEq h4).1 hc).2 (Y x)), ?_⟩
      rw [hJl x (neg_le_neg h3.le)]
      linarith
    · obtain ⟨h4, -, h5⟩ := hJm x (neg_le_neg h2) (neg_le_neg h3)
      have hH := (isCritical_congr_const_add (c := 1) hl.neg
        (hk2.mono fun y hy => hy.trans (sub_eq_add_neg _ _))).1
      have hfx := hf.splitting.pseudoGradient.pos x fun hc => hk1.ne' (by
        rw [hf.splitting.pseudoGradient.eq_zero x hc]; exact map_zero _)
      refine ⟨fun hc => (h5 (Y x) (hH ▸ hk1) ?_ (lt_of_lt_of_eq hk1 (DFunLike.congr_fun
        hk2.mfderiv_eq (Y x)))).ne' (DFunLike.congr_fun hc.2 (Y x)), (mul_pos hc0 hf1).trans_le h4⟩
      exact lt_of_lt_of_eq (mul_pos hc0 hfx) (DFunLike.congr_fun
        ((hf.morse.1.mdifferentiable (by simp) x).hasMFDerivAt.const_smul c).mfderiv (Y x)).symm
  have hout : ∀ x, 0 < levelFn T x → IsCriticalPoint (𝓡 3) (fun x => -J x) x →
      IsCriticalPoint (𝓡 3) (fun x => -f x) x ∧ (fun x => -J x) =ᶠ[𝓝 x] fun y => c * -f y :=
      fun x h1 hc => by
    have h2 := not_le.1 fun h => (hrise x h1 h).1 (isCriticalPoint_neg_iff.1 hc)
    have h3 : (fun x => -J x) =ᶠ[𝓝 x] fun y => c * -f y := by
      filter_upwards [hl.continuous.continuousAt.eventually_const_lt h2] with y hy
      rw [hJf y (neg_le_neg hy.le), mul_neg]
    refine ⟨(isCriticalPoint_affine_iff (hf.morse.1.neg.mdifferentiable (by simp) x) 0
      hc0.ne').1 ?_, h3⟩
    simpa using (isCriticalPoint_iff_of_eventuallyEq h3).1 hc
  have hn := isSplitting_neg hf.morse hf.splitting
  have hF : IsSideHeight (levelFn T) (fun x => levelFn T x - 1) fun x => -J x :=
  { contMDiff := hJ.neg
    eventuallyEq := eventually_nhdsSet_iff_forall.2 fun x hx => by
      filter_upwards [hl.continuous.continuousAt.eventually_lt_const
        (show levelFn T x < δ / 2 from (show levelFn T x = 0 from hx) ▸ half_pos hδ)] with y hy
      rw [hJl y (neg_le_neg hy.le), neg_sub]
    abs_lt := fun x hx => by
      have h1 := abs_lt.1 (hcf x)
      rw [abs_neg, abs_lt]
      rcases le_total δ (levelFn T x) with h2 | h2
      · rw [hJf x (neg_le_neg h2)]
        constructor <;> linarith
      rcases le_total (levelFn T x) (δ / 2) with h3 | h3
      · rw [hJl x (neg_le_neg h3)]
        constructor <;> linarith
      · obtain ⟨h4, h5, -⟩ := hJm x (neg_le_neg h2) (neg_le_neg h3)
        constructor <;> linarith
    nondegenerate := fun x hx hc => by
      obtain ⟨h1, h2⟩ := hout x hx hc
      have h3 := isNondegenerateCriticalPoint_affine (hf.morse.neg.2 x h1) 0 hc0.ne'
      exact (by simpa using h3 : IsNondegenerateCriticalPoint _ _ _).congr_of_eventuallyEq h2
    ne_zero := fun x hx hc h0 => by
      obtain ⟨h1, h2⟩ := hout x hx hc
      rw [h2.eq_of_nhds, mul_neg, neg_eq_zero, mul_eq_zero, or_iff_right hc0.ne'] at h0
      exact not_isCriticalPoint_of_isOrdered hf h0 (isCriticalPoint_neg_iff.1 h1)
    neg_iff := fun x hx hc => by
      obtain ⟨h1, h2⟩ := hout x hx hc
      rw [isLowCritical_iff_of_eventuallyEq h2, SmallFacts.isLowCritical_const_mul_iff h1.1 hc0,
        ← hn.neg_iff x h1, h2.eq_of_nhds]
      exact smul_neg_iff_of_pos_left hc0 }
  obtain ⟨G, Z, -, h1, h2, h3⟩ := exists_isOrdered_of_isSideHeight hl hF (fun x _ => hq x) hq0 hqT
  refine ⟨_, _, h1, Set.ext fun x => ?_, fun x hx =>
    (h2 x ((mem_closedTube_iff_levelFn x).1 hx)).mono fun y hy => congrArg (-·) hy⟩
  rw [← hfV, mem_ofPred_eq]
  rcases le_or_gt (levelFn T x) 0 with h4 | h4
  · rw [(h2 x h4).eq_of_nhds]
    exact iff_of_false (hfT x h4).not_gt (neg_pos.2 (hqT x h4).1).not_gt
  · rw [h3 x h4, neg_neg]
    rcases le_or_gt (levelFn T x) δ with h5 | h5
    · exact iff_of_false (hband x h4 h5).1.2.not_gt (hrise x h4 h5).2.not_gt
    · rw [hJf x (neg_le_neg h5.le)]
      exact (smul_neg_iff_of_pos_left hc0).symm

/-- Sides below a tube are below it for every function of the tube. -/
theorem isBelow (hV : IsTubeSide T V) : V.IsBelow (fun x => -q x) T.closedTube := by
  obtain ⟨f, Y, hf, hVf, hfT⟩ := hV.exists_isOrdered hw hq hq0 hqT
  exact isBelow_of_isOrdered hf hVf hfT fun x hx =>
    neg_pos.2 (hqT x ((mem_closedTube_iff_levelFn x).1 hx)).1

/-- **Sides below a tube** are joined by steps off the tube. -/
theorem eqvGen_isTubeStep (hU : IsTubeSide T U) (hV : IsTubeSide T V) :
    Relation.EqvGen (IsTubeStep (fun x => -q x) T) U V := by
  obtain ⟨f, Y, hf, hUf, hfT⟩ := hU.exists_isOrdered hw hq hq0 hqT
  obtain ⟨f', Y', hf', hVf, hfT'⟩ := hV.exists_isOrdered hw hq hq0 hqT
  have he : ∀ x ∈ T.closedTube, 0 < -q x := fun x hx =>
    neg_pos.2 (hqT x ((mem_closedTube_iff_levelFn x).1 hx)).1
  have hzero : ∀ {f : X.carrier → ℝ} {Y : X.carrier → E3} {W : BasedSide X}, IsOrdered f Y →
      W.carrier = {x | f x < 0} → f X.basepoint = 0 := fun {f Y W} hf hW =>
    frontier_lt_subset_eq hf.morse.1.continuous continuous_const (hW ▸ W.mem_frontier)
  obtain ⟨f₁, Y₁, V₁, hf₁, hff₁, hfT₁, hV₁, hstep⟩ := exists_isTubeStep_of_isOrdered hf hf'
    (hzero hf hUf) (hzero hf' hVf) hw hfT' he hVf
  exact (eqvGen_isTubeStep_of_isOrdered hf hf₁ (hzero hf hUf) hff₁ hw hfT hfT₁ he
    (fun x hx => (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)) hUf
    hV₁).trans _ _ _ (.rel _ _ hstep)

end IsTubeSide

end RefinedNotions

end
