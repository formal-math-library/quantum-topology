/-
Extension of functions smooth on one side of a hyperplane.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Expansion

/-!
# Extension across one face

Let `S` be a convex set of parameters with unique differentials.  A function smooth on `S` times
the closed half line extends smoothly to `S` times the line, if the smooth functions on `S` extend
to the space: subtract a Borel function with the same Taylor series at the face, and what is left
extends by zero.

## Main results

* `QuantisationTheory.BVBFV.exists_eqOn_half`
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {S : Set P}

/-- The parameters times the closed half line. -/
theorem uniqueDiffOn_prod_Ici (hSu : UniqueDiffOn ℝ S) :
    UniqueDiffOn ℝ (S ×ˢ Ici (0 : ℝ)) :=
  hSu.prod (uniqueDiffOn_Ici 0)

/-- Division by the last coordinate on one side. -/
theorem exists_eqOn_smul_of_zero [CompleteSpace W] (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)
    {f : P × ℝ → W} (hf : ContDiffOn ℝ ∞ f (S ×ˢ Ici 0)) (h0 : ∀ z ∈ S, f (z, 0) = 0) :
    ∃ g : P × ℝ → W, ContDiffOn ℝ ∞ g (S ×ˢ Ici 0) ∧ ∀ x ∈ S ×ˢ Ici 0, f x = x.2 • g x := by
  set D := S ×ˢ Ici (0 : ℝ) with hD
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_prod_Ici hSu
  let ψ : P × ℝ → ℝ → W := fun x s => fderivWithin ℝ f D (x.1, s * x.2) (0, 1)
  have hmaps : MapsTo (fun p : (P × ℝ) × ℝ => (p.1.1, p.2 * p.1.2)) (D ×ˢ Icc (0 : ℝ) 1) D :=
    fun p hp => ⟨hp.1.1, mul_nonneg hp.2.1 hp.1.2⟩
  have hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (D ×ˢ Icc (0 : ℝ) 1) :=
    (((hf.fderivWithin hDu (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffOn_const).comp
      (by fun_prop : ContDiff ℝ ∞ fun p : (P × ℝ) × ℝ => (p.1.1, p.2 * p.1.2)).contDiffOn hmaps)
  refine ⟨fun x => ∫ s in (0 : ℝ)..1, ψ x s,
    contDiffOn_intervalIntegral_of_convex (hS.prod (convex_Ici 0)) hDu hψ, fun x hx => ?_⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => f (x.1, s * x.2)) (x.2 • ψ x s) (Icc 0 1) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s : ℝ => (x.1, s * x.2)) ((0 : P), x.2) (Icc 0 1) s :=
      ((hasDerivAt_const s x.1).prodMk (hasDerivAt_mul_const x.2)).hasDerivWithinAt
    have hmem : (x.1, s * x.2) ∈ D := hmaps (x := (x, s)) ⟨hx, hs⟩
    refine ((((hf.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt).comp_hasDerivWithinAt s h1
      fun t ht => hmaps (x := (x, t)) ⟨hx, ht⟩).congr_deriv ?_
    rw [show ((0 : P), x.2) = x.2 • ((0 : P), (1 : ℝ)) by simp, map_smul]
  have hc : ContinuousOn (fun s => x.2 • ψ x s) (Icc 0 1) :=
    (hψ.continuousOn.comp (Continuous.prodMk_right x).continuousOn fun s hs => ⟨hx, hs⟩).const_smul
      x.2
  have hcf : ContinuousOn (fun s => f (x.1, s * x.2)) (Icc 0 1) :=
    fun s hs => (hd s hs).continuousWithinAt
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcf
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simp only [intervalIntegral.integral_smul, one_mul, zero_mul, h0 _ hx.1, sub_zero] at h2
  exact h2.symm

/-- A function on one side is flat at the face: every power of the last coordinate divides it. -/
def IsFlatAtFace (S : Set P) (h : P × ℝ → W) : Prop :=
  ∀ N : ℕ, ∃ g : P × ℝ → W, ContDiffOn ℝ ∞ g (S ×ˢ Ici 0) ∧
    ∀ x ∈ S ×ˢ Ici 0, h x = x.2 ^ N • g x

/-- The derivative within the side of a flat function is flat. -/
theorem IsFlatAtFace.fderivWithin (hSu : UniqueDiffOn ℝ S) {h : P × ℝ → W}
    (hh : IsFlatAtFace S h) : IsFlatAtFace S (fderivWithin ℝ h (S ×ˢ Ici 0)) := by
  intro N
  obtain ⟨g, hg, he⟩ := hh (N + 1)
  have hDu := uniqueDiffOn_prod_Ici hSu
  refine ⟨fun x => ((N + 1 : ℕ) : ℝ) • (ContinuousLinearMap.snd ℝ P ℝ).smulRight (g x) +
    x.2 • _root_.fderivWithin ℝ g (S ×ˢ Ici 0) x, ?_, fun x hx => ?_⟩
  · exact ((contDiffOn_const.smulRight hg).const_smul _).add
      (contDiffOn_snd.smul (hg.fderivWithin hDu (by simp)))
  · have h1 := ((hasDerivAt_pow (N + 1) x.2).comp_hasFDerivAt x
      hasFDerivAt_snd).hasFDerivWithinAt.fun_smul
        (s := S ×ˢ Ici 0) (hg.differentiableOn (by simp) x hx).hasFDerivWithinAt
    rw [(h1.congr he (he x hx)).fderivWithin (hDu x hx)]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel, pow_succ, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    module

open Classical in
/-- A function on one side, continued by zero. -/
def extendByZero (h : P × ℝ → W) (x : P × ℝ) : W :=
  if 0 ≤ x.2 then h x else 0

/-- The continuation by zero of a flat smooth function has the continued derivative. -/
theorem hasFDerivWithinAt_extendByZero (hSu : UniqueDiffOn ℝ S) {h : P × ℝ → W}
    (hh : ContDiffOn ℝ ∞ h (S ×ˢ Ici 0)) (hflat : IsFlatAtFace S h) {x : P × ℝ}
    (hx : x ∈ S ×ˢ (univ : Set ℝ)) :
    HasFDerivWithinAt (extendByZero h)
      (extendByZero (_root_.fderivWithin ℝ h (S ×ˢ Ici 0)) x) (S ×ˢ univ) x := by
  have hsplit : S ×ˢ (univ : Set ℝ) = S ×ˢ Ici 0 ∪ S ×ˢ Iic 0 := by
    rw [← prod_union, Ici_union_Iic]
  rcases lt_trichotomy x.2 0 with hlt | heq | hgt
  · have hev : extendByZero h =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with y hy
      simp [extendByZero, not_le.2 (show y.2 < 0 from hy)]
    simp only [extendByZero, not_le.2 hlt, if_false]
    exact ((hasFDerivAt_const (0 : W) x).congr_of_eventuallyEq hev).hasFDerivWithinAt
  · have hxD : x ∈ S ×ˢ Ici (0 : ℝ) := ⟨hx.1, heq.ge⟩
    obtain ⟨g, hg, he⟩ := hflat 1
    obtain ⟨g', -, he'⟩ := hflat.fderivWithin hSu 1
    have hd0 : _root_.fderivWithin ℝ h (S ×ˢ Ici 0) x = 0 := by simp [he' x hxD, heq]
    have h0 : h x = 0 := by simp [he x hxD, heq]
    simp only [extendByZero, heq.ge, if_true, hd0]
    rw [hsplit]
    refine HasFDerivWithinAt.union ?_ ?_
    · refine (((hh.differentiableOn (by simp) x hxD).hasFDerivWithinAt).congr_fderiv hd0).congr
        (fun y hy => ?_) (by simp [extendByZero, heq.ge])
      simp [extendByZero, show (0 : ℝ) ≤ y.2 from hy.2]
    · refine (hasFDerivWithinAt_const (0 : W) x _).congr (fun y hy => ?_) ?_
      · rcases (show y.2 ≤ 0 from hy.2).lt_or_eq with hy0 | hy0
        · simp [extendByZero, not_le.2 hy0]
        · simp [extendByZero, he y ⟨hy.1, hy0.ge⟩, hy0]
      · simp [extendByZero, heq.ge, h0]
  · have hxD : x ∈ S ×ˢ Ici (0 : ℝ) := ⟨hx.1, hgt.le⟩
    have hnhds : S ×ˢ Ici (0 : ℝ) ∈ 𝓝[S ×ˢ univ] x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hgt)] with y hy hy'
      exact ⟨hy.1, le_of_lt hy'⟩
    simp only [extendByZero, hgt.le, if_true]
    refine (((hh.differentiableOn (by simp) x hxD).hasFDerivWithinAt).congr (fun y hy => ?_)
      (by simp [extendByZero, hgt.le])).mono_of_mem_nhdsWithin hnhds
    simp [extendByZero, show (0 : ℝ) ≤ y.2 from hy.2]

/-- **A flat function continues by zero.** -/
theorem contDiffOn_extendByZero (hSu : UniqueDiffOn ℝ S) {h : P × ℝ → W}
    (hh : ContDiffOn ℝ ∞ h (S ×ˢ Ici 0)) (hflat : IsFlatAtFace S h) :
    ContDiffOn ℝ ∞ (extendByZero h) (S ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing W with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivWithinAt_extendByZero hSu hh hflat hx).continuousWithinAt
  | succ m ih =>
    have hu : UniqueDiffOn ℝ (S ×ˢ (univ : Set ℝ)) := hSu.prod uniqueDiffOn_univ
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun x hx => (hasFDerivWithinAt_extendByZero hSu hh hflat hx).differentiableWithinAt,
      fun he => absurd he (by simp), ?_⟩
    exact (ih (hh.fderivWithin (uniqueDiffOn_prod_Ici hSu) (by simp))
      (hflat.fderivWithin hSu)).congr fun x hx =>
        (hasFDerivWithinAt_extendByZero hSu hh hflat hx).fderivWithin (hu x hx)

variable [FiniteDimensional ℝ P] [CompleteSpace W]

/-- **Extension across one face.** -/
theorem exists_eqOn_half (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)
    (hext : ∀ c : P → W, ContDiffOn ℝ ∞ c S → ∃ c' : P → W, ContDiff ℝ ∞ c' ∧ EqOn c' c S)
    {f : P × ℝ → W} (hf : ContDiffOn ℝ ∞ f (S ×ˢ Ici 0)) :
    ∃ F : P × ℝ → W, ContDiffOn ℝ ∞ F (S ×ˢ univ) ∧ EqOn F f (S ×ˢ Ici 0) := by
  set D := S ×ˢ Ici (0 : ℝ) with hD
  have hrest : ∀ G : P × ℝ → W, ContDiffOn ℝ ∞ G D → ContDiffOn ℝ ∞ (fun z => G (z, 0)) S :=
    fun G hG => hG.comp (by fun_prop : ContDiff ℝ ∞ fun z : P => (z, (0 : ℝ))).contDiffOn
      fun z hz => ⟨hz, self_mem_Ici⟩
  have step : ∀ G : {G : P × ℝ → W // ContDiffOn ℝ ∞ G D},
      ∃ H : {G : P × ℝ → W // ContDiffOn ℝ ∞ G D}, ∀ x ∈ D,
        G.1 x = G.1 (x.1, 0) + x.2 • H.1 x := by
    rintro ⟨G, hG⟩
    obtain ⟨H, hH, he⟩ := exists_eqOn_smul_of_zero hS hSu
      (f := fun x : P × ℝ => G x - G (x.1, 0))
      (hG.sub ((hrest G hG).comp contDiffOn_fst fun x hx => hx.1)) (by simp)
    exact ⟨⟨H, hH⟩, fun x hx => sub_eq_iff_eq_add'.1 (he x hx)⟩
  choose next hnext using step
  let fs : ℕ → {G : P × ℝ → W // ContDiffOn ℝ ∞ G D} := fun n => next^[n] ⟨f, hf⟩
  choose c hc hce using fun n => hext _ (hrest _ (fs n).2)
  have hsum : ∀ N, ∀ x ∈ D, f x =
      (∑ n ∈ Finset.range N, x.2 ^ n • c n x.1) + x.2 ^ N • (fs N).1 x := by
    intro N x hx
    induction N with
    | zero => simp [fs]
    | succ N ih =>
      rw [ih, hnext (fs N) x hx, show (fs N).1 (x.1, 0) = c N x.1 from (hce N hx.1).symm,
        Finset.sum_range_succ, smul_add, smul_smul,
        ← pow_succ, ← add_assoc,
        show next (fs N) = fs (N + 1) from (Function.iterate_succ_apply' next N _).symm]
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_contDiff_taylor_eq c hc
  have hdiff : ContDiffOn ℝ ∞ (fun x => f x - Φ x) D := hf.sub hΦ.contDiffOn
  have hflat : IsFlatAtFace S fun x => f x - Φ x := fun N => by
    obtain ⟨ρ, hρ, hρe⟩ := hΦe N
    refine ⟨fun x => (fs N).1 x - ρ x, (fs N).2.sub hρ.contDiffOn, fun x hx => ?_⟩
    dsimp only
    rw [hsum N x hx, hρe x, smul_sub]
    abel
  refine ⟨Φ + extendByZero fun x => f x - Φ x,
    hΦ.contDiffOn.add (contDiffOn_extendByZero hSu hdiff hflat), fun x hx => ?_⟩
  simp [extendByZero, show (0 : ℝ) ≤ x.2 from hx.2]

end QuantisationTheory.BVBFV

end
