/-
Derivatives of the sections of the line bundle of a dot.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PartialDerivative
import Canon.FurtherTheorems.DottedFoams.DotSection

/-!
# Derivatives of sections

A section of the line bundle of a dot is smooth along smooth families of connections.  Its
derivative along such a family depends only on the derivative of the family: it is the derivative
along a straight line.

## Main results

* `WebFoams.exists_oneForm_smul`: Hadamard's lemma for families of connections and forms.
* `FurtherTheorems.DottedFoams.DotSection.hasDerivAt_value`: the derivative.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FurtherTheorems.DottedFoams GaugeAnalysis

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

namespace WebFoams

variable {A : BifoldAtlas n I M S} {P : BifoldBundle A} {b : ℝ → FrameOneForm A}

/-- The mean derivative of the family `b` between `0` and `r`. -/
def meanVelocity (b : ℝ → FrameOneForm A) (r : ℝ) : FrameOneForm A := fun i x μ =>
  ∫ t in (0 : ℝ)..1, deriv (fun s => b s i x μ) (t * r)

section

variable (hb : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => b p.1 i p.2 μ) (univ ×ˢ A.domain i))
include hb

/-- The family at one point. -/
theorem contDiff_apply {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (μ : Fin n) :
    ContDiff ℝ ∞ fun r => b r i x μ :=
  contDiffOn_univ.1 ((hb i μ).comp (contDiffOn_id.prodMk contDiffOn_const) fun r _ =>
    ⟨mem_univ r, hx⟩)

/-- The mean derivatives are a smooth family. -/
theorem contDiffOn_meanVelocity (i : A.Index) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => meanVelocity b p.1 i p.2 μ)
      (univ ×ˢ A.domain i) := by
  have ho : IsOpen ((univ : Set ℝ) ×ˢ A.domain i) := isOpen_univ.prod (A.isOpen_domain i)
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => deriv (fun s => b s i p.2 μ) p.1)
      (univ ×ˢ A.domain i) := by
    refine (((hb i μ).fderiv_of_isOpen ho (by simp)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : Coord n))))).congr fun p hp => ?_
    have h2 := (((hb i μ).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact (h2.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  exact ParametricInterval.contDiffOn_integral ho (f := fun q : (ℝ × Coord n) × ℝ =>
    deriv (fun s => b s i q.1.2 μ) (q.2 * q.1.1)) (h1.comp (((contDiff_snd.mul
      (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn)
        fun q hq => ⟨mem_univ _, hq.1.2⟩)

/-- The increments of the family. -/
theorem apply_eq_add_smul_meanVelocity {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (μ : Fin n) (r : ℝ) : b r i x μ = b 0 i x μ + r • meanVelocity b r i x μ := by
  have h1 := contDiff_apply hb hx μ
  have h2 (t : ℝ) : HasDerivAt (fun t => b (t * r) i x μ)
      (r • deriv (fun s => b s i x μ) (t * r)) t := by
    have h3 := ((h1.differentiable (by simp)) (t * r)).hasDerivAt
    exact h3.scomp t (by simpa using (hasDerivAt_id t).mul_const r)
  have h4 : Continuous fun t => r • deriv (fun s => b s i x μ) (t * r) :=
    ((h1.continuous_deriv (by simp)).comp (continuous_id.mul continuous_const)).const_smul r
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => h2 t) (h4.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul, one_mul, zero_mul] at h5
  rw [meanVelocity, h5, add_sub_cancel]

/-- **Hadamard's lemma** for smooth families of connections or of forms. -/
theorem exists_oneForm_smul (h : ∀ r, P.IsOneForm (b r - b 0)) : ∃ q : ℝ → FrameOneForm A,
    (∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => q p.1 i p.2 μ) (univ ×ˢ A.domain i)) ∧
      (∀ r, P.IsOneForm (q r)) ∧ ∀ r, b r = b 0 + r • q r := by
  have hout {i : A.Index} {x : Coord n} (hx : x ∉ A.domain i) (r : ℝ) (μ : Fin n) :
      b r i x μ = b 0 i x μ :=
    sub_eq_zero.1 (congrFun ((h r).2.1 i x hx) μ)
  have hq {i : A.Index} {x : Coord n} (hx : x ∉ A.domain i) (r : ℝ) :
      meanVelocity b r i x = 0 := funext fun μ => by
    have h1 : (fun s => b s i x μ) = fun _ => b 0 i x μ := funext fun s => hout hx s μ
    simp [meanVelocity, h1]
  have heq (r : ℝ) : b r = b 0 + r • meanVelocity b r := by
    funext i x μ
    by_cases hx : x ∈ A.domain i
    · exact apply_eq_add_smul_meanVelocity hb hx μ r
    · have h1 : meanVelocity b r i x μ = 0 := congrFun (hq hx r) μ
      show b r i x μ = b 0 i x μ + r • meanVelocity b r i x μ
      rw [hout hx r μ, h1]
      exact (add_eq_left.2 (smul_zero r)).symm
  have hc {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (μ : Fin n) :
      Continuous fun r => meanVelocity b r i x μ :=
    (contDiff_apply (contDiffOn_meanVelocity hb) hx μ).continuous
  -- a continuous function whose product with the variable is zero
  have key {f : ℝ → End3} (hf : Continuous f) (h0 : ∀ r, r • f r = 0) (r : ℝ) : f r = 0 := by
    have h1 : Dense {r : ℝ | r ≠ 0} := dense_compl_singleton 0
    exact congrFun (Continuous.ext_on h1 hf continuous_const fun r hr =>
      (smul_eq_zero.1 (h0 r)).resolve_left hr) r
  have hsub (r : ℝ) : r • meanVelocity b r = b r - b 0 := by
    rw [eq_sub_iff_add_eq', ← heq r]
  refine ⟨meanVelocity b, contDiffOn_meanVelocity hb, fun r => ⟨fun i μ => ?_,
    fun i x hx => hq hx r, fun i x μ => ?_, fun i j U ψ hl x hx hf μ => ?_⟩, heq⟩
  · exact (contDiffOn_meanVelocity hb i μ).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun x hx => ⟨mem_univ r, hx⟩
  · by_cases hx : x ∈ A.domain i
    · refine eq_neg_of_add_eq_zero_left (key (f := fun r =>
        star (meanVelocity b r i x μ) + meanVelocity b r i x μ) ?_ (fun r => ?_) r)
      · exact (ContinuousLinearMap.adjoint.continuous.comp (hc hx μ)).add (hc hx μ)
      · have h1 := (h r).2.2.1 i x μ
        rw [← hsub r] at h1
        simp only [Pi.smul_apply, star_smul, star_trivial] at h1
        rw [smul_add, h1, neg_add_cancel]
    · have h1 : meanVelocity b r i x μ = 0 := congrFun (hq hx r) μ
      rw [h1]
      exact (star_zero End3).trans neg_zero.symm
  · have h0 : ψ x ∈ A.domain j := hl.2.2.1 hx
    have h1 : Continuous fun r => ∑ ν, jacobian ψ x ν μ • meanVelocity b r j (ψ x) ν :=
      continuous_finsetSum _ fun ν _ => (hc h0 ν).const_smul (jacobian ψ x ν μ)
    have h1 : Continuous fun r => (∑ ν, jacobian ψ x ν μ • meanVelocity b r j (ψ x) ν) *
        P.transition i j x (ψ x) := h1.mul continuous_const
    have h2 : Continuous fun r => P.transition i j x (ψ x) * meanVelocity b r i x μ :=
      continuous_const.mul (hc (hl.2.1 hx) μ)
    refine sub_eq_zero.1 (key (h1.sub h2) (fun r => ?_) r)
    have h3 := (h r).2.2.2 i j U ψ hl x hx hf μ
    rw [← hsub r] at h3
    simp only [Pi.smul_apply] at h3
    rw [mul_smul_end3] at h3
    rw [Pi.sub_apply, smul_sub_end3, ← h3, ← smul_mul_end3, Finset.smul_sum]
    simp only [smul_comm r, sub_self]

end

end WebFoams

namespace FurtherTheorems.DottedFoams.DotSection

open GaugeAnalysis WebFoams

variable {A : BifoldAtlas 4 I M S} {U w : Set M} {δ : M} (s : DotSection A U w δ)
  (c : MarkedConnection A U w) (N : SpinLift c.bundle (s.ball \ S))

/-- Equal forms give equal values. -/
theorem value_withForm_congr {B B' : FrameOneForm A} (h : B = B') (hB : c.bundle.IsConnection B)
    (hB' : c.bundle.IsConnection B') :
    s.value (withForm c B hB) N = s.value (withForm c B' hB') N := by
  subst h
  rfl

/-- **The derivative along a family of connections** is the derivative along a straight line with
the same direction. -/
theorem hasDerivAt_value {b : ℝ → FrameOneForm A}
    (hb : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 4 => b p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (hc : ∀ r, c.bundle.IsConnection (b r)) {u : FrameOneForm A} (hu : c.bundle.IsOneForm u)
    (hbu : ∀ i, ∀ x ∈ A.domain i, ∀ μ, HasDerivAt (fun r => b r i x μ) (u i x μ) 0) {d : ℝ}
    (h : HasDerivAt (fun r : ℝ => s.value (withForm c (b 0 + r • u)
      (isConnection_add (hc 0) (isOneForm_smul r hu))) N) d 0) :
    HasDerivAt (fun r => s.value (withForm c (b r) (hc r)) N) d 0 := by
  obtain ⟨q, hq, hq', hbq⟩ := exists_oneForm_smul hb fun r => isOneForm_sub (hc r) (hc 0)
  have h0 : q 0 = u := by
    funext i x μ
    by_cases hx : x ∈ A.domain i
    · refine HasDerivAt.unique ?_ (hbu i x hx μ)
      have h1 : HasDerivAt (fun r => q r i x μ) (deriv (fun r => q r i x μ) 0) 0 :=
        ((contDiff_apply hq hx μ).differentiable (by simp) 0).hasDerivAt
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul h1).const_add (b 0 i x μ)
      have h3 : (0 : ℝ) • deriv (fun r => q r i x μ) 0 + (1 : ℝ) • q 0 i x μ = q 0 i x μ := by
        rw [one_smul]
        exact add_eq_right.2 (zero_smul ℝ (deriv (fun r => q r i x μ) 0))
      exact (h2.congr_deriv h3).congr_of_eventuallyEq
        (.of_forall fun r => congrFun (congrFun (congrFun (hbq r) i) x) μ)
    · rw [(hq' 0).2.1 i x hx, hu.2.1 i x hx]
  obtain ⟨e, he, he', hqe⟩ := exists_oneForm_smul (P := c.bundle) hq fun r => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (q 0)]
    exact isOneForm_add (hq' r) (isOneForm_smul _ (hq' 0))
  -- a family with two parameters
  let C (t : Coord 2) : FrameOneForm A := b 0 + (t 0 • u + t 1 • e (t 0))
  have hC (t : Coord 2) : c.bundle.IsConnection (C t) := isConnection_add (hc 0)
    (isOneForm_add (isOneForm_smul _ hu) (isOneForm_smul _ (he' _)))
  have h1 : ContDiff ℝ ∞ fun t => s.value (withForm c (C t) (hC t)) N := by
    refine s.contDiff_value c N 2 C hC fun i μ => ?_
    have hp (k : Fin 2) : ContDiff ℝ ∞ fun p : Coord 2 × Coord 4 => p.1 k :=
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp contDiff_fst
    refine ContDiffOn.add (((hc 0).1 i μ).comp contDiffOn_snd fun p hp => hp.2) (.add ?_ ?_)
    · exact (hp 0).contDiffOn.smul ((hu.1 i μ).comp contDiffOn_snd fun p hp => hp.2)
    · exact (hp 1).contDiffOn.smul ((he i μ).comp ((hp 0).prodMk contDiff_snd).contDiffOn
        fun p hp => ⟨mem_univ _, hp.2⟩)
  have h2 := (h1.differentiable (by simp) 0).hasFDerivAt
  have hcurve {f : ℝ → ℝ} (hf : HasDerivAt f 0 0) :
      HasDerivAt (fun r : ℝ => (!₂[r, f r] : Coord 2)) !₂[1, 0] 0 := by
    have h3 : HasDerivAt (fun r : ℝ => ![r, f r]) ![1, 0] 0 := hasDerivAt_pi.2 fun k => by
      fin_cases k
      exacts [hasDerivAt_id _, hf]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 h3
  have hline := hcurve (hasDerivAt_const 0 (0 : ℝ))
  have hcurve := hcurve (by simpa using hasDerivAt_pow 2 (0 : ℝ))
  have h3 : (0 : Coord 2) = !₂[0, 0] := by
    ext k
    fin_cases k <;> rfl
  have h4 := (h2.comp_hasDerivAt_of_eq 0 hline h3).congr_of_eventuallyEq
    (f₁ := fun r : ℝ => s.value (withForm c (b 0 + r • u)
      (isConnection_add (hc 0) (isOneForm_smul r hu))) N)
    (.of_forall fun r => s.value_withForm_congr c N
      (congrArg (b 0 + ·) (add_eq_left.2 (zero_smul ℝ (e r))).symm) _ _)
  rw [h.unique h4]
  refine (h2.comp_hasDerivAt_of_eq 0 hcurve (by simpa using h3)).congr_of_eventuallyEq
    (.of_forall fun r => s.value_withForm_congr c N ?_ _ _)
  rw [hbq r, hqe r, h0]
  refine congrArg (b 0 + ·) ((smul_add r u (r • e r)).trans (congrArg (r • u + ·) ?_))
  rw [smul_smul, ← sq]
  rfl

/-- **The derivative along a family with several parameters.** -/
theorem fderiv_value {k : ℕ} {γ : Coord k → FrameOneForm A}
    (hγ : ∀ i μ, ContDiffOn ℝ ∞ (fun p : Coord k × Coord 4 => γ p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (hc : ∀ t, c.bundle.IsConnection (γ t)) {v : Coord k} {u : FrameOneForm A}
    (hu : c.bundle.IsOneForm u)
    (hv : ∀ i, ∀ x ∈ A.domain i, ∀ μ, fderiv ℝ (fun t => γ t i x μ) 0 v = u i x μ) {d : ℝ}
    (h : HasDerivAt (fun r : ℝ => s.value (withForm c (γ 0 + r • u)
      (isConnection_add (hc 0) (isOneForm_smul r hu))) N) d 0) :
    fderiv ℝ (fun t => s.value (withForm c (γ t) (hc t)) N) 0 v = d := by
  have h0 : HasDerivAt (fun r : ℝ => r • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hz : (0 : Coord k) = (0 : ℝ) • v := (zero_smul ℝ v).symm
  have hs : ContDiff ℝ ∞ fun p : ℝ × Coord 4 => (p.1 • v, p.2) :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have h1 := s.hasDerivAt_value c N (b := fun r => γ (r • v)) (d := d) (fun i μ =>
    (hγ i μ).comp hs.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩) (fun r => hc _) hu
    (fun i x hx μ => ?_) (h.congr_of_eventuallyEq (.of_forall fun r =>
      s.value_withForm_congr c N (by rw [← hz]) _ _))
  · have h2 := ((s.contDiff_value c N k γ hc hγ).differentiable (by simp) 0).hasFDerivAt
    exact (h2.comp_hasDerivAt_of_eq 0 h0 hz).unique h1
  · have h2 : ContDiff ℝ ∞ fun t => γ t i x μ := contDiffOn_univ.1 ((hγ i μ).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun t _ => ⟨mem_univ t, hx⟩)
    rw [← hv i x hx μ]
    exact (h2.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 h0 hz

end FurtherTheorems.DottedFoams.DotSection
