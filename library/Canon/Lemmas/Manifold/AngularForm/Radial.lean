/-
Integration of a form along the rays of a vector factor.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration along rays

For a form on `E × V` that vanishes far out on the rays `ρ ↦ (z, ρ u)`, the value at `(z, u)` of
the primitive along the rays from `r` on is the integral over `ρ > r` of the contraction of its
pull-back by `(z, u) ↦ (z, ρ u)` with the direction of the ray.

## Main results

* `AngularForm.contDiffOn_radialValue`: smoothness in all arguments, for every `r`.
* `AngularForm.extDeriv_radialValue`: for a closed form, the exterior derivative of the integral
  from `1` on is minus the form.
* `AngularForm.radialValue_smul`: the behaviour under `(r, z, w) ↦ (z, r w)`.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Scaling of the second factor. -/
def scaleSnd (ρ : ℝ) : E × V →L[ℝ] E × V :=
  (ContinuousLinearMap.id ℝ E).prodMap (ρ • ContinuousLinearMap.id ℝ V)

theorem scaleSnd_apply (ρ : ℝ) (w : E × V) : scaleSnd ρ w = (w.1, ρ • w.2) := rfl

/-- The integrand at the time `ρ` of the ray through `u`. -/
def radialKernel (a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (u : V) (ρ : ℝ) :
    (E × V) [⋀^Fin n]→L[ℝ] ℝ :=
  ((a (ρ • u)).curryLeft ((0 : E), u)).compContinuousLinearMap (scaleSnd ρ)

/-- The integral from the time `r` on along the ray through `u`. -/
def radialValue (a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (r : ℝ) (u : V) :
    (E × V) [⋀^Fin n]→L[ℝ] ℝ :=
  ∫ ρ in Ioi r, radialKernel a u ρ

theorem radialKernel_apply (a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (u : V) (ρ : ℝ)
    (ξ : Fin n → E × V) :
    radialKernel a u ρ ξ = a (ρ • u) (Fin.cons ((0 : E), u) fun i => ((ξ i).1, ρ • (ξ i).2)) :=
  rfl

theorem radialKernel_eq_zero {a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {u : V} {ρ : ℝ}
    (h : a (ρ • u) = 0) : radialKernel a u ρ = 0 := by
  ext ξ
  simp [radialKernel_apply, h]

theorem exists_of_radialValue_ne_zero {a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {u : V} {r : ℝ}
    (h : radialValue a r u ≠ 0) : ∃ ρ, r < ρ ∧ a (ρ • u) ≠ 0 := by
  by_contra hne
  push Not at hne
  exact h (setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => radialKernel_eq_zero (hne ρ hρ))

/-- The integral over the ray is an integral over a segment. -/
theorem radialValue_eq_intervalIntegral {a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {u : V}
    {r R : ℝ} (hr : r ≤ R) (h : ∀ ρ, R < ρ → a (ρ • u) = 0) :
    radialValue a r u = ∫ ρ in r..R, radialKernel a u ρ := by
  rw [intervalIntegral.integral_of_le hr, radialValue]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun ρ hρ => hρ.1) fun ρ hρ => radialKernel_eq_zero (h ρ (not_le.1 fun h' => hρ.2 ⟨hρ.1, h'⟩))

section Family

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Φ : Y × V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {O O' : Set (Y × V)} {B : Y × V → ℝ}

theorem contDiffOn_radialKernel (hΦ : ContDiffOn ℝ ∞ Φ O')
    (hm : ∀ p ∈ O, ∀ ρ : ℝ, (p.1, ρ • p.2) ∈ O') :
    ContDiffOn ℝ ∞ (fun c : ℝ × (Y × V) => radialKernel (fun u => Φ (c.2.1, u)) c.2.2 c.1)
      (univ ×ˢ O) := by
  have h1 : ContDiffOn ℝ ∞ (fun c : ℝ × (Y × V) => Φ (c.2.1, c.1 • c.2.2)) (univ ×ˢ O) :=
    hΦ.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).contDiffOn fun c hc => hm _ hc.2 c.1
  have h2 : ContDiffOn ℝ ∞ (fun c : ℝ × (Y × V) => ((0 : E), c.2.2)) (univ ×ˢ O) :=
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun c : ℝ × (Y × V) => (Φ (c.2.1, c.1 • c.2.2)).curryLeft
      ((0 : E), c.2.2)) (univ ×ˢ O) :=
    ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × V) (F := ℝ)
      (n := n)).contDiff.comp_contDiffOn h1).clm_apply h2
  have h4 : ContDiff ℝ ∞ (scaleSnd : ℝ → E × V →L[ℝ] E × V) :=
    ((ContinuousLinearMap.prodMapL ℝ E E V V).contDiff).comp
      (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    (h3.prodMk (h4.comp contDiff_fst).contDiffOn)

/-- **Smoothness**, for every lower limit. -/
theorem contDiffOn_radialValue (hΦ : ContDiffOn ℝ ∞ Φ O') (hO : IsOpen O)
    (hm : ∀ p ∈ O, ∀ ρ : ℝ, (p.1, ρ • p.2) ∈ O') (hB : ContinuousOn B O)
    (hv : ∀ p ∈ O, ∀ ρ, B p < ρ → Φ (p.1, ρ • p.2) = 0) :
    ContDiffOn ℝ ∞ (fun c : ℝ × (Y × V) => radialValue (fun u => Φ (c.2.1, u)) c.1 c.2.2)
      (univ ×ˢ O) := by
  intro c hc
  set R := max (B c.2) c.1 + 1 with hR
  have h1 : ∀ᶠ c' in 𝓝 c, c'.2 ∈ O ∧ B c'.2 < R ∧ c'.1 < R := by
    have hbs : ContinuousAt (fun c' : ℝ × (Y × V) => B c'.2) c :=
      (hB.continuousAt (hO.mem_nhds hc.2)).comp continuousAt_snd
    refine ((hO.preimage continuous_snd).eventually_mem hc.2).and
      ((hbs.eventually_lt_const ?_).and (continuousAt_fst.eventually_lt_const ?_))
    · linarith [le_max_left (B c.2) c.1]
    · linarith [le_max_right (B c.2) c.1]
  obtain ⟨t, ht, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set f : (ℝ × (Y × V)) × ℝ → (E × V) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
    (R - z.1.1) • radialKernel (fun u => Φ (z.1.2.1, u)) z.1.2.2 (z.1.1 + (R - z.1.1) * z.2)
  have hf : ContDiffOn ℝ ∞ f (ball c t ×ˢ Icc 0 1) := by
    refine (ContDiff.contDiffOn (contDiff_const.sub (contDiff_fst.comp contDiff_fst))).smul ?_
    exact (contDiffOn_radialKernel hΦ hm).comp
      (f := fun z : (ℝ × (Y × V)) × ℝ => (z.1.1 + (R - z.1.1) * z.2, z.1.2))
      (((contDiff_fst.comp contDiff_fst).add ((contDiff_const.sub
        (contDiff_fst.comp contDiff_fst)).mul contDiff_snd)).prodMk
          (contDiff_snd.comp contDiff_fst)).contDiffOn
      fun z hz => ⟨mem_univ _, (hball _ hz.1).1⟩
  have hsm : ContDiffOn ℝ ∞ (fun c' => ∫ s in (0 : ℝ)..1, f (c', s)) (ball c t) :=
    ConvexPrimitive.contDiffOn_parametric_integral (convex_ball c t)
      isOpen_ball.uniqueDiffOn hf
  have heq : ∀ c' ∈ ball c t, radialValue (fun u => Φ (c'.2.1, u)) c'.1 c'.2.2 =
      ∫ s in (0 : ℝ)..1, f (c', s) := fun c' hc' => by
    obtain ⟨hO', hB', hr'⟩ := hball c' hc'
    rw [radialValue_eq_intervalIntegral hr'.le fun ρ hρ => hv _ hO' ρ (hB'.trans hρ)]
    simp only [f]
    rw [intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_add_mul
        (f := fun ρ => radialKernel (fun u => Φ (c'.2.1, u)) c'.2.2 ρ)]
    congr 1 <;> ring
  exact ((hsm.congr heq).contDiffAt (ball_mem_nhds c ht)).contDiffWithinAt

end Family

/-- Multiples of the first argument in the other arguments do not count. -/
theorem apply_cons_add_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X [⋀^Fin (n + 1)]→L[ℝ] ℝ) (a : X) (v : Fin n → X) (c : Fin n → ℝ) :
    f (Fin.cons a fun i => v i + c i • a) = f (Fin.cons a v) := by
  classical
  set h := (f.curryLeft a).toContinuousMultilinearMap.toMultilinearMap
  show h (v + fun i => c i • a) = h v
  rw [MultilinearMap.map_add_univ, Finset.sum_eq_single Finset.univ]
  · rw [Finset.piecewise_univ]
  · intro s _ hs
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra hne
      push Not at hne
      exact hs (Finset.eq_univ_iff_forall.2 hne)
    show f (Fin.cons a (s.piecewise v fun i => c i • a)) = 0
    have hupd : (Fin.cons a (s.piecewise v fun i => c i • a) : Fin (n + 1) → X) =
        Function.update (Fin.cons a (Function.update (s.piecewise v fun i => c i • a) i a)
          : Fin (n + 1) → X) i.succ (c i • a) := by
      rw [← Fin.cons_update, Function.update_idem]
      congr 1
      refine (Function.update_eq_self_iff.2 ?_).symm
      simp [hi]
    rw [hupd, show ∀ m j (r : ℝ) x, f (Function.update m j (r • x)) = r • f (Function.update m j x)
      from fun m j r x => f.toAlternatingMap.map_update_smul m j r x]
    · simp only [smul_eq_mul, mul_eq_zero]
      refine Or.inr (f.map_eq_zero_of_eq _ ?_ (Fin.succ_ne_zero i).symm)
      simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · simp

theorem integrable_radialKernel {a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {u : V} {B : ℝ}
    (ha : Continuous (radialKernel a u)) (h : ∀ ρ, B < |ρ| → a (ρ • u) = 0) :
    Integrable (radialKernel a u) :=
  ha.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -B) (b := B))
    fun ρ hρ => radialKernel_eq_zero (h ρ (by
      by_contra hne
      exact hρ (abs_le.1 (not_lt.1 hne)))))

/-- The polar map. -/
def polarMap (p : ℝ × (E × V)) : E × V := (p.2.1, p.1 • p.2.2)

theorem fderiv_polarMap (p ξ : ℝ × (E × V)) :
    fderiv ℝ polarMap p ξ = (ξ.2.1, p.1 • ξ.2.2 + ξ.1 • p.2.2) := by
  have hf : HasFDerivAt (fun q : ℝ × (E × V) => q.1) (ContinuousLinearMap.fst ℝ ℝ (E × V)) p :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun q : ℝ × (E × V) => q.2) (ContinuousLinearMap.snd ℝ ℝ (E × V)) p :=
    hasFDerivAt_snd
  have h := hs.fst.prodMk (hf.fun_smul hs.snd)
  rw [show fderiv ℝ polarMap p = _ from h.fderiv]
  simp

/-- **The polar law.** -/
theorem radialValue_smul {a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {z : E} {w : V} {r B : ℝ}
    (hr : 0 < r) (hc : Continuous fun ρ : ℝ => a (ρ • w)) (h : ∀ ρ, B < |ρ| → a (ρ • w) = 0) :
    (radialValue a 1 (r • w)).compContinuousLinearMap (fderiv ℝ polarMap (r, (z, w))) =
      (radialValue a r w).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ (E × V)) := by
  have hk : ∀ v : V, (Continuous fun ρ : ℝ => a (ρ • v)) → Continuous (radialKernel a v) :=
    fun v hv => (Manifold.contDiff_alternating_compContinuousLinearMap (V := ℝ)
        (E := E × V) (E' := E × V) (k := n)).continuous.comp
      ((((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × V) (F := ℝ)
        (n := n)).continuous.comp hv).clm_apply continuous_const).prodMk
        ((ContinuousLinearMap.prodMapL ℝ E E V V).continuous.comp
          (continuous_const.prodMk (continuous_id.smul continuous_const))))
  have hc' : Continuous fun ρ : ℝ => a (ρ • r • w) := by
    simp only [smul_smul]
    exact hc.comp (continuous_id.mul continuous_const)
  have h' : ∀ ρ, B / r < |ρ| → a (ρ • r • w) = 0 := fun ρ hρ => by
    rw [smul_smul]
    exact h _ (by rwa [abs_mul, abs_of_pos hr, ← div_lt_iff₀ hr])
  have hap : ∀ {v : V} {B' r' : ℝ}, (Continuous fun ρ : ℝ => a (ρ • v)) →
      (∀ ρ, B' < |ρ| → a (ρ • v) = 0) → ∀ ξ : Fin n → E × V,
        radialValue a r' v ξ = ∫ ρ in Ioi r', radialKernel a v ρ ξ := fun {v B' r'} hv hB ξ =>
    ((ContinuousAlternatingMap.apply ℝ (E × V) ℝ ξ).integral_comp_comm
      (integrable_radialKernel (hk v hv) hB).integrableOn).symm
  ext ξ
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hap hc' h', hap hc h]
  set K : ℝ → ℝ := fun τ => radialKernel a w τ (ContinuousLinearMap.snd ℝ ℝ (E × V) ∘ ξ) with hK
  have key : ∀ ρ, radialKernel a (r • w) ρ (⇑(fderiv ℝ polarMap (r, (z, w))) ∘ ξ) = r * K (ρ * r) :=
    fun ρ => by
    simp only [hK, radialKernel_apply, Function.comp_apply, fderiv_polarMap,
      ContinuousLinearMap.coe_snd', smul_smul, smul_add]
    have h0 : ((0 : E), r • w) = r • ((0 : E), w) := by simp
    rw [h0]
    set a₀ := a ((ρ * r) • w)
    have hs : ∀ v : Fin n → E × V,
        a₀ (Fin.cons (r • ((0 : E), w)) v) = r * a₀ (Fin.cons ((0 : E), w) v) := fun v => by
      have := (a₀.curryLeft).map_smul r ((0 : E), w)
      exact DFunLike.congr_fun this v
    rw [hs]
    refine congrArg (r * ·) ?_
    have hsplit : (fun i => ((ξ i).2.1, (ρ * r) • (ξ i).2.2 + (ρ * (ξ i).1) • w)) =
        fun i => ((ξ i).2.1, (ρ * r) • (ξ i).2.2) + (ρ * (ξ i).1) • ((0 : E), w) := by
      funext i
      simp
    rw [hsplit, apply_cons_add_smul]
  rw [setIntegral_congr_fun measurableSet_Ioi fun ρ _ => key ρ, integral_const_mul,
    integral_comp_mul_right_Ioi K 1 hr, one_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul]

section Closed

variable {Θ : E × V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {U U' : Set (E × V)} {B : E × V → ℝ}

/-- **For a closed form, the exterior derivative of the integral along the rays.** -/
theorem extDeriv_radialValue (hΘ : ContDiffOn ℝ ∞ Θ U') (hU : IsOpen U) (hU' : IsOpen U')
    (hm : ∀ p ∈ U, ∀ ρ : ℝ, (p.1, ρ • p.2) ∈ U') (hclosed : ∀ p ∈ U', extDeriv Θ p = 0)
    (hB : ContinuousOn B U) (hv : ∀ p ∈ U, ∀ ρ, B p < ρ → Θ (p.1, ρ • p.2) = 0) {q : E × V}
    (hq : q ∈ U) :
    extDeriv (fun p => radialValue (fun u => Θ (p.1, u)) 1 p.2) q = -Θ q := by
  set R := max (B q) 1 + 1 with hR
  have hBR : B q < R := by linarith [le_max_left (B q) 1]
  have h1R : 1 ≤ R := by linarith [le_max_right (B q) 1]
  obtain ⟨t, ht, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hU.eventually_mem hq).and ((hB.continuousAt (hU.mem_nhds hq)).eventually_lt_const hBR))
  set Q : ℝ × (E × V) → E × V := fun c => (c.2.1, c.1 • c.2.2) with hQ
  set pb : ℝ × (E × V) → (ℝ × (E × V)) [⋀^Fin (n + 1)]→L[ℝ] ℝ := fun c =>
    (Θ (Q c)).compContinuousLinearMap (fderiv ℝ Q c) with hpb
  have hQd : ∀ c ξ, fderiv ℝ Q c ξ = (ξ.2.1, c.1 • ξ.2.2 + ξ.1 • c.2.2) := fderiv_polarMap
  have hQs : ContDiff ℝ ∞ Q :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
  have hQm : ∀ c ∈ (univ : Set ℝ) ×ˢ U, Q c ∈ U' := fun c hc => hm _ hc.2 c.1
  have hpbs : ContDiffOn ℝ ∞ pb (univ ×ˢ U) :=
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hΘ.comp hQs.contDiffOn hQm).prodMk (hQs.fderiv_right (m := ∞) le_rfl).contDiffOn)
  have hpbz : ∀ c ∈ (univ : Set ℝ) ×ˢ U, extDeriv pb c = 0 := fun c hc => by
    rw [hpb,
      extDeriv_pullback ((hΘ.contDiffAt (hU'.mem_nhds (hQm c hc))).differentiableAt (by simp))
      hQs.contDiffAt (by simpa using (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)),
      hclosed _ (hQm c hc)]
    ext v
    simp
  ext ξ
  set v : Fin (n + 2) → ℝ × (E × V) := Fin.cons (1, 0) fun i => (0, ξ i) with hv'
  set φ : ℝ → ℝ := fun ρ => Θ (q.1, ρ • q.2) fun i => ((ξ i).1, ρ • (ξ i).2) with hφ
  set T : Fin (n + 1) → ℝ → ℝ := fun i ρ =>
    fderiv ℝ (fun c => pb c (i.succ.removeNth v)) (ρ, q) ((0 : ℝ), ξ i) with hT
  have hmem : ∀ ρ : ℝ, (ρ, q) ∈ (univ : Set ℝ) ×ˢ U := fun ρ => ⟨mem_univ _, hq⟩
  have hUo : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have happ : ∀ w, ContDiffOn ℝ ∞ (fun c => pb c w) (univ ×ˢ U) := fun w =>
    (ContinuousAlternatingMap.apply ℝ _ ℝ w).contDiff.comp_contDiffOn hpbs
  have hφd : ∀ ρ, HasDerivAt φ (∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * T i ρ) ρ := fun ρ => by
    have hd0 : HasFDerivAt (fun c => pb c (Fin.removeNth 0 v))
        (fderiv ℝ (fun c => pb c (Fin.removeNth 0 v)) (ρ, q)) (ρ, q) :=
      (((happ _).contDiffAt (hUo.mem_nhds (hmem ρ))).differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun τ => pb (τ, q) (Fin.removeNth 0 v))
        (fderiv ℝ (fun c => pb c (Fin.removeNth 0 v)) (ρ, q) (1, 0)) ρ :=
      HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (τ, q)) ρ hd0
        ((hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ q))
    have heq : (fun τ => pb (τ, q) (Fin.removeNth 0 v)) = φ := by
      funext τ
      simp [hpb, hφ, hv', Fin.removeNth_zero, Fin.tail_cons, Function.comp_def, hQd]
      rfl
    rw [heq] at hd
    refine hd.congr_deriv ?_
    have h :=
      extDeriv_apply ((hpbs.contDiffAt (hUo.mem_nhds (hmem ρ))).differentiableAt (by simp)) v
    rw [hpbz _ (hmem ρ), Fin.sum_univ_succ] at h
    change (0 : ℝ) = _ at h
    have hv0 : v 0 = (1, 0) := rfl
    have hvs : ∀ i : Fin (n + 1), v i.succ = (0, ξ i) := fun i => by simp [hv']
    simp only [Fin.val_zero, pow_zero, one_smul, hv0, hvs, Fin.val_succ, pow_succ, mul_neg, mul_one,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, neg_mul, Finset.sum_neg_distrib] at h
    simp only [hT]
    linarith
  -- differentiation under the integral
  have hmain : ∀ i : Fin (n + 1),
      fderiv ℝ (fun p => radialValue (fun u => Θ (p.1, u)) 1 p.2 (i.removeNth ξ)) q (ξ i) =
        ∫ ρ in (1 : ℝ)..R, T i ρ := fun i => by
    set w := i.succ.removeNth v
    have hw : w = Fin.cons (1, 0) fun j => (0, i.removeNth ξ j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [w, hv', Fin.removeNth]
      · simp [w, hv', Fin.removeNth, Fin.succ_succAbove_succ]
    set f : (E × V) × ℝ → ℝ := fun z => (R - 1) * pb (1 + (R - 1) * z.2, z.1) w with hf
    have hfs : ContDiffOn ℝ ∞ f (ball q t ×ˢ Icc 0 1) :=
      contDiffOn_const.mul ((happ w).comp
        (f := fun z : (E × V) × ℝ => (1 + (R - 1) * z.2, z.1))
        ((contDiff_const.add (contDiff_const.mul contDiff_snd)).prodMk contDiff_fst).contDiffOn
          fun z hz => ⟨mem_univ _, (hball _ hz.1).1⟩)
    have hval : ∀ p ∈ ball q t, radialValue (fun u => Θ (p.1, u)) 1 p.2 (i.removeNth ξ) =
        ∫ s in (0 : ℝ)..1, f (p, s) := fun p hp => by
      obtain ⟨hpU, hpB⟩ := hball p hp
      have hvan : ∀ ρ, R < ρ → Θ (p.1, ρ • p.2) = 0 := fun ρ hρ => hv p hpU ρ (hpB.trans hρ)
      rw [radialValue_eq_intervalIntegral h1R hvan]
      have hK : ContinuousOn (fun c : ℝ × (E × V) =>
          radialKernel (fun u => Θ (c.2.1, u)) c.2.2 c.1) ((univ : Set ℝ) ×ˢ U) :=
        (contDiffOn_radialKernel (Y := E) hΘ hm).continuousOn
      have hcont : Continuous fun ρ => radialKernel (fun u => Θ (p.1, u)) p.2 ρ := by
        have h := hK.comp_continuous (f := fun ρ : ℝ => (ρ, p)) (Continuous.prodMk_left p)
          fun ρ => ⟨mem_univ _, hpU⟩
        exact h
      rw [show (∫ ρ in (1 : ℝ)..R, radialKernel (fun u => Θ (p.1, u)) p.2 ρ) (i.removeNth ξ) =
          ∫ ρ in (1 : ℝ)..R, radialKernel (fun u => Θ (p.1, u)) p.2 ρ (i.removeNth ξ) from
        ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth ξ)).intervalIntegral_comp_comm
          (hcont.intervalIntegrable 1 R)).symm]
      simp only [hf]
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
        (f := fun ρ => pb (ρ, p) w) (R - 1) 1
      rw [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hsub
      rw [hsub]
      refine intervalIntegral.integral_congr fun ρ _ => ?_
      simp only [radialKernel_apply, hpb, hw,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      refine congrArg (Θ (Q (ρ, p))) ?_
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      all_goals simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hQd]
      all_goals simp
    have hd := (ConvexPrimitive.hasFDerivWithinAt_integral (convex_ball q t)
      isOpen_ball.uniqueDiffOn (hfs.of_le (by simp)) (mem_ball_self ht)).hasFDerivAt
        (ball_mem_nhds q ht)
    have heq : (fun p => radialValue (fun u => Θ (p.1, u)) 1 p.2 (i.removeNth ξ)) =ᶠ[𝓝 q]
        fun p => ∫ s in (0 : ℝ)..1, f (p, s) := by
      filter_upwards [ball_mem_nhds q ht] with p hp using hval p hp
    rw [heq.fderiv_eq, hd.fderiv]
    have hint : IntervalIntegrable (fun s => (fderivWithin ℝ f (ball q t ×ˢ Icc 0 1) (q, s)).comp
        (ContinuousLinearMap.inl ℝ (E × V) ℝ)) volume 0 1 :=
      ((((hfs.continuousOn_fderivWithin (isOpen_ball.uniqueDiffOn.prod
        (uniqueDiffOn_Icc zero_lt_one)) (by simp)).clm_comp continuousOn_const).comp
          (Continuous.prodMk_right q).continuousOn
            fun s hs => ⟨mem_ball_self ht, hs⟩)).intervalIntegrable_of_Icc zero_le_one
    rw [ContinuousLinearMap.intervalIntegral_apply hint]
    have hsub := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (f := fun ρ => T i ρ) (R - 1) 1
    rw [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel,
      ← intervalIntegral.integral_const_mul] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hchain : HasFDerivAt (fun p => f (p, s))
        ((R - 1) • (fderiv ℝ (fun c => pb c w) (1 + (R - 1) * s, q)).comp
          (ContinuousLinearMap.inr ℝ ℝ (E × V))) q :=
      (((((happ w).contDiffAt (hUo.mem_nhds (hmem _))).differentiableAt
        (by simp)).hasFDerivAt).comp q (hasFDerivAt_prodMk_right (1 + (R - 1) * s) q)).const_mul _
    have hwith : HasFDerivWithinAt (fun p => f (p, s))
        ((fderivWithin ℝ f (ball q t ×ˢ Icc 0 1) (q, s)).comp
          (ContinuousLinearMap.inl ℝ (E × V) ℝ)) (ball q t) q :=
      HasFDerivWithinAt.comp (f := fun p : E × V => (p, s)) q
        ((hfs.differentiableOn (by simp)) (q, s) ⟨mem_ball_self ht, hs⟩).hasFDerivWithinAt
        (hasFDerivAt_prodMk_left q s).hasFDerivWithinAt fun p hp => ⟨hp, hs⟩
    rw [hchain.unique (hwith.hasFDerivAt (ball_mem_nhds q ht)) |>.symm]
    simp [hT, w]
  have hcT : ∀ i, Continuous (T i) := fun i =>
    ((((happ _).continuousOn_fderiv_of_isOpen hUo (by simp)).comp_continuous
      (Continuous.prodMk_left q) hmem).clm_apply continuous_const)
  have hθ : DifferentiableAt ℝ (fun p => radialValue (fun u => Θ (p.1, u)) 1 p.2) q := by
    have h := (contDiffOn_radialValue (Y := E) hΘ hU hm hB hv).comp
      (f := fun p : E × V => ((1 : ℝ), p)) (contDiff_const.prodMk contDiff_id).contDiffOn
      (s := U) fun p hp => ⟨mem_univ _, hp⟩
    exact (h.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  rw [extDeriv_apply hθ, ContinuousAlternatingMap.neg_apply]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hmain,
    ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
      ((hcT i).intervalIntegrable 1 R).const_mul _,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hφd ρ)
      ((continuous_finsetSum _ fun i _ => continuous_const.mul (hcT i)).intervalIntegrable 1 R)]
  have hend : φ R = 0 := by simp [hφ, hv q hq R hBR]
  rw [hend, zero_sub]
  simp [hφ]

end Closed

end AngularForm
