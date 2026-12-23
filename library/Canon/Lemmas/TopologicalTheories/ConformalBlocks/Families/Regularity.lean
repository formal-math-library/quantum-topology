/-
The solutions of the Beltrami equations of a family are smooth in parameter and point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Dependence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Coefficient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Regularity of the solutions with parameters

Let forms `σ p` of type `(0, 1)` depend smoothly on `p` and let `σ p` be
`(∂̄u + k̄) - μ (∂u + k)` for the coefficients `μ` of a family of complex structures.  In a
coordinate of the family the derivative `h = ∂v` of a local potential `v` satisfies `∂̄h = ∂σ'`
with `σ'` explicit in `σ`.  The Cauchy–Pompeiu formula writes `h` as the convolution of a smooth
family with `1 / z` and an integral of both parts against a smooth family of test functions, and
the latter is smooth by the smooth dependence in the space of energy.

## Main results

* `FarTopology.ConformalBlocks.exists_potential`: local potentials.
* `FarTopology.ConformalBlocks.eq_integral_of_cut`: the Cauchy–Pompeiu formula with a cut-off.
* `FarTopology.ConformalBlocks.contDiffOn_jointParts`: both parts are smooth in parameter and point.
-/

noncomputable section

open Set Filter Metric MeasureTheory StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff Topology ComplexConjugate Real Convolution

namespace FarTopology.ConformalBlocks

/-- The two Wirtinger derivatives commute. -/
theorem wirtingerBar_wirtinger_comm {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z) :
    wirtingerBar (wirtinger v) z = wirtinger (wirtingerBar v) z := by
  have hs := hv.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hA : ∀ a, DifferentiableAt ℝ (fun w => fderiv ℝ v w a) z := fun a =>
    hd.clm_apply (differentiableAt_const a)
  have he : ∀ a b, fderiv ℝ (fun w => fderiv ℝ v w a) z b = fderiv ℝ (fderiv ℝ v) z b a :=
    fun a b => by rw [fderiv_clm_apply hd (differentiableAt_const a)]; simp
  have h1 : wirtinger v = fun w => (1 / 2) * fderiv ℝ v w 1 + (-Complex.I / 2) *
      fderiv ℝ v w Complex.I := by
    funext w; rw [wirtinger]; ring
  have h2 : wirtingerBar v = fun w => (1 / 2) * fderiv ℝ v w 1 + (Complex.I / 2) *
      fderiv ℝ v w Complex.I := by
    funext w; rw [wirtingerBar]; ring
  rw [h1, h2, (wirtinger_add ((hA 1).const_mul _) ((hA _).const_mul _)).2,
    (wirtinger_add ((hA 1).const_mul _) ((hA _).const_mul _)).1,
    (wirtinger_const_mul _ (hA 1)).1, (wirtinger_const_mul _ (hA 1)).2,
    (wirtinger_const_mul _ (hA _)).1, (wirtinger_const_mul _ (hA _)).2]
  simp only [wirtinger, wirtingerBar, he, hs.eq Complex.I 1]
  ring

/-- **The Cauchy–Pompeiu formula** for a function cut off by `χ`, where `χ = 1`. -/
theorem eq_integral_of_cut {O : Set ℂ} (hO : IsOpen O) {h χ : ℂ → ℂ} (hh : ContDiffOn ℝ ∞ h O)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ O) {ζ : ℂ}
    (h1 : χ ζ = 1) :
    -(π : ℂ) * h ζ = (∫ ξ, wirtingerBar χ ξ * h ξ / (ξ - ζ)) +
      ∫ ξ, χ ξ * wirtingerBar h ξ / (ξ - ζ) := by
  have hχb := (contDiff_wirtinger hχ).2
  have hsub' : tsupport (wirtingerBar χ) ⊆ O := (closure_minimal (fun ξ hξ => by_contra fun hn =>
    (Function.mem_support.1 hξ) (wirtinger_of_notMem_tsupport hn).2) (isClosed_tsupport χ)).trans
      hsub
  have hcut : ∀ {ρ g : ℂ → ℂ}, ContDiff ℝ ∞ ρ → tsupport ρ ⊆ O → ContDiffOn ℝ ∞ g O →
      ContDiff ℝ ∞ fun x => ρ x * g x := fun {ρ g} hρ hρO hg => Beltrami.contDiff_mul_of_eq_zero hρ
    (isClosed_tsupport ρ) hρO hO (fun x hx => image_eq_zero_of_notMem_tsupport hx) hg
  have hP := hcut hχb hsub' hh
  have hQ := hcut hχ hsub (contDiffOn_wirtinger hO hh).2
  have hint : ∀ {g : ℂ → ℂ}, Continuous g → HasCompactSupport g →
      Integrable fun t => g (ζ + t) / t := fun {g} hg hgc => by
    simpa [smul_eq_mul, div_eq_mul_inv] using
      locallyIntegrable_inv.integrable_smul_left_of_hasCompactSupport
      (hg.comp (continuous_const_add ζ)) (hgc.comp_homeomorph (Homeomorph.addLeft ζ))
  have htr : ∀ g : ℂ → ℂ, ∫ ξ, g ξ / (ξ - ζ) = ∫ t, g (ζ + t) / t := fun g => by
    rw [← integral_add_left_eq_self _ ζ]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp)
  have hφ : ContDiff ℝ ∞ fun t => χ (ζ + t) * h (ζ + t) :=
    (hcut hχ hsub hh).comp (contDiff_const.add contDiff_id)
  have hφc : HasCompactSupport fun t => χ (ζ + t) * h (ζ + t) :=
    (hχc.mul_right (f' := h)).comp_homeomorph (Homeomorph.addLeft ζ)
  have hd : ∀ t, wirtingerBar (fun t => χ (ζ + t) * h (ζ + t)) t =
      wirtingerBar χ (ζ + t) * h (ζ + t) + χ (ζ + t) * wirtingerBar h (ζ + t) := fun t => by
    have hD := (hcut hχ hsub hh).differentiable (by simp) |>.differentiableAt
      (x := ζ + t)
    have hc := (wirtinger_comp_holomorphic (u := fun x => χ x * h x) (w := fun t => ζ + t) (z := t)
      hD (differentiableAt_id.const_add ζ)).2
    rw [((hasDerivAt_id' t).const_add ζ).deriv, map_one, mul_one] at hc
    refine hc.trans ?_
    by_cases ht : ζ + t ∈ O
    · exact (wirtinger_mul (hχ.differentiable (by simp)).differentiableAt
        ((hh.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ht))).2
    · have hn : ζ + t ∉ tsupport χ := fun hm => ht (hsub hm)
      rw [(wirtinger_of_notMem_tsupport fun hm => hn ((tsupport_mul_subset_left) hm)).2,
        (wirtinger_of_notMem_tsupport hn).2, image_eq_zero_of_notMem_tsupport hn]
      simp
  have hmain := integral_wirtingerBar_div (hφ.of_le (by norm_num)) hφc
  simp only [hd, add_div, add_zero, h1, one_mul] at hmain
  rw [integral_add (hint (g := fun ξ => wirtingerBar χ ξ * h ξ) hP.continuous
    (hasCompactSupport_wirtinger hχc).2.mul_right)
    (hint (g := fun ξ => χ ξ * wirtingerBar h ξ) hQ.continuous hχc.mul_right)] at hmain
  rw [htr, htr, ← hmain]

/-- A Cauchy kernel with cut-offs in both variables, supported apart, is smooth. -/
theorem contDiff_cutKernel {O : Set ℂ} (hO : IsOpen O) {κ ρ : ℂ → ℂ} (hκ : ContDiff ℝ ∞ κ)
    (hρ : ContDiff ℝ ∞ ρ) (hκ₀ : ∀ x ∈ O, κ x = 0) (hρs : tsupport ρ ⊆ O) :
    ContDiff ℝ ∞ fun q : ℂ × ℂ => κ q.1 / (q.1 - q.2) * ρ q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.1 = q.2
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    by_cases h : q.2 ∈ O
    · filter_upwards [continuousAt_fst.preimage_mem_nhds (hO.mem_nhds (hq ▸ h))] with x hx
      rw [hκ₀ _ hx, zero_div, zero_mul]
    · filter_upwards [continuousAt_snd.preimage_mem_nhds
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds fun hm => h (hρs hm))] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · exact (((hκ.contDiffAt.comp q contDiffAt_fst).mul
      ((contDiffAt_fst.sub contDiffAt_snd).inv (sub_ne_zero.2 hq))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [div_eq_mul_inv])).mul
      (hρ.contDiffAt.comp q contDiffAt_snd)

/-- The Cauchy transform of a smooth family with supports in a compact set is smooth. -/
theorem contDiffOn_integral_div_sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → ℂ → ℂ} {s : Set P} {k : Set ℂ} (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p x, p ∈ s → x ∉ k → g p x = 0)
    (hg : ContDiffOn ℝ ∞ (fun q : P × ℂ => g q.1 q.2) (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => ∫ ξ, g q.1 ξ / (ξ - q.2)) (s ×ˢ univ) := by
  refine (contDiffOn_convolution_right_with_param (μ := volume) (n := ⊤)
    (ContinuousLinearMap.mul ℝ ℂ) hs hk hgs locallyIntegrable_inv hg).neg.congr fun q _ => ?_
  rw [MeasureTheory.convolution_def, ← integral_neg, ← integral_sub_left_eq_self _ _ q.2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply', sub_sub_cancel_left, div_neg]
  ring

section Potential

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Local potentials**: on a disc in a chart the parts are the derivatives of one function. -/
theorem exists_potential (w : Beltrami.smoothFunctions X × holomorphicOneForms X)
    (e : atlas ℂ X) {z : ℂ} {r : ℝ} (hr : ball z r ⊆ e.1.target) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (ball z r) ∧ ∀ x ∈ ball z r,
      wirtinger v x = del w.1.1 e x + w.2.1 e x ∧
        wirtingerBar v x = dbar w.1.1 e x + conj (w.2.1 e x) := by
  obtain ⟨K, hK⟩ := ((w.2.2 e e).1.mono hr).isExactOn_ball
  have hKs : ContDiffOn ℝ ∞ K (ball z r) :=
    (DifferentiableOn.contDiffOn (fun x hx => (hK x hx).differentiableAt.differentiableWithinAt)
      isOpen_ball).restrict_scalars ℝ
  refine ⟨fun x => w.1.1 (e.1.symm x) + (K x + conj (K x)),
    ((w.1.2 e).mono hr).add (hKs.add (Complex.conjCLE.contDiff.comp_contDiffOn hKs)),
    fun x hx => ?_⟩
  have hd := (hK x hx).differentiableAt.restrictScalars ℝ
  have hdc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x hd
  have hu : DifferentiableAt ℝ (fun y => w.1.1 (e.1.symm y)) x :=
    IsSmoothFunction.differentiableAt w.1.2 e (hr hx)
  obtain ⟨h1, h2⟩ := wirtinger_of_differentiableAt (hK x hx).differentiableAt
  rw [(hK x hx).deriv] at h1
  have hc : wirtinger (fun y => conj (K y)) x = 0 ∧
      wirtingerBar (fun y => conj (K y)) x = conj (w.2.1 e x) := by
    rw [(wirtinger_conj hd).1, (wirtinger_conj hd).2, h1, h2, map_zero]
    exact ⟨rfl, rfl⟩
  have hs := wirtinger_add hu (hd.add hdc)
  have hs' := wirtinger_add (f := K) (g := fun y => conj (K y)) hd hdc
  simp only [del, dbar, indicator_of_mem (hr hx), Function.comp_def]
  exact ⟨hs.1.trans (congrArg _ (hs'.1.trans (by rw [h1, hc.1, add_zero]))),
    hs.2.trans (congrArg _ (hs'.2.trans (by rw [h2, hc.2, zero_add])))⟩

end Potential

section Integrals

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The integrals of both parts against test functions which depend on an additional point. -/
theorem contDiffOn_integral_parts_prod {U : Set P} (hU : IsOpen U)
    {μ σ : P → atlas ℂ X → ℂ → ℂ} (hμ : ∀ p, Beltrami.IsCoefficient (μ p))
    (hμs : Beltrami.IsSmoothFamilyOn μ U)
    (hb : ∀ p, ∃ c < 1, 0 ≤ c ∧ ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ p e z‖ ≤ c)
    (hσ : ∀ p, σ p ∈ zeroOneForms X) (hσs : Beltrami.IsSmoothFamilyOn σ U)
    (w : P → Beltrami.smoothFunctions X × holomorphicOneForms X)
    (hw : ∀ p ∈ U, σ p = fun e z => dbar (w p).1.1 e z + conj ((w p).2.1 e z) -
      μ p e z * (del (w p).1.1 e z + (w p).2.1 e z))
    (e : atlas ℂ X) {ψ : P × ℂ → ℂ → ℂ}
    (hψ : ContDiff ℝ ∞ fun q : (P × ℂ) × ℂ => ψ q.1 q.2) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.1.target) (hs : ∀ q, ∀ z ∉ K, ψ q z = 0) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => ∫ z in K, ψ q z *
        (dbar (w q.1).1.1 e z + conj ((w q.1).2.1 e z))) (U ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => ∫ z in K, ψ q z *
        (del (w q.1).1.1 e z + (w q.1).2.1 e z)) (U ×ˢ univ) := by
  have hpull : ∀ φ : P → atlas ℂ X → ℂ → ℂ, Beltrami.IsSmoothFamilyOn φ U →
      Beltrami.IsSmoothFamilyOn (fun q : P × ℂ => φ q.1) (U ×ˢ univ) := fun φ hφ e' =>
    (hφ e').comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn fun q hq => ⟨hq.1.1, hq.2⟩
  exact Beltrami.contDiffOn_integral_parts (N := LinearMap.id) (fun _ => rfl)
    (hU.prod isOpen_univ) (μ := fun q : P × ℂ => μ q.1) (σ := fun q => σ q.1) (fun q => hμ q.1)
    (hpull μ hμs) (fun q _ => hb q.1) (fun q => hσ q.1) (hpull σ hσs) (fun q => w q.1)
    (fun q hq => hw q.1 hq.1) e hψ hK hKt hs

end Integrals

/-- **The part `∂v` in a coordinate `f`**: `∂(v ∘ G)` for the inverse `G` of `f` is recovered
from integrals of both parts over the domain and of `∂τ`, for `τ = ∂̄(v ∘ G)`. -/
theorem eq_part_of_coordinate {D O : Set ℂ} (hD : IsOpen D) (hO : IsOpen O) {f G v μ τ χ : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f D) (hfO : MapsTo f D O) (hG : ContDiffOn ℝ ∞ G O)
    (hGD : MapsTo G O D) (hGf : LeftInvOn G f D) (hfG : LeftInvOn f G O)
    (hv : ContDiffOn ℝ ∞ v D) (hμ : ∀ y ∈ D, wirtingerBar f y = μ y * wirtinger f y)
    (hJ : ∀ y ∈ D, 0 < (fderiv ℝ f y).det)
    (hτ : ∀ y ∈ D, τ (f y) * ((fderiv ℝ f y).det : ℂ) =
      (wirtingerBar v y - μ y * wirtinger v y) * wirtinger f y)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ O) {y₀ : ℂ}
    (hy₀ : y₀ ∈ D) (h1 : χ (f y₀) = 1) :
    wirtinger v y₀ = -(π : ℂ)⁻¹ * ((∫ y in D, wirtingerBar χ (f y) / (f y - f y₀) *
        (conj (wirtinger f y) * wirtinger v y - conj (wirtingerBar f y) * wirtingerBar v y)) +
      ∫ ξ, χ ξ * wirtinger τ ξ / (ξ - f y₀)) * wirtinger f y₀ +
        τ (f y₀) * conj (wirtingerBar f y₀) := by
  set v' : ℂ → ℂ := v ∘ G
  have hv' : ContDiffOn ℝ ∞ v' O := hv.comp hG hGD
  have hfd : ∀ y ∈ D, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hy)
  have hparts : ∀ y ∈ D,
      wirtinger v y = wirtinger v' (f y) * wirtinger f y +
          wirtingerBar v' (f y) * conj (wirtingerBar f y) ∧
        wirtingerBar v y = wirtinger v' (f y) * wirtingerBar f y +
          wirtingerBar v' (f y) * conj (wirtinger f y) := fun y hy => by
    have hev : v =ᶠ[𝓝 y] v' ∘ f := by
      filter_upwards [hD.mem_nhds hy] with x hx
      exact congrArg v (hGf hx).symm
    rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2]
    exact wirtinger_comp ((hv'.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hfO hy))) (hfd y hy)
  have hτv : ∀ ξ ∈ O, wirtingerBar v' ξ = τ ξ := fun ξ hξ => by
    obtain ⟨ha, hb⟩ := hparts _ (hGD hξ)
    have h := hτ _ (hGD hξ)
    rw [hfG hξ] at h ha hb
    rw [ha, hb, hμ _ (hGD hξ)] at h
    refine mul_right_cancel₀ (b := ((fderiv ℝ f (G ξ)).det : ℂ))
      (Complex.ofReal_ne_zero.2 (hJ _ (hGD hξ)).ne') ?_
    rw [h, det_fderiv, Complex.ofReal_sub, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self, hμ _ (hGD hξ), map_mul]
    ring
  have hsecond : ∀ ξ, χ ξ * wirtingerBar (wirtinger v') ξ = χ ξ * wirtinger τ ξ := fun ξ => by
    by_cases hξ : ξ ∈ tsupport χ
    · have hξO := hO.mem_nhds (hsub hξ)
      rw [wirtingerBar_wirtinger_comm ((hv'.contDiffAt hξO).of_le (WithTop.coe_le_coe.2 le_top)),
        (wirtinger_congr (by filter_upwards [hξO] using hτv)).1]
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  have hcp := eq_integral_of_cut hO (contDiffOn_wirtinger hO hv').1 hχ hχc hsub h1
  simp only [hsecond] at hcp
  have himg : O = f '' D := Subset.antisymm (fun ξ hξ => ⟨G ξ, hGD hξ, hfG hξ⟩) hfO.image_subset
  have hfirst : ∫ ξ, wirtingerBar χ ξ * wirtinger v' ξ / (ξ - f y₀) =
      ∫ y in D, wirtingerBar χ (f y) / (f y - f y₀) *
        (conj (wirtinger f y) * wirtinger v y - conj (wirtingerBar f y) * wirtingerBar v y) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun ξ hξ => by
        rw [(wirtinger_of_notMem_tsupport fun h => hξ (hsub h)).2, zero_mul, zero_div],
      himg, integral_image_eq_integral_abs_det_fderiv_smul volume hD.measurableSet
        (fun y hy => (hfd y hy).hasFDerivAt.hasFDerivWithinAt) hGf.injOn]
    refine setIntegral_congr_fun hD.measurableSet fun y hy => ?_
    obtain ⟨ha, hb⟩ := hparts y hy
    rw [abs_of_pos (hJ y hy)]
    simp only [Complex.real_smul, det_fderiv, Complex.ofReal_sub,
      Complex.normSq_eq_conj_mul_self, ha, hb]
    ring
  rw [← hfirst, ← hcp, (hparts y₀ hy₀).1, hτv _ (hfO hy₀)]
  field_simp

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- Test functions pulled back by a coordinate with a parameter, cut off in it, are smooth. -/
theorem contDiff_testFamily {Φ : OpenPartialHomeomorph (P × ℂ) (P × ℂ)} {F g : P × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F Φ.source) (hΦ : ∀ x ∈ Φ.source, Φ x = (x.1, F x))
    (hg : ContDiffOn ℝ ∞ g Φ.source) {l : Set P} {k : Set ℂ} (hl : IsCompact l)
    (hk : IsCompact k) (hlk : l ×ˢ k ⊆ Φ.target) {α : P → ℂ} (hα : ContDiff ℝ ∞ α)
    (hαl : ∀ p ∉ l, α p = 0) {K : ℂ × ℂ → ℂ} (hK : ContDiff ℝ ∞ K)
    (hKk : ∀ ξ ∉ k, ∀ ζ, K (ξ, ζ) = 0) :
    ContDiff ℝ ∞ fun q : (P × ℂ) × ℂ =>
      α q.1.1 * Φ.source.indicator (fun x => K (F x, q.1.2) * g x) (q.1.1, q.2) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hproj : ContDiffAt ℝ ∞ (fun q : (P × ℂ) × ℂ => (q.1.1, q.2)) q :=
    (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
  have hKc : IsClosed (Φ.symm '' l ×ˢ k) :=
    ((hl.prod hk).image_of_continuousOn (Φ.continuousOn_symm.mono hlk)).isClosed
  by_cases hq : (q.1.1, q.2) ∈ Φ.source
  · have hnh := Φ.open_source.mem_nhds hq
    refine ((hα.comp contDiff_fst.fst).contDiffAt.mul ((hK.contDiffAt.comp q
      (((hF.contDiffAt hnh).comp q hproj).prodMk contDiff_fst.snd.contDiffAt)).mul
        ((hg.contDiffAt hnh).comp q hproj))).congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.preimage_mem_nhds hnh] with x hx
    rw [indicator_of_mem (show (x.1.1, x.2) ∈ Φ.source from hx)]
    rfl
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds
      fun h => hq (by
        obtain ⟨y, hy, hyq⟩ := h
        exact hyq ▸ Φ.map_target (hlk hy)))] with x hx
    by_cases hx₁ : x.1.1 ∈ l
    · by_cases hx₂ : (x.1.1, x.2) ∈ Φ.source
      · have hF' : F (x.1.1, x.2) ∉ k := fun h => hx
          ⟨(x.1.1, F (x.1.1, x.2)), ⟨hx₁, h⟩, by rw [← hΦ _ hx₂]; exact Φ.left_inv hx₂⟩
        rw [indicator_of_mem hx₂, hKk _ hF', zero_mul, mul_zero]
      · rw [indicator_of_notMem hx₂, mul_zero]
    · rw [hαl _ hx₁, zero_mul]

omit [FiniteDimensional ℝ P] in
/-- The derivative of a smooth family, cut off inside its domain, is smooth. -/
theorem contDiffOn_cut_wirtinger {T : Set (P × ℂ)} (hT : IsOpen T) {τ : P × ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ T) {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) {s : Set P}
    (hs : s ×ˢ tsupport χ ⊆ T) :
    ContDiffOn ℝ ∞ (fun x : P × ℂ => χ x.2 * wirtinger (fun ξ => τ (x.1, ξ)) x.2)
      (s ×ˢ univ) := fun x hx => by
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hξ : x.2 ∈ tsupport χ
  · exact (hχ.contDiffAt.comp x contDiffAt_snd).mul
      ((Beltrami.contDiffOn_wirtinger_param (T := fun p ξ => τ (p, ξ)) hT hτ).1.contDiffAt
        (hT.mem_nhds (hs ⟨hx.1, hξ⟩)))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hξ)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

variable {S : BordismB.ClosedOrientedManifold 2} {C : P → ComplexStructure S}

/-- **Both parts are smooth in parameter and point together.** -/
theorem contDiffOn_jointParts (hC : HasCoordinateFamilies C) (p₀ : P) {U : Set P} (hU : IsOpen U)
    {σ : P → atlas ℂ (C p₀).Curve → ℂ → ℂ} (hσ : ∀ p, σ p ∈ zeroOneForms (C p₀).Curve)
    (hσs : Beltrami.IsSmoothFamilyOn σ U)
    (w : P → Beltrami.smoothFunctions (C p₀).Curve × holomorphicOneForms (C p₀).Curve)
    (hw : ∀ p ∈ U, σ p = fun e z => dbar (w p).1.1 e z + conj ((w p).2.1 e z) -
      coefficientFamily C p₀ p e z * (del (w p).1.1 e z + (w p).2.1 e z))
    (e : atlas ℂ (C p₀).Curve) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => del (w q.1).1.1 e q.2 + (w q.1).2.1 e q.2)
        (U ×ˢ e.1.target) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => dbar (w q.1).1.1 e q.2 + conj ((w q.1).2.1 e q.2))
        (U ×ˢ e.1.target) := by
  have hμs := isSmoothFamilyOn_coefficientFamily hC p₀
  have hμ : ∀ p, Beltrami.IsCoefficient (coefficientFamily C p₀ p) := fun p =>
    Beltrami.isCoefficient_coefficientOf ((C p₀).isPositiveChange_change (C p))
  suffices ha : ContDiffOn ℝ ∞ (fun q : P × ℂ => del (w q.1).1.1 e q.2 + (w q.1).2.1 e q.2)
      (U ×ˢ e.1.target) by
    refine ⟨ha, ((hσs e).add (((hμs e).mono (Set.prod_mono (subset_univ U) Subset.rfl)).mul
      ha)).congr fun q hq => ?_⟩
    rw [congrFun (congrFun (hw q.1 hq.1) e) q.2]
    ring
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  -- a coordinate of the family near the point
  obtain ⟨Ψ, F, hmem, -, hΨe, hFd, hΨsm, hgood⟩ := exists_readingHomeomorph hC (C p₀) p e hz
  set Fw : P × ℂ → ℂ := fun x => wirtinger (fun y => F (x.1, y)) x.2
  set Fb : P × ℂ → ℂ := fun x => wirtingerBar (fun y => F (x.1, y)) x.2
  obtain ⟨hFw, hFb⟩ :=
    Beltrami.contDiffOn_wirtinger_param (T := fun p y => F (p, y)) Ψ.open_source hFd
  obtain ⟨ε, hε, hbox⟩ := (nhds_basis_closedBall).mem_iff.1
    ((Ψ.open_source.inter (hU.prod e.1.open_target)).mem_nhds ⟨hmem, hp, hz⟩)
  rw [← closedBall_prod_same] at hbox
  have hbox' : ball p ε ×ˢ ball z ε ⊆ Ψ.source ∩ U ×ˢ e.1.target :=
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans hbox
  set Φ := Ψ.restrOpen (ball p ε ×ˢ ball z ε) (isOpen_ball.prod isOpen_ball)
  have hsrc : ∀ x, x ∈ Φ.source ↔ x ∈ ball p ε ×ˢ ball z ε := fun x =>
    ⟨fun h => h.2, fun h => ⟨(hbox' h).1, h⟩⟩
  have hsrc' : Φ.source ⊆ Ψ.source := fun x hx => hx.1
  have hΦe : ∀ x ∈ Φ.source, Φ x = (x.1, F x) := fun x hx => hΨe x hx.1
  have hsym : ∀ y ∈ Φ.target, (Φ.symm y).1 = y.1 ∧ F (Φ.symm y) = y.2 := fun y hy => by
    have h := (hΦe _ (Φ.map_target hy)).symm.trans (Φ.right_inv hy)
    exact ⟨(congrArg Prod.fst h :), (congrArg Prod.snd h :)⟩
  have hsymd : ContDiffOn ℝ ∞ Φ.symm Φ.target := hΨsm.mono fun y hy => hy.1
  have hμe : ∀ x ∈ Φ.source, Fb x = coefficientFamily C p₀ x.1 e x.2 * Fw x := fun x hx =>
    (hgood x hx.1).2
  set J : P × ℂ → ℝ := fun x => (fderiv ℝ (fun y => F (x.1, y)) x.2).det
  have hJ : ∀ x ∈ Φ.source, 0 < J x := fun x hx => (hgood x hx.1).1
  -- the cut-offs in the coordinate
  set ζ₀ : ℂ := F (p, z)
  have hmem₀ : (p, z) ∈ Φ.source := (hsrc _).2 ⟨mem_ball_self hε, mem_ball_self hε⟩
  obtain ⟨δ, hδ, hbox₁⟩ := (nhds_basis_closedBall).mem_iff.1
    (Φ.open_target.mem_nhds ((hΦe _ hmem₀) ▸ Φ.map_source hmem₀ : (p, ζ₀) ∈ Φ.target))
  rw [← closedBall_prod_same] at hbox₁
  have hp' : ∀ q ∈ closedBall p δ, q ∈ U := fun q hq => by
    have hy : (q, ζ₀) ∈ Φ.target := hbox₁ ⟨hq, mem_closedBall_self hδ.le⟩
    have h := ((hsrc _).1 (Φ.map_target hy)).1
    rw [(hsym _ hy).1] at h
    exact (hbox' (mk_mem_prod h (mem_ball_self hε))).2.1
  let β : ContDiffBump ζ₀ := ⟨δ / 2, δ, by linarith, by linarith⟩
  let γ : ContDiffBump ζ₀ := ⟨δ / 6, δ / 4, by linarith, by linarith⟩
  let α : ContDiffBump p := ⟨δ / 2, δ, by linarith, by linarith⟩
  set χ : ℂ → ℂ := fun ξ => (β ξ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hsupp : ∀ {r : ℝ} {b : ℂ → ℝ}, tsupport b = closedBall ζ₀ r →
      tsupport (fun ξ => (b ξ : ℂ)) ⊆ closedBall ζ₀ r := fun {r b} hb =>
    hb ▸ closure_mono fun ξ hξ h => hξ (show ((b ξ : ℝ) : ℂ) = 0 by rw [h, Complex.ofReal_zero])
  have hχt : tsupport χ ⊆ closedBall ζ₀ δ := hsupp β.tsupport_eq
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ζ₀ δ)
      ((subset_tsupport χ).trans hχt)
  have hκ₀ : ∀ ξ ∈ ball ζ₀ (δ / 2), wirtingerBar χ ξ = 0 := fun ξ hξ => by
    have h : χ =ᶠ[𝓝 ξ] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
      show ((β y : ℝ) : ℂ) = 1
      rw [β.one_of_mem_closedBall (ball_subset_closedBall hy), Complex.ofReal_one]
    rw [(wirtinger_congr h).2]
    simp [wirtingerBar]
  set Kf : ℂ × ℂ → ℂ := fun q => wirtingerBar χ q.1 / (q.1 - q.2) * (γ q.2 : ℂ)
  have hKf : ContDiff ℝ ∞ Kf := contDiff_cutKernel isOpen_ball (contDiff_wirtinger hχ).2
    (Complex.ofRealCLM.contDiff.comp γ.contDiff) hκ₀
    ((hsupp γ.tsupport_eq).trans (closedBall_subset_ball (show δ / 4 < δ / 2 by linarith)))
  let ψ : (P × ℂ → ℂ) → P × ℂ → ℂ → ℂ := fun g q y =>
    (α q.1 : ℂ) * Φ.source.indicator (fun x => Kf (F x, q.2) * g x) (q.1, y)
  have hψ : ∀ g, ContDiffOn ℝ ∞ g Φ.source →
      ContDiff ℝ ∞ fun q : (P × ℂ) × ℂ => ψ g q.1 q.2 := fun g hg =>
    contDiff_testFamily (hFd.mono hsrc') hΦe hg (isCompact_closedBall p δ)
      (isCompact_closedBall ζ₀ δ) hbox₁ (Complex.ofRealCLM.contDiff.comp α.contDiff)
      (fun q hq => Beltrami.bump_eq_zero α hq)
      hKf fun ξ hξ ζ => by
        simp only [Kf, (wirtinger_of_notMem_tsupport fun h => hξ (hχt h)).2, zero_div, zero_mul]
  have hψ₀ : ∀ (g : P × ℂ → ℂ) (q : P × ℂ) (y : ℂ), y ∉ closedBall z ε → ψ g q y = 0 :=
    fun g q y hy => by
      simp only [ψ, indicator_of_notMem fun h : (q.1, y) ∈ Φ.source =>
        hy (ball_subset_closedBall ((hsrc _).1 h).2), mul_zero]
  have hg₁ : ContDiffOn ℝ ∞ (fun x => conj (Fw x)) Φ.source :=
    Complex.conjCLE.contDiff.comp_contDiffOn (hFw.mono hsrc')
  have hg₂ : ContDiffOn ℝ ∞ (fun x => -conj (Fb x)) Φ.source :=
    (Complex.conjCLE.contDiff.comp_contDiffOn (hFb.mono hsrc')).neg
  have hKt : closedBall z ε ⊆ e.1.target := fun y hy =>
    (hbox (mk_mem_prod (mem_closedBall_self hε.le) hy)).2.2
  -- the integrals against the test functions are smooth
  have hI := fun g (hg : ContDiffOn ℝ ∞ g Φ.source) =>
    contDiffOn_integral_parts_prod hU hμ (fun e' => (hμs e').mono
      (Set.prod_mono (subset_univ U) Subset.rfl))
      (fun q => Beltrami.exists_norm_coefficientOf_le
        ((C p₀).isPositiveChange_change (C q))) hσ hσs w hw e (ψ := ψ g) (hψ g hg)
      (isCompact_closedBall z ε) hKt (hψ₀ g)
  have hI₁ := (hI _ hg₁).2
  have hI₂ := (hI _ hg₂).1
  -- the explicit part
  set τ : P × ℂ → ℂ := fun y =>
    (fun x => σ x.1 e x.2 * Fw x * (J x : ℂ)⁻¹) (Φ.symm y) with hτdef
  have hτ : ContDiffOn ℝ ∞ τ Φ.target := by
    have hn : ∀ {f : P × ℂ → ℂ}, ContDiffOn ℝ ∞ f Φ.source →
        ContDiffOn ℝ ∞ (fun x => Complex.normSq (f x)) Φ.source := fun hf => by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_norm_sq ℝ).comp_contDiffOn hf
    have hJs : ContDiffOn ℝ ∞ J Φ.source :=
      ((hn (hFw.mono hsrc')).sub (hn (hFb.mono hsrc'))).congr fun x _ => det_fderiv _ _
    have hJi : ContDiffOn ℝ ∞ (fun x => ((J x : ℂ))⁻¹) Φ.source :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hJs).inv
        fun x hx => Complex.ofReal_ne_zero.2 (hJ x hx).ne'
    exact ((((hσs e).mono fun x hx => (hbox' ((hsrc x).1 hx)).2).mul (hFw.mono hsrc')).mul
      hJi).comp hsymd fun y hy => Φ.map_target hy
  have hconv := contDiffOn_integral_div_sub isOpen_ball (isCompact_closedBall ζ₀ δ)
    (g := fun q ξ => χ ξ * wirtinger (fun ξ' => τ (q, ξ')) ξ)
    (fun q ξ _ hξ => by rw [image_eq_zero_of_notMem_tsupport fun h => hξ (hχt h), zero_mul])
    (contDiffOn_cut_wirtinger Φ.open_target hτ hχ (s := ball p δ)
      ((Set.prod_mono ball_subset_closedBall hχt).trans hbox₁))
  set H : P × ℂ → ℂ := fun x => -(π : ℂ)⁻¹ *
    ((∫ y in closedBall z ε, ψ (fun x => conj (Fw x)) x y *
        (del (w x.1).1.1 e y + (w x.1).2.1 e y)) +
      (∫ y in closedBall z ε, ψ (fun x => -conj (Fb x)) x y *
        (dbar (w x.1).1.1 e y + conj ((w x.1).2.1 e y))) +
      ∫ ξ, χ ξ * wirtinger (fun ξ' => τ (x.1, ξ')) ξ / (ξ - x.2))
  have hH : ContDiffOn ℝ ∞ H ((U ∩ ball p δ) ×ˢ univ) :=
    contDiffOn_const.mul (((hI₁.mono (Set.prod_mono inter_subset_left Subset.rfl)).add
      (hI₂.mono (Set.prod_mono inter_subset_left Subset.rfl))).add
        (hconv.mono (Set.prod_mono inter_subset_right Subset.rfl)))
  -- the formula
  have hformula : ∀ x ∈ Φ.source, x.1 ∈ ball p (δ / 2) → F x ∈ ball ζ₀ (δ / 6) →
      del (w x.1).1.1 e x.2 + (w x.1).2.1 e x.2 =
        H (Φ x) * Fw x + τ (Φ x) * conj (Fb x) := by
    rintro ⟨q, y₀⟩ hx hx₁ hx₂
    have hq : q ∈ closedBall p δ :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hx₁)
    have hqU : q ∈ U := hp' q hq
    set D : Set ℂ := {y | (q, y) ∈ Φ.source}
    have hDo : IsOpen D := Φ.open_source.preimage (continuous_const.prodMk continuous_id)
    have hDK : D ⊆ closedBall z ε := fun y hy => ball_subset_closedBall ((hsrc _).1 hy).2
    obtain ⟨v, hv, hvd⟩ := exists_potential (w q) e (z := z) (r := ε)
      fun y hy => hKt (ball_subset_closedBall hy)
    have hG : ∀ ξ, (q, ξ) ∈ Φ.target → Φ.symm (q, ξ) = (q, (Φ.symm (q, ξ)).2) := fun ξ hξ =>
      Prod.ext (hsym _ hξ).1 rfl
    have key := eq_part_of_coordinate hDo
      (O := {ξ | (q, ξ) ∈ Φ.target})
      (Φ.open_target.preimage (continuous_const.prodMk continuous_id))
      (f := fun y => F (q, y)) (G := fun ξ => (Φ.symm (q, ξ)).2) (v := v)
      (μ := fun y => coefficientFamily C p₀ q e y) (τ := fun ξ => τ (q, ξ)) (χ := χ) (y₀ := y₀)
      (hFd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => hsrc' hy)
      (fun y hy => show (q, F (q, y)) ∈ Φ.target from hΦe (q, y) hy ▸ Φ.map_source hy)
      (hsymd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun ξ hξ => hξ).snd
      (fun ξ hξ => show (q, (Φ.symm (q, ξ)).2) ∈ Φ.source from hG ξ hξ ▸ Φ.map_target hξ)
      (fun y hy => show (Φ.symm (q, F (q, y))).2 = y by
        rw [← hΦe (q, y) hy, Φ.left_inv hy])
      (fun ξ hξ => show F (q, (Φ.symm (q, ξ)).2) = ξ from hG ξ hξ ▸ (hsym _ hξ).2)
      (hv.mono fun y hy => ((hsrc _).1 hy).2) (fun y hy => hμe (q, y) hy)
      (fun y hy => hJ (q, y) hy)
      (fun y hy => by
        obtain ⟨h1, h2⟩ := hvd y ((hsrc _).1 hy).2
        have hs := congrFun (congrFun (hw q hqU) e) y
        rw [h1, h2, ← hs]
        show τ (q, F (q, y)) * (J (q, y) : ℂ) = σ q e y * Fw (q, y)
        rw [← hΦe (q, y) hy, hτdef]
        simp only [Φ.left_inv hy]
        exact inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.2 (hJ _ hy).ne') _)
      hχ hχc (fun ξ hξ => hbox₁ ⟨hq, hχt hξ⟩) hx
      (show ((β (F (q, y₀)) : ℝ) : ℂ) = 1 by
        rw [β.one_of_mem_closedBall (closedBall_subset_closedBall (show δ / 6 ≤ δ / 2 by linarith)
          (ball_subset_closedBall hx₂)), Complex.ofReal_one])
    rw [(hvd y₀ ((hsrc _).1 hx).2).1] at key
    refine key.trans ?_
    rw [hΦe _ hx]
    congr 2
    show -(π : ℂ)⁻¹ * _ = -(π : ℂ)⁻¹ * _
    congr 2
    have hi : ∀ g, ContDiffOn ℝ ∞ g Φ.source → ∀ f : ℂ → ℂ, ContinuousOn f e.1.target →
        IntegrableOn (fun y => ψ g (q, F (q, y₀)) y * f y) (closedBall z ε) := fun g hg f hf =>
      (((hψ g hg).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hf.mono hKt)).integrableOn_compact (isCompact_closedBall z ε)
    have hdc := contDiffOn_wirtinger e.1.open_target ((w q).1.2 e)
    have hk : ContinuousOn ((w q).2.1 e) e.1.target := ((w q).2.2 e e).1.continuousOn
    have hca : ContinuousOn (fun y => del (w q).1.1 e y + (w q).2.1 e y) e.1.target :=
      (hdc.1.continuousOn.congr fun y hy => indicator_of_mem hy _).add hk
    have hcb : ContinuousOn (fun y => dbar (w q).1.1 e y + conj ((w q).2.1 e y)) e.1.target :=
      (hdc.2.continuousOn.congr fun y hy => indicator_of_mem hy _).add
        (Complex.conjCLE.continuous.comp_continuousOn hk)
    dsimp only
    rw [← integral_add (hi _ hg₁ _ hca) (hi _ hg₂ _ hcb),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall hDK
        fun y hy => by simp [ψ, indicator_of_notMem (show (q, y) ∉ Φ.source from hy.2)]]
    refine setIntegral_congr_fun hDo.measurableSet fun y hy => ?_
    obtain ⟨h1, h2⟩ := hvd y ((hsrc _).1 hy).2
    simp only [ψ, indicator_of_mem (show (q, y) ∈ Φ.source from hy),
      α.one_of_mem_closedBall (ball_subset_closedBall hx₁), Kf,
      γ.one_of_mem_closedBall (ball_subset_closedBall hx₂), Complex.ofReal_one, one_mul, mul_one,
      ← h1, ← h2]
    show _ / _ * (conj (Fw (q, y)) * _ - conj (Fb (q, y)) * _) = _
    ring
  have hc₀ : ContinuousAt F (p, z) :=
    hFd.continuousOn.continuousAt (Ψ.open_source.mem_nhds hmem₀.1)
  have hnh₀ := Φ.open_source.mem_nhds hmem₀
  have hΦd : ContDiffAt ℝ ∞ Φ (p, z) :=
    (contDiffAt_fst.prodMk (hFd.contDiffAt (Ψ.open_source.mem_nhds hmem₀.1))).congr_of_eventuallyEq
      (by filter_upwards [hnh₀] with x hx using hΦe x hx)
  have hHn : (U ∩ ball p δ) ×ˢ univ ∈ 𝓝 (Φ (p, z)) := by
    rw [hΦe _ hmem₀]
    exact ((hU.inter isOpen_ball).prod isOpen_univ).mem_nhds ⟨⟨hp, mem_ball_self hδ⟩, trivial⟩
  refine (((((hH.contDiffAt hHn).comp (p, z) hΦd).mul ((hFw.mono hsrc').contDiffAt hnh₀)).add
    (((hτ.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hmem₀))).comp (p, z) hΦd).mul
      ((Complex.conjCLE.contDiff.comp_contDiffOn (hFb.mono hsrc')).contDiffAt hnh₀))
    ).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hnh₀,
    continuousAt_fst.preimage_mem_nhds (ball_mem_nhds p (show 0 < δ / 2 by linarith)),
    hc₀.preimage_mem_nhds (ball_mem_nhds ζ₀ (show 0 < δ / 6 by linarith))] with x hx hx₁ hx₂
  exact hformula x hx hx₁ hx₂

end FarTopology.ConformalBlocks

end
