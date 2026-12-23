/-
Generic perturbations of a curve in a vector space by a weighted moving point.
-/
import Canon.Lemmas.Skein.Homotopy.GenericNodes
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Generic perturbations of a curve by a weighted moving point

A curve `A` in a finite-dimensional real vector space `V` is perturbed to
`t ↦ A t + ρ t • (w.1 + lam t • w.2)`, with a weight function `ρ`, a second function `lam` and a
pair `w` of vectors of `V`.  Where the weight does not vanish, the value of the perturbed curve
can be moved freely by the choice of `w.1`, its velocity can be moved by the choice of `w` where
moreover `lam` has nonzero derivative, and its values at two parameters with different values of
`lam` can be moved apart.  Parametric transversality (`Skein.Homotopy.Generic.ae_ne_zero_of_affine`)
then shows that in dimension at least three, for almost every `w`, the perturbed curve has
nowhere vanishing velocity on the open set `S` where the weight does not vanish, takes different
values at parameters of `S` with different values of `lam`, and misses any given countable family
of continuously differentiable curves.

The functions `ρ` and `lam` may be periodic, so that a closed curve can be perturbed to a closed
curve.

## Main definitions and results

* `Skein.Homotopy.perturb A ρ lam w`: the perturbed curve.
* `Skein.Homotopy.ae_deriv_perturb_ne_zero`, `ae_perturb_ne_perturb`, `ae_perturb_ne`: the three
  generic properties.
* `Skein.Homotopy.exists_perturb`: a pair `w` in a given nonempty open set with all of them.
-/

open MeasureTheory Set Filter Topology Module
open scoped ContDiff

noncomputable section

namespace Skein.Homotopy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ℝ → V} {ρ lam : ℝ → ℝ}

/-- The curve `A` perturbed by the weight `ρ` times the moving point `t ↦ w.1 + lam t • w.2`. -/
def perturb (A : ℝ → V) (ρ lam : ℝ → ℝ) (w : V × V) (t : ℝ) : V :=
  A t + ρ t • (w.1 + lam t • w.2)

/-- Where the weight vanishes the curve is not perturbed. -/
theorem perturb_of_eq_zero (A : ℝ → V) (lam : ℝ → ℝ) (w : V × V) {t : ℝ} (h : ρ t = 0) :
    perturb A ρ lam w t = A t := by
  simp [perturb, h]

/-- The perturbation by the zero pair does nothing. -/
@[simp] theorem perturb_zero (A : ℝ → V) (ρ lam : ℝ → ℝ) (t : ℝ) : perturb A ρ lam 0 t = A t := by
  simp [perturb]

/-- The velocity of the perturbed curve. -/
theorem hasDerivAt_perturb {A' : V} {ρ' lam' t : ℝ} (hA : HasDerivAt A A' t)
    (hρ : HasDerivAt ρ ρ' t) (hlam : HasDerivAt lam lam' t) (w : V × V) :
    HasDerivAt (perturb A ρ lam w)
      (A' + (ρ t • (lam' • w.2) + ρ' • (w.1 + lam t • w.2))) t := by
  have h := hA.add (hρ.smul ((hasDerivAt_const t w.1).add (hlam.smul_const w.2)))
  rw [zero_add] at h
  exact h

/-- At a zero of a nonnegative weight the perturbed curve has the velocity of the curve. -/
theorem deriv_perturb_of_eq_zero {t : ℝ} (hA : DifferentiableAt ℝ A t)
    (hρ : DifferentiableAt ℝ ρ t) (hlam : DifferentiableAt ℝ lam t) (hρ0 : ∀ s, 0 ≤ ρ s)
    (h : ρ t = 0) (w : V × V) : deriv (perturb A ρ lam w) t = deriv A t := by
  have hmin : IsLocalMin ρ t := Eventually.of_forall fun s => h ▸ hρ0 s
  rw [(hasDerivAt_perturb hA.hasDerivAt hρ.hasDerivAt hlam.hasDerivAt w).deriv, h,
    hmin.deriv_eq_zero, zero_smul, zero_smul, add_zero, add_zero]

/-- The perturbed curve depends continuously on the pair `w` and the parameter. -/
theorem continuousOn_perturb {S : Set ℝ} (hA : ContinuousOn A S) (hρ : Continuous ρ)
    (hlam : Continuous lam) :
    ContinuousOn (fun q : (V × V) × ℝ => perturb A ρ lam q.1 q.2) (univ ×ˢ S) := by
  have h1 : ContinuousOn (fun q : (V × V) × ℝ => A q.2) (univ ×ˢ S) :=
    hA.comp continuous_snd.continuousOn fun q hq => hq.2
  have h2 : Continuous fun q : (V × V) × ℝ => ρ q.2 • (q.1.1 + lam q.2 • q.1.2) := by
    fun_prop
  exact h1.add h2.continuousOn

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **A generic perturbation is immersed.**  In a space of dimension at least two, for almost
every pair `w` the perturbed curve has nonzero velocity at all points of an open set `S` on which
the curve is smooth, the weight does not vanish and `lam` has nonzero derivative. -/
theorem ae_deriv_perturb_ne_zero (μ : Measure (V × V)) [μ.IsAddHaarMeasure]
    (hV : 1 < finrank ℝ V) {S : Set ℝ} (hS : IsOpen S) (hA : ContDiffOn ℝ ∞ A S)
    (hρ : ContDiff ℝ ∞ ρ) (hlam : ContDiff ℝ ∞ lam) (hρS : ∀ t ∈ S, ρ t ≠ 0)
    (hlamS : ∀ t ∈ S, deriv lam t ≠ 0) :
    ∀ᵐ w ∂μ, ∀ t ∈ S, deriv (perturb A ρ lam w) t ≠ 0 := by
  have hA1 : ContDiffOn ℝ 1 (deriv A) S :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hS).1 hA).2.of_le (by exact_mod_cast le_top)
  have hρ1 : ContDiff ℝ 1 (deriv ρ) :=
    (contDiff_infty_iff_deriv.1 hρ).2.of_le (by exact_mod_cast le_top)
  have hlam1 : ContDiff ℝ 1 (deriv lam) :=
    (contDiff_infty_iff_deriv.1 hlam).2.of_le (by exact_mod_cast le_top)
  have hρ0 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hlam0 : ContDiff ℝ 1 lam := hlam.of_le (by exact_mod_cast le_top)
  set G : (V × V) × ℝ → V := fun z =>
    ρ z.2 • (deriv lam z.2 • z.1.2) + deriv ρ z.2 • (z.1.1 + lam z.2 • z.1.2) with hGdef
  have hG : ContDiff ℝ 1 G := by
    refine ContDiff.add (ContDiff.smul (hρ0.comp contDiff_snd)
      (ContDiff.smul (hlam1.comp contDiff_snd) (contDiff_snd.comp contDiff_fst)))
      (ContDiff.smul (hρ1.comp contDiff_snd) (ContDiff.add (contDiff_fst.comp contDiff_fst)
        (ContDiff.smul (hlam0.comp contDiff_snd) (contDiff_snd.comp contDiff_fst))))
  have hlin : ∀ t, IsLinearMap ℝ fun w => G (w, t) := by
    intro t
    constructor
    · intro w w'
      simp only [hGdef, Prod.fst_add, Prod.snd_add, smul_add]
      abel
    · intro c w
      simp only [hGdef, Prod.smul_fst, Prod.smul_snd, smul_add]
      simp only [smul_comm c]
  have hsurj : ∀ t ∈ S, Function.Surjective fun w => G (w, t) := by
    intro t ht y
    by_cases h0 : deriv ρ t = 0
    · refine ⟨(0, (ρ t * deriv lam t)⁻¹ • y), ?_⟩
      simp only [hGdef, h0, zero_smul, add_zero, smul_smul]
      rw [mul_inv_cancel₀ (mul_ne_zero (hρS t ht) (hlamS t ht)), one_smul]
    · refine ⟨((deriv ρ t)⁻¹ • y, 0), ?_⟩
      simp only [hGdef, smul_zero, add_zero, zero_add, smul_smul]
      rw [mul_inv_cancel₀ h0, one_smul]
  have hXY : finrank ℝ ℝ < finrank ℝ V := by
    rw [Module.finrank_self]
    exact hV
  filter_upwards [Generic.ae_ne_zero_of_affine μ hS hA1 hG hlin hsurj hXY] with w hw t ht
  have hAd : DifferentiableAt ℝ A t :=
    (hA.differentiableOn (by simp)).differentiableAt (hS.mem_nhds ht)
  rw [(hasDerivAt_perturb hAd.hasDerivAt ((hρ.differentiable (by simp)) t).hasDerivAt
    ((hlam.differentiable (by simp)) t).hasDerivAt w).deriv]
  exact hw t ht

/-- **A generic perturbation is injective.**  In a space of dimension at least three, for almost
every pair `w` the perturbed curve takes different values at any two parameters of an open set
`S`, on which the curve is continuously differentiable and the weight does not vanish, at which
`lam` takes different values. -/
theorem ae_perturb_ne_perturb (μ : Measure (V × V)) [μ.IsAddHaarMeasure]
    (hV : 2 < finrank ℝ V) {S : Set ℝ} (hS : IsOpen S) (hA : ContDiffOn ℝ 1 A S)
    (hρ : ContDiff ℝ 1 ρ) (hlam : ContDiff ℝ 1 lam) (hρS : ∀ t ∈ S, ρ t ≠ 0) :
    ∀ᵐ w ∂μ, ∀ t ∈ S, ∀ t' ∈ S, lam t ≠ lam t' →
      perturb A ρ lam w t ≠ perturb A ρ lam w t' := by
  set Ω : Set (ℝ × ℝ) := {x | x.1 ∈ S ∧ x.2 ∈ S ∧ lam x.1 ≠ lam x.2} with hΩdef
  have hΩ : IsOpen Ω :=
    (hS.preimage continuous_fst).inter ((hS.preimage continuous_snd).inter
      (isOpen_ne_fun (hlam.continuous.comp continuous_fst) (hlam.continuous.comp continuous_snd)))
  have hB : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => A x.1 - A x.2) Ω :=
    (hA.comp contDiff_fst.contDiffOn fun x hx => hx.1).sub
      (hA.comp contDiff_snd.contDiffOn fun x hx => hx.2.1)
  set G : (V × V) × (ℝ × ℝ) → V := fun z =>
    ρ z.2.1 • (z.1.1 + lam z.2.1 • z.1.2) - ρ z.2.2 • (z.1.1 + lam z.2.2 • z.1.2) with hGdef
  have hG : ContDiff ℝ 1 G := by
    have h1 : ContDiff ℝ 1 fun z : (V × V) × (ℝ × ℝ) => z.2.1 := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ 1 fun z : (V × V) × (ℝ × ℝ) => z.2.2 := contDiff_snd.comp contDiff_snd
    have h3 : ContDiff ℝ 1 fun z : (V × V) × (ℝ × ℝ) => z.1.1 := contDiff_fst.comp contDiff_fst
    have h4 : ContDiff ℝ 1 fun z : (V × V) × (ℝ × ℝ) => z.1.2 := contDiff_snd.comp contDiff_fst
    exact ContDiff.sub (ContDiff.smul (hρ.comp h1) (h3.add (ContDiff.smul (hlam.comp h1) h4)))
      (ContDiff.smul (hρ.comp h2) (h3.add (ContDiff.smul (hlam.comp h2) h4)))
  have hlin : ∀ x, IsLinearMap ℝ fun w => G (w, x) := by
    intro x
    constructor
    · intro w w'
      simp only [hGdef, Prod.fst_add, Prod.snd_add, smul_add]
      abel
    · intro c w
      simp only [hGdef, Prod.smul_fst, Prod.smul_snd, smul_add, smul_sub]
      simp only [smul_comm c]
  have hsurj : ∀ x ∈ Ω, Function.Surjective fun w => G (w, x) := by
    rintro ⟨t, t'⟩ ⟨ht, -, hne⟩ y
    by_cases h0 : ρ t = ρ t'
    · refine ⟨(0, (ρ t * (lam t - lam t'))⁻¹ • y), ?_⟩
      have hne' : ρ t * (lam t - lam t') ≠ 0 := mul_ne_zero (hρS t ht) (sub_ne_zero.2 hne)
      simp only [hGdef, ← h0, zero_add, smul_smul, ← sub_smul]
      rw [show ρ t * (lam t * (ρ t * (lam t - lam t'))⁻¹) -
          ρ t * (lam t' * (ρ t * (lam t - lam t'))⁻¹) =
          (ρ t * (lam t - lam t')) * (ρ t * (lam t - lam t'))⁻¹ by ring,
        mul_inv_cancel₀ hne', one_smul]
    · refine ⟨((ρ t - ρ t')⁻¹ • y, 0), ?_⟩
      simp only [hGdef, smul_zero, add_zero, smul_smul, ← sub_smul]
      rw [← sub_mul, mul_inv_cancel₀ (sub_ne_zero.2 h0), one_smul]
  have hXY : finrank ℝ (ℝ × ℝ) < finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact hV
  filter_upwards [Generic.ae_ne_zero_of_affine μ hΩ hB hG hlin hsurj hXY] with w hw t ht t' ht' hne
  intro h
  apply hw (t, t') ⟨ht, ht', hne⟩
  simp only [hGdef, perturb] at h ⊢
  rw [sub_add_sub_comm, h, sub_self]

/-- **A generic perturbation misses a given curve.**  In a space of dimension at least three,
for almost every pair `w` the perturbed curve, at the parameters of an open set `S` on which the
curve is continuously differentiable and the weight does not vanish, does not meet a curve `z`
which is continuously differentiable on the open set `W`. -/
theorem ae_perturb_ne (μ : Measure (V × V)) [μ.IsAddHaarMeasure]
    (hV : 2 < finrank ℝ V) {S : Set ℝ} (hS : IsOpen S) (hA : ContDiffOn ℝ 1 A S)
    (hρ : ContDiff ℝ 1 ρ) (hlam : ContDiff ℝ 1 lam) (hρS : ∀ t ∈ S, ρ t ≠ 0) {W : Set ℝ}
    (hW : IsOpen W) {z : ℝ → V} (hz : ContDiffOn ℝ 1 z W) :
    ∀ᵐ w ∂μ, ∀ t ∈ S, ∀ s ∈ W, perturb A ρ lam w t ≠ z s := by
  have hB : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => A x.1 - z x.2) (S ×ˢ W) :=
    (hA.comp contDiff_fst.contDiffOn fun x hx => hx.1).sub
      (hz.comp contDiff_snd.contDiffOn fun x hx => hx.2)
  set G : (V × V) × (ℝ × ℝ) → V := fun q => ρ q.2.1 • (q.1.1 + lam q.2.1 • q.1.2) with hGdef
  have hG : ContDiff ℝ 1 G := by
    have h1 : ContDiff ℝ 1 fun q : (V × V) × (ℝ × ℝ) => q.2.1 := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ 1 fun q : (V × V) × (ℝ × ℝ) => q.1.1 := contDiff_fst.comp contDiff_fst
    have h4 : ContDiff ℝ 1 fun q : (V × V) × (ℝ × ℝ) => q.1.2 := contDiff_snd.comp contDiff_fst
    exact ContDiff.smul (hρ.comp h1) (h3.add (ContDiff.smul (hlam.comp h1) h4))
  have hlin : ∀ x, IsLinearMap ℝ fun w => G (w, x) := by
    intro x
    constructor
    · intro w w'
      simp only [hGdef, Prod.fst_add, Prod.snd_add, smul_add]
      abel
    · intro c w
      simp only [hGdef, Prod.smul_fst, Prod.smul_snd, smul_add]
      simp only [smul_comm c]
  have hsurj : ∀ x ∈ S ×ˢ W, Function.Surjective fun w => G (w, x) := by
    rintro ⟨t, s⟩ ⟨ht, -⟩ y
    refine ⟨((ρ t)⁻¹ • y, 0), ?_⟩
    simp only [hGdef, smul_zero, add_zero, smul_smul]
    rw [mul_inv_cancel₀ (hρS t ht), one_smul]
  have hXY : finrank ℝ (ℝ × ℝ) < finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact hV
  filter_upwards [Generic.ae_ne_zero_of_affine μ (hS.prod hW) hB hG hlin hsurj hXY]
    with w hw t ht s hs
  intro h
  apply hw (t, s) ⟨ht, hs⟩
  simp only [hGdef, perturb] at h ⊢
  rw [sub_add_eq_add_sub, h, sub_self]

omit [MeasurableSpace V] [BorelSpace V] in
/-- **Generic perturbations exist.**  Let `V` have dimension at least three, let the curve `A` be
smooth on the open set `S`, on which the weight `ρ` does not vanish and `lam` has nonzero
derivative, and let `z i` be countably many curves, continuously differentiable on open sets
`W i`.  Then every nonempty open set of pairs contains a pair `w` for which the perturbed curve
has nonzero velocity on `S`, takes different values at the parameters of `S` with different
values of `lam`, and at the parameters of `S` meets none of the curves `z i` on `W i`. -/
theorem exists_perturb (hV : 2 < finrank ℝ V) {S : Set ℝ} (hS : IsOpen S)
    (hA : ContDiffOn ℝ ∞ A S) (hρ : ContDiff ℝ ∞ ρ) (hlam : ContDiff ℝ ∞ lam)
    (hρS : ∀ t ∈ S, ρ t ≠ 0) (hlamS : ∀ t ∈ S, deriv lam t ≠ 0) {ι : Type*} [Countable ι]
    {W : ι → Set ℝ} (hW : ∀ i, IsOpen (W i)) {z : ι → ℝ → V}
    (hz : ∀ i, ContDiffOn ℝ 1 (z i) (W i)) {U : Set (V × V)} (hU : IsOpen U)
    (hUn : U.Nonempty) :
    ∃ w ∈ U, (∀ t ∈ S, deriv (perturb A ρ lam w) t ≠ 0) ∧
      (∀ t ∈ S, ∀ t' ∈ S, lam t ≠ lam t' → perturb A ρ lam w t ≠ perturb A ρ lam w t') ∧
      ∀ i, ∀ t ∈ S, ∀ s ∈ W i, perturb A ρ lam w t ≠ z i s := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  set μ : Measure (V × V) := Measure.addHaar with hμ
  have hA1 : ContDiffOn ℝ 1 A S := hA.of_le (by exact_mod_cast le_top)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hlam1 : ContDiff ℝ 1 lam := hlam.of_le (by exact_mod_cast le_top)
  have h1 := ae_deriv_perturb_ne_zero μ (by omega) hS hA hρ hlam hρS hlamS
  have h2 := ae_perturb_ne_perturb μ hV hS hA1 hρ1 hlam1 hρS
  have h3 : ∀ᵐ w ∂μ, ∀ i, ∀ t ∈ S, ∀ s ∈ W i, perturb A ρ lam w t ≠ z i s :=
    ae_all_iff.2 fun i => ae_perturb_ne μ hV hS hA1 hρ1 hlam1 hρS (hW i) (hz i)
  have h : ∀ᵐ w ∂μ.restrict U, (∀ t ∈ S, deriv (perturb A ρ lam w) t ≠ 0) ∧
      (∀ t ∈ S, ∀ t' ∈ S, lam t ≠ lam t' → perturb A ρ lam w t ≠ perturb A ρ lam w t') ∧
      ∀ i, ∀ t ∈ S, ∀ s ∈ W i, perturb A ρ lam w t ≠ z i s :=
    ae_restrict_of_ae (h1.and (h2.and h3))
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (hU.measure_ne_zero μ hUn) h

end Skein.Homotopy
