import Canon.Other.Proofs.Lemmas.Knot.Chain.Motion

/-!
# Integrals along chains of curves

A field of covectors is integrated along the curves of a chain. Chains with the same integrals of
all fields that are continuous on a set have the same boundary and the same Gauss pairing with the
chains off that set, and their images under a map again have the same integrals.

## Main statements

* `Canon.ChainLinking.flux_arc`: the integral along a part of a curve.
* `Canon.ChainLinking.SameFlux.boundary_eq`, `Canon.ChainLinking.SameFlux.pairing_eq`.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Canon.ChainLinking

/-- The integral of a field of covectors along a chain. -/
def flux (F : V → V →L[ℝ] ℝ) : Chain →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun γ => ∫ s in (0 : ℝ)..1, F (γ s) (deriv γ s)

lemma flux_eq_sum (F : V → V →L[ℝ] ℝ) (C : Chain) :
    flux F C = ∑ γ ∈ C.support, (C γ : ℝ) * ∫ s in (0 : ℝ)..1, F (γ s) (deriv γ s) := by
  simp [flux, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

/-- The part of a curve from one parameter to another, resting at both ends. -/
def arc (γ : ℝ → V) (a b s : ℝ) : V := γ (a + flat s * (b - a))

section Arc

variable {γ : ℝ → V} {A B a b : ℝ}

lemma arc_time_mem (a b s : ℝ) : a + flat s * (b - a) ∈ uIcc a b := by
  obtain ⟨h0, h1⟩ := flat_mem_Icc s
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; constructor <;> nlinarith
  · rw [uIcc_of_ge h]; constructor <;> nlinarith

@[simp] lemma arc_zero (γ : ℝ → V) (a b : ℝ) : arc γ a b 0 = γ a := by
  simp [arc, flat_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]

@[simp] lemma arc_one (γ : ℝ → V) (a b : ℝ) : arc γ a b 1 = γ b := by
  simp [arc, flat_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)]

lemma range_arc_subset (γ : ℝ → V) (a b : ℝ) : range (arc γ a b) ⊆ γ '' uIcc a b := by
  rintro _ ⟨s, rfl⟩
  exact ⟨_, arc_time_mem a b s, rfl⟩

lemma contDiff_arc (hγ : ContDiffOn ℝ 1 γ (Icc A B)) (h : uIcc a b ⊆ Icc A B) :
    ContDiff ℝ 1 (arc γ a b) :=
  contDiffOn_univ.1 (hγ.comp (contDiff_const.add (contDiff_flat.mul contDiff_const)).contDiffOn
    fun s _ => h (arc_time_mem a b s))

lemma range_arc_subset_image (γ : ℝ → V) (a b : ℝ) :
    range (arc γ a b) ⊆ arc γ a b '' Icc 0 1 := by
  rintro _ ⟨s, rfl⟩
  rcases le_total s 0 with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    simp [arc, flat_of_le (h0.trans (by norm_num : (0 : ℝ) ≤ 1 / 3)),
      flat_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rcases le_total s 1 with h1 | h1
  · exact ⟨s, ⟨h0, h1⟩, rfl⟩
  · refine ⟨1, by simp, ?_⟩
    simp [arc, flat_of_ge ((by norm_num : (2 / 3 : ℝ) ≤ 1).trans h1),
      flat_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)]

lemma isSmooth_arc (hγ : ContDiffOn ℝ 1 γ (Icc A B)) (h : uIcc a b ⊆ Icc A B) (m : ℤ) :
    IsSmooth (Finsupp.single (arc γ a b) m) := fun η hη => by
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hη)]
  exact ⟨contDiff_arc hγ h, range_arc_subset_image γ a b⟩

/-- The integral along a part of a curve is the integral over its parameters, with sign. -/
theorem flux_arc (hγ : ContDiffOn ℝ 1 γ (Icc A B)) (hAB : A < B) (h : uIcc a b ⊆ Icc A B)
    {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F (γ '' uIcc a b)) (m : ℤ) :
    flux F (Finsupp.single (arc γ a b) m) =
      m * ∫ t in a..b, F (γ t) (derivWithin γ (Icc A B) t) := by
  simp only [flux, Finsupp.linearCombination_single, zsmul_eq_mul]
  congr 1
  set u : ℝ → ℝ := fun s => a + flat s * (b - a)
  have hu : ∀ s, HasDerivAt u (deriv flat s * (b - a)) s := fun s =>
    ((contDiff_flat.differentiable one_ne_zero s).hasDerivAt.mul_const (b - a)).const_add a
  have hd : ∀ s, deriv (arc γ a b) s =
      (deriv flat s * (b - a)) • derivWithin γ (Icc A B) (u s) := fun s =>
    (((hγ.differentiableOn one_ne_zero _ (h (arc_time_mem a b s))).hasDerivWithinAt).scomp_hasDerivAt
      s (hu s) fun x => h (arc_time_mem a b x)).deriv
  have hcont : ContinuousOn (fun t => F (γ t) (derivWithin γ (Icc A B) t)) (uIcc a b) :=
    (hF.comp (hγ.continuousOn.mono h) (mapsTo_image _ _)).clm_apply
      ((hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl).mono h)
  have key := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1) (f := u)
    (f' := fun s => deriv flat s * (b - a))
    (g := fun t => F (γ t) (derivWithin γ (Icc A B) t)) (fun s _ => hu s)
    ((contDiff_flat.continuous_deriv le_rfl).mul_const _).continuousOn
    (hcont.mono (by rintro _ ⟨s, -, rfl⟩; exact arc_time_mem a b s))
  simp only [u, flat_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3),
    flat_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1), zero_mul, add_zero, one_mul,
    add_sub_cancel] at key
  rw [← key]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hd s, map_smul, smul_eq_mul, arc, comp_apply, u]
  ring

end Arc

/-- The two chains have the same integral of every field continuous on the set. -/
def SameFlux (S : Set V) (C D : Chain) : Prop :=
  ∀ F : V → V →L[ℝ] ℝ, ContinuousOn F S → flux F C = flux F D

variable {S S' : Set V} {C C' D D' : Chain}

lemma SameFlux.symm (h : SameFlux S C D) : SameFlux S D C := fun F hF => (h F hF).symm

lemma SameFlux.mono (h : SameFlux S C D) (hS : S ⊆ S') : SameFlux S' C D :=
  fun F hF => h F (hF.mono hS)

lemma SameFlux.add (h : SameFlux S C D) (h' : SameFlux S C' D') :
    SameFlux S (C + C') (D + D') := fun F hF => by rw [map_add, map_add, h F hF, h' F hF]

/-- The integral along the image is that of the pulled back field. -/
lemma flux_mapChain {f : V → V} (hf : ContDiff ℝ 1 f) (hC : IsSmooth C) (F : V → V →L[ℝ] ℝ) :
    flux F (mapChain f C) = flux (fun x => (F (f x)).comp (fderiv ℝ f x)) C := by
  conv_lhs => rw [eq_family C, mapChain_family]
  conv_rhs => rw [eq_family C]
  simp only [family, flux, map_sum, Finsupp.linearCombination_single]
  refine Finset.sum_congr rfl fun γ _ => congrArg _ (intervalIntegral.integral_congr fun s _ => ?_)
  simp only [comp_apply, ContinuousLinearMap.comp_apply]
  rw [((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
    ((hC _ γ.2).1.differentiable one_ne_zero s).hasDerivAt).deriv]

/-- Images of chains with the same integrals have the same integrals. -/
theorem SameFlux.mapChain (h : SameFlux S C D) {f : V → V} (hf : ContDiff ℝ 1 f)
    (hC : IsSmooth C) (hD : IsSmooth D) :
    SameFlux (f '' S) (mapChain f C) (mapChain f D) := fun F hF => by
  rw [flux_mapChain hf hC, flux_mapChain hf hD]
  exact h _ ((hF.comp hf.continuous.continuousOn (mapsTo_image f S)).clm_comp
    (hf.continuous_fderiv one_ne_zero).continuousOn)

/-- The integral of a differential is the sum of the function over the boundary. -/
lemma flux_fderiv {g : V → ℝ} (hg : ContDiff ℝ 1 g) (hC : IsSmooth C) :
    flux (fderiv ℝ g) C = Finsupp.linearCombination ℤ g (boundary C) := by
  conv_lhs => rw [eq_family C]
  conv_rhs => rw [eq_family C, boundary_family]
  simp only [family, flux, map_sum, Finsupp.linearCombination_single, map_smul, map_sub,
    one_smul]
  refine Finset.sum_congr rfl fun γ _ => congrArg _ ?_
  have hd : ∀ s, HasDerivAt (fun x => g ((γ : ℝ → V) x))
      (fderiv ℝ g ((γ : ℝ → V) s) (deriv (γ : ℝ → V) s)) s := fun s =>
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
      ((hC _ γ.2).1.differentiable one_ne_zero s).hasDerivAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((((hg.continuous_fderiv one_ne_zero).comp (hC _ γ.2).1.continuous).clm_apply
      ((hC _ γ.2).1.continuous_deriv le_rfl)).intervalIntegrable 0 1)

/-- Chains with the same integrals have the same boundary. -/
theorem SameFlux.boundary_eq (h : SameFlux S C D) (hC : IsSmooth C) (hD : IsSmooth D) :
    boundary C = boundary D := by
  classical
  rw [← sub_eq_zero]
  set d := boundary C - boundary D with hd
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hp => ?_)
  let g : V → ℝ := fun x => ∏ q ∈ d.support.erase p, ‖x - q‖ ^ 2
  have hg : ContDiff ℝ 1 g :=
    contDiff_prod fun q _ => (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hzero : Finsupp.linearCombination ℤ g d = 0 := by
    rw [hd, map_sub, ← flux_fderiv hg hC, ← flux_fderiv hg hD,
      h _ (hg.continuous_fderiv one_ne_zero).continuousOn, sub_self]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single_of_mem p hp
    fun q hq hne => by
      rw [show g q = 0 from Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hq⟩) (by simp),
        smul_zero], smul_eq_zero] at hzero
  refine hzero.elim (Finsupp.mem_support_iff.1 hp) fun hgp => ?_
  obtain ⟨q, hq, hq0⟩ := Finset.prod_eq_zero_iff.1 hgp
  simp [sub_eq_zero] at hq0
  exact (Finset.mem_erase.1 hq).1 hq0.symm

/-- The covector that the curve `δ` at time `t` gives at a point. -/
def kernel (δ : ℝ → V) (t : ℝ) (x : V) : V →L[ℝ] ℝ :=
  (‖x - δ t‖ ^ 3)⁻¹ • innerSL ℝ !₂[deriv δ t 1 * (x 2 - δ t 2) - deriv δ t 2 * (x 1 - δ t 1),
    deriv δ t 2 * (x 0 - δ t 0) - deriv δ t 0 * (x 2 - δ t 2),
    deriv δ t 0 * (x 1 - δ t 1) - deriv δ t 1 * (x 0 - δ t 0)]

lemma kernel_apply (γ δ : ℝ → V) (s t : ℝ) :
    kernel δ t (γ s) (deriv γ s) = GaussIntegral.density γ δ s t := by
  simp [kernel, GaussIntegral.density, Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma continuousOn_kernel (δ : ℝ → V) (t : ℝ) : ContinuousOn (kernel δ t) {δ t}ᶜ := by
  have hn : Continuous fun x : V => ‖x - δ t‖ ^ 3 := by fun_prop
  have hw : Continuous fun x : V =>
      (!₂[deriv δ t 1 * (x 2 - δ t 2) - deriv δ t 2 * (x 1 - δ t 1),
        deriv δ t 2 * (x 0 - δ t 0) - deriv δ t 0 * (x 2 - δ t 2),
        deriv δ t 0 * (x 1 - δ t 1) - deriv δ t 1 * (x 0 - δ t 0)] : V) := by fun_prop
  exact (hn.continuousOn.inv₀ fun x hx => pow_ne_zero _
    (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))).smul ((innerSL ℝ).continuous.comp hw).continuousOn

/-- Chains with the same integrals on a set pair alike with a chain off it. -/
theorem SameFlux.pairing_eq (h : SameFlux S C C') (hC : IsSmooth C) (hC' : IsSmooth C')
    (hD : IsSmooth D) (hCS : points C ⊆ S) (hCS' : points C' ⊆ S) (hdis : Disjoint S (points D)) :
    pairing C D = pairing C' D := by
  conv_lhs => rw [eq_family D]
  conv_rhs => rw [eq_family D]
  simp only [family, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have hone : ∀ E : Chain, IsSmooth E → points E ⊆ S →
      pairing E (Finsupp.single (δ : ℝ → V) (D δ)) = (D δ : ℝ) * ((4 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..1, flux (kernel δ t) E) := fun E hE hES => by
    have hne : ∀ γ ∈ E.support, ∀ s t, γ s ≠ (δ : ℝ → V) t := fun γ hγ s t =>
      hdis.ne_of_mem (hES (mem_points.2 ⟨γ, hγ, s, rfl⟩)) (mem_points.2 ⟨δ, δ.2, t, rfl⟩)
    conv_lhs => rw [eq_family E]
    simp only [pairing, family, map_sum, Finsupp.linearCombination_single, LinearMap.smul_apply,
      LinearMap.coe_sum, Finset.sum_apply, zsmul_eq_mul, flux_eq_sum, kernel_apply]
    rw [intervalIntegral.integral_finsetSum (f := fun γ t => (E γ : ℝ) *
        ∫ s in (0 : ℝ)..1, GaussIntegral.density γ δ s t) fun γ hγ =>
      (continuous_const.mul (GaussIntegral.continuous_inner_integral (hE γ hγ).1 (hD _ δ.2).1
        (hne γ hγ))).intervalIntegrable 0 1, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_coe_sort E.support]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [gaussLinkingIntegral_eq_density, intervalIntegral.integral_const_mul]
    ring
  rw [hone C hC hCS, hone C' hC' hCS']
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact h _ ((continuousOn_kernel δ t).mono fun x hx e =>
    hdis.ne_of_mem hx (mem_points.2 ⟨δ, δ.2, t, rfl⟩) e)

/-- Chains with the same integrals also pair alike as second factors. -/
theorem SameFlux.pairing_eq_right (h : SameFlux S C C') (hC : IsSmooth C) (hC' : IsSmooth C')
    (hD : IsSmooth D) (hCS : points C ⊆ S) (hCS' : points C' ⊆ S) (hdis : Disjoint S (points D)) :
    pairing D C = pairing D C' := by
  rw [pairing_comm hC hD (hdis.mono_left hCS), pairing_comm hC' hD (hdis.mono_left hCS')]
  exact h.pairing_eq hC hC' hD hCS hCS' hdis

end Canon.ChainLinking
