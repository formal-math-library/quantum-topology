/-
Closed real forms of maps to the circle; every closed real form is a combination of them.
-/
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealForms
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Forms of maps to the circle

The form of a smooth map `u` to the circle is `∂` of its local phases.  Null maps have exact
forms, every class of maps to the circle has a map with a form, and up to exact forms every closed
real form is a real combination of such forms: the differences of local primitives form a cocycle
with finitely many real values, which is a real combination of integral cocycles.

## Main definitions

* `StableMappingClass.Moduli.IsPhaseForm u a`: `u = exp F` near each point with `a = ∂F`.

## Main results

* `StableMappingClass.Moduli.IsPhaseForm.exists_eq_del_of_isNull`
* `StableMappingClass.Moduli.exists_isPhaseForm_cls_eq`
* `StableMappingClass.Moduli.exists_eq_sum_phaseForms`
-/

open Set Filter Topology Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The family `a` is `∂` of the local phases of the map `u` to the circle. -/
def IsPhaseForm (u : C(X, Circle)) (a : atlas ℂ X → ℂ → ℂ) : Prop :=
  (∀ e : atlas ℂ X, EqOn (a e) 0 e.1.targetᶜ) ∧
    ∀ x, ∃ W F, x ∈ W ∧ IsRealPrimitive a W F ∧ ∀ y ∈ W, u y = Circle.exp (F y)

variable [RiemannSurface X] {a b : atlas ℂ X → ℂ → ℂ} {u v : C(X, Circle)} {W : Set X}

omit [RiemannSurface X] in
/-- The zero family has the primitive `0`. -/
theorem isRealPrimitive_zero (hW : IsOpen W) :
    IsRealPrimitive (0 : atlas ℂ X → ℂ → ℂ) W fun _ => 0 :=
  ⟨hW, contMDiffOn_const, fun e z _ _ => by
    show (0 : ℂ) = wirtinger (fun _ => ((0 : ℝ) : ℂ)) z
    rw [(wirtinger_of_differentiableAt (differentiableAt_const _)).1, deriv_const]⟩

/-- Primitives of finitely many families on one open set add. -/
theorem isRealPrimitive_sum {κ : Type*} (s : Finset κ) (hW : IsOpen W)
    {c : κ → atlas ℂ X → ℂ → ℂ} {F : κ → X → ℝ} (h : ∀ k, IsRealPrimitive (c k) W (F k)) :
    IsRealPrimitive (∑ k ∈ s, c k) W fun y => ∑ k ∈ s, F k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRealPrimitive_zero hW
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ((h k).add ih).mono hW fun y hy => ⟨hy, hy⟩

/-- A form of a map is a closed real form. -/
theorem IsPhaseForm.mem_realClosedForms (h : IsPhaseForm u a) : a ∈ realClosedForms X :=
  ⟨h.1, fun x => by
    obtain ⟨W, F, hx, hF, -⟩ := h.2 x
    exact ⟨W, F, hx, hF⟩⟩

omit [RiemannSurface X] in
/-- The constant map `1` has the form `0`. -/
theorem isPhaseForm_one : IsPhaseForm (1 : C(X, Circle)) 0 :=
  ⟨fun _ _ _ => rfl, fun x =>
    ⟨univ, fun _ => 0, mem_univ x, isRealPrimitive_zero isOpen_univ, fun y _ => by simp⟩⟩

/-- Forms of products. -/
theorem IsPhaseForm.mul (hu : IsPhaseForm u a) (hv : IsPhaseForm v b) :
    IsPhaseForm (u * v) (a + b) := by
  refine ⟨fun e z hz => by simp [hu.1 e hz, hv.1 e hz], fun x => ?_⟩
  obtain ⟨W, F, hx, hF, hFu⟩ := hu.2 x
  obtain ⟨W', G, hx', hG, hGv⟩ := hv.2 x
  exact ⟨W ∩ W', _, ⟨hx, hx'⟩, hF.add hG, fun y hy => by
    rw [ContinuousMap.mul_apply, hFu y hy.1, hGv y hy.2, Circle.exp_add]⟩

/-- Forms of powers. -/
theorem IsPhaseForm.zpow (hu : IsPhaseForm u a) (n : ℤ) :
    IsPhaseForm (u ^ n) ((n : ℝ) • a) := by
  refine ⟨fun e z hz => by simp [hu.1 e hz], fun x => ?_⟩
  obtain ⟨W, F, hx, hF, hFu⟩ := hu.2 x
  exact ⟨W, _, hx, hF.const_smul n, fun y hy => by
    rw [ContinuousMap.zpow_apply, hFu y hy, Circle.exp_intCast_mul]⟩

/-- Forms of finite products. -/
theorem isPhaseForm_prod {κ : Type*} (s : Finset κ) {w : κ → C(X, Circle)}
    {c : κ → atlas ℂ X → ℂ → ℂ} (h : ∀ k, IsPhaseForm (w k) (c k)) :
    IsPhaseForm (∏ k ∈ s, w k) (∑ k ∈ s, c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPhaseForm_one
  | insert k s hk ih => simpa only [Finset.sum_insert hk, Finset.prod_insert hk] using (h k).mul ih

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Continuous logarithms of one map differ by a constant near each point. -/
theorem eventually_sub_eq_of_exp_eq {F G : X → ℝ} {x : X} (hF : ContinuousAt F x)
    (hG : ContinuousAt G x) (h : ∀ᶠ y in 𝓝 x, Circle.exp (F y) = Circle.exp (G y)) :
    ∀ᶠ y in 𝓝 x, F y - G y = F x - G x := by
  filter_upwards [h, (hF.sub hG).eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)] with y hy hlt
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (F y - G y) = Circle.exp (F x - G x) by
    rw [Circle.exp_sub, Circle.exp_sub, hy, h.self_of_nhds, div_self', div_self'])
  simp only [Real.dist_eq, Pi.sub_apply, hm, add_sub_cancel_left, abs_mul,
    abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  simp [hm, hm0]

/-- **A null map has an exact form.** -/
theorem IsPhaseForm.exists_eq_del_of_isNull (h : IsPhaseForm u a) (hu : IsNull u) :
    ∃ H : X → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧ a = del fun x => (H x : ℂ) := by
  obtain ⟨G, hG⟩ := hu
  choose W F hxW hF hFu using h.2
  have hloc : ∀ x, ∀ᶠ y in 𝓝 x, G y = F x y + (G x - F x x) := fun x => by
    have hW : W x ∈ 𝓝 x := (hF x).isOpen.mem_nhds (hxW x)
    filter_upwards [eventually_sub_eq_of_exp_eq G.continuous.continuousAt
      ((hF x).contMDiffOn.continuousOn.continuousAt hW)
      (by filter_upwards [hW] with y hy; rw [← hG, hFu x y hy])] with y hy
    linarith
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G := fun x =>
    (((hF x).contMDiffOn.contMDiffAt ((hF x).isOpen.mem_nhds (hxW x))).add
      contMDiffAt_const).congr_of_eventuallyEq (hloc x)
  refine ⟨G, hsm, eq_del h.mem_realClosedForms ⟨isOpen_univ, hsm.contMDiffOn, fun e z hz _ => ?_⟩⟩
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (hloc (e.1.symm z))
  rw [(hF _).eq_wirtinger e z hz (hxW _)]
  refine (wirtinger_chartReading_congr hz (c := G (e.1.symm z) - F (e.1.symm z) (e.1.symm z)) ?_
    (contDiffAt_chartReading (hF _).isOpen (hF _).contMDiffOn e.2 hz (hxW _)).2).symm
  filter_upwards [hVo.mem_nhds hxV] with y hy
  rw [hV hy]
  ring

/-- Real numbers are integral combinations of finitely many, through maps linear over `ℚ`. -/
theorem exists_integral_coordinates {S : Set ℝ} (hS : S.Finite) :
    ∃ (m : ℕ) (ψ : Fin m → ℝ →ₗ[ℚ] ℚ) (c : Fin m → ℝ),
      (∀ k, ∀ s ∈ S, ∃ n : ℤ, ψ k s = n) ∧ ∀ s ∈ S, s = ∑ k, (ψ k s : ℝ) * c k := by
  classical
  let V := Submodule.span ℚ S
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ hS
  let B := Module.finBasis ℚ V
  choose φ hφ using fun k => LinearMap.exists_extend (B.coord k)
  let D : ℕ := ∏ s ∈ hS.toFinset, ∏ k, (φ k s).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun k _ => (φ k s).den_nz)
  refine ⟨_, fun k => (D : ℚ) • φ k, fun k => (B k : ℝ) / (D : ℝ), fun k s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht⟩ : (φ k s).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun k => (φ k s).den) (Finset.mem_univ k)).trans
        (Finset.dvd_prod_of_mem (fun s => ∏ k, (φ k s).den) (hS.mem_toFinset.2 hs))
    refine ⟨t * (φ k s).num, ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, ht, Nat.cast_mul, mul_comm ((φ k s).den : ℚ), mul_assoc,
      Rat.den_mul_eq_num]
    push_cast
    ring
  · have hval : ∀ k, φ k s = B.repr ⟨s, Submodule.subset_span hs⟩ k := fun k =>
      LinearMap.congr_fun (hφ k) ⟨s, Submodule.subset_span hs⟩
    conv_lhs => rw [show s = ((⟨s, Submodule.subset_span hs⟩ : V) : ℝ) from rfl,
      ← B.sum_repr ⟨s, Submodule.subset_span hs⟩]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, hval, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast]
    field_simp [show (D : ℝ) ≠ 0 by exact_mod_cast hD]

variable [CompactSpace X]

/-- **Every class of maps to the circle has a map with a form.** -/
theorem exists_isPhaseForm_cls_eq (α : H1 X) :
    ∃ u b, cls u = α ∧ IsPhaseForm u b := by
  obtain ⟨w, rfl⟩ := cls_surjective α
  obtain ⟨f, hf, -⟩ := (continuous_subtype_val.comp w.continuous).exists_contMDiff_approx
    𝓘(ℝ, ℂ) ⊤ (ε := fun _ => (1 : ℝ) / 2) continuous_const fun _ => by norm_num
  have hq : ∀ x, (f x / (w x : ℂ)) ∈ Complex.slitPlane := fun x => by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖f x / (w x : ℂ) - 1‖ < 1 := by
      rw [div_sub_one (Circle.coe_ne_zero _), norm_div, Circle.norm_coe, div_one]
      have := hf x
      rw [dist_eq_norm] at this
      exact this.trans (by norm_num)
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith
  have hf0 : ∀ x, f x ≠ 0 := fun x h => by
    have := Complex.slitPlane_ne_zero (hq x)
    simp [h] at this
  have hwc : Continuous fun x => (w x : ℂ) := continuous_subtype_val.comp w.continuous
  let G : C(X, ℝ) := ⟨fun x => Complex.arg (f x / (w x : ℂ)),
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := fun x => f x / (w x : ℂ))
      (Complex.continuousAt_arg (hq x))
      (f.contMDiff.continuous.continuousAt.div hwc.continuousAt (Circle.coe_ne_zero _))⟩
  let E : C(X, Circle) := ⟨fun x => Circle.exp (G x), by fun_prop⟩
  let u : C(X, Circle) := w * E
  have hu : ∀ x, (u x : ℂ) = (‖f x‖⁻¹ : ℝ) • f x := fun x => by
    have h := Complex.norm_mul_exp_arg_mul_I (f x / (w x : ℂ))
    rw [norm_div, Circle.norm_coe, div_one] at h
    show (w x : ℂ) * (Circle.exp (G x) : ℂ) = _
    rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀
      (by simpa using hf0 x), mul_left_comm, show G x = Complex.arg (f x / (w x : ℂ)) from rfl, h,
      mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  have hcls : cls u = cls w := by
    have hE : IsNull E := ⟨G, fun _ => rfl⟩
    rw [show u = w * E from rfl, cls_mul, cls_eq_zero_iff.2 hE, add_zero]
  -- the local phases
  let W : X → Set X := fun x => {y | f y / f x ∈ Complex.slitPlane}
  let F : X → X → ℝ := fun x y => Complex.arg (f y / f x) + Complex.arg (f x)
  have hW : ∀ x, IsOpen (W x) := fun x =>
    Complex.isOpen_slitPlane.preimage (f.contMDiff.continuous.div_const _)
  have hxW : ∀ x, x ∈ W x := fun x => by simp [W, hf0 x]
  have hF : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (F x) (W x) := fun x y hy => by
    have h : ContDiffAt ℝ ∞ (fun t : ℂ => (Complex.log (t / f x)).im) (f y) :=
      Complex.imCLM.contDiff.contDiffAt.comp (f y)
        (((Complex.contDiffAt_log hy).comp (f y)
          (contDiffAt_id.div_const (f x))).restrict_scalars ℝ)
    refine ((((h.contMDiffAt).comp y f.contMDiff.contMDiffAt).add
      (contMDiffAt_const (c := Complex.arg (f x)))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)).contMDiffWithinAt
    simp [F, Complex.log_im]
  have hFu : ∀ x, ∀ y ∈ W x, u y = Circle.exp (F x y) := fun x y hy => by
    refine Subtype.ext ?_
    rw [hu, Circle.coe_exp, Complex.real_smul, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h1 := Complex.norm_mul_exp_arg_mul_I (f y / f x)
    have h2 := Complex.norm_mul_exp_arg_mul_I (f x)
    rw [norm_div, Complex.ofReal_div] at h1
    have hx : (‖f x‖ : ℂ) ≠ 0 := by simpa using hf0 x
    have hy : (‖f y‖ : ℂ) ≠ 0 := by simpa using hf0 y
    rw [Complex.ofReal_inv, eq_comm, eq_inv_mul_iff_mul_eq₀ hy]
    calc (‖f y‖ : ℂ) * (Complex.exp (Complex.arg (f y / f x) * Complex.I) *
          Complex.exp (Complex.arg (f x) * Complex.I))
        = ((‖f y‖ : ℂ) / ‖f x‖ * Complex.exp (Complex.arg (f y / f x) * Complex.I)) *
          (‖f x‖ * Complex.exp (Complex.arg (f x) * Complex.I)) := by field_simp
      _ = f y := by rw [h1, h2, div_mul_cancel₀ _ (hf0 x)]
  obtain ⟨b, hb, hbF⟩ := exists_realClosedForm_of_local W F hW (fun x => ⟨x, hxW x⟩) hF
    fun i j x hi hj => eventually_sub_eq_of_exp_eq
      ((hF i).continuousOn.continuousAt ((hW i).mem_nhds hi))
      ((hF j).continuousOn.continuousAt ((hW j).mem_nhds hj))
      (by filter_upwards [(hW i).mem_nhds hi, (hW j).mem_nhds hj] with y hy hy'
          rw [← hFu i y hy, ← hFu j y hy'])
  exact ⟨u, b, hcls, hb.1, fun x => ⟨W x, F x, hxW x, hbF x, hFu x⟩⟩

omit [RiemannSurface X] [CompactSpace X] in
/-- A product with a cut-off that vanishes where the factor is not smooth is smooth. -/
theorem contMDiffAt_mul_of_tsupport {ρ f : X → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {y : X}
    (hf : y ∈ tsupport ρ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f y) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun t => ρ t * f t) y := by
  by_cases hy : y ∈ tsupport ρ
  · exact hρ.contMDiffAt.mul (hf hy)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with t ht
    simp [ht]

/-- **Every closed real form is a real combination of forms of maps, up to an exact form.** -/
theorem exists_eq_sum_phaseForms (ha : a ∈ realClosedForms X) :
    ∃ (m : ℕ) (w : Fin m → C(X, Circle)) (c : Fin m → atlas ℂ X → ℂ → ℂ) (r : Fin m → ℝ)
      (H : X → ℝ), (∀ k, IsPhaseForm (w k) (c k)) ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧
        a = (∑ k, r k • c k) + del fun x => (H x : ℂ) := by
  classical
  choose W F hxW hF using ha.2
  choose K hK hxK hKW using fun x => exists_compact_subset (hF x).isOpen (hxW x)
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => interior (K x))
    fun x => isOpen_interior.mem_nhds (hxK x)
  let U : s → Set X := fun i => interior (K i)
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_interior
  have hUcov : ∀ y, ∃ i, y ∈ U i := fun y => by
    have := mem_univ y
    rw [← Set.top_eq_univ, ← hs] at this
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 this
    exact ⟨⟨x, hx⟩, hy⟩
  have hUK : ∀ i : s, U i ⊆ K i := fun i => interior_subset
  have hUW : ∀ i : s, U i ⊆ W i := fun i => (hUK i).trans (hKW i)
  -- the finitely many values of the cocycle
  let S : Set ℝ := ⋃ p : s × s, (fun y => F p.1 y - F p.2 y) '' (K p.1 ∩ K p.2)
  have hS : S.Finite := finite_iUnion fun p => by
    have : CompactSpace ↥(K p.1 ∩ K p.2 : Set X) := isCompact_iff_compactSpace.1
      ((hK p.1).inter (hK p.2))
    rw [image_eq_range]
    refine IsLocallyConstant.range_finite (IsLocallyConstant.iff_eventually_eq _ |>.2 fun y => ?_)
    exact continuous_subtype_val.continuousAt.eventually
      ((hF p.1).eventually_sub_eq (hF p.2) (hKW _ y.2.1) (hKW _ y.2.2))
  have hmemS : ∀ (i j : s) (y), y ∈ K i → y ∈ K j → F i y - F j y ∈ S := fun i j y hi hj =>
    mem_iUnion.2 ⟨(i, j), y, ⟨hi, hj⟩, rfl⟩
  obtain ⟨m, ψ, c, hint, hsum⟩ := exists_integral_coordinates hS
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ U hU
    fun y _ => mem_iUnion.2 (hUcov y)
  have hρsum : ∀ y, ∑ j, ρ j y = 1 := fun y => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ y)
  -- the integral cocycles as maps to the circle
  let G : Fin m → s → X → ℝ := fun k i y =>
    2 * Real.pi * ∑ j, ρ j y * (ψ k (F i y - F j y) : ℝ)
  have hGsm : ∀ k i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (G k i) (U i) := fun k i y hy => by
    refine (contMDiffAt_const.mul (ContMDiffAt.sum fun j _ => ?_)).contMDiffWithinAt
    refine contMDiffAt_mul_of_tsupport (ρ j).contMDiff fun hj => ?_
    refine (contMDiffAt_const (c := (ψ k (F i y - F j y) : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hF i).eventually_sub_eq (hF j) (hUW i hy) (hUW j (hρ j hj))] with t ht
    rw [ht]
  have hGdiff : ∀ k i l y, G k i y - G k l y = 2 * Real.pi * (ψ k (F i y - F l y) : ℝ) :=
    fun k i l y => by
      simp only [G, ← mul_sub, ← Finset.sum_sub_distrib]
      have h : ∀ j : s, (ψ k (F i y - F j y) : ℝ) - ψ k (F l y - F j y) = ψ k (F i y - F l y) :=
        fun j => by rw [← Rat.cast_sub, ← map_sub, sub_sub_sub_cancel_right]
      simp only [h, ← Finset.sum_mul, hρsum, one_mul]
  choose idx hidx using hUcov
  have hexp : ∀ k i, ∀ y ∈ U i, Circle.exp (G k (idx y) y) = Circle.exp (G k i y) :=
    fun k i y hy => by
      obtain ⟨n, hn⟩ := hint k _ (hmemS (idx y) i y (hUK _ (hidx y)) (hUK _ hy))
      refine Circle.exp_eq_exp.2 ⟨n, ?_⟩
      have := hGdiff k (idx y) i y
      rw [hn, Rat.cast_intCast] at this
      linarith
  let w : Fin m → C(X, Circle) := fun k => ⟨fun y => Circle.exp (G k (idx y) y),
    continuous_iff_continuousAt.2 fun x =>
      (Circle.exp.continuous.continuousAt.comp ((hGsm k (idx x)).continuousOn.continuousAt
        ((hU _).mem_nhds (hidx x)))).congr (by
          filter_upwards [(hU _).mem_nhds (hidx x)] with y hy
          exact (hexp k _ y hy).symm)⟩
  have hloc : ∀ k, ∃ b ∈ realClosedForms X, ∀ i, IsRealPrimitive b (U i) (G k i) := fun k =>
    exists_realClosedForm_of_local U (G k) hU (fun y => ⟨idx y, hidx y⟩) (hGsm k)
      fun i l x hi hl => by
        filter_upwards [(hF i).eventually_sub_eq (hF l) (hUW i hi) (hUW l hl)] with y hy
        rw [hGdiff, hGdiff, hy]
  choose b hb hbG using hloc
  let H : X → ℝ := fun y => ∑ j : s, ρ j y * F j y
  have hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H := fun y =>
    ContMDiffAt.sum fun j _ => contMDiffAt_mul_of_tsupport (ρ j).contMDiff fun hj =>
      (hF j).contMDiffOn.contMDiffAt ((hF j).isOpen.mem_nhds (hUW j (hρ j hj)))
  refine ⟨m, w, b, fun k => c k / (2 * Real.pi), H,
    fun k => ⟨(hb k).1, fun x => ⟨U (idx x), G k (idx x), hidx x, hbG k _, hexp k _⟩⟩, hH, ?_⟩
  funext e z
  by_cases hz : z ∈ e.1.target
  · set i := idx (e.1.symm z) with hi
    have hR := ((isRealPrimitive_sum Finset.univ (hU i) fun k =>
      (hbG k i).const_smul (c k / (2 * Real.pi))).add (isRealPrimitive_del hH)).mono (hU i)
        fun y hy => ⟨hy, mem_univ y⟩
    rw [hR.eq_wirtinger e z hz (hidx _), (hF i).eq_wirtinger e z hz (hUW i (hidx _))]
    refine (wirtinger_chartReading_congr hz (c := 0) ?_
      (contDiffAt_chartReading (hF i).isOpen (hF i).contMDiffOn e.2 hz (hUW i (hidx _))).2).symm
    filter_upwards [(hU i).mem_nhds (hidx _)] with y hy
    have hj : ∀ j : s, ρ j y * (∑ k, (ψ k (F i y - F j y) : ℝ) * c k) =
        ρ j y * (F i y - F j y) := fun j => by
      by_cases h0 : ρ j y = 0
      · simp [h0]
      · rw [← hsum _ (hmemS i j y (hUK i hy) (hUK j (hρ j (subset_tsupport _ h0))))]
    have hG : ∑ k, c k / (2 * Real.pi) * G k i y = F i y - H y := by
      calc ∑ k, c k / (2 * Real.pi) * G k i y
          = ∑ k, ∑ j : s, ρ j y * ((ψ k (F i y - F j y) : ℝ) * c k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [G, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp
        _ = ∑ j : s, ρ j y * (F i y - F j y) := by
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum, hj]
        _ = F i y - H y := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hρsum, one_mul, H]
    rw [hG]
    ring
  · simp [ha.1 e hz, (hb _).1 e hz, del, indicator_of_notMem hz]

end StableMappingClass.Moduli
