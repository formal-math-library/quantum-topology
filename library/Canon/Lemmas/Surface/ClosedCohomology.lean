/-
The first cohomology of a closed surface.
-/
import Canon.Lemmas.Surface.StandardCup
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The first cohomology of a closed surface

For a space `X` the group `Bruschlinsky.H1 X` of continuous maps to the circle modulo the maps with
a continuous logarithm is the first cohomology group with integer coefficients.  On a closed
orientable surface of genus `g` it is free of rank `2 g`: the standard surface carries `2 g`
functions without zeros that are a basis of all such functions modulo exponentials
(`ContinuousLog.isLogBasis_double`), and their directions are a basis of the maps to the circle.

## Main results

* `ContinuousLog.IsLogBasis.finite_and_finrank_H1`: the rank from a logarithmic basis.
* `Surface.IsOfType.finite_and_finrank_H1_of_closed`: the rank on a closed surface.
-/

open Module AlgebraicTopology Bruschlinsky

/-- **Logarithmic bases and maps to the circle.**  If the nowhere vanishing functions on a space
modulo exponentials have a basis, then the directions of its members are a basis of the maps to the
circle modulo the maps with a logarithm. -/
theorem ContinuousLog.IsLogBasis.finite_and_finrank_H1 {X : Type} {ι : Type*} [TopologicalSpace X]
    [Fintype ι] {V : ι → X → ℂ} (hV : ContinuousLog.IsLogBasis V) :
    Module.Finite ℤ (H1 X) ∧ finrank ℤ (H1 X) = Fintype.card ι := by
  obtain ⟨hc, h0, hgen, hind⟩ := hV
  let v (i : ι) : C(X, Circle) := circleDir (V i) (hc i) (h0 i)
  let p (n : ι → ℤ) : C(X, Circle) := ∏ i, v i ^ n i
  let l (n : ι → ℤ) (x : X) : ℝ := ∑ i, n i * Real.log ‖V i x‖
  have hl (n : ι → ℤ) : Continuous (l n) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((hc i).norm.log fun x => norm_ne_zero_iff.2 (h0 i x))
  -- a power product and the power product of the directions
  have key (n : ι → ℤ) (x : X) : ∏ i, V i x ^ n i = Complex.exp (l n x) * (p n x : ℂ) := by
    have h1 : (p n x : ℂ) = ∏ i, (V i x / ‖V i x‖) ^ n i := by
      rw [ContinuousMap.prod_apply]
      exact map_prod Circle.coeHom _ _
    rw [h1, Complex.ofReal_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h : (‖V i x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 i x))
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.exp_int_mul, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (h0 i x)), ← mul_zpow, mul_div_cancel₀ _ h]
  let f : (ι → ℤ) →ₗ[ℤ] H1 X := Fintype.linearCombination ℤ fun i => cls (v i)
  have hf (n : ι → ℤ) : f n = cls (p n) := by
    simp only [f, Fintype.linearCombination_apply, ← cls_zsmul]
    exact (map_sum (QuotientAddGroup.mk' _) (fun i => Additive.ofMul (v i ^ n i)) _).symm
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun n hn => by
    obtain ⟨F, hF⟩ := cls_eq_zero_iff.1 ((hf n).symm.trans hn)
    refine hind n ⟨fun x => l n x + F x * Complex.I, by fun_prop, fun x => ?_⟩
    rw [key, hF, Complex.exp_add, Circle.coe_exp]
  have hsurj : Function.Surjective f := fun a => by
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨n, φ, hφ, h⟩ := hgen (fun x => (u x : ℂ)) (by fun_prop) fun _ => Circle.coe_ne_zero _
    refine ⟨n, (hf n).trans (cls_eq_cls_iff.2 ⟨⟨fun x => -(φ x).im, by fun_prop⟩, fun x => ?_⟩)⟩
    have h1 := h x
    rw [key] at h1
    have h2 : l n x + (φ x).re = 0 := by
      have h3 := congrArg norm h1
      rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_exp,
        Complex.norm_exp, mul_one, ← Real.exp_add, eq_comm, Real.exp_eq_one_iff,
        Complex.ofReal_re] at h3
    refine Circle.ext ?_
    rw [ContinuousMap.div_apply, Circle.coe_div, div_eq_iff (Circle.coe_ne_zero _), h1,
      Circle.coe_exp, mul_right_comm, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    refine ((mul_eq_right₀ (Circle.coe_ne_zero _)).2 ?_).symm
    exact (congrArg Complex.exp (Complex.ext (by simpa using h2) (by simp))).trans Complex.exp_zero
  let e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, Module.finrank_pi]⟩

/-- **The first cohomology of a closed surface.**  On a closed orientable surface of genus `g` the
classes of maps to the circle form a finitely generated abelian group of rank `2 g`. -/
theorem Surface.IsOfType.finite_and_finrank_H1_of_closed {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) : Module.Finite ℤ (H1 S) ∧ finrank ℤ (H1 S) = 2 * g := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  obtain ⟨h, hr⟩ := ((ContinuousLog.isLogBasis_double (isHoleData_standard g)).comp_homeomorph
    (Homeomorph.refl (standard g))).finite_and_finrank_H1
  let f := pullbackEquiv (e.trans ((Homeomorph.setCongr (by simp)).trans
    (Homeomorph.Set.univ (standard g))))
  exact ⟨Module.Finite.equiv f, f.finrank_eq.symm.trans (hr.trans (by simp [two_mul]))⟩
