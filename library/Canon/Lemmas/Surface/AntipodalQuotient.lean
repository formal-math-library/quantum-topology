/-
The quotient of a sphere by the antipodal map: covering, fundamental group, logarithms.
-/
import Canon.Lemmas.Surface.PlanarPoint
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Quotients of a sphere by the antipodal map

Let `q` be a quotient map from the unit sphere of a real normed space `E` onto a space `Y` whose
fibres are the pairs `{x, -x}`: then `Y` is a real projective space.

* `Surface.isQuotientCoveringMap_of_antipodal`: `q` is the quotient covering map of the action of
  the group `{1, -1}`, the unit sphere of `ℝ`, on the sphere.
* `Surface.not_simplyConnectedSpace_of_antipodal`: if the sphere is simply connected, `Y` is
  not.
* `Surface.exists_log_of_antipodal`: if the sphere is connected and every continuous complex
  function without zeros on it is an exponential, the same holds on `Y`.
* `Surface.isPlanarAt_of_antipodal`: if the sphere is planar at every point, so is `Y`.
-/

open Topology Set

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] {Y : Type*} [TopologicalSpace Y]
  {q : Metric.sphere (0 : E) 1 → Y}

/-- A point of the unit sphere of `ℝ` is `1` or `-1`. -/
theorem coe_unitSphere_real (c : Metric.sphere (0 : ℝ) 1) : (c : ℝ) = 1 ∨ (c : ℝ) = -1 := by
  have h : ‖(c : ℝ)‖ = 1 := mem_sphere_zero_iff_norm.1 c.2
  rw [Real.norm_eq_abs] at h
  exact (abs_eq zero_le_one).1 h

/-- A quotient map of the unit sphere whose fibres are the pairs of antipodal points is the
quotient covering map of the action of `{1, -1}` on the sphere. -/
theorem isQuotientCoveringMap_of_antipodal [NormedSpace ℝ E] (hq : IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) :
    IsQuotientCoveringMap q (Metric.sphere (0 : ℝ) 1) := by
  refine ⟨hq, inferInstance, ?_, ?_⟩
  · intro e₁ e₂
    constructor
    · intro h
      rcases (hfib e₂ e₁).1 h.symm with h1 | h1
      · refine ⟨1, ?_⟩
        change (1 : Metric.sphere (0 : ℝ) 1) • e₂ = e₁
        rw [one_smul, h1]
      · refine ⟨⟨-1, by simp⟩, ?_⟩
        rw [h1]
        apply Subtype.ext
        change (-1 : ℝ) • (e₂ : E) = -(e₂ : E)
        rw [neg_one_smul]
    · rintro ⟨c, rfl⟩
      refine ((hfib e₂ (c • e₂)).2 ?_).symm
      rcases coe_unitSphere_real c with hc | hc
      · left
        apply Subtype.ext
        change (c : ℝ) • (e₂ : E) = e₂
        rw [hc, one_smul]
      · right
        apply Subtype.ext
        change (c : ℝ) • (e₂ : E) = -(e₂ : E)
        rw [hc, neg_one_smul]
  · intro e
    refine ⟨Metric.ball e 1, Metric.ball_mem_nhds e one_pos, fun c hc => ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hc
    rcases coe_unitSphere_real c with h1 | h1
    · exact Subtype.ext h1
    · exfalso
      have hy1 : ‖(y : E) - e‖ < 1 := by
        have := Metric.mem_ball.1 hy
        rwa [Subtype.dist_eq, dist_eq_norm] at this
      have hy2 : ‖-(y : E) - e‖ < 1 := by
        have := Metric.mem_ball.1 hy'
        rw [Subtype.dist_eq, dist_eq_norm] at this
        have hcoe : ((c • y : Metric.sphere (0 : E) 1) : E) = -(y : E) := by
          change (c : ℝ) • (y : E) = -(y : E)
          rw [h1, neg_one_smul]
        rwa [hcoe] at this
      have he : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.1 e.2
      have h2 : ‖(2 : ℝ) • (e : E)‖ ≤ ‖(y : E) - e‖ + ‖-(y : E) - e‖ := by
        have : (2 : ℝ) • (e : E) = -(((y : E) - e) + (-(y : E) - e)) := by
          rw [two_smul]
          abel
        rw [this, norm_neg]
        exact norm_add_le _ _
      rw [norm_smul, he] at h2
      norm_num at h2
      linarith

/-- The quotient of a simply connected sphere by the antipodal map is not simply connected: its
fundamental group has two elements. -/
theorem not_simplyConnectedSpace_of_antipodal [NormedSpace ℝ E]
    [SimplyConnectedSpace (Metric.sphere (0 : E) 1)]
    (hq : IsQuotientMap q) (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) :
    ¬ SimplyConnectedSpace Y := by
  intro hY
  have hcov := isQuotientCoveringMap_of_antipodal hq hfib
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : E) 1) := inferInstance
  let φ := hcov.fundamentalGroupEquiv (x := q x) ⟨x, rfl⟩
  have hsub : Subsingleton (FundamentalGroup Y (q x)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (SimplyConnectedSpace.paths_homotopic a b)
  have h1 : φ.symm (MulOpposite.op ⟨-1, by simp⟩) = φ.symm (MulOpposite.op 1) :=
    Subsingleton.elim _ _
  have h2 := MulOpposite.op_injective (φ.symm.injective h1)
  have h3 : (-1 : ℝ) = 1 := congrArg Subtype.val h2
  norm_num at h3

/-- If the sphere is connected and every continuous complex function without zeros on it is the
exponential of a continuous function, then the same holds on its quotient by the antipodal
map. -/
theorem exists_log_of_antipodal [PreconnectedSpace (Metric.sphere (0 : E) 1)]
    (hq : IsQuotientMap q) (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x)
    (hlog : ∀ F : Metric.sphere (0 : E) 1 → ℂ, Continuous F → (∀ x, F x ≠ 0) →
      ∃ φ : Metric.sphere (0 : E) 1 → ℂ, Continuous φ ∧ ∀ x, F x = Complex.exp (φ x))
    (f : Y → ℂ) (hf : Continuous f) (h0 : ∀ y, f y ≠ 0) :
    ∃ φ : Y → ℂ, Continuous φ ∧ ∀ y, f y = Complex.exp (φ y) := by
  obtain ⟨φ, hφ, hφf⟩ := hlog (f ∘ q) (hf.comp hq.continuous) (fun x => h0 (q x))
  have hneg : ∀ x, q (-x) = q x := fun x => ((hfib x (-x)).2 (Or.inr rfl)).symm
  -- the difference of the logarithm at antipodal points is an integer multiple of `2 π i`
  have hint : ∀ x, ∃ m : ℤ, φ (-x) = φ x + m * (2 * Real.pi * Complex.I) := by
    intro x
    have h1 : Complex.exp (φ (-x)) = Complex.exp (φ x) := by
      rw [← hφf, ← hφf, Function.comp_apply, Function.comp_apply, hneg]
    exact Complex.exp_eq_exp_iff_exists_int.1 h1
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hhc : Continuous fun x : Metric.sphere (0 : E) 1 =>
      ((φ (-x) - φ x) / (2 * Real.pi * Complex.I)).re :=
    Complex.continuous_re.comp (((hφ.comp continuous_neg).sub hφ).div_const _)
  have hval : ∀ x, ∀ m : ℤ, φ (-x) = φ x + m * (2 * Real.pi * Complex.I) →
      ((φ (-x) - φ x) / (2 * Real.pi * Complex.I)).re = m := by
    intro x m hm
    rw [hm, add_sub_cancel_left, mul_div_assoc, div_self hpi, mul_one]
    simp
  have hzero : ∀ x, ((φ (-x) - φ x) / (2 * Real.pi * Complex.I)).re = 0 := by
    intro x₀
    obtain ⟨m, hm⟩ := hint x₀
    have hm' : φ (- -x₀) = φ (-x₀) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [neg_neg, hm]
      push_cast
      ring
    have h1 := hval x₀ m hm
    have h2 := hval (-x₀) (-m) hm'
    by_contra hne
    rw [h1] at hne
    have hm0 : m ≠ 0 := fun h => hne (by rw [h]; simp)
    have hhalf : (1 / 2 : ℝ) ∈ range fun x : Metric.sphere (0 : E) 1 =>
        ((φ (-x) - φ x) / (2 * Real.pi * Complex.I)).re := by
      rcases lt_or_gt_of_ne hm0 with hneg' | hpos
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg'
        refine intermediate_value_univ x₀ (-x₀) hhc ⟨?_, ?_⟩
        · rw [h1]
          linarith
        · rw [h2]
          push_cast
          linarith
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
        refine intermediate_value_univ (-x₀) x₀ hhc ⟨?_, ?_⟩
        · rw [h2]
          push_cast
          linarith
        · rw [h1]
          linarith
    obtain ⟨z, hz⟩ := hhalf
    obtain ⟨k, hk⟩ := hint z
    have hz' : ((φ (-z) - φ z) / (2 * Real.pi * Complex.I)).re = 1 / 2 := hz
    rw [hval z k hk] at hz'
    have h3 : (2 : ℝ) * k = 1 := by linarith
    have h4 : (2 : ℤ) * k = 1 := by exact_mod_cast h3
    omega
  have heven : ∀ x, φ (-x) = φ x := by
    intro x
    obtain ⟨m, hm⟩ := hint x
    have h1 := hval x m hm
    rw [hzero x] at h1
    have hm0 : m = 0 := by exact_mod_cast h1.symm
    rw [hm, hm0]
    simp
  have hfac : ∀ a b, q a = q b → φ a = φ b := by
    intro a b hab
    rcases (hfib a b).1 hab with h | h
    · rw [h]
    · rw [h, heven]
  have hcomp : (fun y => φ (Function.surjInv hq.surjective y)) ∘ q = φ := by
    funext x
    exact hfac _ _ (Function.surjInv_eq hq.surjective (q x))
  refine ⟨fun y => φ (Function.surjInv hq.surjective y), ?_, fun y => ?_⟩
  · rw [hq.continuous_iff, hcomp]
    exact hφ
  · have h1 := hφf (Function.surjInv hq.surjective y)
    rwa [Function.comp_apply, Function.surjInv_eq hq.surjective y] at h1

/-- A partial homeomorphism maps planar points of its source to planar points. -/
theorem IsPlanarAt.map_openPartialHomeomorph {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) (h : IsPlanarAt x) :
    IsPlanarAt (e x) := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨e.symm.trans ψ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  refine ⟨e.map_source hx, ?_⟩
  change e.symm (e x) ∈ ψ.source
  rw [e.left_inv hx]
  exact hψ

/-- If the sphere is planar at every point, so is its quotient by the antipodal map. -/
theorem isPlanarAt_of_antipodal [NormedSpace ℝ E] (hq : IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x)
    (hE : ∀ x : Metric.sphere (0 : E) 1, IsPlanarAt x) (y : Y) : IsPlanarAt y := by
  obtain ⟨x, rfl⟩ := hq.surjective y
  obtain ⟨e, hxe, he⟩ :=
    (isQuotientCoveringMap_of_antipodal hq hfib).isCoveringMap.isLocalHomeomorph x
  rw [he]
  exact (hE x).map_openPartialHomeomorph e hxe

end Surface
