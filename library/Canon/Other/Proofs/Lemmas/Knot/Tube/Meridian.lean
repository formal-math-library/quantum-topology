import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport
import Canon.Other.Proofs.Skein.LocalizedSkeinModule
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Small loops about a knot are powers of the meridian

A closed curve in the punctured tube about a knot that misses one meridian disc is freely
homotopic to a power of the meridian of the tube, so every value invariant under conjugation
sees it as that power.
-/

noncomputable section

open Set Canon.Skein
open scoped Manifold ContDiff

namespace Canon

namespace Knot.IsSmoothTube

variable {K : Knot} {f : Circle × ℂ → SphereThree}

/-- A point of the tube off its core is off the knot. -/
theorem mem_sphereComplement (hf : K.IsSmoothTube f) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    f p ∈ K.sphereComplement := fun h => by
  obtain ⟨z, hz⟩ := hf.2.2.2.symm ▸ h
  exact hp (congrArg Prod.snd (hf.1.injective hz)).symm

/-- The meridian `t ↦ f (1, exp (2πit) / 2)` of a tube. -/
def meridianCurve (hf : K.IsSmoothTube f) : C(ℝ, K.sphereComplement) :=
  ⟨fun t => ⟨f (1, (1 / 2 : ℝ) * (Circle.exp (2 * Real.pi * t) : ℂ)),
      hf.mem_sphereComplement (by simp)⟩,
    (hf.1.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The meridian curve has period one. -/
theorem periodic_meridianCurve (hf : K.IsSmoothTube f) :
    Function.Periodic hf.meridianCurve 1 := fun t => by
  have h : Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t) := by
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  simp only [meridianCurve, ContinuousMap.coe_mk, h]

variable {x₀ : K.sphereComplement} [PathConnectedSpace K.sphereComplement] {G V : Type*} [Group G]

/-- The transport along `d` periods of a curve of period one is the power of that along one. -/
theorem _root_.Canon.Skein.transport_zero_intCast {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] {x₀ : M} {ρ : FundamentalGroup M x₀ →* G} {c : C(ℝ, M)}
    (hc : Function.Periodic c 1) (d : ℤ) :
    transport ρ c 0 d = transport ρ c 0 1 ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have h := transport_add_one (ρ := ρ) hc 0 (n : ℝ)
    rw [zero_add] at h
    push_cast at ih ⊢
    rw [← transport_mul c 0 1, h, add_comm (n : ℤ) 1, zpow_one_add, ih]
  | pred n ih =>
    have h := transport_add_one (ρ := ρ) hc 0 ((-n - 1 : ℤ) : ℝ)
    push_cast at ih h ⊢
    rw [zero_add, sub_add_cancel] at h
    rw [← h, sub_eq_neg_add, zpow_add, ← ih, zpow_neg_one, transport_inv, ← transport_mul c 1 0]

/-- A closed curve in the punctured tube off one meridian disc has, for every loop invariant, the
value of some power of the meridian, the power depending on the curve alone. -/
theorem exists_loopValue_eq_zpow (hf : K.IsSmoothTube f) {c : C(ℝ, K.sphereComplement)}
    (hc : Function.Periodic c 1) {z₀ : Circle} (hz : ∀ t, ∃ p : Circle × ℂ,
      f p = (c t : SphereThree) ∧ p.1 ≠ z₀) :
    ∃ a : ℤ, ∀ {G V : Type*} [Group G] (ρ : FundamentalGroup K.sphereComplement x₀ →* G)
      {τ : G → V}, IsLoopInvariant τ →
        loopValue ρ τ c = τ (transport ρ hf.meridianCurve 0 1 ^ a) := by
  choose q hq hne using hz
  have hqc : Continuous q := hf.1.isEmbedding.continuous_iff.2
    (by rw [show f ∘ q = fun t => (c t : SphereThree) from funext hq]; fun_prop)
  have hq0 : ∀ t, (q t).2 ≠ 0 := fun t h0 => (c t).2 (hf.2.2.2 ▸ ⟨(q t).1, by
    rw [← hq t, ← Prod.mk.eta (p := q t), h0]⟩)
  have hper : ∀ t, q (t + 1) = q t := fun t => hf.1.injective (by rw [hq, hq, hc t])
  -- an angle for the coordinate along the knot
  let φ : ℝ → ℝ := fun t => Complex.arg (-((q t).1 * z₀⁻¹ : Circle)) +
    Complex.arg (-(z₀ : ℂ))
  have hslit : ∀ t, -(((q t).1 * z₀⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff_arg, neg_ne_zero]
    refine ⟨fun h => hne t ?_, Circle.coe_ne_zero _⟩
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.1 h
    have h1 : ((q t).1 * z₀⁻¹ : Circle) = 1 := by
      generalize ((q t).1 * z₀⁻¹ : Circle) = u at hre him
      rw [Complex.neg_re, neg_lt_zero] at hre
      rw [Complex.neg_im, neg_eq_zero] at him
      have hn := Circle.normSq_coe u
      rw [Complex.normSq_apply, him] at hn
      exact Circle.ext (Complex.ext (by simp; nlinarith) (by simpa using him))
    exact mul_inv_eq_one.1 h1
  have hφc : Continuous φ := by
    refine (continuous_iff_continuousAt.2 fun t => ?_).add continuous_const
    refine ContinuousAt.comp (f := fun t => -(((q t).1 * z₀⁻¹ : Circle) : ℂ))
      (Complex.continuousAt_arg (hslit t)) ?_
    exact ((continuous_subtype_val.comp ((hqc.fst).mul continuous_const)).neg).continuousAt
  have hφ : ∀ t, Circle.exp (φ t) = (q t).1 := fun t => by
    refine Circle.ext ?_
    have e : ∀ w : ℂ, ‖w‖ = 1 → ((Circle.exp (Complex.arg w) : Circle) : ℂ) = w := fun w hw => by
      rw [Circle.coe_exp]; simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
    rw [Circle.exp_add, Circle.coe_mul, e _ (by rw [norm_neg]; exact Circle.norm_coe _),
      e _ (by rw [norm_neg]; exact Circle.norm_coe _)]
    simp
  -- an angle for the coordinate across it
  have hw : ∀ t, (‖(q t).2‖ : ℂ)⁻¹ * (q t).2 ∈ Submonoid.unitSphere ℂ := fun t => by
    simp [Submonoid.unitSphere, hq0 t]
  let w : C(ℝ, Circle) :=
    ⟨fun t => ⟨(‖(q t).2‖ : ℂ)⁻¹ * (q t).2, hw t⟩,
      (((Complex.continuous_ofReal.comp hqc.snd.norm).inv₀ fun t => by simpa using hq0 t).mul
        hqc.snd).subtype_mk hw⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts w 0
    (Complex.arg (w 0)) (Circle.exp_arg _)
  have hθ' : ∀ t, Circle.exp (θ t) = w t := fun t => congr_fun hθ t
  have hint : ∀ t, ∃ m : ℤ, (θ (t + 1) - θ t) / (2 * Real.pi) = m := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθ' (t + 1)).trans
      ((Subtype.ext (show (‖(q (t + 1)).2‖ : ℂ)⁻¹ * (q (t + 1)).2 = (‖(q t).2‖ : ℂ)⁻¹ * (q t).2 by
        rw [hper])).trans (hθ' t).symm))
    exact ⟨m, by rw [hm]; field_simp; ring⟩
  choose m hm using hint
  have hconst : ∀ t, m t = m 0 := by
    have hmc : Continuous m := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
      (by rw [show ((fun n : ℤ => (n : ℝ)) ∘ m) = fun t => (θ (t + 1) - θ t) / (2 * Real.pi) from
        funext fun t => (hm t).symm]; fun_prop)
    exact fun t => PreconnectedSpace.constant inferInstance hmc
  refine ⟨m 0, fun {G V} _ ρ {τ} hτ => ?_⟩
  -- the homotopy in the coordinates of the tube
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hσ : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpos : ∀ s t, 0 < (1 - σ s) * ‖(q t).2‖ + σ s / 2 := fun s t => by
    have := hσ s
    have := norm_pos_iff.2 (hq0 t)
    rcases eq_or_lt_of_le (hσ s).1 with h | h <;> nlinarith
  let F : C(ℝ × ℝ, K.sphereComplement) :=
    ⟨fun x => ⟨f (Circle.exp ((1 - σ x.1) * φ x.2),
      (((1 - σ x.1) * ‖(q x.2).2‖ + σ x.1 / 2 : ℝ) : ℂ) *
        (Circle.exp ((1 - σ x.1) * θ x.2 + σ x.1 * (2 * Real.pi * (m 0 * x.2))) : ℂ)),
      hf.mem_sphereComplement (mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos x.1 x.2).ne')
        (Circle.coe_ne_zero _))⟩,
      (hf.1.continuous.comp (by fun_prop)).subtype_mk _⟩
  let u : C(ℝ, ℝ) := ⟨fun t => m 0 * t, by fun_prop⟩
  rw [hτ.loopValue_eq_of_homotopy F (c := c) (c' := hf.meridianCurve.comp u)
    (fun s t => ?_) (fun t => ?_) (fun t => ?_)]
  · rw [loopValue, transport_comp]
    simp [u, transport_zero_intCast hf.periodic_meridianCurve]
  · refine Subtype.ext ?_
    show f _ = f _
    have hφp : φ (t + 1) = φ t := by simp [φ, hper]
    have hθp : θ (t + 1) = θ t + 2 * Real.pi * m 0 := by
      have := hm t
      rw [hconst] at this
      field_simp at this
      linarith
    rw [hper, hφp, hθp, show (1 - σ s) * (θ t + 2 * Real.pi * m 0) +
        σ s * (2 * Real.pi * (m 0 * (t + 1))) =
      (1 - σ s) * θ t + σ s * (2 * Real.pi * (m 0 * t)) + m 0 * (2 * Real.pi) by ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · refine Subtype.ext ?_
    show _ = f (Circle.exp ((1 - σ 0) * φ t), (((1 - σ 0) * ‖(q t).2‖ + σ 0 / 2 : ℝ) : ℂ) *
      (Circle.exp ((1 - σ 0) * θ t + σ 0 * (2 * Real.pi * (m 0 * t))) : ℂ))
    have e : σ 0 = 0 := by simp [σ]
    rw [← hq, e, sub_zero, one_mul, one_mul, one_mul, zero_div, add_zero, zero_mul, add_zero, hφ,
      hθ']
    refine congrArg f (Prod.ext rfl ?_)
    show (q t).2 = (‖(q t).2‖ : ℂ) * ((‖(q t).2‖ : ℂ)⁻¹ * (q t).2)
    rw [mul_inv_cancel_left₀ (by simpa using hq0 t)]
  · refine Subtype.ext ?_
    have e : σ 1 = 1 := by simp [σ]
    show f _ = f _
    simp [u, e]

end Knot.IsSmoothTube

end Canon

end
