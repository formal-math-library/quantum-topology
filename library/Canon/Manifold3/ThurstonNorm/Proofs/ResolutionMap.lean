/-
The resolution of two sheets as a map to the circle.
-/
import Canon.Lemmas.CircleFibration.ForwardArc
import Canon.Lemmas.CircleFibration.StepSpeed
import Canon.Lemmas.CircleFibration.WindingClass

/-!
# The resolution of two sheets as a map to the circle

For maps `f` and `g` to the circle and weights `p`, `q` the product of the powers of their steps is
in the class of `g ^ p * f ^ q` and lifts to the height over the grid.  When the windows are narrow
it turns forward, along any field that turns `f` and `g` forward on their fibres over one, off the
fibre over `exp (π i (p + q))`.  So it is a product over every arc that misses this value.

## Main definitions

* `Manifold3.resolutionMap`

## Main results

* `Manifold3.exp_heightFn`, `Manifold3.windingNumber_resolutionMap`
* `Manifold3.exists_forall_angularSpeed_resolutionMap_pos`
-/

noncomputable section

open scoped Topology Manifold ContDiff Real
open Set Filter

namespace Manifold3

variable {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2)

section Algebra

variable {N : Type*} [TopologicalSpace N]

/-- The resolution of `p` copies of the sheet of `g` and `q` copies of that of `f`. -/
def resolutionMap (f g : C(N, Circle)) (p q : ℕ) : C(N, Circle) :=
  ((Circle.stepMap hw hw').comp g) ^ p * ((Circle.stepMap hw hw').comp f) ^ q

/-- The value of the resolution is the product of the powers of the steps. -/
theorem resolutionMap_apply (f g : C(N, Circle)) (p q : ℕ) (x : N) :
    resolutionMap hw hw' f g p q x =
      Circle.stepMap hw hw' (g x) ^ p * Circle.stepMap hw hw' (f x) ^ q :=
  rfl

/-- The height over the grid lifts the resolution. -/
theorem exp_heightFn {f g : C(N, Circle)} {X : Type*} [TopologicalSpace X] {cover : X → N}
    {τ : C(X, ℝ × ℝ)} (hτg : ∀ x, Circle.exp (2 * π * (τ x).1) = g (cover x))
    (hτf : ∀ x, Circle.exp (2 * π * (τ x).2) = f (cover x)) (p q : ℕ) (x : X) :
    Circle.exp (2 * π * Topology.Grid.heightFn τ hw hw' p q x) =
      resolutionMap hw hw' f g p q (cover x) := by
  show Circle.exp (2 * π * (p * Topology.Grid.step w (τ x).1 +
    q * Topology.Grid.step w (τ x).2)) = _
  rw [resolutionMap_apply, ← hτg, ← hτf, Circle.stepMap_exp, Circle.stepMap_exp, mul_add,
    Circle.exp_add, mul_left_comm, Circle.exp_natCast_mul, mul_left_comm _ (q : ℝ),
    Circle.exp_natCast_mul]

/-- The resolution is in the class of the product of the powers. -/
theorem windingNumber_resolutionMap {x₀ : N} {α β : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {f g : C(N, Circle)}
    (hf : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = α γ)
    (hg : ∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = β γ) (p q : ℕ)
    (γ : FundamentalGroup N x₀) :
    Circle.windingNumber (resolutionMap hw hw' f g p q x₀)
      (FundamentalGroup.map (resolutionMap hw hw' f g p q) x₀ γ) = (β ^ p * α ^ q) γ := by
  have hpow : ∀ (k : ℕ) (h : C(N, Circle)),
      Circle.windingNumber ((((Circle.stepMap hw hw').comp h) ^ k) x₀)
        (FundamentalGroup.map (((Circle.stepMap hw hw').comp h) ^ k) x₀ γ) =
      Circle.windingNumber (h x₀) (FundamentalGroup.map h x₀ γ) ^ k := fun k h => by
    rw [← zpow_natCast (Circle.windingNumber (h x₀) _),
      ← Circle.windingNumber_eq_of_homotopic_maps (Circle.homotopic_stepMap_comp hw hw' h) γ,
      ← Circle.windingNumber_zpow_apply]
    exact Circle.windingNumber_eq_of_homotopic_maps (by rw [zpow_natCast]) γ
  rw [show Circle.windingNumber (resolutionMap hw hw' f g p q x₀)
      (FundamentalGroup.map (resolutionMap hw hw' f g p q) x₀ γ) = _ from
    Circle.windingNumber_mul_apply _ _ γ, hpow, hpow, hg, hf]
  rfl

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The resolution of smooth maps is smooth. -/
theorem contMDiff_resolutionMap {f g : C(M, Circle)}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (p q : ℕ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (resolutionMap hw hw' f g p q y : ℂ) :=
  Circle.contMDiff_mul (Circle.contMDiff_pow (Circle.contMDiff_stepMap_comp hw hw' hg) p)
    (Circle.contMDiff_pow (Circle.contMDiff_stepMap_comp hw hw' hf) q)

/-- The speed of the resolution. -/
theorem angularSpeed_resolutionMap {f g : C(M, Circle)}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (p q : ℕ) (x : M) (X : E) :
    Circle.angularSpeed I (resolutionMap hw hw' f g p q) x X =
      p * (deriv (Topology.Grid.step w) (Complex.arg (g x) / (2 * π)) *
          Circle.angularSpeed I g x X) +
        q * (deriv (Topology.Grid.step w) (Complex.arg (f x) / (2 * π)) *
          Circle.angularSpeed I f x X) := by
  have hg1 := (Circle.contMDiff_stepMap_comp hw hw' hg).of_le (m := 1) (by simp)
  have hf1 := (Circle.contMDiff_stepMap_comp hw hw' hf).of_le (m := 1) (by simp)
  show Circle.angularSpeed I (fun y => Circle.stepMap hw hw' (g y) ^ p *
    Circle.stepMap hw hw' (f y) ^ q) x X = _
  rw [Circle.angularSpeed_mul (Circle.contMDiff_pow hg1 p) (Circle.contMDiff_pow hf1 q),
    Circle.angularSpeed_pow hg1, Circle.angularSpeed_pow hf1,
    Circle.angularSpeed_stepMap_comp hw hw' (hg.of_le (by simp)),
    Circle.angularSpeed_stepMap_comp hw hw' (hf.of_le (by simp))]

omit hw hw'

/-- A field that turns a map forward on its fibre over one does so wherever the turn of the map is
small. -/
private theorem exists_forall_angularSpeed_pos [IsManifold I ∞ M] [CompactSpace M]
    {g : C(M, Circle)} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hgv : ∀ x, g x = 1 → 0 < Circle.angularSpeed I g x (v x)) :
    ∃ δ > (0 : ℝ), ∀ x, |Complex.arg (g x) / (2 * π)| < δ →
      0 < Circle.angularSpeed I g x (v x) := by
  have hK : IsClosed (g '' {x | Circle.angularSpeed I g x (v x) ≤ 0}) :=
    ((isClosed_le (Circle.contMDiff_angularSpeed hg hv).continuous continuous_const).isCompact.image
      g.continuous).isClosed
  have h1 : (1 : Circle) ∉ g '' {x | Circle.angularSpeed I g x (v x) ≤ 0} :=
    fun ⟨x, hx, hx1⟩ => (hgv x hx1).not_ge hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 <|
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).continuousAt (x := (0 : ℝ))
      |>.preimage_mem_nhds (show _ ∈ 𝓝 (Circle.exp (2 * π * 0)) from by
        rw [mul_zero, Circle.exp_zero]; exact hK.isOpen_compl.mem_nhds h1)
  refine ⟨δ, hδ, fun x hx => not_le.1 fun hle => hball (mem_ball_zero_iff.2 hx) ⟨x, hle, ?_⟩⟩
  show g x = Circle.exp (2 * π * (Complex.arg (g x) / (2 * π)))
  rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- **The resolution turns forward off one fibre.**  If a field turns two maps forward on their
fibres over one and the windows are narrow, the field turns every resolution of the two forward at
all points where it is not `exp (π i (p + q))`. -/
theorem exists_forall_angularSpeed_resolutionMap_pos [IsManifold I ∞ M] [CompactSpace M]
    {f g : C(M, Circle)} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hfv : ∀ x, f x = 1 → 0 < Circle.angularSpeed I f x (v x))
    (hgv : ∀ x, g x = 1 → 0 < Circle.angularSpeed I g x (v x)) :
    ∃ δ > (0 : ℝ), ∀ {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2), w ≤ δ → ∀ {p q : ℕ}, 0 < p → 0 < q →
      ∀ x, resolutionMap hw hw' f g p q x ≠ Circle.exp (2 * π * (((p : ℝ) + q) / 2)) →
        0 < Circle.angularSpeed I (resolutionMap hw hw' f g p q) x (v x) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_forall_angularSpeed_pos hf hv hfv
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_forall_angularSpeed_pos hg hv hgv
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {w} hw hw' hwδ {p q} hp hq x hx => ?_⟩
  refine (angularSpeed_resolutionMap hw hw' hf hg p q x _).symm ▸ ?_
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases Circle.window_or_stepMap_eq hw hw' (g x) with ⟨hgw, hgd⟩ | ⟨hgd, hge⟩ <;>
    rcases Circle.window_or_stepMap_eq hw hw' (f x) with ⟨hfw, hfd⟩ | ⟨hfd, hfe⟩
  · exact add_pos (mul_pos hp' (mul_pos hgd (h2 x (hgw.trans_le (hwδ.trans (min_le_right _ _))))))
      (mul_pos hq' (mul_pos hfd (h1 x (hfw.trans_le (hwδ.trans (min_le_left _ _))))))
  · rw [hfd, zero_mul, mul_zero, add_zero]
    exact mul_pos hp' (mul_pos hgd (h2 x (hgw.trans_le (hwδ.trans (min_le_right _ _)))))
  · rw [hgd, zero_mul, mul_zero, zero_add]
    exact mul_pos hq' (mul_pos hfd (h1 x (hfw.trans_le (hwδ.trans (min_le_left _ _)))))
  · refine absurd ?_ hx
    rw [resolutionMap_apply, hge, hfe, ← pow_add, ← Circle.exp_natCast_mul]
    congr 1
    push_cast
    ring

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {f g : C(N, Circle)} {p q : ℕ} (hw : 0 < w) (hw' : w < 1 / 2)
  (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
  (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
  {v : (x : N) → TangentSpace (𝓡∂ 3) x}
  (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
  (hpos : ∀ x, resolutionMap hw hw' f g p q x ≠ Circle.exp (2 * π * (((p : ℝ) + q) / 2)) →
    0 < Circle.angularSpeed (𝓡∂ 3) (resolutionMap hw hw' f g p q) x (v x))
include hf hg htan hpos

/-- The resolution is a product over every closed arc that misses the exceptional value. -/
theorem exists_homeomorph_prod_resolutionMap
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    {a b : ℝ} (hab : a ≤ b) (hb : b < a + 1)
    (harc : ∀ t ∈ Icc a b, ∀ n : ℤ, t ≠ ((p : ℝ) + q) / 2 + n) :
    ∃ h : ↥(resolutionMap hw hw' f g p q ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) ≃ₜ
        ↥((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ×
          ↥(resolutionMap hw hw' f g p q ⁻¹' {Circle.exp (2 * π * a)}),
      ∀ x, ((h x).1 : Circle) = resolutionMap hw hw' f g p q x :=
  Circle.exists_homeomorph_prod_of_forward_arc (contMDiff_resolutionMap hw hw' hf hg p q) hv htan
    hab hb fun x ⟨t, ht, htx⟩ => hpos x fun h =>
      let ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1 (h.symm.trans htx.symm)
      harc t ht n hn

end Manifold3
