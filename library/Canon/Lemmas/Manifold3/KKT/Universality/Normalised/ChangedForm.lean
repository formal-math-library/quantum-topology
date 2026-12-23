/-
The two-form of a changed set of members on the pairs of points off their cores.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.CrossWedge

/-!
# The changed form

Let pairs of one-forms `φ a`, `ψ a` be given with signs `s a` and a symmetric matrix `k`.  To a
two-form `η` on pairs of points the changed form adds
`-∑ s a (φ a ∧ ψ a + ψ a ∧ φ a) + ∑ s a s b k a b φ a ∧ φ b`, the first factor at the first
point.  It is antisymmetric, smooth and closed where `η` and the one-forms are.

With the first point on a solid torus on which every one-form is a combination of the angular form
of the meridian and that of the core, and on which `η` is the latter wedge a one-form `γ` plus a
form `b` of the second point, the changed form is `b` plus the meridian form wedge the form
`tubeRest` of the meridian coefficients, provided `tubeRest` of the core coefficients cancels
`γ`.  This happens on the solid tori of a leaf and of a node.

## Main definitions and results

* `Manifold.changedForm`, `Manifold.changedForm_swap`, `Manifold.isSmoothFormOn_changedForm`,
  `Manifold.extDeriv_changedForm`.
* `Manifold.HasTubeValues`, `Manifold.tubeRest`, `Manifold.changedForm_tube_apply`.
* `Manifold.tubeRest_leaf_core`, `Manifold.tubeRest_node_core`: the cancellations.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : Type*} [Fintype A]

/-- The changed form. -/
def changedForm (η : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ) (s : A → ℝ)
    (k : A → A → ℝ) (φ ψ : A → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ :=
  η - ∑ a, s a • (crossWedge (φ a) (ψ a) + crossWedge (ψ a) (φ a)) +
    ∑ a, ∑ b, (s a * s b * k a b) • crossWedge (φ a) (φ b)

variable {η η' : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ} {s : A → ℝ}
  {k : A → A → ℝ} {φ ψ : A → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The values of the changed form. -/
theorem changedForm_apply (p : M × M) (v : Fin 2 → TangentSpace (I.prod I) p) :
    changedForm η s k φ ψ p v = η p v -
      (∑ a, s a * (crossWedge (φ a) (ψ a) p v + crossWedge (ψ a) (φ a) p v)) +
        ∑ a, ∑ b, s a * s b * k a b * crossWedge (φ a) (φ b) p v := by
  simp [changedForm, Finset.sum_apply, ContinuousAlternatingMap.sum_apply, mul_add]

/-- **The exchange of the points** changes the sign. -/
theorem changedForm_swap (hk : ∀ a b, k a b = k b a) {p : M × M}
    (hη : pullback (I.prod I) (I.prod I) Prod.swap η p = -η p) :
    pullback (I.prod I) (I.prod I) Prod.swap (changedForm η s k φ ψ) p =
      -changedForm η s k φ ψ p := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = -(changedForm η s k φ ψ p v)
  rw [pullback_apply, changedForm_apply, changedForm_apply]
  have hx : ∀ α β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, crossWedge α β p.swap
      (fun i => mfderiv (I.prod I) (I.prod I) Prod.swap p (v i)) = -crossWedge β α p v := by
    intro α β
    have := congrArg (fun A => A p v) (crossWedge_swap α β)
    exact (pullback_apply _ _ _ v).symm.trans this
  have h0 : η p.swap (fun i => mfderiv (I.prod I) (I.prod I) Prod.swap p (v i)) = -η p v :=
    (pullback_apply _ _ _ v).symm.trans (congrArg (fun A => A v) hη)
  simp only [hx, h0]
  rw [Finset.sum_comm (f := fun a b => s a * s b * k a b * -crossWedge (φ b) (φ a) p v)]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_add_rev, neg_sub, mul_add]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    show s a * s b * k a b * crossWedge (φ b) (φ a) p v =
      s b * s a * k b a * crossWedge (φ b) (φ a) p v by rw [hk a b, mul_comm (s a)]]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

variable [IsManifold I ∞ M] {U : Set M} {W : Set (M × M)}

/-- **The changed form is smooth** where the forms are. -/
theorem isSmoothFormOn_changedForm (hU : IsOpen U) (hW : W ⊆ U ×ˢ U)
    (hη : IsSmoothFormOn (I.prod I) W η) (hφ : ∀ a, IsSmoothFormOn I U (φ a))
    (hψ : ∀ a, IsSmoothFormOn I U (ψ a)) :
    IsSmoothFormOn (I.prod I) W (changedForm η s k φ ψ) :=
  (hη.sub (isSmoothFormOn_sum _ fun a _ =>
    (((hφ a).crossWedge hU hU (hψ a)).mono hW |>.add
      (((hψ a).crossWedge hU hU (hφ a)).mono hW)).smul (s a))).add
    (isSmoothFormOn_sum _ fun a _ => isSmoothFormOn_sum _ fun b _ =>
      (((hφ a).crossWedge hU hU (hφ b)).mono hW).smul _)

/-- **The changed form is closed** where the forms are. -/
theorem extDeriv_changedForm (hU : IsOpen U) (hW : W ⊆ U ×ˢ U)
    (hη : IsSmoothFormOn (I.prod I) W η) (hφ : ∀ a, IsSmoothFormOn I U (φ a))
    (hψ : ∀ a, IsSmoothFormOn I U (ψ a)) (hdφ : ∀ a, ∀ x ∈ U, extDeriv I (φ a) x = 0)
    (hdψ : ∀ a, ∀ x ∈ U, extDeriv I (ψ a) x = 0) {p : M × M} (hp : p ∈ W)
    (hdη : extDeriv (I.prod I) η p = 0) :
    extDeriv (I.prod I) (changedForm η s k φ ψ) p = 0 := by
  have hφψ := fun a => ((hφ a).crossWedge hU hU (hψ a)).mono hW
  have hψφ := fun a => ((hψ a).crossWedge hU hU (hφ a)).mono hW
  have hφφ := fun a b => ((hφ a).crossWedge hU hU (hφ b)).mono hW
  have h1 : ∀ a ∈ Finset.univ, IsSmoothFormOn (I.prod I) W
      (s a • (crossWedge (φ a) (ψ a) + crossWedge (ψ a) (φ a))) := fun a _ =>
    ((hφψ a).add (hψφ a)).smul _
  have h2 : ∀ a b, IsSmoothFormOn (I.prod I) W
      ((s a * s b * k a b) • crossWedge (φ a) (φ b)) := fun a b => (hφφ a b).smul _
  have h3 : ∀ a ∈ Finset.univ, IsSmoothFormOn (I.prod I) W
      (∑ b, (s a * s b * k a b) • crossWedge (φ a) (φ b)) := fun a _ =>
    isSmoothFormOn_sum _ fun b _ => h2 a b
  rw [changedForm, (hη.sub (isSmoothFormOn_sum _ h1)).extDeriv_add (isSmoothFormOn_sum _ h3) hp,
    hη.extDeriv_sub (isSmoothFormOn_sum _ h1) hp, extDeriv_sum_apply _ h1 hp,
    extDeriv_sum_apply _ h3 hp, hdη,
    Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun a _ => ?_, sub_zero, add_zero]
  · rw [extDeriv_sum_apply _ (fun b _ => h2 a b) hp]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Manifold.extDeriv_smul, Pi.smul_apply, extDeriv_crossWedge hU hU (hφ a) (hφ b) (hW hp)
      (hdφ a _ (hW hp).1) (hdφ b _ (hW hp).2), smul_zero]
  · rw [Manifold.extDeriv_smul, Pi.smul_apply, (hφψ a).extDeriv_add (hψφ a) hp,
      extDeriv_crossWedge hU hU (hφ a) (hψ a) (hW hp) (hdφ a _ (hW hp).1) (hdψ a _ (hW hp).2),
      extDeriv_crossWedge hU hU (hψ a) (hφ a) (hW hp) (hdψ a _ (hW hp).1) (hdφ a _ (hW hp).2),
      add_zero, smul_zero]

end Manifold

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] {A : Type*} [Fintype A]

/-- The derivative of a solid torus, as a map of the model spaces. -/
def tubeDeriv (f : ℝ × ℂ → M) (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] E₃ :=
  mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p

/-- On the solid torus `f` of radius `r`, off the core, the one-form is `m` times the angular form
of the meridian plus `l` times that of the core. -/
def HasTubeValues (f : ℝ × ℂ → M) (r : ℝ) (ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (m l : ℝ) : Prop :=
  ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < r → ∀ u : ℝ × ℂ,
    ν (f (t, w)) ![tubeDeriv f (t, w) u] =
      m / (2 * π) * (u.2 / w).im + l / (2 * π) * u.1

/-- The form of the second point which goes with given coefficients of the one-forms at the first
point. -/
def tubeRest (s : A → ℝ) (k : A → A → ℝ)
    (φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (m m' : A → ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ a, ∑ b, (s a * s b * k a b * m a) • φ b - ∑ a, s a • (m a • ψ a + m' a • φ a)

variable {s : A → ℝ} {k : A → A → ℝ}
  {φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The values of this form. -/
theorem tubeRest_apply (m m' : A → ℝ) (y : M) (v : Fin 1 → TangentSpace (𝓡 3) y) :
    tubeRest s k φ ψ m m' y v = (∑ a, ∑ b, s a * s b * k a b * m a * φ b y v) -
      ∑ a, s a * (m a * ψ a y v + m' a * φ a y v) := by
  simp [tubeRest, Finset.sum_apply, ContinuousAlternatingMap.sum_apply, mul_add]

variable {f : ℝ × ℂ → M} {r : ℝ} {m l m' l' : A → ℝ}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {b : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The changed form with the first point on a solid torus.**  The terms in the angle of the core
cancel and the meridian form remains. -/
theorem changedForm_tube_apply (hφ : ∀ a, HasTubeValues f r (φ a) (m a) (l a))
    (hψ : ∀ a, HasTubeValues f r (ψ a) (m' a) (l' a)) {t : ℝ} {w : ℂ} (hw : w ≠ 0) (hwr : ‖w‖ < r)
    {y : M} (u u' : ℝ × ℂ) (z z' : E₃)
    (hη : η (f (t, w), y) ![(tubeDeriv f (t, w) u, z),
        (tubeDeriv f (t, w) u', z')] =
      b y ![z, z'] + (u.1 / (2 * π) * γ y ![z'] - u'.1 / (2 * π) * γ y ![z]))
    (hz : γ y ![z] + tubeRest s k φ ψ l l' y ![z] = 0)
    (hz' : γ y ![z'] + tubeRest s k φ ψ l l' y ![z'] = 0) :
    changedForm η s k φ ψ (f (t, w), y) ![(tubeDeriv f (t, w) u, z),
        (tubeDeriv f (t, w) u', z')] =
      b y ![z, z'] + ((u.2 / w).im / (2 * π) * tubeRest s k φ ψ m m' y ![z'] -
        (u'.2 / w).im / (2 * π) * tubeRest s k φ ψ m m' y ![z]) := by
  refine (changedForm_apply (f (t, w), y) _).trans ?_
  simp only [crossWedge_apply_pair]
  rw [hη]
  simp only [tubeRest_apply, Finset.mul_sum, ← Finset.sum_sub_distrib] at hz hz' ⊢
  rw [show γ y ![z] = -(∑ a, ∑ b, s a * s b * k a b * l a * φ b y ![z] -
      ∑ a, s a * (l a * ψ a y ![z] + l' a * φ a y ![z])) by
        rw [← Finset.sum_sub_distrib]; linarith,
    show γ y ![z'] = -(∑ a, ∑ b, s a * s b * k a b * l a * φ b y ![z'] -
      ∑ a, s a * (l a * ψ a y ![z'] + l' a * φ a y ![z'])) by
        rw [← Finset.sum_sub_distrib]; linarith]
  have hA : ∀ a, s a * (φ a (f (t, w)) ![tubeDeriv f (t, w) u] * ψ a y ![z'] -
      φ a (f (t, w)) ![tubeDeriv f (t, w) u'] * ψ a y ![z] +
      (ψ a (f (t, w)) ![tubeDeriv f (t, w) u] * φ a y ![z'] -
      ψ a (f (t, w)) ![tubeDeriv f (t, w) u'] * φ a y ![z])) =
      (u.2 / w).im / (2 * π) * (s a * (m a * ψ a y ![z'] + m' a * φ a y ![z'])) -
        (u'.2 / w).im / (2 * π) * (s a * (m a * ψ a y ![z] + m' a * φ a y ![z])) +
        (u.1 / (2 * π) * (s a * (l a * ψ a y ![z'] + l' a * φ a y ![z'])) -
          u'.1 / (2 * π) * (s a * (l a * ψ a y ![z] + l' a * φ a y ![z]))) := fun a => by
    rw [hφ a t w hw hwr u, hφ a t w hw hwr u', hψ a t w hw hwr u, hψ a t w hw hwr u']
    ring
  have hB : ∀ a b, s a * s b * k a b *
      (φ a (f (t, w)) ![tubeDeriv f (t, w) u] * φ b y ![z'] -
      φ a (f (t, w)) ![tubeDeriv f (t, w) u'] * φ b y ![z]) =
      (u.2 / w).im / (2 * π) * (s a * s b * k a b * m a * φ b y ![z']) -
        (u'.2 / w).im / (2 * π) * (s a * s b * k a b * m a * φ b y ![z]) +
        (u.1 / (2 * π) * (s a * s b * k a b * l a * φ b y ![z']) -
          u'.1 / (2 * π) * (s a * s b * k a b * l a * φ b y ![z])) := fun a b => by
    rw [hφ a t w hw hwr u, hφ a t w hw hwr u']
    ring
  simp only [hA, hB, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

variable [DecidableEq A] (a₀ : A) {y : M} (v : Fin 1 → TangentSpace (𝓡 3) y)

/-- On the solid torus of the leaf `a₀` the terms in the angle of the core cancel `ψ a₀`. -/
theorem tubeRest_leaf_core (hs : s a₀ * s a₀ = 1) :
    ψ a₀ y v + tubeRest s k φ ψ (fun a => if a = a₀ then s a else 0) (k a₀) y v = 0 := by
  rw [tubeRest_apply]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show s a₀ * (s a₀ * ψ a₀ y v) = ψ a₀ y v by rw [← mul_assoc, hs, one_mul],
    Finset.sum_congr rfl fun b _ => show s a₀ * s b * k a₀ b * s a₀ * φ b y v =
      s b * (k a₀ b * φ b y v) by linear_combination (s b * k a₀ b * φ b y v) * hs]
  ring

/-- On the solid torus of the node of `a₀` the terms in the angle of the core cancel `φ a₀`. -/
theorem tubeRest_node_core (hs : s a₀ * s a₀ = 1) :
    φ a₀ y v + tubeRest s k φ ψ (fun _ => 0) (fun a => if a = a₀ then s a else 0) y v = 0 := by
  rw [tubeRest_apply]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, zero_add, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linear_combination (-(φ a₀ y v)) * hs

end Manifold

end
