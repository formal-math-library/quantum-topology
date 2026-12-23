/-
Closed and exact forms on open sets, with a pointwise condition.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Closed and exact forms on open sets

For a pointwise linear condition `P` on the forms of each degree, which is meant to be kept by the
exterior derivative (such as vanishing on the vectors tangent to a part of the boundary), this file
gives the forms which are smooth on an open set and satisfy `P` there, and among them the closed
and the exact ones.  Forms are functions on the whole manifold; only their values on the open set
matter.

## Main definitions

* `Manifold.LocalCohomology.smoothFormsOn`, `cocyclesOn`, `coboundariesOn`.
* `Manifold.LocalCohomology.IsStableUnderExtDeriv`: the exterior derivative keeps the condition.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))

/-- The forms of degree `q` which are smooth at the points of `U` and satisfy `P` there. -/
def smoothFormsOn (U : Set M) (q : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | ∀ x ∈ U,
    ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x) ∧ η x ∈ P q x}
  zero_mem' x hx := ⟨by
    rw [formInChart_zero]
    exact contDiffWithinAt_const, (P q x).zero_mem⟩
  add_mem' {a b} ha hb x hx := ⟨by
    rw [formInChart_add]
    exact (ha x hx).1.add (hb x hx).1, (P q x).add_mem (ha x hx).2 (hb x hx).2⟩
  smul_mem' c a ha x hx := ⟨by
    rw [formInChart_smul]
    exact (ha x hx).1.const_smul c, (P q x).smul_mem c (ha x hx).2⟩

/-- The exterior derivative of a form smooth on an open set and satisfying `P` there satisfies
`P` there. -/
def IsStableUnderExtDeriv : Prop :=
  ∀ (q : ℕ) (U : Set M), IsOpen U → ∀ η ∈ smoothFormsOn P U q,
    ∀ x ∈ U, Manifold.extDeriv I η x ∈ P (q + 1) x

variable {P}

/-- A form smooth on a set, read in the chart at a point of the set, is differentiable there. -/
theorem differentiableWithinAt_of_mem {U : Set M} {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : η ∈ smoothFormsOn P U q) {x : M}
    (hx : x ∈ U) : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x) :=
  (h x hx).1.differentiableWithinAt (by simp)

/-- Smaller open sets ask less. -/
theorem smoothFormsOn_anti {U V : Set M} (hVU : V ⊆ U) (q : ℕ) :
    smoothFormsOn P U q ≤ smoothFormsOn P V q := fun _ h x hx => h x (hVU hx)

/-- A form which agrees near every point of `U` with a form smooth there is smooth on `U`. -/
theorem mem_smoothFormsOn_of_eventuallyEq {U : Set M} {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ x ∈ U, ∃ θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffWithinAt ℝ ∞ (formInChartB I x θ) (range I) (extChartAt I x x) ∧
        θ x ∈ P q x ∧ ∀ᶠ y in 𝓝 x, η y = θ y) :
    η ∈ smoothFormsOn P U q := fun x hx => by
  obtain ⟨θ, hθ, hθP, heq⟩ := h x hx
  have heq' : formInChartB I x η =ᶠ[𝓝[range I] (extChartAt I x x)] formInChartB I x θ :=
    formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
      (by rwa [extChartAt_to_inv])
  exact ⟨hθ.congr_of_eventuallyEq heq' (heq'.self_of_nhdsWithin (mem_range_self _)),
    by rw [heq.self_of_nhds]; exact hθP⟩

/-- The product of a smooth function and a form smooth on `U` is smooth on `U`. -/
theorem fun_smul_mem_smoothFormsOn {U : Set M} {q : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : η ∈ smoothFormsOn P U q) : (fun x => f x • η x) ∈ smoothFormsOn P U q := fun x hx => by
  have h1 : ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    have := (contMDiffAt_iff.1 (hf x)).2
    simpa [chartAt_self_eq, Function.comp_def] using this
  have h2 : formInChartB I x (fun y => f y • η y) =
      fun z => (f ∘ (extChartAt I x).symm) z • formInChartB I x η z := by
    funext z
    ext v
    rfl
  exact ⟨by rw [h2]; exact h1.smul (h x hx).1, (P q x).smul_mem (f x) (h x hx).2⟩

/-- The exterior derivative commutes at every point with multiplication by a real number. -/
theorem extDeriv_smul_apply {q : ℕ} (c : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (x : M) : Manifold.extDeriv I (c • η) x = c • Manifold.extDeriv I η x :=
  congrFun (Manifold.extDeriv_smul c η) x

/-- The exterior derivative is subtractive at the points where both forms are smooth. -/
theorem extDeriv_sub_apply {q : ℕ} {a b : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} {U : Set M}
    (ha : a ∈ smoothFormsOn P U q) (hb : b ∈ smoothFormsOn P U q) {x : M} (hx : x ∈ U) :
    Manifold.extDeriv I (a - b) x = Manifold.extDeriv I a x - Manifold.extDeriv I b x := by
  have h := extDeriv_add_apply
    (differentiableWithinAt_of_mem ((smoothFormsOn P U q).sub_mem ha hb) hx)
    (differentiableWithinAt_of_mem hb hx)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The exterior derivative of the zero form vanishes. -/
theorem extDeriv_zero_apply {q : ℕ} (x : M) :
    Manifold.extDeriv I (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) x = 0 := by
  rw [← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ), extDeriv_smul_apply,
    zero_smul]

variable (P)

/-- The forms of degree `q` which are smooth, closed and satisfy `P` on `U`. -/
def cocyclesOn (U : Set M) (q : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | η ∈ smoothFormsOn P U q ∧ ∀ x ∈ U, Manifold.extDeriv I η x = 0}
  zero_mem' := ⟨(smoothFormsOn P U q).zero_mem, fun x _ => extDeriv_zero_apply x⟩
  add_mem' {a b} ha hb := ⟨(smoothFormsOn P U q).add_mem ha.1 hb.1, fun x hx => by
    rw [extDeriv_add_apply (differentiableWithinAt_of_mem ha.1 hx)
      (differentiableWithinAt_of_mem hb.1 hx), ha.2 x hx, hb.2 x hx, add_zero]⟩
  smul_mem' c a ha := ⟨(smoothFormsOn P U q).smul_mem c ha.1, fun x hx => by
    rw [extDeriv_smul_apply, ha.2 x hx, smul_zero]⟩

/-- The forms of degree `q` which are on `U` the exterior derivative of a form smooth on `U`
which satisfies `P` there; in degree zero, those which vanish on `U`. -/
def coboundariesOn (U : Set M) :
    (q : ℕ) → Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
  | 0 =>
    { carrier := {η | ∀ x ∈ U, η x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb x hx => show a x + b x = 0 by rw [ha x hx, hb x hx, add_zero]
      smul_mem' := fun c a ha x hx => show c • a x = 0 by rw [ha x hx, smul_zero] }
  | q + 1 =>
    { carrier := {η | ∃ α ∈ smoothFormsOn P U q, ∀ x ∈ U, Manifold.extDeriv I α x = η x}
      zero_mem' := ⟨0, (smoothFormsOn P U q).zero_mem, fun x _ => extDeriv_zero_apply x⟩
      add_mem' := by
        rintro a b ⟨α, hα, ha⟩ ⟨β, hβ, hb⟩
        exact ⟨α + β, (smoothFormsOn P U q).add_mem hα hβ, fun x hx => by
          rw [extDeriv_add_apply (differentiableWithinAt_of_mem hα hx)
            (differentiableWithinAt_of_mem hβ hx), ha x hx, hb x hx]
          rfl⟩
      smul_mem' := by
        rintro c a ⟨α, hα, ha⟩
        exact ⟨c • α, (smoothFormsOn P U q).smul_mem c hα, fun x hx => by
          rw [extDeriv_smul_apply, ha x hx]
          rfl⟩ }

end Manifold.LocalCohomology
