import Canon.Lemmas.Manifold.LocalCohomology.Forms
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Primitives glued from two open sets

* `Manifold.LocalCohomology.indicator_fun_smul_mem`: a form smooth on `W` times a smooth function
  which vanishes near the points of `V` outside `W`, extended by zero, is smooth on `V`.
* `Manifold.LocalCohomology.exists_agreeing`: two forms whose difference near the intersection is
  exact can be changed by exact forms to agree on the intersection, after shrinking.
* `Manifold.LocalCohomology.exists_glued_primitive`: primitives on two open sets whose difference
  on the intersection is exact glue to a primitive on the union, after shrinking.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))

variable {P}

section Union

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
open Classical in
/-- A form smooth on `W` times a smooth function which vanishes near the points of `V` outside
`W`, extended by zero, is smooth on `V`. -/
theorem indicator_fun_smul_mem {W V : Set M} (hW : IsOpen W) {q : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {γ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hγ : γ ∈ smoothFormsOn P W q) (hV : V ⊆ interior {x | f x = 0} ∪ W) :
    (fun x => if x ∈ W then f x • γ x else 0) ∈ smoothFormsOn P V q := by
  refine mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_
  rcases hV hx with h0 | hxW
  · refine ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, (P q x).zero_mem, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 h0] with y hy
    have hy' : f y = 0 := hy
    rw [hy', zero_smul, ite_self]
    rfl
  · refine ⟨fun y => f y • γ y, (fun_smul_mem_smoothFormsOn hf hγ x hxW).1,
      (fun_smul_mem_smoothFormsOn hf hγ x hxW).2, ?_⟩
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact if_pos hy

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
open Classical in
/-- Two forms whose difference near the intersection is exact can be changed by exact forms to
agree on the intersection, after shrinking. -/
theorem exists_agreeing (hd : IsStableUnderExtDeriv P) {V₁ V₂ W : Set M}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hW : IsOpen W) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hV₁f : V₁ ⊆ interior {x | f x = 0} ∪ W)
    (hV₂f : V₂ ⊆ interior {x | f x = 1} ∪ W) (hVW : V₁ ∩ V₂ ⊆ W) {p : ℕ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : α ∈ smoothFormsOn P V₁ p) (hβ : β ∈ smoothFormsOn P V₂ p)
    (hex : α - β ∈ coboundariesOn P W p) :
    ∃ a b : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      a ∈ smoothFormsOn P V₁ p ∧ (∀ x ∈ V₁, Manifold.extDeriv I a x = Manifold.extDeriv I α x) ∧
      b ∈ smoothFormsOn P V₂ p ∧ (∀ x ∈ V₂, Manifold.extDeriv I b x = Manifold.extDeriv I β x) ∧
      a - α ∈ coboundariesOn P V₁ p ∧ b - β ∈ coboundariesOn P V₂ p ∧
      ∀ x ∈ V₁ ∩ V₂, a x = b x := by
  cases p with
  | zero =>
    exact ⟨α, β, hα, fun x _ => rfl, hβ, fun x _ => rfl, by rw [sub_self]; exact zero_mem _,
      by rw [sub_self]; exact zero_mem _, fun x hx => sub_eq_zero.1 (hex x (hVW hx))⟩
  | succ l =>
    obtain ⟨γ, hγ, hγd⟩ := hex
    have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => f x - 1 := hf.sub contMDiff_const
    set γ₁ : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ :=
      fun x => if x ∈ W then f x • γ x else 0 with hγ₁def
    set γ₂ : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ :=
      fun x => if x ∈ W then (f x - 1) • γ x else 0 with hγ₂def
    have hγ₁ : γ₁ ∈ smoothFormsOn P V₁ l := indicator_fun_smul_mem hW hf hγ hV₁f
    have hγ₂ : γ₂ ∈ smoothFormsOn P V₂ l := indicator_fun_smul_mem hW hg hγ <| by
      simpa [sub_eq_zero] using hV₂f
    have hd₁ : Manifold.extDeriv I γ₁ ∈ smoothFormsOn P V₁ (l + 1) := fun x hx =>
      ⟨contDiffWithinAt_formInChart_extDeriv hV₁ (fun y hy => (hγ₁ y hy).1) hx,
        hd l V₁ hV₁ γ₁ hγ₁ x hx⟩
    have hd₂ : Manifold.extDeriv I γ₂ ∈ smoothFormsOn P V₂ (l + 1) := fun x hx =>
      ⟨contDiffWithinAt_formInChart_extDeriv hV₂ (fun y hy => (hγ₂ y hy).1) hx,
        hd l V₂ hV₂ γ₂ hγ₂ x hx⟩
    refine ⟨α - Manifold.extDeriv I γ₁, β - Manifold.extDeriv I γ₂,
      Submodule.sub_mem _ hα hd₁, fun x hx => ?_, Submodule.sub_mem _ hβ hd₂, fun x hx => ?_,
      ⟨-γ₁, Submodule.neg_mem _ hγ₁, fun x hx => ?_⟩,
      ⟨-γ₂, Submodule.neg_mem _ hγ₂, fun x hx => ?_⟩, fun x hx => ?_⟩
    · rw [extDeriv_sub_apply hα hd₁ hx,
        extDeriv_extDeriv_apply hV₁ (fun y hy => (hγ₁ y hy).1) hx, sub_zero]
    · rw [extDeriv_sub_apply hβ hd₂ hx,
        extDeriv_extDeriv_apply hV₂ (fun y hy => (hγ₂ y hy).1) hx, sub_zero]
    · rw [← neg_one_smul ℝ γ₁, extDeriv_smul_apply, sub_sub_cancel_left, neg_one_smul]
      rfl
    · rw [← neg_one_smul ℝ γ₂, extDeriv_smul_apply, sub_sub_cancel_left, neg_one_smul]
      rfl
    · have hxW := hVW hx
      have hdiff : Manifold.extDeriv I γ₁ x - Manifold.extDeriv I γ₂ x =
          Manifold.extDeriv I γ x := by
        rw [← extDeriv_sub_apply (U := V₁ ∩ V₂) (smoothFormsOn_anti inter_subset_left l hγ₁)
          (smoothFormsOn_anti inter_subset_right l hγ₂) hx]
        refine extDeriv_congr_of_eqOn hW (fun y hy => ?_) hxW
        show γ₁ y - γ₂ y = γ y
        rw [hγ₁def, hγ₂def]
        simp only [if_pos hy]
        rw [← sub_smul, sub_sub_cancel, one_smul]
      show α x - Manifold.extDeriv I γ₁ x = β x - Manifold.extDeriv I γ₂ x
      rw [sub_eq_sub_iff_sub_eq_sub, hdiff, hγd x hxW]
      rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
open Classical in
/-- Primitives on two open sets whose difference on the intersection is exact glue to a primitive
on the union, after shrinking. -/
theorem exists_glued_primitive (hd : IsStableUnderExtDeriv P) {V₁ V₂ W : Set M}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hW : IsOpen W) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hV₁f : V₁ ⊆ interior {x | f x = 0} ∪ W)
    (hV₂f : V₂ ⊆ interior {x | f x = 1} ∪ W) (hVW : V₁ ∩ V₂ ⊆ W) {p : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : α ∈ smoothFormsOn P V₁ p) (hαd : ∀ x ∈ V₁, Manifold.extDeriv I α x = η x)
    (hβ : β ∈ smoothFormsOn P V₂ p) (hβd : ∀ x ∈ V₂, Manifold.extDeriv I β x = η x)
    (hex : α - β ∈ coboundariesOn P W p) : η ∈ coboundariesOn P (V₁ ∪ V₂) (p + 1) := by
  -- primitives which agree on the intersection
  obtain ⟨a, b, ha, had, hb, hbd, -, -, hab⟩ :=
    exists_agreeing hd hV₁ hV₂ hW hf hV₁f hV₂f hVW hα hβ hex
  set θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ := fun x => if x ∈ V₁ then a x else b x
    with hθdef
  have hθ₁ : ∀ x ∈ V₁, ∀ᶠ y in 𝓝 x, θ y = a y := fun x hx =>
    eventually_of_mem (hV₁.mem_nhds hx) fun y hy => if_pos hy
  have hθ₂ : ∀ x ∈ V₂, ∀ᶠ y in 𝓝 x, θ y = b y := fun x hx =>
    eventually_of_mem (hV₂.mem_nhds hx) fun y hy => by
      rw [hθdef]
      by_cases h : y ∈ V₁
      · simp only [if_pos h, hab y ⟨h, hy⟩]
      · simp only [if_neg h]
  refine ⟨θ, mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with hx | hx
    · exact ⟨a, (ha x hx).1, (ha x hx).2, hθ₁ x hx⟩
    · exact ⟨b, (hb x hx).1, (hb x hx).2, hθ₂ x hx⟩
  · rcases hx with hx | hx
    · rw [extDeriv_congr_of_eventuallyEq (hθ₁ x hx), had x hx, hαd x hx]
    · rw [extDeriv_congr_of_eventuallyEq (hθ₂ x hx), hbd x hx, hβd x hx]

end Union

end Manifold.LocalCohomology
