import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local homeomorphisms of connected sets to the line

A real function which on a preconnected set is locally a homeomorphism onto intervals is injective
on it and has open image.

## Main results

* `TangleGeneral.injOn_of_localSection`: injectivity.
-/

open Set Filter
open scoped Topology

namespace TangleGeneral

variable {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} {f : X → ℝ}

/-- Continuous sections over a preconnected set of values of a function which is locally injective
on the set agree when they agree somewhere. -/
theorem eqOn_of_section (hf : ∀ y ∈ A, ∃ W ∈ 𝓝 y, InjOn f (A ∩ W)) {J : Set ℝ}
    (hJ : IsPreconnected J) {σ τ : ℝ → X} (hσ : ContinuousOn σ J) (hτ : ContinuousOn τ J)
    (hσA : ∀ r ∈ J, σ r ∈ A ∧ f (σ r) = r) (hτA : ∀ r ∈ J, τ r ∈ A ∧ f (τ r) = r) {r₀ : ℝ}
    (hr₀ : r₀ ∈ J) (he : σ r₀ = τ r₀) : EqOn σ τ J := by
  have := Subtype.preconnectedSpace hJ
  let S : Set J := {r | σ r = τ r}
  have hcl : IsClosed S := isClosed_eq hσ.domRestrict hτ.domRestrict
  have hop : IsOpen S := isOpen_iff_mem_nhds.2 fun r hr ↦ by
    obtain ⟨W, hW, hinj⟩ := hf _ (hσA r r.2).1
    filter_upwards [hσ.domRestrict.continuousAt.preimage_mem_nhds hW,
      hτ.domRestrict.continuousAt.preimage_mem_nhds (hr ▸ hW)] with q hq hq'
    exact hinj ⟨(hσA q q.2).1, hq⟩ ⟨(hτA q q.2).1, hq'⟩ ((hσA q q.2).2.trans (hτA q q.2).2.symm)
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨r₀, hr₀⟩, he⟩
  exact fun r hr ↦ (Set.eq_univ_iff_forall.1 this ⟨r, hr⟩ :)

open Classical in
/-- **A local homeomorphism of a preconnected set to the line is injective.** -/
theorem injOn_of_localSection (hA : IsPreconnected A)
    (hloc : ∀ y ∈ A, ∃ W ∈ 𝓝 y, ∃ (J : Set ℝ) (τ : ℝ → X), J.OrdConnected ∧
      ContinuousOn τ J ∧ (∀ r ∈ J, τ r ∈ A ∧ f (τ r) = r) ∧
      ∀ z ∈ A ∩ W, f z ∈ J ∧ τ (f z) = z) : InjOn f A := by
  have hinj : ∀ y ∈ A, ∃ W ∈ 𝓝 y, InjOn f (A ∩ W) := fun y hy ↦ by
    obtain ⟨W, hW, J, τ, -, -, -, hτ⟩ := hloc y hy
    exact ⟨W, hW, fun a ha b hb e ↦ (hτ a ha).2.symm.trans (e ▸ (hτ b hb).2)⟩
  intro y₀ hy₀ y₁ hy₁ he
  let B : Set X := {y | y ∈ A ∧ ∃ σ : ℝ → X, ContinuousOn σ (uIcc (f y₀) (f y)) ∧
    (∀ r ∈ uIcc (f y₀) (f y), σ r ∈ A ∧ f (σ r) = r) ∧ σ (f y₀) = y₀ ∧ σ (f y) = y}
  have hstep : ∀ y ∈ A, ∃ W ∈ 𝓝 y, ∀ a ∈ A ∩ W, ∀ b ∈ A ∩ W, a ∈ B → b ∈ B := fun y hy ↦ by
    obtain ⟨W, hW, J, τ, hJ, hτc, hτA, hτ⟩ := hloc y hy
    refine ⟨W, hW, fun a ha b hb ⟨_, σ, hσc, hσA, hσ₀, hσa⟩ ↦ ⟨hb.1, ?_⟩⟩
    have hab : uIcc (f a) (f b) ⊆ J := hJ.uIcc_subset (hτ a ha).1 (hτ b hb).1
    let s := fun r ↦ if r ∈ uIcc (f y₀) (f a) then σ r else τ r
    have hov : ∀ r ∈ uIcc (f y₀) (f a) ∩ uIcc (f a) (f b), σ r = τ r := fun r hr ↦
      eqOn_of_section hinj ((ordConnected_uIcc.inter ordConnected_uIcc).isPreconnected)
        (hσc.mono inter_subset_left) ((hτc.mono hab).mono inter_subset_right)
        (fun r hr ↦ hσA r hr.1) (fun r hr ↦ hτA r (hab hr.2))
        ⟨right_mem_uIcc, left_mem_uIcc⟩ (hσa.trans (hτ a ha).2.symm) hr
    have h₁ : EqOn s σ (uIcc (f y₀) (f a)) := fun r hr ↦ if_pos hr
    have h₂ : EqOn s τ (uIcc (f a) (f b)) := fun r hr ↦ by
      by_cases h : r ∈ uIcc (f y₀) (f a)
      exacts [(if_pos h).trans (hov r ⟨h, hr⟩), if_neg h]
    have hsub : uIcc (f y₀) (f b) ⊆ uIcc (f y₀) (f a) ∪ uIcc (f a) (f b) :=
      uIcc_subset_uIcc_union_uIcc
    refine ⟨s, (((hσc.congr h₁).union_of_isClosed ((hτc.mono hab).congr h₂) isClosed_Icc
      isClosed_Icc).mono hsub), fun r hr ↦ ?_, (h₁ left_mem_uIcc).trans hσ₀, ?_⟩
    · rcases hsub hr with h | h
      · rw [h₁ h]
        exact hσA r h
      · rw [h₂ h]
        exact hτA r (hab h)
    · rw [h₂ right_mem_uIcc]
      exact (hτ b hb).2
  have hB : y₀ ∈ B := ⟨hy₀, fun _ ↦ y₀, continuousOn_const, fun r hr ↦ by
    rw [uIcc_self, mem_singleton_iff] at hr
    exact ⟨hy₀, hr.symm⟩, rfl, rfl⟩
  have := Subtype.preconnectedSpace hA
  have hclopen : IsClopen ((↑) ⁻¹' B : Set A) := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha ↦ ?_),
      isOpen_iff_mem_nhds.2 fun a ha ↦ ?_⟩ <;>
    obtain ⟨W, hW, hiff⟩ := hstep a a.2 <;>
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hW] with b hb
    · exact fun hbB ↦ ha (hiff b ⟨b.2, hb⟩ a ⟨a.2, mem_of_mem_nhds hW⟩ hbB)
    · exact hiff a ⟨a.2, mem_of_mem_nhds hW⟩ b ⟨b.2, hb⟩ ha
  obtain ⟨-, σ, -, -, hσ₀, hσ₁⟩ :=
    (Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨⟨y₀, hy₀⟩, hB⟩) ⟨y₁, hy₁⟩ :)
  rw [← he] at hσ₁
  exact hσ₀.symm.trans hσ₁

end TangleGeneral
