/-
Potentials on finite graphs.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Circulation

/-!
# Potentials on finite graphs

An integer function on the edges of a finite graph, with loops and multiple edges allowed, is the
change of a function on the vertices when it has sum zero round every simple cycle.

## Main results

* `LowDimensionalTopology.exists_potential`
-/

open Finset Function Relation

namespace LowDimensionalTopology

variable {V E : Type*} [Fintype E]

/-- **Sums zero round the simple cycles give a potential.** -/
theorem exists_potential (src tgt : E → V) (g : E → ℤ)
    (hg : ∀ (n : ℕ) (c : Fin (n + 1) → E) (forward : Fin (n + 1) → Bool), Injective c →
      Injective (fun i ↦ if forward i then src (c i) else tgt (c i)) →
      (∀ i, (if forward i then tgt (c i) else src (c i)) =
        (if forward (i + 1) then src (c (i + 1)) else tgt (c (i + 1)))) →
      ∑ i, (if forward i then g (c i) else -g (c i)) = 0) :
    ∃ π : V → ℤ, ∀ e, π (tgt e) - π (src e) = g e := by
  classical
  -- the net flow into a vertex
  let inc : (E → ℤ) → V → ℤ := fun z v ↦
    (∑ e with tgt e = v, z e) - ∑ e with src e = v, z e
  have hzero : ∀ z, (∀ v, inc z v = 0) → ∑ e, z e * g e = 0 := fun z hz ↦ by
    simpa using sum_zsmul_eq_zero_of_forall_simple_cycle src tgt z g (fun v ↦ sub_eq_zero.1 (hz v))
      fun n c fw h₁ h₂ h₃ _ ↦ hg n c fw h₁ h₂ h₃
  have hadd : ∀ z z' v, inc (z + z') v = inc z v + inc z' v := fun z z' v ↦ by
    simp only [inc, Pi.add_apply, sum_add_distrib]; ring
  have hneg : ∀ z v, inc (-z) v = -inc z v := fun z v ↦ by
    simp only [inc, Pi.neg_apply, sum_neg_distrib]; ring
  have hsingle : ∀ e v, inc (Pi.single e 1) v =
      (if tgt e = v then 1 else 0) - if src e = v then 1 else 0 := fun e v ↦ by
    simp only [inc, sum_filter]
    congr 1 <;> (rw [sum_eq_single e (fun f _ hf ↦ by simp [hf]) (by simp)]; simp)
  suffices h : ∀ F : Finset E, ∃ π : V → ℤ, ∀ e ∈ F, π (tgt e) - π (src e) = g e by
    obtain ⟨π, hπ⟩ := h univ
    exact ⟨π, fun e ↦ hπ e (mem_univ e)⟩
  intro F
  induction F using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert e F _ ih =>
    obtain ⟨π, hπ⟩ := ih
    set r : V → V → Prop := EqvGen fun a b ↦ ∃ f ∈ F, src f = a ∧ tgt f = b
    -- a chain along a connection
    have hchain : ∀ a b, r a b → ∃ z : E → ℤ,
        (∀ v, inc z v = (if b = v then 1 else 0) - if a = v then 1 else 0) ∧
          ∑ f, z f * g f = π b - π a := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨f, hf, rfl, rfl⟩ := hab
        exact ⟨Pi.single f 1, hsingle f, by simp [Pi.single_apply, hπ f hf]⟩
      | refl a => exact ⟨0, fun v ↦ by simp [inc], by simp⟩
      | symm a b _ ih =>
        obtain ⟨z, h₁, h₂⟩ := ih
        exact ⟨-z, fun v ↦ by rw [hneg, h₁, neg_sub], by simp [h₂]⟩
      | trans a b c _ _ ih ih' =>
        obtain ⟨z, h₁, h₂⟩ := ih
        obtain ⟨z', h₁', h₂'⟩ := ih'
        exact ⟨z + z', fun v ↦ by rw [hadd, h₁, h₁']; ring, by
          simp only [Pi.add_apply, add_mul, sum_add_distrib, h₂, h₂']; ring⟩
    by_cases hr : r (src e) (tgt e)
    · refine ⟨π, fun f hf ↦ ?_⟩
      rcases mem_insert.1 hf with rfl | hf
      · obtain ⟨z, h₁, h₂⟩ := hchain _ _ hr
        have := hzero (z + -Pi.single f 1) fun v ↦ by rw [hadd, hneg, h₁, hsingle, add_neg_cancel]
        simp only [Pi.add_apply, Pi.neg_apply, add_mul, neg_mul, sum_add_distrib, sum_neg_distrib,
          h₂] at this
        simp [Pi.single_apply] at this
        omega
      · exact hπ f hf
    · -- shift the part of the head
      refine ⟨fun v ↦ π v + if r (tgt e) v then g e - (π (tgt e) - π (src e)) else 0,
        fun f hf ↦ ?_⟩
      rcases mem_insert.1 hf with rfl | hf
      · have h₁ : ¬ r (tgt f) (src f) := fun h ↦ hr (.symm _ _ h)
        simp [h₁, r, EqvGen.refl (tgt f)]
        ring
      · have : r (tgt e) (tgt f) ↔ r (tgt e) (src f) :=
          ⟨fun h ↦ .trans _ _ _ h (.symm _ _ (.rel _ _ ⟨f, hf, rfl, rfl⟩)),
            fun h ↦ .trans _ _ _ h (.rel _ _ ⟨f, hf, rfl, rfl⟩)⟩
        simp only [this]
        rw [← hπ f hf]
        ring

end LowDimensionalTopology
