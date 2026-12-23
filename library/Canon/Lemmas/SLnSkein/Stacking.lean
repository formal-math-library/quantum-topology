/-
Stacks of stated webs and spanning by classes.
-/
import Canon.Skein.SLn.Stated
import Canon.Lemmas.SLnSkein.Union
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Stacking of stated webs

An increasing change of the height carries a web to a web, and one joined to the identity through
increasing changes carries it to an isotopic web.  Two webs at heights of opposite signs together
form a web.  So any two webs have a stack, and the classes of webs span both skein algebras.

## Main results

* `Skein.FramedWeb.exists_isStack`: any two webs have a stack.
* `Skein.StatedSLnSkein.span_range_mk`, `Skein.SLnSkeinAlgebra.span_range_mk`: the classes of
  webs span.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- Any two webs have a stack, closed when both are. -/
theorem FramedWeb.exists_isStack (W₁ W₂ : FramedWeb I S n) :
    ∃ W : FramedWeb I S n, FramedWeb.IsStack W₁ W₂ W ∧
      (W₁.IsClosed → W₂.IsClosed → W.IsClosed) := by
  have hpos : ∀ x, 0 < deriv Real.exp x := fun x => by
    rw [Real.deriv_exp]
    exact Real.exp_pos x
  have hd : ∀ x, HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-x)) x := fun x => by
    simpa using ((hasDerivAt_id' x).neg.exp).fun_neg
  obtain ⟨U₁, hi₁, _, _, c₁, e₁, s₁, hw₁, hf₁, hv₁, hs₁, hc₁, he₁, hC₁⟩ :=
    W₁.exists_isotopic_liftHeight Real.contDiff_exp hpos
  obtain ⟨U₂, hi₂, _, _, c₂, e₂, s₂, hw₂, hf₂, hv₂, hs₂, hc₂, he₂, hC₂⟩ :=
    W₂.exists_isotopic_liftHeight (G := fun x : ℝ => -Real.exp (-x))
      (contDiff_neg.exp).neg (fun x => by rw [(hd x).deriv]; exact Real.exp_pos _)
  have p1 : ∀ {y}, y ∈ range Real.exp → 0 < y := by rintro _ ⟨x, rfl⟩; exact Real.exp_pos x
  have p2 : ∀ {y}, y ∈ range (fun x : ℝ => -Real.exp (-x)) → y < 0 := by
    rintro _ ⟨x, rfl⟩
    exact neg_neg_of_pos (Real.exp_pos _)
  have hw := hw₁.append hw₂ (fun i t => p1 (hc₁ i t)) (fun j t _ => p1 (he₁ j t))
    (fun i t => p2 (hc₂ i t)) (fun j t _ => p2 (he₂ j t))
  have hst : ∀ k, webStates (Fin.append e₁ e₂) (Fin.append s₁ s₂) k =
      U₁.states k ∪ U₂.states k := fun k => by rw [webStates_append, hs₁, hs₂]
  refine ⟨⟨_, _, _, _, _, _, _, Fin.append s₁ s₂, hw, rfl, rfl, rfl⟩,
    ⟨U₁, U₂, hi₁, hi₂, ?_, ?_, by simp [webFrames_append, hf₁, hf₂],
      by simp [webVertices_append, hv₁, hv₂], hst⟩,
    fun h h' k => (hst k).trans (by rw [hC₁ h k, hC₂ h' k, union_empty])⟩
  · rintro z ⟨x, hx, rfl⟩
    rw [hf₁] at hx
    rcases hx with hx | hx <;> obtain ⟨i, t, -, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
    exacts [p1 (hc₁ i t), p1 (he₁ i t)]
  · rintro z ⟨x, hx, rfl⟩
    rw [hf₂] at hx
    rcases hx with hx | hx <;> obtain ⟨i, t, -, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
    exacts [p2 (hc₂ i t), p2 (he₂ i t)]

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {R : Type*} [CommRing R]

/-- The classes of stated webs span the stated skein algebra. -/
theorem StatedSLnSkein.span_range_mk (v : Rˣ) :
    Submodule.span R (range (StatedSLnSkein.mk (n := n) o R v)) = ⊤ := by
  let ψ := RingQuot.mkAlgHom R (statedSLnSkeinRel n o R v)
  set N := Submodule.span R (range (StatedSLnSkein.mk (n := n) o R v))
  have hone : (1 : StatedSLnSkein n o R v) ∈ N := Submodule.subset_span
    ⟨∅, (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)⟩
  have hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N := fun a ha b hb => by
    induction ha, hb using Submodule.span_induction₂ with
    | zero_left => rw [zero_mul]; exact N.zero_mem
    | zero_right => rw [mul_zero]; exact N.zero_mem
    | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact N.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact N.add_mem h₁ h₂
    | smul_left r _ _ _ _ h => rw [Algebra.smul_mul_assoc]; exact N.smul_mem r h
    | smul_right r _ _ _ _ h => rw [Algebra.mul_smul_comm]; exact N.smul_mem r h
    | mem_mem _ _ h₁ h₂ =>
      obtain ⟨W₁, rfl⟩ := h₁
      obtain ⟨W₂, rfl⟩ := h₂
      obtain ⟨W, hW, -⟩ := FramedWeb.exists_isStack W₁ W₂
      refine Submodule.subset_span ⟨W, ?_⟩
      show StatedSLnSkein.mk o R v W = ψ _ * ψ _
      rw [← map_mul]
      exact (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr ⟨W₁, W₂, W, hW, rfl, rfl⟩)))).symm
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (statedSLnSkeinRel n o R v) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact N.smul_mem r hone
  | grade1 W => exact Submodule.subset_span ⟨W, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact hmul _ ha _ hb
  | add a b ha hb => rw [map_add]; exact N.add_mem ha hb

/-- The classes of closed webs span the skein algebra of closed webs. -/
theorem SLnSkeinAlgebra.span_range_mk (p : Rˣ) :
    Submodule.span R (range (SLnSkeinAlgebra.mk (n := n) o R p)) = ⊤ := by
  let ψ := RingQuot.mkAlgHom R (slnSkeinRel n o R p)
  set N := Submodule.span R (range (SLnSkeinAlgebra.mk (n := n) o R p))
  have hone : (1 : SLnSkeinAlgebra n o R p) ∈ N := Submodule.subset_span
    ⟨⟨∅, fun _ => rfl⟩, (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)⟩
  have hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N := fun a ha b hb => by
    induction ha, hb using Submodule.span_induction₂ with
    | zero_left => rw [zero_mul]; exact N.zero_mem
    | zero_right => rw [mul_zero]; exact N.zero_mem
    | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact N.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact N.add_mem h₁ h₂
    | smul_left r _ _ _ _ h => rw [Algebra.smul_mul_assoc]; exact N.smul_mem r h
    | smul_right r _ _ _ _ h => rw [Algebra.mul_smul_comm]; exact N.smul_mem r h
    | mem_mem _ _ h₁ h₂ =>
      obtain ⟨W₁, rfl⟩ := h₁
      obtain ⟨W₂, rfl⟩ := h₂
      obtain ⟨W, hW, hC⟩ := FramedWeb.exists_isStack W₁.1 W₂.1
      refine Submodule.subset_span ⟨⟨W, hC W₁.2 W₂.2⟩, ?_⟩
      show SLnSkeinAlgebra.mk o R p _ = ψ _ * ψ _
      rw [← map_mul]
      exact (RingQuot.mkAlgHom_rel R
        (.inr (.inr (.inr ⟨W₁, W₂, ⟨W, hC W₁.2 W₂.2⟩, hW, rfl, rfl⟩)))).symm
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (slnSkeinRel n o R p) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact N.smul_mem r hone
  | grade1 W => exact Submodule.subset_span ⟨W, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact hmul _ ha _ hb
  | add a b ha hb => rw [map_add]; exact N.add_mem ha hb

end Skein

end
