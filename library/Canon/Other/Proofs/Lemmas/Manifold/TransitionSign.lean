import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The sign of a change of coordinates

In an oriented manifold the change between two injective parametrisations by a vector space has
a determinant of one sign, however many pieces their common part has.

## Main results

* `Canon.exists_sign_det_transition`
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The determinant of the change between two parametrisations of an oriented manifold has one
sign. -/
theorem exists_sign_det_transition (o : ManifoldOrientation I M) {f g : E → M}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ f) (hg : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ g)
    (hgi : Injective g) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ z, f z ∈ range g → 0 < ε * (fderiv ℝ (invFun g ∘ f) z).det := by
  let oE := ManifoldOrientation.ofVectorSpace (finBasis ℝ E).orientation
  have hall : ∀ (k : E → M), IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ k →
      (∀ z, PreservesOrientationAt oE o k z) ∨ ∀ z, PreservesOrientationAt (-oE) o k z := by
    intro k hk
    have hb : ∀ z, Bijective (differential 𝓘(ℝ, E) I k z) := fun z =>
      bijective_differential (hk z) (by simp)
    have hc : ∀ z, ContMDiffAt 𝓘(ℝ, E) I 1 k z := fun z => (hk.contMDiff z).of_le (by simp)
    rcases preservesOrientationAt_or_neg (o := oE) (o' := o) (hb 0) with h | h
    · exact .inl fun z => h.of_isPreconnected isPreconnected_univ (fun y _ => hc y)
        (fun y _ => hb y) (mem_univ 0) (mem_univ z)
    · exact .inr fun z => preservesOrientationAt_neg_left_iff.2 (h.of_isPreconnected
        isPreconnected_univ (fun y _ => hc y) (fun y _ => hb y) (mem_univ 0) (mem_univ z))
  obtain ⟨a, ha, hfa⟩ : ∃ a, (a = oE ∨ a = -oE) ∧ ∀ z, PreservesOrientationAt a o f z := by
    rcases hall f hf with h | h
    exacts [⟨oE, .inl rfl, h⟩, ⟨-oE, .inr rfl, h⟩]
  obtain ⟨b, hb, hgb⟩ : ∃ b, (b = oE ∨ b = -oE) ∧ ∀ z, PreservesOrientationAt b o g z := by
    rcases hall g hg with h | h
    exacts [⟨oE, .inl rfl, h⟩, ⟨-oE, .inr rfl, h⟩]
  -- the orientation is carried to itself or to its opposite
  suffices h : ∀ z, f z ∈ range g →
      PreservesOrientationAt a b (invFun g ∘ f) z ∧ (fderiv ℝ (invFun g ∘ f) z).det ≠ 0 by
    have key : ∀ z, f z ∈ range g → ∀ p : Orientation ℝ E (Fin (finrank ℝ E)),
        PreservesOrientation (fderiv ℝ (invFun g ∘ f) z).toLinearMap p p ↔
          0 < (fderiv ℝ (invFun g ∘ f) z).det := fun z _ p =>
      preservesOrientation_self_iff_det_pos _ p
    by_cases hab : a = b
    · refine ⟨1, .inl rfl, fun z hz => ?_⟩
      have := (h z hz).1
      rw [hab] at this
      rw [one_mul]
      refine (key z hz _).1 (?_ : PreservesOrientation _ (b.orient z) (b.orient z))
      unfold PreservesOrientationAt differential at this
      rw [mfderiv_eq_fderiv] at this
      rcases hb with rfl | rfl <;> exact this
    · have hab' : a = -b := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      obtain ⟨h1, hne⟩ := h z hz
      rw [hab', preservesOrientationAt_neg_left_iff] at h1
      rw [neg_one_mul, neg_pos]
      refine lt_of_le_of_ne (le_of_not_gt fun hpos => ?_) hne
      unfold PreservesOrientationAt differential at h1
      rw [mfderiv_eq_fderiv] at h1
      have h2 := (key z hz (b.orient z)).2 hpos
      rcases hb with rfl | rfl <;> exact PreservesOrientation.not_neg h2 h1
  intro z hz
  obtain ⟨y, hy⟩ := hz
  have : Nonempty M := ⟨f z⟩
  have hT : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (invFun g ∘ f) z := by
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      ((hf z).comp (K := 𝓘(ℝ, E)) (P := E) (g := (hg y).localInverse)
        (hy ▸ (hg y).localInverse_isLocalDiffeomorphAt)) ?_
    filter_upwards [hf.contMDiff.continuous.continuousAt.eventually
      (hy ▸ (hg y).localInverse_eventuallyEq_right)] with w hw
    exact hgi ((invFun_eq (f := g) ⟨_, hw⟩).trans hw.symm)
  have hbij := bijective_differential hT (by simp)
  refine ⟨?_, ?_⟩
  · refine PreservesOrientationAt.of_comp_left (hgb _) ((hfa z).congr ?_)
      (hg.mdifferentiable (by simp) _) (hT.mdifferentiableAt (by simp))
    filter_upwards [hf.contMDiff.continuous.continuousAt.eventually
      (hg.isOpen_range.eventually_mem (x := f z) ⟨y, hy⟩)] with w hw
    exact invFun_eq hw
  · unfold differential at hbij
    rw [mfderiv_eq_fderiv] at hbij
    intro h0
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot.2 hbij.1))).ne_zero h0

end Canon
