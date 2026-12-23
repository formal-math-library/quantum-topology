/-
The double of an annulus with rims on the seam is a torus.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Doubled annuli

An annulus that meets the seam of a doubling in its two rims has a torus as preimage in the
double, the second coordinate of the torus running up the first copy and down the second.

## Main results

* `LowDimensionalTopology.Doubling.exists_torus_preimage`: the preimage is a torus over the same circles.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval

namespace LowDimensionalTopology.Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M)

/-- The height on the annulus of a point of the circle. -/
def circleHeight (w : Circle) : I :=
  ⟨Real.arccos (w : ℂ).re / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_nonneg,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

/-- The height is continuous. -/
theorem continuous_circleHeight : Continuous circleHeight :=
  ((Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)).div_const
    _).subtype_mk _

/-- The real part is the cosine of the height. -/
theorem cos_circleHeight (w : Circle) : Real.cos (Real.pi * circleHeight w) = (w : ℂ).re := by
  show Real.cos (Real.pi * (Real.arccos (w : ℂ).re / Real.pi)) = _
  have h : |(w : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe w).le
  rw [mul_div_cancel₀ _ Real.pi_pos.ne', Real.cos_arccos (abs_le.1 h).1 (abs_le.1 h).2]

/-- The height is at an end exactly on the real axis. -/
theorem circleHeight_eq_iff (w : Circle) :
    (circleHeight w = 0 ∨ circleHeight w = 1) ↔ (w : ℂ).im = 0 := by
  have hsq := Complex.normSq_apply (w : ℂ)
  rw [Circle.normSq_coe] at hsq
  constructor
  · intro h
    have h' : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h <;> rw [← cos_circleHeight, h]
      · simp
      · simp
    rcases h' with h' | h' <;> rw [h'] at hsq <;> exact mul_self_eq_zero.1 (by linarith)
  · intro h
    rw [h, mul_zero, add_zero] at hsq
    rcases mul_self_eq_one_iff.1 hsq.symm with h' | h'
    · exact .inl (Subtype.ext (by simp [circleHeight, h']))
    · refine .inr (Subtype.ext ?_)
      simp [circleHeight, h', Real.pi_pos.ne']

/-- **The double of an annulus is a torus.**  An annulus whose rims are its points on the seam has
as preimage a torus lying over it circle by circle. -/
theorem exists_torus_preimage [T2Space M] (j : C(Circle × I, X)) (hj : Injective j)
    (hrim : ∀ p, j p ∈ D.seam ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ h : C(Canon.Torus, M), IsEmbedding h ∧ range h = D.fold ⁻¹' range j ∧
      ∀ z w, D.fold (h (z, w)) = j (z, circleHeight w) := by
  let P : Bool → Canon.Torus → M := fun b p => D.copy b (j (p.1, circleHeight p.2))
  have hP : ∀ b, Continuous (P b) := fun b => (D.copy b).continuous.comp
    (j.continuous.comp (continuous_fst.prodMk (continuous_circleHeight.comp continuous_snd)))
  have heq : ∀ p : Canon.Torus, (p.2 : ℂ).im = 0 → P false p = P true p := fun p hp =>
    D.copy_seam ((hrim _).2 ((circleHeight_eq_iff p.2).2 hp)) _ _
  let h : Canon.Torus → M := fun p => if 0 ≤ (p.2 : ℂ).im then P false p else P true p
  have him : Continuous fun p : Canon.Torus => (p.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous h := continuous_if_le continuous_const him (hP false).continuousOn
    (hP true).continuousOn fun p hp => heq p hp.symm
  have hfold : ∀ z w, D.fold (h (z, w)) = j (z, circleHeight w) := fun z w => by
    simp only [h]
    split_ifs <;> exact D.fold_copy _ _
  have hinj : Injective h := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ he
    have hf := congrArg D.fold he
    rw [hfold, hfold] at hf
    obtain ⟨rfl, hh⟩ := Prod.ext_iff.1 (hj hf)
    have hre : (w : ℂ).re = (w' : ℂ).re := by
      have h' : circleHeight w = circleHeight w' := hh
      rw [← cos_circleHeight, ← cos_circleHeight, h']
    have habs : (w : ℂ).im = (w' : ℂ).im ∨ (w : ℂ).im = -(w' : ℂ).im := by
      refine mul_self_eq_mul_self_iff.1 ?_
      have h1 := Complex.normSq_apply (w : ℂ)
      have h2 := Complex.normSq_apply (w' : ℂ)
      rw [Circle.normSq_coe] at h1 h2
      rw [hre] at h1
      linarith
    refine Prod.ext rfl (Circle.ext (Complex.ext hre ?_))
    by_contra hne
    have hneg := habs.resolve_left hne
    have hw0 : (w : ℂ).im ≠ 0 := fun h0 => hne (by
      rw [h0] at hneg ⊢
      linarith)
    have hseam : j (z, circleHeight w) ∉ D.seam :=
      fun hs => hw0 ((circleHeight_eq_iff w).1 ((hrim _).1 hs))
    simp only [h] at he
    split_ifs at he with h1 h2 h2
    · exact hne (by linarith)
    · exact absurd (D.eq_of_copy_eq he hseam) Bool.false_ne_true
    · exact absurd (D.eq_of_copy_eq he hseam).symm Bool.false_ne_true
    · exact hne (by linarith [lt_of_not_ge h1, lt_of_not_ge h2])
  refine ⟨⟨h, hc⟩, (hc.isClosedEmbedding hinj).isEmbedding,
    Subset.antisymm (range_subset_iff.2 fun p => ⟨_, (hfold p.1 p.2).symm⟩) ?_, hfold⟩
  intro y hy
  obtain ⟨b, x, rfl⟩ := D.exists_copy y
  rw [mem_preimage, D.fold_copy] at hy
  obtain ⟨⟨z, s⟩, rfl⟩ := hy
  have hs0 : 0 ≤ Real.pi * s := mul_nonneg Real.pi_nonneg s.2.1
  have hs1 : Real.pi * s ≤ Real.pi := mul_le_of_le_one_right Real.pi_nonneg s.2.2
  have hsin : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs1
  have hht : ∀ θ, θ = Real.pi * s ∨ θ = -(Real.pi * s) → circleHeight (Circle.exp θ) = s :=
    fun θ hθ => by
    refine Subtype.ext ?_
    show Real.arccos (Circle.exp θ : ℂ).re / Real.pi = s
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, show Real.cos θ = Real.cos (Real.pi * s) by
      rcases hθ with rfl | rfl <;> simp, Real.arccos_cos hs0 hs1,
      mul_div_cancel_left₀ _ Real.pi_pos.ne']
  cases b
  · refine ⟨(z, Circle.exp (Real.pi * s)), ?_⟩
    show h _ = _
    simp only [h]
    rw [if_pos (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; exact hsin)]
    simp only [P, hht _ (.inl rfl)]
  · refine ⟨(z, Circle.exp (-(Real.pi * s))), ?_⟩
    show h _ = _
    simp only [h]
    split_ifs with hi
    · rw [heq _ (le_antisymm (by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        linarith) hi)]
      simp only [P, hht _ (.inr rfl)]
    · simp only [P, hht _ (.inr rfl)]

/-- Two points with one fold are equal or flipped. -/
theorem eq_or_eq_flip {y y' : M} (h : D.fold y' = D.fold y) : y' = y ∨ y' = D.flip y := by
  obtain ⟨b, x, rfl⟩ := D.exists_copy y
  obtain ⟨b', x', rfl⟩ := D.exists_copy y'
  rw [D.fold_copy, D.fold_copy] at h
  subst h
  rw [D.flip_copy]
  cases b <;> cases b' <;> simp

/-- The height of the inverse is the height. -/
theorem circleHeight_inv (w : Circle) : circleHeight w⁻¹ = circleHeight w := by
  refine Subtype.ext ?_
  simp [circleHeight]

/-- **The flip turns the torus over an annulus over.** -/
theorem flip_torus {j : C(Circle × I, X)} {h : C(Canon.Torus, M)} (hh : IsEmbedding h)
    (hj : ∀ p, j p ∈ D.seam ↔ p.2 = 0 ∨ p.2 = 1)
    (hfold : ∀ z w, D.fold (h (z, w)) = j (z, circleHeight w)) (z w : Circle) :
    D.flip (h (z, w)) = h (z, w⁻¹) := by
  have hf : D.fold (h (z, w⁻¹)) = D.fold (h (z, w)) := by rw [hfold, hfold, circleHeight_inv]
  rcases D.eq_or_eq_flip hf with h' | h'
  · have hw : w⁻¹ = w := (Prod.ext_iff.1 (hh.injective h')).2
    have him : (w : ℂ).im = 0 := by
      have := congrArg (fun u : Circle => (u : ℂ).im) hw
      simp only [Circle.coe_inv_eq_conj, Complex.conj_im] at this
      linarith
    have hs : D.fold (h (z, w)) ∈ D.seam := by
      rw [hfold]
      exact (hj _).2 ((circleHeight_eq_iff w).2 him)
    rw [h']
    refine D.flip_eq_self_iff.2 ⟨_, hs, ?_⟩
    obtain ⟨b, x, hb⟩ := D.exists_copy (h (z, w))
    rw [← hb, D.fold_copy] at hs ⊢
    exact D.copy_seam hs _ _
  · exact h'.symm

end LowDimensionalTopology.Doubling

end
