/-
The skein module of the real line: there is no framed link but the empty one.
-/
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.ModuleLift

/-!
# The skein module of the real line

A band is an immersed piece of surface, and no surface is immersed in a line.  Hence the real
line has no framed link but the empty one, there is no skein relation, and the skein module of
the line is free of rank one, spanned by the class of the empty link, for every ring of
coefficients and every unit.  This is the smallest model in which skein modules can be computed
by hand.

## Main results

* `Skein.FramedLink.eq_empty_of_real`: every framed link of the real line is empty.
* `Skein.SkeinModule.realCoeff`: the coefficient of the empty link, a linear functional on the
  skein module of the line.
* `Skein.SkeinModule.eq_realCoeff_smul`: every skein of the line is its coefficient times the
  class of the empty link.
* `Skein.SkeinModule.mk_empty_ne_zero_of_real`: over a nontrivial ring the class of the empty
  link of the line is not zero.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- The real line has no framed link but the empty one. -/
theorem FramedLink.eq_empty_of_real (L : FramedLink 𝓘(ℝ, ℝ) ℝ) : L = ∅ := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  apply FramedLink.ext
  rw [FramedLink.coe_empty]
  have hL' : (L : Set ℝ) = bandSet b := hL
  rw [hL']
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨i, s, t, ht, -⟩
  have hinj := hb.2.2.1 i s t ht
  have h1 : Module.finrank ℝ (ℝ × ℝ) ≤ Module.finrank ℝ ℝ :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (b i) (s, t)).toLinearMap) hinj
  simp at h1

namespace SkeinModule

variable (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) (R : Type*) [CommRing R] (A : Rˣ)

/-- The coefficient of the empty link in a skein of the real line: the linear functional on the
skein module of the line which is `1` on the class of the empty link. -/
noncomputable def realCoeff : SkeinModule o R A →ₗ[R] R :=
  lift o R A (fun _ => (1 : R)) (fun _ _ _ => rfl)
    (fun Lp _ _ h => by
      have hp := h.nonempty.1
      rw [FramedLink.eq_empty_of_real Lp, FramedLink.coe_empty] at hp
      exact absurd hp Set.not_nonempty_empty)
    (fun _ L' h => by
      have hp := h.nonempty
      rw [FramedLink.eq_empty_of_real L', FramedLink.coe_empty] at hp
      exact absurd hp Set.not_nonempty_empty)

/-- The coefficient of the class of a framed link of the line is `1`. -/
theorem realCoeff_mk (L : FramedLink 𝓘(ℝ, ℝ) ℝ) : realCoeff o R A (mk o R A L) = 1 :=
  lift_mk o R A _ _ _ _ L

/-- Every skein of the real line is its coefficient times the class of the empty link. -/
theorem eq_realCoeff_smul (x : SkeinModule o R A) : x = realCoeff o R A x • mk o R A ∅ := by
  refine induction_on o R A (p := fun x => x = realCoeff o R A x • mk o R A ∅) x (fun L => ?_)
    (fun x y hx hy => ?_) (fun r x hx => ?_)
  · rw [realCoeff_mk, one_smul, FramedLink.eq_empty_of_real L]
  · rw [map_add, add_smul, ← hx, ← hy]
  · rw [map_smul, smul_assoc, ← hx]

/-- Over a nontrivial ring the class of the empty link of the real line is not zero, for every
unit `A`. -/
theorem mk_empty_ne_zero_of_real [Nontrivial R] : mk o R A ∅ ≠ 0 := by
  intro h
  have h1 := realCoeff_mk o R A ∅
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end SkeinModule

end Skein
