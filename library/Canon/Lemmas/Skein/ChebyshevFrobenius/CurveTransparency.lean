/-
Level curves of an annulus and embedded circles as parametrised simple closed curves.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Skein.CurveClassProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Simple closed curves of a surface: level curves and embedded circles

Two sources of parametrised simple closed curves (`Skein.KCF.IsLoop`) of a surface `S`, with
their classes in the skein algebra of `S`.

* `Skein.KCF.isLoop_level_and_curveClass_eq`: every level curve `t ↦ τ (t, v)` of an annulus `τ`
  of the surface is a simple closed curve, and its class is the class of the core `t ↦ τ (t, 0)`
  of the annulus.
* `Skein.KCF.isLoop_comp_exp`: a smooth embedded circle `γ : C(Circle, S)`, run through once in
  unit time, is a simple closed curve with the same image.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A level curve of an annulus is a simple closed curve. -/
theorem isLoop_level {τ : ℝ × ℝ → S} (hτ : IsBandFamily I (fun _ : Fin 1 => τ)) {v : ℝ}
    (hv : |v| ≤ 1) : IsLoop I (fun t => τ (t, v)) :=
  ⟨hτ.contMDiff_level 0 v, hτ.periodic_level 0 v, hτ.mfderiv_level_ne_zero 0 hv,
    fun t t' e => (hτ.2.2.2.1 0 0 t v t' v hv hv e).2.2, fun t => hτ.2.2.2.2 0 t v hv⟩

/-- The level curves of an annulus of a surface are simple closed curves with the class of the
core of the annulus: a level curve is a parallel copy of the core. -/
theorem isLoop_level_and_curveClass_eq [T2Space S] [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    {τ : ℝ × ℝ → S} (hτ : IsBandFamily I (fun _ : Fin 1 => τ)) {v : ℝ} (hv : |v| ≤ 1)
    (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ) :
    IsLoop I (fun t => τ (t, v)) ∧
      curveClass o R A (range fun t => τ (t, v)) = curveClass o R A (range fun t => τ (t, 0)) := by
  have hl := isLoop_level hτ hv
  refine ⟨hl, ?_⟩
  obtain ⟨B, hB⟩ := exists_framedLink_iUnion_range_prod_Icc (I := I)
    (γ := fun _ : Fin 1 => fun s : ℝ => τ (s, v)) (fun _ => hl.contMDiff) (fun _ => hl.periodic)
    (fun _ => hl.mfderiv_ne_zero)
    (fun j j' t t' e => ⟨Subsingleton.elim j j', hl.eq_add_int t t' e⟩)
    (fun _ => hl.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  have hB' : (B : Set (S × ℝ)) = (range fun s : ℝ => τ (s, v)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hB, iUnion_const]
  have h1 := mk_iUnion_level_eq_pow o R A hτ 0 (k := 1) (c := fun _ => v) (fun _ => hv)
    (Function.injective_of_subsingleton _) (B := B) (by rw [hB', iUnion_const])
  rw [curveClass_eq_mk_of_coe_eq o R A hB', h1, pow_one]

/-- A smooth embedded circle in the interior of `S`, run through once in unit time, is a simple
closed curve, with the same image. -/
theorem isLoop_comp_exp (γ : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    IsLoop I (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) ∧
      (range fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) = range γ := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hm : ∀ t : ℝ, HasFDerivAt (fun t : ℝ => 2 * Real.pi * t)
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) t := fun t =>
    (hasFDerivAt_id t).const_mul (2 * Real.pi)
  refine ⟨⟨?_, ?_, ?_, ?_, fun t => hint _⟩, ?_⟩
  · exact hsm.comp (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * Real.pi * t)
  · intro t
    change γ (Circle.exp (2 * Real.pi * (t + 1))) = γ (Circle.exp (2 * Real.pi * t))
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  · intro t h0
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) :=
      hsm.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t :=
      (hm t).differentiableAt.mdifferentiableAt
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) t =
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t) :=
      mfderiv_comp t h1 h2
    rw [hcomp, mfderiv_eq_fderiv, (hm t).fderiv] at h0
    have h3 : ∀ y : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t)
        (2 * Real.pi * y) = 0 := fun y =>
      congrArg (fun f : ℝ →L[ℝ] TangentSpace I (γ (Circle.exp (2 * Real.pi * t))) => f y) h0
    refine himm (2 * Real.pi * t) (ContinuousLinearMap.ext fun x => ?_)
    have h4 := h3 ((show ℝ from x) / (2 * Real.pi))
    rwa [mul_div_cancel₀ _ hπ] at h4
  · intro t t' e
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj e)
    refine ⟨-k, ?_⟩
    have h1 : 2 * Real.pi * t' = 2 * Real.pi * (t - k) := by rw [mul_sub, hk]; ring
    rw [mul_left_cancel₀ hπ h1]
    push_cast
    ring
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨z, rfl⟩
      refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
      change γ (Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi)))) = γ z
      rw [mul_div_cancel₀ _ hπ, Circle.exp_arg]

end Skein.KCF
