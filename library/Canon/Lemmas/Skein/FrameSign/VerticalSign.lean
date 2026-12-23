/-
The frame sign of the vertical band over a simple closed curve of an immersed surface.
-/
import Canon.Lemmas.Skein.FrameSign.Presentation
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# The frame sign of the vertical band over a curve of an immersed surface

Let `j` be an immersion of a surface `S` in `ℝ³` with a continuous transverse field `N`, and
let `τ` be the parallelization of the thickened surface `S × ℝ` that sends a tangent vector
`(w, a)` at `(x, s)` to `dj_x w + a N x`.  Over a simple closed curve `γ` of `S` stands the
vertical band `γ × [-1, 1]`, a framed knot of the thickened surface.  Its frames along its core
are the frames of the velocity vectors of `γ` for the immersion
(`Skein.FrameSign.immersionFrame`), so the frame sign of the band is the opposite of the value
of the spin structure of the immersed surface on the tangent lift of `γ`.

## Main results

* `Skein.isBandFamily_verticalBand_circle`, `Skein.bandSet_verticalBand_circle`: the vertical
  band over a simple closed curve parametrised by the circle, as a family of one band.
* `Skein.FrameSign.bandFrame_verticalBand_circle`: its frames along the core.
* `Skein.FrameSign.frameSign_eq_neg_immersionSpin`: the frame sign of the vertical band over
  `γ` is minus the value of the spin structure on the tangent lift of `γ`.
-/

open Set Matrix FundamentalGroup

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The velocity of a curve run `2π` times faster is `2π` times the velocity of the curve. -/
theorem mfderiv_comp_two_pi_mul {c : ℝ → S} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c (2 * Real.pi * t)) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (2 * Real.pi * t)) t (1 : ℝ) : E) =
      (2 * Real.pi) • (mfderiv 𝓘(ℝ, ℝ) I c (2 * Real.pi * t) (1 : ℝ) : E) := by
  have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t :=
    hd.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp t hc hlin
  have h2' : fderiv ℝ (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) = 2 * Real.pi :=
    fderiv_apply_one_eq_deriv.trans hd.deriv
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) =
      (2 * Real.pi) • (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
    exact h2'
  have h3 : (mfderiv 𝓘(ℝ, ℝ) I (c ∘ fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) I c (2 * Real.pi * t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ)) :=
    congrArg (fun A : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace I _ => A (1 : ℝ)) h1
  rw [h2] at h3
  exact h3.trans ((mfderiv 𝓘(ℝ, ℝ) I c (2 * Real.pi * t)).map_smul (2 * Real.pi) (1 : ℝ))

/-- A simple closed curve parametrised by the circle has the same points as the curve of period
`1` that runs through it. -/
theorem range_comp_circleExp_two_pi_mul {X : Type*} (γ : Circle → X) :
    range (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) = range γ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨t / (2 * Real.pi), ?_⟩
    change γ (Circle.exp (2 * Real.pi * (t / (2 * Real.pi)))) = γ (Circle.exp t)
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- The vertical band of half-height `1` at height `0` over a smooth regular simple closed curve
in the interior of a surface, parametrised by the circle, is a family of one band. -/
theorem isBandFamily_verticalBand_circle {γ : C(Circle, S)} (hγi : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 =>
      verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1 := by
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * Real.pi * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => hγ.comp hlin) (fun _ t => ?_) (fun _ t h0 => ?_) (fun _ t t' h => ?_)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => hint _)
  · rw [mul_add, mul_one, Circle.exp_add_two_pi]
  · have h1 := mfderiv_comp_two_pi_mul (c := fun t : ℝ => γ (Circle.exp t)) (t := t)
      (hγ.mdifferentiableAt (by simp))
    have h2 : (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) t (1 : ℝ) : E) =
        0 := congrArg (fun A : ℝ →L[ℝ] E => A 1) h0
    rw [h1, smul_eq_zero] at h2
    exact hreg (2 * Real.pi * t)
      (ContinuousLinearMap.ext_ring (h2.resolve_left Real.two_pi_pos.ne'))
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγi h)
    refine ⟨-m, ?_⟩
    have h1 : 2 * Real.pi * (t' + m - t) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne'
    push_cast
    linarith

/-- The vertical band of half-height `1` at height `0` over a closed curve parametrised by the
circle sweeps out the product of the curve with the segment `[-1, 1]` of heights. -/
theorem bandSet_verticalBand_circle {X : Type*} (γ : Circle → X) :
    bandSet (fun _ : Fin 1 =>
      verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1) =
      range γ ×ˢ Icc (-1 : ℝ) 1 := by
  rw [bandSet_verticalBand_const_const
    (fun (_ : Fin 1) (t : ℝ) => γ (Circle.exp (2 * Real.pi * t))) 0 one_pos, iUnion_const,
    range_comp_circleExp_two_pi_mul, zero_sub, zero_add]

namespace FrameSign

open Manifold Manifold.PuncturedTangentBundle

variable [IsManifold I ∞ S] {j N : S → EuclideanSpace ℝ (Fin 3)}
  {τ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) → Fin 3 → ℝ}

/-- The frames along the core of the vertical band over a smooth regular closed curve `γ` of an
immersed surface, for the parallelization `(w, a) ↦ dj w + a N` of the thickened surface, are
the frames of the velocity vectors of `γ`. -/
theorem bandFrame_verticalBand_circle
    (hτ : ∀ (x : S) (s : ℝ) (w : E) (a : ℝ), τ ⟨(x, s), (w, a)⟩ =
      WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x w) + a • WithLp.ofLp (N x))
    {γ : C(Circle, S)} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) (t : ℝ) :
    bandFrame (I.prod 𝓘(ℝ, ℝ)) τ
        (verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1) (t, 0) =
      immersionFrame I j N (tangentLift γ hγ hreg (Circle.exp (2 * Real.pi * t))).1 := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) :=
    hγ.mdifferentiableAt (by simp)
  have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t :=
    (differentiableAt_id.const_mul _).mdifferentiableAt
  have hc2 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) t :=
    hc.comp t hlin
  have hD := mfderiv_verticalBand (I := I) (γ := fun t : ℝ => γ (Circle.exp (2 * Real.pi * t)))
    (h := fun _ => (0 : ℝ)) 1 (p := (t, 0)) hc2 (differentiableAt_const _)
  -- the velocity of the curve
  set w : E := mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) (1 : ℝ)
  have d1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1) (t, 0)
      (1, 0) : E × ℝ) = ((2 * Real.pi) • w, 0) := by
    rw [hD]
    refine Prod.ext (mfderiv_comp_two_pi_mul hc) ?_
    change deriv (fun _ : ℝ => (0 : ℝ)) t * 1 + 1 * 0 = 0
    simp
  have d2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1) (t, 0)
      (0, 1) : E × ℝ) = (0, 1) := by
    rw [hD]
    refine Prod.ext ?_ ?_
    · exact map_zero (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) t)
    · change deriv (fun _ : ℝ => (0 : ℝ)) t * 0 + 1 * 1 = 1
      simp
  have e1 : (⟨verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1 (t, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1) (t, 0)
        (1, 0)⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
      ⟨(γ (Circle.exp (2 * Real.pi * t)), 0 + 1 * 0), ((2 * Real.pi) • w, 0)⟩ :=
    congrArg (Bundle.TotalSpace.mk _) d1
  have e2 : (⟨verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1 (t, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (verticalBand (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (fun _ => 0) 1) (t, 0)
        (0, 1)⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
      ⟨(γ (Circle.exp (2 * Real.pi * t)), 0 + 1 * 0), ((0 : E), (1 : ℝ))⟩ :=
    congrArg (Bundle.TotalSpace.mk _) d2
  have e3 : (tangentLift γ hγ hreg (Circle.exp (2 * Real.pi * t))).1 =
      ⟨γ (Circle.exp (2 * Real.pi * t)), w⟩ :=
    congrArg (Bundle.TotalSpace.mk _) (mfderiv_circle_mul_exp γ (hγ.of_le (by simp)) _)
  rw [bandFrame, e1, e2, hτ, hτ, e3]
  set x : S := γ (Circle.exp (2 * Real.pi * t))
  have k1 : WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x ((2 * Real.pi) • w)) +
      (0 : ℝ) • WithLp.ofLp (N x) = (2 * Real.pi) • immersionDeriv I j x w := by
    rw [zero_smul, add_zero]
    exact (immersionDeriv I j x).map_smul (2 * Real.pi) w
  have k2 : WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x (0 : E)) +
      (1 : ℝ) • WithLp.ofLp (N x) =
      (0 : ℝ) • immersionDeriv I j x w + (1 : ℝ) • WithLp.ofLp (N x) :=
    congrArg (· + (1 : ℝ) • WithLp.ofLp (N x))
      ((immersionDeriv I j x).map_zero.trans (zero_smul ℝ _).symm)
  have h1 := flagFrame_smul_add (immersionDeriv I j x w) (WithLp.ofLp (N x)) Real.two_pi_pos 0
    one_pos
  exact (congrArg₂ flagFrame k1 k2).trans h1

variable [Fact (Module.finrank ℝ E = 2)] [T2Space S]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- **The frame sign of the vertical band over a curve.**  Let `j` be an immersion of a
connected orientable surface `S` in `ℝ³` with a continuous transverse field `N`, and let `τ` be
a parallelization of the thickened surface that sends a tangent vector `(w, a)` at `(x, s)` to
`dj_x w + a N x`.  For a smooth regular simple closed curve `γ` in the interior of `S`, the
frame sign of a framed link whose underlying set is the product of `γ` with the segment
`[-1, 1]` of heights is minus the value of the spin structure of the immersed surface on the
elements of the fundamental group that represent the tangent lift of `γ`. -/
theorem frameSign_eq_neg_immersionSpin
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    [ConnectedSpace S] (ho : Manifold.IsOrientableB I S)
    (hτ : IsParallelization (I.prod 𝓘(ℝ, ℝ)) τ)
    (hτ' : ∀ (x : S) (s : ℝ) (w : E) (a : ℝ), τ ⟨(x, s), (w, a)⟩ =
      WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x w) + a • WithLp.ofLp (N x))
    {γ : C(Circle, S)} (hγi : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) {v₀ : PuncturedTangentBundle I S}
    {h : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hh : RepresentsLoop h (tangentLift γ hγ hreg))
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hK : (K : Set (S × ℝ)) = range γ ×ˢ Icc (-1 : ℝ) 1) :
    K.frameSign (I.prod 𝓘(ℝ, ℝ)) τ =
      -(immersionSpin hj hN hinj htr ho v₀).toMonoidHom h := by
  rw [immersionSpin_eq_seg hj hN hinj htr ho hh,
    FramedLink.frameSign_eq hτ (isBandFamily_verticalBand_circle hγi hγ hreg hint)
      (hK.trans (bandSet_verticalBand_circle γ).symm),
    linkSignOf, Fin.prod_univ_one, bandSign, bandLoop]
  exact congrArg (fun F : ℝ → Frame => -seg F 0 1)
    (funext fun t => bandFrame_verticalBand_circle hτ' hγ hreg t)

end FrameSign

end Skein
