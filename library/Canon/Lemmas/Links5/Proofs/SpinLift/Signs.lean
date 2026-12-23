/-
Spin groups and spin lifts contain the same matrices over the simple closed curves.
-/
import Canon.Lemmas.Links5.Proofs.SpinLift.Curves
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroupExists
import Canon.Models.Published5.SpinLift

/-!
# The matrices over the simple closed curves

Let a punctured surface be immersed in space with a transverse field.  The frames along a closed
curve of the surface have a sign, the value of the spin structure of the immersion on the tangent
vectors of the curve.  Over a simple closed curve the spin groups of the classical limit and the
spin lifts for this spin structure contain the same matrix, the tangent lift times this sign.

## Main definitions

* `Links5.SpinLift.curveSign`: the sign of the frames along a closed curve.
* `Links5.SpinLift.puncturedSpin`: the spin structure of the punctured surface.

## Main statements

* `Links5.SpinLift.signMatrix_mul_mem`: the matrix of a simple closed curve in a spin group.
* `Links5.SpinLift.signMatrix_mul_mem_of_isSpinLift`: the matrix of a closed curve in a spin lift.
-/

open UpperHalfPlane Teichmuller Set Skein.FrameSign Skein.RogerYang.Classical
open Manifold.PuncturedTangentBundle
open scoped Manifold ContDiff MatrixGroups EuclideanSpace

noncomputable section

namespace Links5.SpinLift

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- The sign of the frames along a closed curve of the punctured surface. -/
def curveSign (ι : S → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (γ : C(Circle, S)) : ℤˣ :=
  seg (fun t => immersionFrame (𝓡 2) j N ⟨ι (γ (Circle.exp (2 * Real.pi * t))),
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => ι (γ (Circle.exp (2 * Real.pi * s)))) t (1 : ℝ)⟩) 0 1

/-- The velocity of a closed curve of the punctured surface, seen in the closed surface. -/
theorem velocity_eq (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι) {γ : C(Circle, S)}
    (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => γ (Circle.exp t)) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => ι (γ (Circle.exp (2 * Real.pi * s)))) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = (2 * Real.pi) •
        (mfderiv (𝓡 2) (𝓡 2) ι (γ (Circle.exp (2 * Real.pi * t)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 2)) := by
  have h1 := Skein.mfderiv_comp_two_pi_mul (c := fun t : ℝ => ι (γ (Circle.exp t))) (t := t)
    ((hι.contMDiff.comp hsm).mdifferentiableAt (by simp))
  rw [h1]
  refine congrArg ((2 * Real.pi) • ·) ?_
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
    (mfderiv_comp (2 * Real.pi * t) (hι.contMDiff.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp)))

/-- Over a simple closed curve a spin group contains the tangent lift times the sign of the
frames. -/
theorem signMatrix_mul_mem (h : IsSpinGroup ι j N p Γ) (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι)
    (hιi : Function.Injective ι) {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {l : C(ℝ, ℍ)} {T : SL(2, ℝ)} (hl : ∀ s, p (l s) = γ (Circle.exp (2 * Real.pi * s)))
    (hc : ContDiff ℝ 1 fun t => (l t : ℂ)) (hl' : ∀ t, deriv (fun s => (l s : ℂ)) t ≠ 0)
    (hT : IsTangentLift l T) : signMatrix (curveSign ι j N γ) * T ∈ Γ := by
  obtain ⟨M, hM, hMT, hMl⟩ := exists_deck h.isUniformization (periodic γ) hl hc hl' hT
  have hs := h.simple_loop (fun s => ι (γ (Circle.exp (2 * Real.pi * s))))
    ((hι.contMDiff.comp hsm).comp (contDiff_const.mul contDiff_id).contMDiff) (fun t h0 => ?_)
    (periodic (ι ∘ γ)) (fun s t e => ?_) l M (fun t => congrArg ι (hl t)) hM
    (by simpa using hMl 0)
  · change _ ∧ curveSign ι j N γ = -1 ∨ _ ∧ 2 ≤ ((curveSign ι j N γ : ℤ) : ℝ) * _ at hs
    rcases eq_neg_one_or_two_le_trace h.isUniformization hinj hl hc hl' hT with ⟨h0, rfl⟩ | ⟨h0, h2⟩
    · rw [(hs.resolve_right fun h1 => h1.1 h0).2]
      simp [signMatrix, Γ.one_mem]
    · have h3 := (hs.resolve_left fun h1 => h0 h1.1).2
      rcases hMT with rfl | rfl <;> rcases Int.units_eq_one_or (curveSign ι j N γ) with e | e <;>
        rw [e] at h3 ⊢
      · rwa [map_one, one_mul]
      · push_cast at h3
        linarith
      · simp at h3
        linarith
      · rwa [signMatrix_neg_one, neg_one_mul]
  · rw [velocity_eq hι hsm, smul_eq_zero] at h0
    have h1 := ((hι _).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1
      (h0.resolve_left Real.two_pi_pos.ne')
    exact hreg _ (ContinuousLinearMap.ext_ring h1)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj (hιi e.symm))
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩

/-- The differential of the immersion of the punctured surface. -/
theorem mfderiv_comp_apply (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (x : S) (w : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (j ∘ ι) x w =
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j (ι x) (mfderiv (𝓡 2) (𝓡 2) ι x w) :=
  DFunLike.congr_fun (mfderiv_comp x (hj.mdifferentiableAt (by simp))
    (hι.contMDiff.mdifferentiableAt (by simp))) w

variable [IsManifold (𝓡 2) ∞ S]

/-- The spin structure of the punctured surface immersed in space by `j`, with the transverse field
`N`. -/
def puncturedSpin (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    [ConnectedSpace S] (ho : Manifold.IsOrientableB (𝓡 2) S)
    (v₀ : Manifold.PuncturedTangentBundle (𝓡 2) S) : Surface.SpinStructureB (𝓡 2) S v₀ :=
  immersionSpin (j := j ∘ ι) (N := N ∘ ι) (hj.comp hι.contMDiff) (hN.comp hι.contMDiff.continuous)
    (fun x w w' h => by
      rw [mfderiv_comp_apply hι hj, mfderiv_comp_apply hι hj] at h
      exact ((hι x).mfderivToContinuousLinearEquiv (by simp)).injective (hinj _ h))
    (fun x ⟨w, hw⟩ => htr (ι x) ⟨_, (mfderiv_comp_apply hι hj x w).symm.trans hw⟩) ho v₀

/-- The value of the spin structure on the tangent vectors of a closed curve is the sign of the
frames along the curve. -/
theorem puncturedSpin_eq (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    [ConnectedSpace S] (ho : Manifold.IsOrientableB (𝓡 2) S)
    {v₀ : Manifold.PuncturedTangentBundle (𝓡 2) S} {γ : C(Circle, S)}
    (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {g : FundamentalGroup (Manifold.PuncturedTangentBundle (𝓡 2) S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg)) :
    (puncturedSpin hι hj hN hinj htr ho v₀).toMonoidHom g = curveSign ι j N γ := by
  refine (immersionSpin_eq_seg _ _ _ _ ho hg).trans
    (congrArg (fun F : ℝ → Frame => seg F 0 1) (funext fun t => ?_))
  set x : S := γ (Circle.exp (2 * Real.pi * t))
  set w : EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) (1 : ℝ)
  have h1 : (tangentLift γ hsm hreg (Circle.exp (2 * Real.pi * t))).1 = ⟨x, w⟩ :=
    congrArg (Bundle.TotalSpace.mk _) (Manifold.mfderiv_circle_mul_exp γ (hsm.of_le (by simp)) _)
  have h2 : immersionDeriv (𝓡 2) (j ∘ ι) x w =
      immersionDeriv (𝓡 2) j (ι x) (mfderiv (𝓡 2) (𝓡 2) ι x w) :=
    congrArg WithLp.ofLp (mfderiv_comp_apply hι hj x w)
  have h3 := congrArg (immersionDeriv (𝓡 2) j (ι x)) (velocity_eq hι hsm t)
  have h4 := flagFrame_smul_add (immersionDeriv (𝓡 2) (j ∘ ι) x w) (WithLp.ofLp (N (ι x)))
    Real.two_pi_pos 0 one_pos
  rw [zero_smul, one_smul, zero_add] at h4
  rw [h1]
  refine h4.symm.trans (congrArg (flagFrame · _) ?_)
  rw [h2, ← map_smul]
  exact h3.symm

/-- A spin lift contains, over every closed curve, the tangent lift times the sign of the frames. -/
theorem signMatrix_mul_mem_of_isSpinLift (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    [ConnectedSpace S] (ho : Manifold.IsOrientableB (𝓡 2) S)
    {v₀ : Manifold.PuncturedTangentBundle (𝓡 2) S}
    (h : Published5.IsSpinLift (puncturedSpin hι hj hN hinj htr ho v₀) p Γ) {γ : C(Circle, S)}
    (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {l : C(ℝ, ℍ)} {T : SL(2, ℝ)} (hl : ∀ s, p (l s) = γ (Circle.exp (2 * Real.pi * s)))
    (hc : ContDiff ℝ 1 fun t => (l t : ℂ)) (hl' : ∀ t, deriv (fun s => (l s : ℂ)) t ≠ 0)
    (hT : IsTangentLift l T) : signMatrix (curveSign ι j N γ) * T ∈ Γ := by
  have := Published5.SpinLiftModel.pathConnectedSpace_vec
  have := (Published5.SpinLiftModel.push_surjective h.isLocalDiffeomorph
    h.isUniformization.2.1.surjective).pathConnectedSpace
    (Published5.SpinLiftModel.continuous_push h.isLocalDiffeomorph)
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift γ hsm hreg)
  obtain ⟨h1, h2⟩ := h.mem_of_curve γ hsm hreg g T hg
    (isHolonomyLift h.isUniformization (periodic γ) hl hc hl' hT)
  rw [puncturedSpin_eq hι hj hN hinj htr ho hsm hreg hg] at h1 h2
  rcases Int.units_eq_one_or (curveSign ι j N γ) with e | e
  · rw [e, map_one, one_mul]
    exact h1 e
  · rw [e, signMatrix_neg_one, neg_one_mul]
    exact h2 e

end Links5.SpinLift
