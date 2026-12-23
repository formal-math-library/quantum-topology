/-
The perturbation lemma for families of closed curves with transversal double points.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The perturbation lemma for curves with transversal double points

A singular link is an immersion of circles whose only multiple points are transversal double
points.  This file proves that a small deformation of such a curve, or of a compact family of
such curves, which keeps the `j`-th double point on the wall `u j = 0` of the parameter space
and moves its two branches apart at non-zero speed across that wall, has no other multiple
points: the curve with parameter `u` has exactly the double points of the walls through `u`.

Everything is stated for raw curves: a family of `c` closed curves is a map
`X : F → (Fin k → ℝ) → Fin c → ℝ → E`, periodic of period `2π` in the last variable, where `F` is
a finite-dimensional space of auxiliary parameters `τ`, and `Fin k → ℝ` is the space of the `k`
deformation parameters.  Two parameter points `p q : Fin c × ℝ` are the same point of the
circles when `p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)`.

## Main results

* `Vassiliev.Perturbation.eventually_eq_of_hasStrictFDerivAt`: a map of a finite-dimensional
  space that is strictly differentiable at a point with injective derivative is injective near
  that point.
* `Vassiliev.Perturbation.eventually_deriv_ne_zero`: deformations of immersions are immersions.
* `Vassiliev.Perturbation.eventually_eq_iff`: the perturbation lemma.
* `Vassiliev.Perturbation.eventually_frame_mem`: open conditions on the two velocities at a
  double point and the velocity of separation persist.
* `Vassiliev.Perturbation.exists_pos_forall_abs_le`: the three statements on a cube
  `|u j| ≤ δ`.

The proof has no estimates: near a point of the diagonal and near a double point the claim is
the injectivity of a map with injective derivative, elsewhere it is continuity, and compactness
of the parameter set and of a period of the circles makes the neighbourhoods uniform.
-/

open scoped ContDiff Topology
open Real Filter Set

namespace Vassiliev.Perturbation

section LocalInjectivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map that is strictly differentiable at a point of a finite-dimensional space, with
injective derivative there, is injective near that point. -/
theorem eventually_eq_of_hasStrictFDerivAt {f : E → F} {f' : E →L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hinj : Function.Injective f') :
    ∀ᶠ p : E × E in 𝓝 (a, a), f p.1 = f p.2 → p.1 = p.2 := by
  obtain ⟨K, hK, hanti⟩ :=
    f'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : (0 : ℝ) < (K : ℝ)⁻¹ / 2 := by positivity
  filter_upwards [hf.isLittleO.def hc] with p hp h
  have h1 : ‖f' (p.1 - p.2)‖ ≤ (K : ℝ)⁻¹ / 2 * ‖p.1 - p.2‖ := by
    have h0 : f p.1 - f p.2 - f' (p.1 - p.2) = -f' (p.1 - p.2) := by rw [h]; simp
    rwa [h0, norm_neg] at hp
  have h2 : ‖p.1 - p.2‖ ≤ K * ‖f' (p.1 - p.2)‖ := by
    have := hanti.le_mul_dist (p.1 - p.2) 0
    simpa [dist_eq_norm] using this
  have h3 : ‖p.1 - p.2‖ ≤ ‖p.1 - p.2‖ / 2 := by
    calc ‖p.1 - p.2‖ ≤ K * ‖f' (p.1 - p.2)‖ := h2
      _ ≤ K * ((K : ℝ)⁻¹ / 2 * ‖p.1 - p.2‖) := by gcongr
      _ = ‖p.1 - p.2‖ / 2 := by field_simp
  have h4 : ‖p.1 - p.2‖ = 0 := by linarith [norm_nonneg (p.1 - p.2)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

end LocalInjectivity

section Periodicity

variable {F E : Type*} {c k : ℕ} {X : F → (Fin k → ℝ) → Fin c → ℝ → E}

/-- Two parameter points of `c` circles, each circle being `ℝ` modulo `2π`, are the same point. -/
private def Same (p q : Fin c × ℝ) : Prop := p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)

private theorem Same.symm {p q : Fin c × ℝ} (h : Same p q) : Same q p := by
  obtain ⟨h1, m, hm⟩ := h
  exact ⟨h1.symm, -m, by push_cast; linarith⟩

private theorem Same.trans {p q r : Fin c × ℝ} (h : Same p q) (h' : Same q r) : Same p r := by
  obtain ⟨h1, m, hm⟩ := h
  obtain ⟨h2, m', hm'⟩ := h'
  exact ⟨h1.trans h2, m + m', by push_cast; linarith⟩

/-- The coincidences allowed at the deformation parameter `u`, when `a l` and `b l` are the two
parameter points of the `l`-th double point, which is present on the wall `u l = 0`: two
parameter points are matched when they are the same point, or the two points of a double point
whose wall contains `u`. -/
private def Matched (a b : Fin k → Fin c × ℝ) (u : Fin k → ℝ) (p q : Fin c × ℝ) : Prop :=
  Same p q ∨ ∃ l, u l = 0 ∧ ((Same p (a l) ∧ Same q (b l)) ∨ (Same p (b l) ∧ Same q (a l)))

private theorem Matched.congr {a b : Fin k → Fin c × ℝ} {u : Fin k → ℝ} {p q p' q' : Fin c × ℝ}
    (h : Matched a b u p q) (hp : Same p p') (hq : Same q q') : Matched a b u p' q' := by
  rcases h with h | ⟨l, hl, h | h⟩
  · exact Or.inl ((hp.symm.trans h).trans hq)
  · exact Or.inr ⟨l, hl, Or.inl ⟨hp.symm.trans h.1, hq.symm.trans h.2⟩⟩
  · exact Or.inr ⟨l, hl, Or.inr ⟨hp.symm.trans h.1, hq.symm.trans h.2⟩⟩

private theorem exists_int_sub_mem_Icc (t : ℝ) :
    ∃ m : ℤ, t - m * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨⌊t / (2 * π)⌋, ?_, ?_⟩
  · have := Int.floor_le (t / (2 * π))
    have h3 : (⌊t / (2 * π)⌋ : ℝ) * (2 * π) ≤ t := by
      calc (⌊t / (2 * π)⌋ : ℝ) * (2 * π) ≤ t / (2 * π) * (2 * π) := by gcongr
        _ = t := by field_simp
    linarith
  · have := Int.lt_floor_add_one (t / (2 * π))
    have h3 : t < ((⌊t / (2 * π)⌋ : ℝ) + 1) * (2 * π) := by
      calc t = t / (2 * π) * (2 * π) := by field_simp
        _ < ((⌊t / (2 * π)⌋ : ℝ) + 1) * (2 * π) := by gcongr
    linarith

private theorem apply_add_int_mul (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (τ : F)
    (u : Fin k → ℝ) (i : Fin c) (t : ℝ) (m : ℤ) : X τ u i (t + m * (2 * π)) = X τ u i t :=
  (show Function.Periodic (X τ u i) (2 * π) from hper τ u i).int_mul m t

private theorem apply_sub_int_mul (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (τ : F)
    (u : Fin k → ℝ) (i : Fin c) (t : ℝ) (m : ℤ) : X τ u i (t - m * (2 * π)) = X τ u i t := by
  have := apply_add_int_mul hper τ u i (t - m * (2 * π)) m
  rw [sub_add_cancel] at this
  exact this.symm

private theorem apply_eq_of_same (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (τ : F)
    (u : Fin k → ℝ) {p q : Fin c × ℝ} (h : Same p q) : X τ u p.1 p.2 = X τ u q.1 q.2 := by
  obtain ⟨h1, m, hm⟩ := h
  have h2 : p.2 = q.2 + m * (2 * π) := by linarith
  rw [h1, h2, apply_add_int_mul hper]

end Periodicity

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {c k : ℕ}

section Derivatives

variable {X : F → (Fin k → ℝ) → Fin c → ℝ → E}

/-- The derivative along the curve, read off the derivative of the joint map. -/
theorem hasDerivAt_curve (i : Fin c)
    (hX : ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    (τ : F) (u : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (X τ u i)
      (fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2) (τ, u, t) (0, 0, 1)) t := by
  have hG := ((hX.differentiable one_ne_zero) (τ, u, t)).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => ((τ, u, s) : F × (Fin k → ℝ) × ℝ)) (0, 0, 1) t :=
    (hasDerivAt_const t τ).prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
  exact hG.comp_hasDerivAt t hγ

/-- The derivative in the `l`-th deformation parameter, read off the derivative of the joint
map. -/
theorem hasDerivAt_param (i : Fin c)
    (hX : ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    (τ : F) (u : Fin k → ℝ) (t : ℝ) (l : Fin k) :
    HasDerivAt (fun x : ℝ => X τ (Function.update u l x) i t)
      (fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2) (τ, u, t)
        (0, Pi.single l 1, 0)) (u l) := by
  have hG := ((hX.differentiable one_ne_zero) (τ, u, t)).hasFDerivAt
  have hγ : HasDerivAt (fun x : ℝ => ((τ, Function.update u l x, t) : F × (Fin k → ℝ) × ℝ))
      (0, Pi.single l 1, 0) (u l) :=
    (hasDerivAt_const (u l) τ).prodMk ((hasDerivAt_update u l (u l)).prodMk
      (hasDerivAt_const (u l) t))
  have hG' : HasFDerivAt (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
      (fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2) (τ, u, t))
      ((fun x : ℝ => ((τ, Function.update u l x, t) : F × (Fin k → ℝ) × ℝ)) (u l)) := by
    simpa using hG
  exact hG'.comp_hasDerivAt (u l) hγ

end Derivatives

section Main

variable {X : F → (Fin k → ℝ) → Fin c → ℝ → E} {T : Set F}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem deriv_add_int_mul (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (τ : F)
    (u : Fin k → ℝ) (i : Fin c) (t : ℝ) (m : ℤ) :
    deriv (X τ u i) (t + m * (2 * π)) = deriv (X τ u i) t := by
  rw [← deriv_comp_add_const]
  congr 1
  funext x
  exact apply_add_int_mul hper τ u i x m

/-- Small deformations of immersions are immersions, uniformly over a compact set of
parameters. -/
theorem eventually_deriv_ne_zero
    (hX : ∀ i, ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (hT : IsCompact T)
    (himm : ∀ τ ∈ T, ∀ i t, deriv (X τ 0 i) t ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ i t, deriv (X τ u i) t ≠ 0 := by
  have key : ∀ i, ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ y ∈ T ×ˢ Icc (0 : ℝ) (2 * π),
      deriv (X y.1 u i) y.2 ≠ 0 := by
    intro i
    apply (hT.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨τ0, t0⟩ ⟨hτ0, -⟩
    have hcont : Continuous fun z : (Fin k → ℝ) × F × ℝ => deriv (X z.2.1 z.1 i) z.2.2 := by
      have : (fun z : (Fin k → ℝ) × F × ℝ => deriv (X z.2.1 z.1 i) z.2.2) = fun z =>
          fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2) (z.2.1, z.1, z.2.2)
            (0, 0, 1) := by
        funext z
        exact (hasDerivAt_curve i (hX i) _ _ _).deriv
      rw [this]
      exact (((hX i).continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    exact hcont.continuousAt.eventually_ne (himm τ0 hτ0 i t0)
  filter_upwards [eventually_all.2 key] with u hu τ hτ i t
  obtain ⟨m, hm⟩ := exists_int_sub_mem_Icc t
  rw [← sub_add_cancel t (m * (2 * π)), deriv_add_int_mul hper]
  exact hu i (τ, t - m * (2 * π)) ⟨hτ, hm⟩

variable [FiniteDimensional ℝ F]

/-- Near a point where the curve has non-zero velocity, the curves of the family are injective,
uniformly in the parameters. -/
private theorem eventually_diag (i : Fin c)
    (hX : ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    {τ0 : F} {u0 : Fin k → ℝ} {s0 : ℝ} (h0 : deriv (X τ0 u0 i) s0 ≠ 0) :
    ∀ᶠ p : (F × (Fin k → ℝ) × ℝ) × (F × (Fin k → ℝ) × ℝ) in 𝓝 ((τ0, u0, s0), (τ0, u0, s0)),
      p.1.1 = p.2.1 → p.1.2.1 = p.2.2.1 →
        X p.1.1 p.1.2.1 i p.1.2.2 = X p.2.1 p.2.2.1 i p.2.2.2 → p.1.2.2 = p.2.2.2 := by
  set G : F × (Fin k → ℝ) × ℝ → E := fun w => X w.1 w.2.1 i w.2.2 with hG
  set G' := fderiv ℝ G (τ0, u0, s0) with hG'
  have h3 : HasStrictFDerivAt G G' (τ0, u0, s0) := hX.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h1 : HasStrictFDerivAt (fun w : F × (Fin k → ℝ) × ℝ => w.1)
      (ContinuousLinearMap.fst ℝ F ((Fin k → ℝ) × ℝ)) (τ0, u0, s0) := hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun w : F × (Fin k → ℝ) × ℝ => w.2.1)
      ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ F ((Fin k → ℝ) × ℝ))) (τ0, u0, s0) :=
    hasStrictFDerivAt_snd.fst
  have hs := h1.prodMk (h2.prodMk h3)
  have hv : G' (0, 0, 1) ≠ 0 := by
    rw [← (hasDerivAt_curve i hX τ0 u0 s0).deriv]
    exact h0
  have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ F ((Fin k → ℝ) × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ F ((Fin k → ℝ) × ℝ))).prod G')) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dτ, du, ds⟩ h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply,
      Prod.mk_eq_zero] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2
    have h4 : ((0, 0, ds) : F × (Fin k → ℝ) × ℝ) = ds • ((0, 0, 1) : F × (Fin k → ℝ) × ℝ) := by
      simp
    rw [h4, map_smul, smul_eq_zero] at h3
    have h5 : ds = 0 := h3.resolve_right hv
    simp [h5]
  filter_upwards [eventually_eq_of_hasStrictFDerivAt hs hinj] with p hp e1 e2 e3
  have := hp (Prod.ext e1 (Prod.ext e2 e3))
  exact congrArg (fun w => w.2.2) this

/-- Near a transversal double point that persists on the wall `u l = 0` and is left
transversally, the curves of the family meet only on the wall and only at the double point,
uniformly in the parameters.  The conclusion is the injectivity near the double point of the
map `(τ, u, s, t) ↦ (τ, u with u l := 0, X τ u ia s - X τ u ib t)`. -/
private theorem eventually_dp (ia ib : Fin c) (l : Fin k)
    (hXa : ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 ia w.2.2)
    (hXb : ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 ib w.2.2)
    {τ0 : F} {u0 : Fin k → ℝ} {sa sb : ℝ}
    (h0 : LinearIndependent ℝ ![deriv (X τ0 u0 ia) sa, deriv (X τ0 u0 ib) sb,
      deriv (fun x => X τ0 (Function.update u0 l x) ia sa) (u0 l) -
        deriv (fun x => X τ0 (Function.update u0 l x) ib sb) (u0 l)]) :
    ∀ᶠ p : (F × (Fin k → ℝ) × ℝ × ℝ) × (F × (Fin k → ℝ) × ℝ × ℝ) in
      𝓝 ((τ0, u0, sa, sb), (τ0, u0, sa, sb)),
      p.1.1 = p.2.1 → Function.update p.1.2.1 l 0 = Function.update p.2.2.1 l 0 →
        X p.1.1 p.1.2.1 ia p.1.2.2.1 - X p.1.1 p.1.2.1 ib p.1.2.2.2 =
          X p.2.1 p.2.2.1 ia p.2.2.2.1 - X p.2.1 p.2.2.1 ib p.2.2.2.2 → p.1 = p.2 := by
  set Ga : F × (Fin k → ℝ) × ℝ → E := fun w => X w.1 w.2.1 ia w.2.2 with hGa
  set Gb : F × (Fin k → ℝ) × ℝ → E := fun w => X w.1 w.2.1 ib w.2.2 with hGb
  set Ga' := fderiv ℝ Ga (τ0, u0, sa) with hGa'
  set Gb' := fderiv ℝ Gb (τ0, u0, sb) with hGb'
  -- the linear maps picking the arguments of the two branches
  let La : F × (Fin k → ℝ) × ℝ × ℝ →L[ℝ] F × (Fin k → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ F _).prod
      (((ContinuousLinearMap.fst ℝ (Fin k → ℝ) _).comp (ContinuousLinearMap.snd ℝ F _)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ F _))))
  let Lb : F × (Fin k → ℝ) × ℝ × ℝ →L[ℝ] F × (Fin k → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ F _).prod
      (((ContinuousLinearMap.fst ℝ (Fin k → ℝ) _).comp (ContinuousLinearMap.snd ℝ F _)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ F _))))
  -- setting the `l`-th coordinate to zero
  let Z : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) l).comp (ContinuousLinearMap.proj l)
  have hZ : ∀ u : Fin k → ℝ, Z u = Function.update u l 0 := by
    intro u
    ext j
    by_cases hj : j = l
    · subst hj
      simp [Z]
    · simp [Z, hj]
  have hLa : ∀ w : F × (Fin k → ℝ) × ℝ × ℝ, La w = (w.1, w.2.1, w.2.2.1) := fun w => rfl
  have hLb : ∀ w : F × (Fin k → ℝ) × ℝ × ℝ, Lb w = (w.1, w.2.1, w.2.2.2) := fun w => rfl
  have h3a : HasStrictFDerivAt Ga Ga' (La (τ0, u0, sa, sb)) :=
    hXa.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h3b : HasStrictFDerivAt Gb Gb' (Lb (τ0, u0, sa, sb)) :=
    hXb.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h1 : HasStrictFDerivAt (fun w : F × (Fin k → ℝ) × ℝ × ℝ => w.1)
      (ContinuousLinearMap.fst ℝ F ((Fin k → ℝ) × ℝ × ℝ)) (τ0, u0, sa, sb) :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun w : F × (Fin k → ℝ) × ℝ × ℝ => Z w.2.1)
      (Z.comp ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ F ((Fin k → ℝ) × ℝ × ℝ)))) (τ0, u0, sa, sb) :=
    (Z.comp ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ F ((Fin k → ℝ) × ℝ × ℝ)))).hasStrictFDerivAt
  have h3 : HasStrictFDerivAt (fun w : F × (Fin k → ℝ) × ℝ × ℝ => Ga (La w) - Gb (Lb w))
      (Ga'.comp La - Gb'.comp Lb) (τ0, u0, sa, sb) :=
    (h3a.comp (τ0, u0, sa, sb) La.hasStrictFDerivAt).sub
      (h3b.comp (τ0, u0, sa, sb) Lb.hasStrictFDerivAt)
  have hs := h1.prodMk (h2.prodMk h3)
  -- the three independent vectors
  have hv1 : Ga' (0, 0, 1) = deriv (X τ0 u0 ia) sa := (hasDerivAt_curve ia hXa τ0 u0 sa).deriv.symm
  have hv2 : Gb' (0, 0, 1) = deriv (X τ0 u0 ib) sb := (hasDerivAt_curve ib hXb τ0 u0 sb).deriv.symm
  have hv3 : Ga' (0, Pi.single l 1, 0) - Gb' (0, Pi.single l 1, 0) =
      deriv (fun x => X τ0 (Function.update u0 l x) ia sa) (u0 l) -
        deriv (fun x => X τ0 (Function.update u0 l x) ib sb) (u0 l) := by
    rw [(hasDerivAt_param ia hXa τ0 u0 sa l).deriv, (hasDerivAt_param ib hXb τ0 u0 sb l).deriv]
  rw [← hv1, ← hv2, ← hv3] at h0
  have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ F ((Fin k → ℝ) × ℝ × ℝ)).prod
      ((Z.comp ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ F ((Fin k → ℝ) × ℝ × ℝ)))).prod
          (Ga'.comp La - Gb'.comp Lb))) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dτ, du, ds, dt⟩ h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply,
      Prod.mk_eq_zero, sub_apply, hLa, hLb] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1
    have hdu : du = Pi.single l (du l) := by
      rw [hZ] at h2
      ext j
      by_cases hj : j = l
      · subst hj; simp
      · have := congrFun h2 j
        simp [hj] at this
        simp [hj, this]
    have e0 : du l • (Pi.single l (1 : ℝ) : Fin k → ℝ) = du := by
      conv_rhs => rw [hdu]
      ext j
      simp [Pi.single_apply]
    have e1 : ((0, du, ds) : F × (Fin k → ℝ) × ℝ) =
        du l • ((0, Pi.single l 1, 0) : F × (Fin k → ℝ) × ℝ) + ds • (0, 0, 1) := by
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, smul_eq_mul,
        mul_one, mul_zero, e0]
    have e2 : ((0, du, dt) : F × (Fin k → ℝ) × ℝ) =
        du l • ((0, Pi.single l 1, 0) : F × (Fin k → ℝ) × ℝ) + dt • (0, 0, 1) := by
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, smul_eq_mul,
        mul_one, mul_zero, e0]
    rw [e1, e2, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at h3
    have h4 := Fintype.linearIndependent_iff.1 h0 ![ds, -dt, du l] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [← h3]
      simp only [smul_sub, neg_smul]
      abel)
    have h5 : ds = 0 := by simpa using h4 0
    have h6 : dt = 0 := by simpa using h4 1
    have h7 : du l = 0 := by simpa using h4 2
    rw [hdu, h5, h6, h7]
    simp
  filter_upwards [eventually_eq_of_hasStrictFDerivAt hs hinj] with p hp e1 e2 e3
  refine hp (Prod.ext e1 (Prod.ext ?_ ?_))
  · simpa [hZ] using e2
  · simpa [hLa, hLb] using e3

/-- The perturbation lemma for coincidences, with the two parameter points of the `l`-th double
point called `a l` and `b l`. -/
private theorem eventually_coincidence
    (hX : ∀ i, ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (hT : IsCompact T)
    {a b : Fin k → Fin c × ℝ}
    (himm : ∀ τ ∈ T, ∀ i t, deriv (X τ 0 i) t ≠ 0)
    (hcoin : ∀ τ ∈ T, ∀ p q : Fin c × ℝ, X τ 0 p.1 p.2 = X τ 0 q.1 q.2 →
      Same p q ∨ ∃ l, (Same p (a l) ∧ Same q (b l)) ∨ (Same p (b l) ∧ Same q (a l)))
    (hwall : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ l, u l = 0 →
      X τ u (a l).1 (a l).2 = X τ u (b l).1 (b l).2)
    (hind : ∀ τ ∈ T, ∀ l, LinearIndependent ℝ ![deriv (X τ 0 (a l).1) (a l).2,
      deriv (X τ 0 (b l).1) (b l).2,
      deriv (fun x => X τ (Function.update 0 l x) (a l).1 (a l).2) 0 -
        deriv (fun x => X τ (Function.update 0 l x) (b l).1 (b l).2) 0]) :
    ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ p q : Fin c × ℝ,
      X τ u p.1 p.2 = X τ u q.1 q.2 ↔ Matched a b u p q := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  -- the direction from right to left
  have hback : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ p q : Fin c × ℝ,
      Matched a b u p q → X τ u p.1 p.2 = X τ u q.1 q.2 := by
    filter_upwards [hwall] with u hu τ hτ p q h
    rcases h with h | ⟨l, hl, h | h⟩
    · exact apply_eq_of_same hper τ u h
    · rw [apply_eq_of_same hper τ u h.1, apply_eq_of_same hper τ u h.2]
      exact hu τ hτ l hl
    · rw [apply_eq_of_same hper τ u h.1, apply_eq_of_same hper τ u h.2]
      exact (hu τ hτ l hl).symm
  -- the direction from left to right, for parameters in one period
  have key : ∀ i j : Fin c, ∀ᶠ u in 𝓝 (0 : Fin k → ℝ),
      ∀ y ∈ T ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)),
        X y.1 u i y.2.1 = X y.1 u j y.2.2 → Matched a b u (i, y.2.1) (j, y.2.2) := by
    intro i j
    have key' : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ),
        ∀ y ∈ T ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)), y.1 ∈ T →
          X y.1 u i y.2.1 = X y.1 u j y.2.2 → Matched a b u (i, y.2.1) (j, y.2.2) := by
      apply (hT.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      rintro ⟨τ0, s0, t0⟩ ⟨hτ0, -⟩
      by_cases heq : X τ0 0 i s0 = X τ0 0 j t0
      · rcases hcoin τ0 hτ0 (i, s0) (j, t0) heq with hsame | ⟨l, hl | hl⟩
        · -- near the diagonal
          obtain ⟨hij, m, hm⟩ := hsame
          have hij' : i = j := hij
          subst hij'
          have hm' : s0 = t0 + m * (2 * π) := by
            have := hm
            simp only at this
            linarith
          have hd := eventually_diag i (hX i) (himm τ0 hτ0 i s0)
          have hφ : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
              (((z.2.1, z.1, z.2.2.1), (z.2.1, z.1, z.2.2.2 + m * (2 * π))) :
                (F × (Fin k → ℝ) × ℝ) × (F × (Fin k → ℝ) × ℝ)) := by fun_prop
          have hφ0 : (fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
              (((z.2.1, z.1, z.2.2.1), (z.2.1, z.1, z.2.2.2 + m * (2 * π))) :
                (F × (Fin k → ℝ) × ℝ) × (F × (Fin k → ℝ) × ℝ))) (0, (τ0, s0, t0)) =
              ((τ0, 0, s0), (τ0, 0, s0)) := by
            simp [hm']
          have hd' := (hφ.tendsto (0, (τ0, s0, t0))).eventually (hφ0 ▸ hd)
          filter_upwards [hd'] with z hz _ hzeq
          have h1 := hz rfl rfl (by rw [apply_add_int_mul hper]; exact hzeq)
          exact Or.inl ⟨rfl, m, by simp only at h1 ⊢; linarith⟩
        · -- near a double point, branches in order
          obtain ⟨⟨hia, m, hm⟩, ⟨hjb, m', hm'⟩⟩ := hl
          have hia' : i = (a l).1 := hia
          have hjb' : j = (b l).1 := hjb
          subst hia' hjb'
          have hm1 : s0 - m * (2 * π) = (a l).2 := by simp only at hm; linarith
          have hm1' : t0 - m' * (2 * π) = (b l).2 := by simp only at hm'; linarith
          have hd := eventually_dp (a l).1 (b l).1 l (hX _) (hX _) (u0 := 0) (hind τ0 hτ0 l)
          have hφ : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
              (((z.2.1, z.1, z.2.2.1 - m * (2 * π), z.2.2.2 - m' * (2 * π)),
                (z.2.1, Function.update z.1 l 0, (a l).2, (b l).2)) :
                (F × (Fin k → ℝ) × ℝ × ℝ) × (F × (Fin k → ℝ) × ℝ × ℝ)) := by
            have : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) => Function.update z.1 l 0 :=
              continuous_fst.update l continuous_const
            fun_prop
          have hφ0 : (fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
              (((z.2.1, z.1, z.2.2.1 - m * (2 * π), z.2.2.2 - m' * (2 * π)),
                (z.2.1, Function.update z.1 l 0, (a l).2, (b l).2)) :
                (F × (Fin k → ℝ) × ℝ × ℝ) × (F × (Fin k → ℝ) × ℝ × ℝ))) (0, (τ0, s0, t0)) =
              ((τ0, 0, (a l).2, (b l).2), (τ0, 0, (a l).2, (b l).2)) := by
            simp [hm1, hm1']
          have hd' := (hφ.tendsto (0, (τ0, s0, t0))).eventually (hφ0 ▸ hd)
          have hψ : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) => Function.update z.1 l 0 :=
            continuous_fst.update l continuous_const
          have hψ0 : (fun z : (Fin k → ℝ) × (F × ℝ × ℝ) => Function.update z.1 l 0)
              (0, (τ0, s0, t0)) = 0 := by simp
          have hw' := (hψ.tendsto (0, (τ0, s0, t0))).eventually (hψ0 ▸ hwall)
          filter_upwards [hd', hw'] with z hz hw hzT hzeq
          have hw1 := hw z.2.1 hzT l (by simp)
          have h1 := hz rfl (by simp) (by
            rw [apply_sub_int_mul hper, apply_sub_int_mul hper, hzeq, hw1, sub_self, sub_self])
          simp only [Prod.mk.injEq] at h1
          obtain ⟨-, h2, h3, h4⟩ := h1
          have hul : z.1 l = 0 := by
            have := congrFun h2 l
            simpa using this
          exact Or.inr ⟨l, hul, Or.inl ⟨⟨rfl, m, by simp only; linarith⟩,
            ⟨rfl, m', by simp only; linarith⟩⟩⟩
        · -- near a double point, branches exchanged
          obtain ⟨⟨hib, m, hm⟩, ⟨hja, m', hm'⟩⟩ := hl
          have hib' : i = (b l).1 := hib
          have hja' : j = (a l).1 := hja
          subst hib' hja'
          have hm1 : s0 - m * (2 * π) = (b l).2 := by simp only at hm; linarith
          have hm1' : t0 - m' * (2 * π) = (a l).2 := by simp only at hm'; linarith
          have hd := eventually_dp (a l).1 (b l).1 l (hX _) (hX _) (u0 := 0) (hind τ0 hτ0 l)
          have hφ : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
              (((z.2.1, z.1, z.2.2.2 - m' * (2 * π), z.2.2.1 - m * (2 * π)),
                (z.2.1, Function.update z.1 l 0, (a l).2, (b l).2)) :
                (F × (Fin k → ℝ) × ℝ × ℝ) × (F × (Fin k → ℝ) × ℝ × ℝ)) := by
            have : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) => Function.update z.1 l 0 :=
              continuous_fst.update l continuous_const
            fun_prop
          have hφ0 : (fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
              (((z.2.1, z.1, z.2.2.2 - m' * (2 * π), z.2.2.1 - m * (2 * π)),
                (z.2.1, Function.update z.1 l 0, (a l).2, (b l).2)) :
                (F × (Fin k → ℝ) × ℝ × ℝ) × (F × (Fin k → ℝ) × ℝ × ℝ))) (0, (τ0, s0, t0)) =
              ((τ0, 0, (a l).2, (b l).2), (τ0, 0, (a l).2, (b l).2)) := by
            simp [hm1, hm1']
          have hd' := (hφ.tendsto (0, (τ0, s0, t0))).eventually (hφ0 ▸ hd)
          have hψ : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) => Function.update z.1 l 0 :=
            continuous_fst.update l continuous_const
          have hψ0 : (fun z : (Fin k → ℝ) × (F × ℝ × ℝ) => Function.update z.1 l 0)
              (0, (τ0, s0, t0)) = 0 := by simp
          have hw' := (hψ.tendsto (0, (τ0, s0, t0))).eventually (hψ0 ▸ hwall)
          filter_upwards [hd', hw'] with z hz hw hzT hzeq
          have hw1 := hw z.2.1 hzT l (by simp)
          have h1 := hz rfl (by simp) (by
            rw [apply_sub_int_mul hper, apply_sub_int_mul hper, ← hzeq, hw1, sub_self, sub_self])
          simp only [Prod.mk.injEq] at h1
          obtain ⟨-, h2, h3, h4⟩ := h1
          have hul : z.1 l = 0 := by
            have := congrFun h2 l
            simpa using this
          exact Or.inr ⟨l, hul, Or.inr ⟨⟨rfl, m, by simp only; linarith⟩,
            ⟨rfl, m', by simp only; linarith⟩⟩⟩
      · -- away from the coincidences of the central curve
        have hc : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
            X z.2.1 z.1 i z.2.2.1 - X z.2.1 z.1 j z.2.2.2 :=
          ((hX i).continuous.comp (by fun_prop : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
            ((z.2.1, z.1, z.2.2.1) : F × (Fin k → ℝ) × ℝ))).sub
          ((hX j).continuous.comp (by fun_prop : Continuous fun z : (Fin k → ℝ) × (F × ℝ × ℝ) =>
            ((z.2.1, z.1, z.2.2.2) : F × (Fin k → ℝ) × ℝ)))
        filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.2 heq)] with z hz _ hzeq
        exact absurd (sub_eq_zero.2 hzeq) hz
    filter_upwards [key'] with u hu y hy
    exact hu y hy hy.1
  have key2 : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ i j : Fin c,
      ∀ y ∈ T ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)),
        X y.1 u i y.2.1 = X y.1 u j y.2.2 → Matched a b u (i, y.2.1) (j, y.2.2) :=
    eventually_all.2 fun i => eventually_all.2 fun j => key i j
  filter_upwards [hback, key2] with u hb hu τ hτ p q
  refine ⟨fun h => ?_, hb τ hτ p q⟩
  obtain ⟨m, hm⟩ := exists_int_sub_mem_Icc p.2
  obtain ⟨m', hm'⟩ := exists_int_sub_mem_Icc q.2
  have h1 := hu p.1 q.1 (τ, p.2 - m * (2 * π), q.2 - m' * (2 * π)) ⟨hτ, hm, hm'⟩ (by
    simp only
    rw [apply_sub_int_mul hper, apply_sub_int_mul hper]
    exact h)
  exact h1.congr ⟨rfl, -m, by push_cast; simp⟩ ⟨rfl, -m', by push_cast; simp⟩

/-- **Perturbation lemma.**  Let `X τ u` be a family of closed curves (`c` circles, each the line
modulo `2π`) in a normed space, depending on a parameter `τ` in a compact set `T` of a
finite-dimensional space and on `k` deformation parameters `u`, jointly of class `C¹`.  Suppose
that every central curve `X τ 0`, `τ ∈ T`, is an immersion whose only multiple points are `k`
double points, the `j`-th one at the fixed parameter points `br j true` and `br j false`; that
the `j`-th double point persists on the wall `u j = 0`; and that at `u = 0` the two velocities at
the `j`-th double point and the velocity at which the two branches separate as `u j` varies are
linearly independent.  Then for all `u` close to `0` and all `τ ∈ T`, two parameter points have
the same image under `X τ u` exactly when they are the same point of the circles or the two
parameter points of a double point whose wall contains `u`. -/
theorem eventually_eq_iff {br : Fin k → Bool → Fin c × ℝ}
    (hX : ∀ i, ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (hT : IsCompact T)
    (himm : ∀ τ ∈ T, ∀ i t, deriv (X τ 0 i) t ≠ 0)
    (hcoin : ∀ τ ∈ T, ∀ p q : Fin c × ℝ, X τ 0 p.1 p.2 = X τ 0 q.1 q.2 →
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
        ∃ j b, (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * π)) ∧
          q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * π))
    (hwall : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ j, u j = 0 →
      X τ u (br j true).1 (br j true).2 = X τ u (br j false).1 (br j false).2)
    (hind : ∀ τ ∈ T, ∀ j, LinearIndependent ℝ ![deriv (X τ 0 (br j true).1) (br j true).2,
      deriv (X τ 0 (br j false).1) (br j false).2,
      deriv (fun x => X τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 -
        deriv (fun x => X τ (Function.update 0 j x) (br j false).1 (br j false).2) 0]) :
    ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ p q : Fin c × ℝ,
      X τ u p.1 p.2 = X τ u q.1 q.2 ↔
        (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
          ∃ j b, u j = 0 ∧ (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * π)) ∧
            q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * π) := by
  have hcoin' : ∀ τ ∈ T, ∀ p q : Fin c × ℝ, X τ 0 p.1 p.2 = X τ 0 q.1 q.2 →
      Same p q ∨ ∃ l, (Same p (br l true) ∧ Same q (br l false)) ∨
        (Same p (br l false) ∧ Same q (br l true)) := by
    intro τ hτ p q h
    rcases hcoin τ hτ p q h with h1 | ⟨j, b, h1, h2⟩
    · exact Or.inl h1
    · cases b
      · exact Or.inr ⟨j, Or.inr ⟨h1, h2⟩⟩
      · exact Or.inr ⟨j, Or.inl ⟨h1, h2⟩⟩
  filter_upwards [eventually_coincidence (a := fun l => br l true) (b := fun l => br l false)
    hX hper hT himm hcoin' hwall hind] with u hu τ hτ p q
  rw [hu τ hτ p q]
  constructor
  · rintro (h1 | ⟨l, hl, h1 | h1⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨l, true, hl, h1.1, h1.2⟩
    · exact Or.inr ⟨l, false, hl, h1.1, h1.2⟩
  · rintro (h1 | ⟨j, b, hj, h1, h2⟩)
    · exact Or.inl h1
    · cases b
      · exact Or.inr ⟨j, hj, Or.inr ⟨h1, h2⟩⟩
      · exact Or.inr ⟨j, hj, Or.inl ⟨h1, h2⟩⟩

omit [FiniteDimensional ℝ F] in
/-- The two velocities at the `j`-th pair of parameter points and the velocity at which the two
branches separate as `u j` varies depend continuously on the parameters; so a condition on
these three vectors that is open and holds at `u = 0` for all `τ` in a compact set `T` holds for
all `u` close to `0` and all `τ ∈ T`.  Examples of open conditions: the three vectors are
linearly independent; in an oriented three-dimensional space, they form a positive basis. -/
theorem eventually_frame_mem {br : Fin k → Bool → Fin c × ℝ}
    (hX : ∀ i, ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    (hT : IsCompact T) {O : Set (Fin 3 → E)} (hO : IsOpen O)
    (h0 : ∀ τ ∈ T, ∀ j, ![deriv (X τ 0 (br j true).1) (br j true).2,
      deriv (X τ 0 (br j false).1) (br j false).2,
      deriv (fun x => X τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 -
        deriv (fun x => X τ (Function.update 0 j x) (br j false).1 (br j false).2) 0] ∈ O) :
    ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ j, ![deriv (X τ u (br j true).1) (br j true).2,
      deriv (X τ u (br j false).1) (br j false).2,
      deriv (fun x => X τ (Function.update u j x) (br j true).1 (br j true).2) (u j) -
        deriv (fun x => X τ (Function.update u j x) (br j false).1 (br j false).2) (u j)] ∈ O := by
  suffices key : ∀ j, ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T,
      ![deriv (X τ u (br j true).1) (br j true).2, deriv (X τ u (br j false).1) (br j false).2,
        deriv (fun x => X τ (Function.update u j x) (br j true).1 (br j true).2) (u j) -
          deriv (fun x => X τ (Function.update u j x) (br j false).1 (br j false).2) (u j)] ∈ O by
    filter_upwards [eventually_all.2 key] with u hu τ hτ j
    exact hu j τ hτ
  intro j
  apply hT.eventually_forall_of_forall_eventually
  intro τ0 hτ0
  have hc : Continuous fun z : (Fin k → ℝ) × F =>
      ![deriv (X z.2 z.1 (br j true).1) (br j true).2,
        deriv (X z.2 z.1 (br j false).1) (br j false).2,
        deriv (fun x => X z.2 (Function.update z.1 j x) (br j true).1 (br j true).2) (z.1 j) -
          deriv (fun x => X z.2 (Function.update z.1 j x) (br j false).1 (br j false).2)
            (z.1 j)] := by
    have e : (fun z : (Fin k → ℝ) × F =>
        ![deriv (X z.2 z.1 (br j true).1) (br j true).2,
          deriv (X z.2 z.1 (br j false).1) (br j false).2,
          deriv (fun x => X z.2 (Function.update z.1 j x) (br j true).1 (br j true).2) (z.1 j) -
            deriv (fun x => X z.2 (Function.update z.1 j x) (br j false).1 (br j false).2)
              (z.1 j)]) = fun z =>
        ![fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 (br j true).1 w.2.2)
            (z.2, z.1, (br j true).2) (0, 0, 1),
          fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 (br j false).1 w.2.2)
            (z.2, z.1, (br j false).2) (0, 0, 1),
          fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 (br j true).1 w.2.2)
            (z.2, z.1, (br j true).2) (0, Pi.single j 1, 0) -
          fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 (br j false).1 w.2.2)
            (z.2, z.1, (br j false).2) (0, Pi.single j 1, 0)] := by
      funext z
      rw [(hasDerivAt_curve _ (hX _) _ _ _).deriv, (hasDerivAt_curve _ (hX _) _ _ _).deriv,
        (hasDerivAt_param _ (hX _) _ _ _ _).deriv, (hasDerivAt_param _ (hX _) _ _ _ _).deriv]
    rw [e]
    have h1 : ∀ (i : Fin c) (s : ℝ) (v : F × (Fin k → ℝ) × ℝ), Continuous fun z : (Fin k → ℝ) × F =>
        fderiv ℝ (fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2) (z.2, z.1, s) v :=
      fun i s v => (((hX i).continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
        continuous_const
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h1 _ _ _
    · exact h1 _ _ _
    · exact (h1 _ _ _).sub (h1 _ _ _)
  exact hc.continuousAt.eventually (hO.mem_nhds (h0 τ0 hτ0 j))

/-- **Perturbation lemma**, with a uniform size.  In the situation of
`Vassiliev.Perturbation.eventually_eq_iff` there is `δ > 0` such that for every `u` in the cube
`|u j| ≤ δ` and every `τ ∈ T` the curve `X τ u` is an immersion whose coincidences are exactly
the double points of the walls containing `u`, and the two velocities at each pair of parameter
points remain linearly independent of the velocity at which the branches separate. -/
theorem exists_pos_forall_abs_le {br : Fin k → Bool → Fin c × ℝ}
    (hX : ∀ i, ContDiff ℝ 1 fun w : F × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2)
    (hper : ∀ τ u i t, X τ u i (t + 2 * π) = X τ u i t) (hT : IsCompact T)
    (himm : ∀ τ ∈ T, ∀ i t, deriv (X τ 0 i) t ≠ 0)
    (hcoin : ∀ τ ∈ T, ∀ p q : Fin c × ℝ, X τ 0 p.1 p.2 = X τ 0 q.1 q.2 →
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
        ∃ j b, (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * π)) ∧
          q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * π))
    (hwall : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ j, u j = 0 →
      X τ u (br j true).1 (br j true).2 = X τ u (br j false).1 (br j false).2)
    (hind : ∀ τ ∈ T, ∀ j, LinearIndependent ℝ ![deriv (X τ 0 (br j true).1) (br j true).2,
      deriv (X τ 0 (br j false).1) (br j false).2,
      deriv (fun x => X τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 -
        deriv (fun x => X τ (Function.update 0 j x) (br j false).1 (br j false).2) 0]) :
    ∃ δ > 0, ∀ u : Fin k → ℝ, (∀ j, |u j| ≤ δ) → ∀ τ ∈ T,
      (∀ i t, deriv (X τ u i) t ≠ 0) ∧
      (∀ p q : Fin c × ℝ, X τ u p.1 p.2 = X τ u q.1 q.2 ↔
        (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
          ∃ j b, u j = 0 ∧ (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * π)) ∧
            q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * π)) ∧
      ∀ j, LinearIndependent ℝ ![deriv (X τ u (br j true).1) (br j true).2,
        deriv (X τ u (br j false).1) (br j false).2,
        deriv (fun x => X τ (Function.update u j x) (br j true).1 (br j true).2) (u j) -
          deriv (fun x => X τ (Function.update u j x) (br j false).1 (br j false).2) (u j)] := by
  have h1 := eventually_deriv_ne_zero hX hper hT himm
  have h2 := eventually_eq_iff hX hper hT himm hcoin hwall hind
  have h3 := eventually_frame_mem (br := br) hX hT
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := E) (ι := Fin 3)) hind
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨ε / 2, by positivity, fun u hu τ hτ => ?_⟩
  have hu' : dist u 0 < ε := by
    rw [dist_zero_right]
    have : ‖u‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      simpa [Real.norm_eq_abs] using hu j
    linarith
  obtain ⟨g1, g2, g3⟩ := H hu'
  exact ⟨g1 τ hτ, g2 τ hτ, g3 τ hτ⟩

end Main

end Vassiliev.Perturbation
