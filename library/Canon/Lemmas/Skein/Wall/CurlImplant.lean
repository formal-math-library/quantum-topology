/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistCurlFields
import Canon.Lemmas.Skein.Wall.WallTrace

/-!
# A curl as a germ in a wall chart

The ribbon of a curl (`Skein.KRel.curlGerm`, `Skein.KRel.IsCurl`) is a germ which can be
implanted into a germ of a tangle through a wall chart: it is smooth, an immersion along its
core, its core is injective and stays in the box of the curl, and it is the standard vertical
band outside the curl.  A curl placed beside the wall has no point over the wall, so that the
germ with the curl implanted is in good position with respect to the wall, and exactly vertical
at the wall, when the given germ is (`Skein.KRel.IsCoreGood.of_eqOffArc`,
`Skein.KRel.isExactAtWall_of_eqOffArc_of_core_notMem`).

## Main results

* `Skein.KRel.IsCurl.contDiff_curlGerm`, `Skein.KRel.IsCurl.injective_fderiv_curlGerm`,
  `Skein.KRel.IsCurl.injective_curlGerm`, `Skein.KRel.IsCurl.curlGerm_mem_box`,
  `Skein.KRel.IsCurl.curlGerm_eq_of_notMem_Ioo`: the ribbon of a curl is a germ to implant.
* `Skein.KRel.IsCurl.curlGerm_notMem_wall`: a curl beside the wall has no point over the wall.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.KRel

namespace IsCurl

variable {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}

/-- The ribbon of a curl is smooth. -/
theorem contDiff_curlGerm (h : IsCurl X Y Z sE sW ρ) (z₀ d : ℝ) :
    ContDiff ℝ ∞ (curlGerm X Y Z z₀ d) := by
  have hsub : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 - d := _root_.contDiff_fst.sub contDiff_const
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const.add (h.contDiff_fst.comp hsub)
  · exact h.contDiff_snd.comp hsub
  · exact (contDiff_const.add (h.contDiff_height.comp hsub)).add _root_.contDiff_snd

/-- The ribbon of a curl is an immersion along its core. -/
theorem injective_fderiv_curlGerm (h : IsCurl X Y Z sE sW ρ) (z₀ d x : ℝ) :
    Injective (fderiv ℝ (curlGerm X Y Z z₀ d) (x, 0)) := by
  set M : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := curlGerm X Y Z z₀ d with hMdef
  have hd : HasFDerivAt M (fderiv ℝ M (x, 0)) (x, 0) :=
    ((h.contDiff_curlGerm z₀ d).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hsub : HasFDerivAt (fun p : ℝ × ℝ => p.1 - d) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) :=
    hasFDerivAt_fst.sub_const d
  have hcomp : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasFDerivAt (fun p : ℝ × ℝ => f (p.1 - d))
      (deriv f (x - d) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) := fun f hf =>
    HasDerivAt.comp_hasFDerivAt (h₂ := f) (f := fun p : ℝ × ℝ => p.1 - d) (x, 0)
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt hsub
  have hproj : ∀ i : Fin 3, HasFDerivAt (fun p : ℝ × ℝ => M p i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ M (x, 0)))
      (x, 0) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (x, 0) hd
  have h0 : HasFDerivAt (fun p : ℝ × ℝ => M p 0)
      (deriv X (x - d) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) :=
    (hcomp X h.contDiff_fst).const_add d
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => M p 1)
      (deriv Y (x - d) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) :=
    hcomp Y h.contDiff_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => M p 2)
      (deriv Z (x - d) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, 0) :=
    ((hcomp Z h.contDiff_height).const_add z₀).add hasFDerivAt_snd
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e0 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) ((hproj 0).unique h0)
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) ((hproj 1).unique h1)
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) ((hproj 2).unique h2)
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, smul_apply,
    ContinuousLinearMap.coe_fst', add_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    at e0 e1 e2
  have hv1 : v.1 = 0 := by
    rcases h.deriv_fst_ne_zero_or (x - d) with hne | hne
    · exact (mul_eq_zero.1 e0.symm).resolve_left hne
    · exact (mul_eq_zero.1 e1.symm).resolve_left hne
  rw [hv1, mul_zero, zero_add] at e2
  exact Prod.ext hv1 e2.symm

/-- The core of the ribbon of a curl is injective. -/
theorem injective_curlGerm (h : IsCurl X Y Z sE sW ρ) (z₀ d : ℝ) :
    Injective fun x : ℝ => curlGerm X Y Z z₀ d (x, 0) := by
  intro x x' hxx
  have e0 := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) hxx) 0
  have e2 := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) hxx) 2
  simp only [curlGerm] at e0 e2
  have e0' : X (x - d) = X (x' - d) := by simpa using e0
  have e2' : Z (x - d) = Z (x' - d) := by simpa using e2
  have e0'' : (1 - 1) * (x - d) + 1 * X (x - d) = (1 - 1) * (x' - d) + 1 * X (x' - d) := by
    rw [sub_self, zero_mul, zero_mul, one_mul, one_mul, e0']
  linarith [h.eq_of_unfold_eq ⟨zero_le_one, le_rfl⟩ e0'' e2']

/-- The first coordinate of a point of the ribbon of a curl over a window which contains the
curl lies in the window. -/
theorem curlGerm_fst_mem_Icc (h : IsCurl X Y Z sE sW ρ) (z₀ : ℝ) {d y₁ y₂ : ℝ}
    (h₁ : y₁ ≤ d - 2) (h₂ : d + 2 ≤ y₂) {x : ℝ} (hx : x ∈ Icc y₁ y₂) (t : ℝ) :
    curlGerm X Y Z z₀ d (x, t) 0 ∈ Icc y₁ y₂ := by
  have e0 : curlGerm X Y Z z₀ d (x, t) 0 = d + X (x - d) := by simp [curlGerm]
  rw [e0]
  rcases le_total |x - d| 2 with hle | hle
  · have := abs_le.1 (h.abs_fst_le (x - d) hle)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [(h.eq_of_two_le_abs (x - d) hle).1]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The core of the ribbon of a curl, of heights smaller than `H`, over a window which contains
the curl stays in the box of the window. -/
theorem curlGerm_mem_box (h : IsCurl X Y Z sE sW ρ) {η H : ℝ} (hZ : ∀ s, |Z s| ≤ η)
    (hηH : η < H) (z₀ : ℝ) {d y₁ y₂ : ℝ} (h₁ : y₁ ≤ d - 2) (h₂ : d + 2 ≤ y₂) :
    ∀ x ∈ Icc y₁ y₂, curlGerm X Y Z z₀ d (x, 0) 0 ∈ Icc y₁ y₂ ∧
      |curlGerm X Y Z z₀ d (x, 0) 1| < 2 ∧ |curlGerm X Y Z z₀ d (x, 0) 2 - z₀| < H := by
  intro x hx
  refine ⟨h.curlGerm_fst_mem_Icc z₀ h₁ h₂ hx 0, ?_, ?_⟩
  · have e1 : curlGerm X Y Z z₀ d (x, 0) 1 = Y (x - d) := by simp [curlGerm]
    rw [e1]
    exact (h.abs_snd_le _).trans_lt (by norm_num)
  · have e2 : curlGerm X Y Z z₀ d (x, 0) 2 - z₀ = Z (x - d) := by simp [curlGerm]
    rw [e2]
    exact (hZ _).trans_lt hηH

/-- Off the interior of a window which contains the curl, the ribbon of a curl is the standard
vertical band over the first axis. -/
theorem curlGerm_eq_of_notMem_Ioo (h : IsCurl X Y Z sE sW ρ) (z₀ : ℝ) {d y₁ y₂ : ℝ}
    (h₁ : y₁ ≤ d - 2) (h₂ : d + 2 ≤ y₂) {x : ℝ} (hx : x ∉ Ioo y₁ y₂) (t : ℝ) :
    curlGerm X Y Z z₀ d (x, t) = !₂[x, 0, z₀ + t] := by
  refine h.curlGerm_of_two_le_abs z₀ d ?_ t
  rw [le_abs]
  by_cases hx1 : y₁ < x
  · exact Or.inl (by linarith [not_lt.1 fun hx2 => hx ⟨hx1, hx2⟩])
  · exact Or.inr (by linarith [not_lt.1 hx1])

end IsCurl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- A curl beside the wall has no point over the wall: the points of its ribbon over a window
which contains the curl and not the wall parameter `0` do not lie over the wall. -/
theorem IsCurl.curlGerm_notMem_wall {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (h : IsCurl X Y Z sE sW ρ)
    (hψ : IsWallChart o W e ψ) (z₀ : ℝ) {d y₁ y₂ : ℝ} (h₁ : y₁ ≤ d - 2) (h₂ : d + 2 ≤ y₂)
    (h0 : (0 : ℝ) ∉ Icc y₁ y₂) {x : ℝ} (hx : x ∈ Icc y₁ y₂) (t : ℝ) :
    (ψ (curlGerm X Y Z z₀ d (x, t))).1 ∉ W := by
  rw [hψ.fst_mem_wall_iff]
  intro h00
  exact h0 (h00 ▸ h.curlGerm_fst_mem_Icc z₀ h₁ h₂ hx t)

end Skein.KRel
