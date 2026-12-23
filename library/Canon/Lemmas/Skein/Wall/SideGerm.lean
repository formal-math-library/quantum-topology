/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.FramingFlip
import Canon.Lemmas.Skein.Wall.SideDet

/-!
# The side germ of a germ of a tangle

A germ of a tangle of the thickened surface `S × ℝ` of an oriented surface has, for every choice
of a nonzero number `ε i` for each closed component, a *side germ*: a germ of a tangle with the
same cores and the same arcs whose transversals along the closed cores leave the bands to the
side of the sign of `ε i`, the side determinant (`Skein.KRel.sideDet`) of the `i`-th closed band
and of its side band having the sign of `ε i` in every fibre chart.  The closed band `c i` is
thickened to a map `Φ i` of three variables (`Skein.Fibred.exists_thickening`) and the side band
is the sheared slice `(s, t) ↦ Φ i (s, t, ε i * t)` near the core.

A germ of a tangle and its side germ are framings in the same class
(`Skein.KRel.framingHomotopic_sideGerm`).

## Main results

* `Skein.Fibred.IsFibreChart.sideDet_eq_mul_tripleDet`: the side determinant of a slice of a map
  of three variables and of a sheared slice is the slope times the determinant of the three
  partial derivatives.
* `Skein.KRel.IsTangleGerm.exists_sideGerm`: the side germ.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace KRel

/-- The determinant of three vectors of space the third of which is the second plus a multiple
of a fourth one. -/
theorem basisFun_det_add_smul_right (T W V : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![T, W, W + θ • V] =
      θ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![T, W, V] := by
  rw [basisFun_det_eq_inner_cross, basisFun_det_eq_inner_cross, Knot.inner_eq_three,
    Knot.inner_eq_three]
  simp only [Knot.cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  ring

end KRel

namespace Fibred

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The side determinant of a sheared slice.**  Let `Φ` be a map of three variables, `g` a band
which near the point `(s, 0)` of its core is the slice `(s, t) ↦ Φ (s, t, 0)`, and `g'` a band
which there is the sheared slice `(s, t) ↦ Φ (s, t, θ * t)`.  Read in a fibre chart, the side
determinant of `g` and `g'` is `θ` times the determinant of the three partial derivatives of
`Φ`. -/
theorem IsFibreChart.sideDet_eq_mul_tripleDet (h : IsFibreChart o p e ψ) {Φ : ℝ × ℝ × ℝ → M}
    {s : ℝ} (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0)) (hs : Φ (s, 0, 0) ∈ range ψ)
    {g g' : ℝ × ℝ → M} {θ : ℝ} (hg : g =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, 0))
    (hg' : g' =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, θ * q.2)) :
    sideDet ψ g g' s = θ * tripleDet (fun x => fibreInv ψ (Φ x)) (s, 0, 0) := by
  have hg0 : g =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, (fun _ : ℝ => (0 : ℝ)) q.1 * q.2) := by
    filter_upwards [hg] with q hq
    rw [hq, zero_mul]
  have hgθ : g' =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, (fun _ : ℝ => θ) q.1 * q.2) := hg'
  rw [sideDet, h.fderiv_fibreInv_comp_shear hΦ hs (differentiableAt_const _) hg0,
    h.fderiv_fibreInv_comp_shear hΦ hs (differentiableAt_const _) hgθ, tripleDet]
  have h1 : shearL 0 (1, 0) = (1, 0, 0) := by simp [shearL]
  have h2 : shearL 0 (0, 1) = (0, 1, 0) := by simp [shearL]
  have h3 : shearL θ (0, 1) = ((0, 1, 0) : ℝ × ℝ × ℝ) + θ • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp [shearL]
  simp only [ContinuousLinearMap.comp_apply, h1, h2, h3, map_add, map_smul]
  exact basisFun_det_add_smul_right _ _ _ θ

end Fibred

namespace KRel

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {X : Set S} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The side germ.**  A germ of a tangle of the thickened surface of an oriented surface has,
for every choice of nonzero numbers `ε i`, a germ with the same cores and the same arcs whose
transversals along the closed cores point to the sides of the bands given by the signs of the
`ε i`: in every fibre chart the side determinant of the `i`-th closed band and of its side band
has the sign of `ε i`. -/
theorem IsTangleGerm.exists_sideGerm (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (hg : IsTangleGerm I X c a) (ε : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0) :
    ∃ cN : Fin n → ℝ × ℝ → S × ℝ, IsTangleGerm I X cN a ∧ SameCores c cN a a ∧
      ∀ i s e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ →
        c i (s, 0) ∈ range ψ → 0 < ε i * sideDet ψ (c i) (cN i) s := by
  obtain ⟨hsm, hper, hinj, -, hint⟩ := hg.closed
  have hp := isFibred_fst hE o
  choose Φ δ hδ hΦsm hΦper hΦzero hΦdet using fun i =>
    exists_thickening hp (hsm i) (hper i) (hinj i) (hint i)
  -- the transversal variable is cut off so that the sheared slices stay in the tubes
  have hden : ∀ i, 0 < |ε i| + 1 := fun i => by positivity
  have hρ : ∀ i, 0 < δ i / (|ε i| + 1) := fun i => div_pos (hδ i) (hden i)
  choose τ hτsm hτlt hτid using fun i => Skein.exists_contDiff_retract_ball (P := ℝ) (hρ i)
  have hτmul : ∀ i t, (|ε i| + 1) * |τ i t| < δ i := fun i t => by
    have h1 : |τ i t| < δ i / (|ε i| + 1) := by
      have := hτlt i t
      rwa [Real.norm_eq_abs] at this
    rw [mul_comm]
    exact (lt_div_iff₀ (hden i)).1 h1
  have hτ1 : ∀ i t, |τ i t| < δ i := fun i t =>
    lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg (ε i)]))
      (hτmul i t)
  have hτ2 : ∀ i t, |ε i * τ i t| < δ i := fun i t => by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (hτmul i t)
  have hτid' : ∀ i t, |t| ≤ δ i / (|ε i| + 1) / 3 → τ i t = t := fun i t ht =>
    hτid i t (by rwa [Real.norm_eq_abs])
  have hτ0 : ∀ i, τ i 0 = 0 := fun i => hτid' i 0 (by
    rw [abs_zero]
    exact (div_pos (hρ i) (by norm_num)).le)
  have h0δ : ∀ i, |(0 : ℝ)| < δ i := fun i => by simpa using hδ i
  have hΦc : ∀ i s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Φ i) (s, 0, 0) := fun i s =>
    hΦsm i (s, 0, 0) (h0δ i) (h0δ i)
  have hΦcore : ∀ i s, Φ i (s, 0, 0) = c i (s, 0) := fun i s => hΦzero i s 0 (h0δ i)
  -- the side bands
  set cN : Fin n → ℝ × ℝ → S × ℝ := fun i q => Φ i (q.1, τ i q.2, ε i * τ i q.2) with hcN
  have hcNsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (cN i) := by
    intro i x
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, τ i q.2, ε i * τ i q.2) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (((hτsm i).comp contDiff_snd).prodMk
        (contDiff_const.mul ((hτsm i).comp contDiff_snd)))
    exact ContMDiffAt.comp (g := Φ i) x (hΦsm i _ (hτ1 i _) (hτ2 i _))
      h1.contMDiff.contMDiffAt
  have hcNcore : ∀ i s, cN i (s, 0) = c i (s, 0) := by
    intro i s
    simp only [hcN]
    rw [hτ0, mul_zero, hΦcore]
  -- near the cores the bands are slices of the thickenings and the side bands sheared slices
  have hnear : ∀ i s, {q : ℝ × ℝ | |q.2| < δ i / (|ε i| + 1) / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
    fun i s => (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
      (by simpa using div_pos (hρ i) (by norm_num : (0 : ℝ) < 3))
  have hshear : ∀ i s, cN i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ i (q.1, q.2, ε i * q.2) := by
    intro i s
    filter_upwards [hnear i s] with q hq
    simp only [hcN]
    rw [hτid' i q.2 (le_of_lt hq)]
  have hslice : ∀ i s, c i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ i (q.1, q.2, 0) := by
    intro i s
    have h1 : {q : ℝ × ℝ | |q.2| < δ i} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using hδ i)
    filter_upwards [h1] with q hq
    exact (hΦzero i q.1 q.2 hq).symm
  have hside : ∀ i s e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ →
      c i (s, 0) ∈ range ψ → sideDet ψ (c i) (cN i) s =
        ε i * tripleDet (fun x => fibreInv ψ (Φ i x)) (s, 0, 0) := fun i s e ψ hψ hx =>
    hψ.sideDet_eq_mul_tripleDet (hΦc i s) (by rw [hΦcore]; exact hx) (hslice i s) (hshear i s)
  refine ⟨cN, hg.of_closed_core_eq hcNsm (fun i s t => ?_) (fun i s => ?_) hcNcore, ?_,
    fun i s e ψ hψ hx => ?_⟩
  · simp only [hcN]
    rw [hΦper]
  · obtain ⟨e, ψ, hψ, hsrc⟩ := hp (c i (s, 0)) (hint i s)
    have hx : c i (s, 0) ∈ range ψ := hψ.mem_range _ (hint i s) hsrc
    exact hψ.injective_mfderiv_of_shear (hΦc i s) (by rw [hΦcore]; exact hx)
      (hΦdet i s e ψ hψ hx).ne' (ϑ := fun _ => ε i) (differentiableAt_const _)
      (hcNsm i).contMDiffAt (hshear i s)
  · rintro (i | j) s -
    · exact (hcNcore i s).symm
    · rfl
  · rw [hside i s e ψ hψ hx, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 (hε i)) (hΦdet i s e ψ hψ hx)

end KRel

end Skein
