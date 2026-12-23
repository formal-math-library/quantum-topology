/-
The framed secant in polar coordinates.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Secant

/-!
# The framed secant in polar coordinates

A map `D` of pairs of points to three-space that vanishes on the diagonal and has the framed
direction as derivative there is, in polar coordinates `(z, s, v)` at the diagonal, `s` times a
smooth function whose value at `s = 0` is the framed direction of `v`.  So near the diagonal it
vanishes only on the diagonal.

## Main definitions

* `Manifold3.KKT.secantLift`: that function.

## Main results

* `Manifold3.KKT.contDiffAt_secantLift`: it is smooth.
* `Manifold3.KKT.eventually_eq_or_secant_ne_zero`: near the diagonal the secant vanishes on the
  diagonal alone.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {a : M}
  {D : M × M → EuclideanSpace ℝ (Fin 3)}

/-- The framed direction of a vector vanishes only if the vector does. -/
theorem eq_zero_of_framedDirection_eq_zero {x₀ : M} {z v : E3}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (h : framedDirection x₀ τ (z, v) = 0) : v = 0 := by
  set x := (extChartAt (𝓡 3) x₀).symm z
  have hx : x ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hz
  have h1 : tangentCoordChange (𝓡 3) x₀ x x v = 0 := (τ x).symm.map_eq_zero_iff.1 h
  have h2 := tangentCoordChange_comp (I := 𝓡 3) (v := v)
    ⟨⟨hx, mem_extChartAt_source (I := 𝓡 3) x⟩, hx⟩
  rw [h1, map_zero, tangentCoordChange_self hx] at h2
  exact h2.symm

variable (τ D) in
/-- The secant divided by the depth, in the polar coordinates of the chart at `x₀`. -/
def secantLift (x₀ : M) (q : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if q.2.1 = 0 then framedDirection x₀ τ (q.1, q.2.2)
  else q.2.1⁻¹ • D ((extChartAt (𝓡 3) x₀).symm q.1,
    (extChartAt (𝓡 3) x₀).symm (q.1 + q.2.1 • q.2.2))

/-- The lift at depth zero. -/
theorem secantLift_zero (x₀ : M) (z v : E3) :
    secantLift τ D x₀ (z, 0, v) = framedDirection x₀ τ (z, v) :=
  if_pos rfl

/-- The secant is the depth times its lift. -/
theorem smul_secantLift (hD0 : ∀ x, D (x, x) = 0) (x₀ : M) (q : E3 × ℝ × E3) :
    q.2.1 • secantLift τ D x₀ q =
      D ((extChartAt (𝓡 3) x₀).symm q.1,
        (extChartAt (𝓡 3) x₀).symm (q.1 + q.2.1 • q.2.2)) := by
  rcases eq_or_ne q.2.1 0 with h | h
  · rw [h, zero_smul, zero_smul, add_zero, hD0]
  · rw [secantLift, if_neg h, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The secant read in a chart is smooth off the point at infinity. -/
theorem contDiffOn_secantInChart
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p) (x₀ : M) :
    ContDiffOn ℝ ∞
      (fun p : E3 × E3 => D ((extChartAt (𝓡 3) x₀).symm p.1, (extChartAt (𝓡 3) x₀).symm p.2))
      {p | (p.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm p.1 ≠ a) ∧
        p.2 ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm p.2 ≠ a} := by
  rintro p ⟨⟨h1, h1a⟩, h2, h2a⟩
  have hs : ∀ z ∈ (extChartAt (𝓡 3) x₀).target,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm z := fun z hz =>
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hf : ContMDiffAt 𝓘(ℝ, E3 × E3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p : E3 × E3 => ((extChartAt (𝓡 3) x₀).symm p.1, (extChartAt (𝓡 3) x₀).symm p.2)) p :=
    ContMDiffAt.prodMk ((hs _ h1).comp p contDiffAt_fst.contMDiffAt)
      ((hs _ h2).comp p contDiffAt_snd.contMDiffAt)
  exact (contMDiffAt_iff_contDiffAt.1 ((hDs _ h1a h2a).comp p hf)).contDiffWithinAt

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The set on which the secant read in a chart is smooth is open. -/
theorem isOpen_chartOff (x₀ a : M) :
    IsOpen {z : E3 | z ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm z ≠ a} :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    isOpen_compl_singleton

/-- A divided difference of the secant at a point of the diagonal. -/
theorem exists_secant_increment
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hD0 : ∀ x, D (x, x) = 0)
    (hDd : ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
      ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
        z v = framedDirection x₀ τ (z, v))
    (x₀ : M) {z₀ : E3} (hz : z₀ ∈ (extChartAt (𝓡 3) x₀).target)
    (hza : (extChartAt (𝓡 3) x₀).symm z₀ ≠ a) :
    ∃ (A : E3 × E3 → E3 →L[ℝ] E3) (U : Set E3), IsOpen U ∧ z₀ ∈ U ∧
      U ⊆ {z | z ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm z ≠ a} ∧
      ContDiff ℝ ∞ A ∧
      (∀ z ∈ U, ∀ w ∈ U, A (z, w) (w - z) =
        D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w)) ∧
      ∀ z ∈ U, ∀ v, A (z, z) v = framedDirection x₀ τ (z, v) := by
  have hO := isOpen_chartOff x₀ a
  set O := {z : E3 | z ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm z ≠ a}
  obtain ⟨f, U', hU', hzU, hsub, hf, heq⟩ :=
    Jacobi.Compactification.exists_contDiff_eqOn_nhds (hO.prod hO)
      (show (z₀, z₀) ∈ O ×ˢ O from ⟨⟨hz, hza⟩, hz, hza⟩) (contDiffOn_secantInChart hDs x₀)
  obtain ⟨H, hH, hinc, hdiag⟩ := Jacobi.Compactification.exists_dividedDifference hf
  obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hprod⟩ := isOpen_prod_iff.1 hU' z₀ z₀ hzU
  refine ⟨fun p => (H (p, (p.1, p.1))).comp (ContinuousLinearMap.inr ℝ E3 E3), U₁ ∩ U₂,
    hU₁.inter hU₂, ⟨hz₁, hz₂⟩, fun z h => (hsub (hprod (show (z, z) ∈ U₁ ×ˢ U₂ from ⟨h.1, h.2⟩))).1,
    ?_, fun z h w h' => ?_,
    fun z h v => ?_⟩
  · exact (hH.comp (by fun_prop)).clm_comp contDiff_const
  · have h1 : ((0 : E3), w - z) = (z, w) - (z, z) := by simp
    show H ((z, w), (z, z)) ((0 : E3), w - z) = _
    rw [h1, hinc, heq (hprod ⟨h.1, h'.2⟩), heq (hprod ⟨h.1, h.2⟩)]
    simp [hD0]
  · have hzz : (z, z) ∈ U' := hprod ⟨h.1, h.2⟩
    have hev : (fun w => f (z, w)) =ᶠ[𝓝 z]
        fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w) := by
      filter_upwards [(hU'.preimage (by fun_prop : Continuous fun w : E3 => (z, w))).mem_nhds hzz]
        with w hw using heq hw
    have hd : HasFDerivAt (fun w => f (z, w))
        ((fderiv ℝ f (z, z)).comp (ContinuousLinearMap.inr ℝ E3 E3)) z :=
      HasFDerivAt.comp (f := fun w : E3 => (z, w)) z
        ((hf.differentiable (by simp)) _).hasFDerivAt
        ((hasFDerivAt_const z z).prodMk (hasFDerivAt_id z))
    show H ((z, z), (z, z)) ((0 : E3), v) = _
    rw [hdiag, ← hDd x₀ z (hsub hzz).1.1 (hsub hzz).1.2 v, ← hev.fderiv_eq, hd.fderiv]
    rfl

/-- The lift of the secant is smooth at the polar coordinates of two points off infinity. -/
theorem contDiffAt_secantLift
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hD0 : ∀ x, D (x, x) = 0)
    (hDd : ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
      ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
        z v = framedDirection x₀ τ (z, v))
    (x₀ : M) {q : E3 × ℝ × E3} (h1 : q.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (h1a : (extChartAt (𝓡 3) x₀).symm q.1 ≠ a)
    (h2 : q.1 + q.2.1 • q.2.2 ∈ (extChartAt (𝓡 3) x₀).target)
    (h2a : (extChartAt (𝓡 3) x₀).symm (q.1 + q.2.1 • q.2.2) ≠ a) :
    ContDiffAt ℝ ∞ (secantLift τ D x₀) q := by
  rcases eq_or_ne q.2.1 0 with hs | hs
  · obtain ⟨A, U, hU, hqU, hsub, hA, hinc, hdiag⟩ := exists_secant_increment hDs hD0 hDd x₀ h1 h1a
    have hA' : ContDiffAt ℝ ∞
        (fun p : E3 × ℝ × E3 => A (p.1, p.1 + p.2.1 • p.2.2) p.2.2) q :=
      ((hA.comp (by fun_prop)).clm_apply (by fun_prop)).contDiffAt
    refine hA'.congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ p : E3 × ℝ × E3 in 𝓝 q, p.1 ∈ U ∧ p.1 + p.2.1 • p.2.2 ∈ U := by
      refine ((continuous_fst.isOpen_preimage _ hU).inter
        ((by fun_prop : Continuous fun p : E3 × ℝ × E3 => p.1 + p.2.1 • p.2.2).isOpen_preimage _
          hU)).mem_nhds ⟨hqU, ?_⟩
      simpa [hs] using hqU
    filter_upwards [hmem] with p hp
    rcases eq_or_ne p.2.1 0 with h | h
    · rw [secantLift, if_pos h, h, zero_smul, add_zero, hdiag p.1 hp.1]
    · have := hinc _ hp.1 _ hp.2
      rw [add_sub_cancel_left, map_smul] at this
      rw [secantLift, if_neg h, ← this, smul_smul, inv_mul_cancel₀ h, one_smul]
  · have hg : ContDiffAt ℝ ∞ (fun p : E3 × ℝ × E3 => D ((extChartAt (𝓡 3) x₀).symm p.1,
        (extChartAt (𝓡 3) x₀).symm (p.1 + p.2.1 • p.2.2))) q :=
      ContDiffAt.comp (f := fun p : E3 × ℝ × E3 => (p.1, p.1 + p.2.1 • p.2.2)) q
        ((contDiffOn_secantInChart hDs x₀).contDiffAt
          (((isOpen_chartOff x₀ a).prod (isOpen_chartOff x₀ a)).mem_nhds
            ⟨⟨h1, h1a⟩, h2, h2a⟩))
        (by fun_prop)
    have hi : ContDiffAt ℝ ∞ (fun p : E3 × ℝ × E3 => p.2.1⁻¹) q :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun p : E3 × ℝ × E3 => p.2.1) q).inv hs
    refine (hi.smul hg).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_fst.comp continuous_snd).isOpen_preimage _
      isOpen_ne).mem_nhds hs] with p hp
    exact if_neg hp

/-- Near the diagonal the secant vanishes on the diagonal alone. -/
theorem eventually_eq_or_secant_ne_zero
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hD0 : ∀ x, D (x, x) = 0)
    (hDd : ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
      ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
        z v = framedDirection x₀ τ (z, v))
    {x : M} (hx : x ≠ a) : ∀ᶠ p : M × M in 𝓝 (x, x), p.1 = p.2 ∨ D p ≠ 0 := by
  set c := extChartAt (𝓡 3) x
  have hxs : x ∈ c.source := mem_extChartAt_source x
  obtain ⟨A, U, hU, hzU, hsub, hA, hinc, hdiag⟩ :=
    exists_secant_increment hDs hD0 hDd x (c.map_source hxs) (by rwa [c.left_inv hxs])
  have hinj : Function.Injective (A (c x, c x) : E3 →ₗ[ℝ] E3) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    exact eq_zero_of_framedDirection_eq_zero (c.map_source hxs) ((hdiag _ hzU v).symm.trans hv)
  set L := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hL : (L : E3 →L[ℝ] E3) = A (c x, c x) := rfl
  have hev : ∀ᶠ z : E3 × E3 in 𝓝 (c x, c x),
      A z ∈ range ((↑) : (E3 ≃L[ℝ] E3) → E3 →L[ℝ] E3) := by
    refine hA.continuous.continuousAt.preimage_mem_nhds ?_
    rw [← hL]
    exact L.nhds
  have hc : ContinuousAt (fun p : M × M => (c p.1, c p.2)) (x, x) :=
    (ContinuousAt.comp (x := (x, x)) (f := Prod.fst) (g := c)
      (continuousAt_extChartAt x) continuousAt_fst).prodMk
      (ContinuousAt.comp (x := (x, x)) (f := Prod.snd) (g := c)
        (continuousAt_extChartAt x) continuousAt_snd)
  filter_upwards [hc.preimage_mem_nhds hev, hc.preimage_mem_nhds
      ((hU.prod hU).mem_nhds ⟨hzU, hzU⟩),
    ((isOpen_extChartAt_source x).prod (isOpen_extChartAt_source x)).mem_nhds ⟨hxs, hxs⟩]
    with p hp hpU hps
  refine or_iff_not_imp_left.2 fun hne hD => hne (c.injOn hps.1 hps.2 ?_)
  obtain ⟨L', hL'⟩ := hp
  have h1 := hinc _ hpU.1 _ hpU.2
  rw [c.left_inv hps.1, c.left_inv hps.2, ← hL'] at h1
  exact (sub_eq_zero.1 (L'.map_eq_zero_iff.1 (h1.trans hD))).symm

end Manifold3.KKT

end
