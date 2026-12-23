/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Thickening

/-!
# The side of a band to which a transversal points

Let `g`, `g'` be two bands in an oriented three-manifold with the same core.  Read in a chart
`ψ`, the velocity of the core, the transversal derivative of `g` and the transversal derivative
of `g'` have a determinant, the *side determinant* `Skein.KRel.sideDet ψ g g' s`.  In the fibre
charts of a fibred map, which preserve the orientation, its sign does not depend on the chart:
it is positive when the transversal of `g'` points to the positive side of the band `g`,
negative when it points to the negative side and zero when it is tangent to the band.

## Main definitions

* `Skein.KRel.sideDet`: the side determinant.

## Main results

* `Skein.Fibred.IsFibreChart.mfderiv_apply_eq`: the differential of a map of the plane, read in
  a fibre chart.
* `Skein.Fibred.IsFibreChart.sideDet_eq_mul`: if the transversal derivative of `g₂` is `α` times
  the velocity of the core plus `β` times the transversal derivative of `g₁`, the side
  determinant of `g₂` is `β` times that of `g₁`.
* `Skein.Fibred.IsFibreChart.exists_sideDet_eq_mul_of_lift`: the side determinant is a positive
  multiple of the determinant read in any parametrisation which preserves the orientation.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function

noncomputable section

namespace Skein

namespace KRel

/-- **The side determinant.**  Read in the chart `ψ`, the determinant of the velocity of the core
of the band `g`, of the transversal derivative of `g` and of the transversal derivative of the
band `g'`, at the parameter `s` of the cores. -/
def sideDet {M : Type*} (ψ : EuclideanSpace ℝ (Fin 3) → M) (g g' : ℝ × ℝ → M) (s : ℝ) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![fderiv ℝ (fun q => Fibred.fibreInv ψ (g q)) (s, 0) (1, 0),
      fderiv ℝ (fun q => Fibred.fibreInv ψ (g q)) (s, 0) (0, 1),
      fderiv ℝ (fun q => Fibred.fibreInv ψ (g' q)) (s, 0) (0, 1)]

/-- The determinant of three vectors of space the third of which is a combination of the first
and of a fourth one. -/
theorem basisFun_det_add_smul (T W W₁ : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![T, W, α • T + β • W₁] =
      β * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![T, W, W₁] := by
  rw [basisFun_det_eq_inner_cross, basisFun_det_eq_inner_cross, Knot.inner_eq_three,
    Knot.inner_eq_three]
  simp only [Knot.cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  ring

/-- The transversal of a band is tangent to the band: the side determinant of a band with
itself vanishes. -/
theorem sideDet_self {M : Type*} (ψ : EuclideanSpace ℝ (Fin 3) → M) (g : ℝ × ℝ → M) (s : ℝ) :
    sideDet ψ g g s = 0 := by
  rw [sideDet, basisFun_det_eq_inner_cross, Knot.inner_eq_three]
  simp only [Knot.cross]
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

/-- A smooth map of the plane of parameters into the image of a fibre chart, read in the chart,
is differentiable. -/
theorem IsFibreChart.differentiableAt_fibreInv_comp (h : IsFibreChart o p e ψ) {g : ℝ × ℝ → M}
    {x : ℝ × ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g x) (hx : g x ∈ range ψ) :
    DifferentiableAt ℝ (fun y => fibreInv ψ (g y)) x :=
  (((h.contMDiffAt_fibreInv hx).comp x hg).mdifferentiableAt (by simp)).differentiableAt

/-- **The differential read in a fibre chart.**  The differential of a smooth map of the plane of
parameters into the image of a fibre chart is the differential of the chart applied to the
derivative of the map read in the chart. -/
theorem IsFibreChart.mfderiv_apply_eq (h : IsFibreChart o p e ψ) {g : ℝ × ℝ → M} {x : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g x) {q₀ : EuclideanSpace ℝ (Fin 3)} (hq : ψ q₀ = g x)
    (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I g x v : E) =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q₀
        (fderiv ℝ (fun y => fibreInv ψ (g y)) x v) : E) := by
  have hx : g x ∈ range ψ := ⟨q₀, hq⟩
  obtain rfl : q₀ = fibreInv ψ (g x) := by
    rw [← hq, h.fibreInv_apply]
  set Y : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => fibreInv ψ (g y) with hY
  have hYd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Y x :=
    ((h.contMDiffAt_fibreInv hx).comp x hg).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Y x) :=
    h.contMDiff.mdifferentiable (by simp) (Y x)
  have hev : g =ᶠ[𝓝 x] ψ ∘ Y := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hx)] with y hy
    exact (h.apply_fibreInv hy).symm
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I g x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Y x)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Y x) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp x hψ hYd
  rw [hcomp, mfderiv_eq_fderiv]
  rfl

/-- **The pointwise identity of side determinants.**  Let `g`, `g₁`, `g₂` be bands with the same
core, read in a fibre chart.  If the transversal derivative of `g₂` at a point of the core is
`α` times the velocity of the core plus `β` times the transversal derivative of `g₁`, then the
side determinant of `g₂` with respect to `g` is `β` times that of `g₁`. -/
theorem IsFibreChart.sideDet_eq_mul (h : IsFibreChart o p e ψ) {g g₁ g₂ : ℝ × ℝ → M} {s : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0)) (hg₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g₁ (s, 0))
    (hg₂ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g₂ (s, 0)) (hx : g (s, 0) ∈ range ψ)
    (h1 : ∀ s', g₁ (s', 0) = g (s', 0)) (h2 : g₂ (s, 0) = g (s, 0)) {α β : ℝ}
    (heq : (mfderiv 𝓘(ℝ, ℝ × ℝ) I g₂ (s, 0) (0, 1) : E) =
      α • (mfderiv 𝓘(ℝ, ℝ × ℝ) I g₁ (s, 0) (1, 0) : E) +
        β • (mfderiv 𝓘(ℝ, ℝ × ℝ) I g₁ (s, 0) (0, 1) : E)) :
    sideDet ψ g g₂ s = β * sideDet ψ g g₁ s := by
  set q₀ : EuclideanSpace ℝ (Fin 3) := fibreInv ψ (g (s, 0)) with hq₀
  have hψq : ψ q₀ = g (s, 0) := h.apply_fibreInv hx
  have hx₁ : g₁ (s, 0) ∈ range ψ := by
    rw [h1]
    exact hx
  have hx₂ : g₂ (s, 0) ∈ range ψ := by
    rw [h2]
    exact hx
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q₀
    with hA
  have hinj : Injective A := injective_mfderiv_of_preservesAt (h.preserves q₀)
  have e1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I g₁ (s, 0) (1, 0) : E) =
      A (fderiv ℝ (fun y => fibreInv ψ (g₁ y)) (s, 0) (1, 0)) :=
    h.mfderiv_apply_eq hg₁ (hψq.trans (h1 s).symm) (1, 0)
  have e2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I g₁ (s, 0) (0, 1) : E) =
      A (fderiv ℝ (fun y => fibreInv ψ (g₁ y)) (s, 0) (0, 1)) :=
    h.mfderiv_apply_eq hg₁ (hψq.trans (h1 s).symm) (0, 1)
  have e3 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I g₂ (s, 0) (0, 1) : E) =
      A (fderiv ℝ (fun y => fibreInv ψ (g₂ y)) (s, 0) (0, 1)) :=
    h.mfderiv_apply_eq hg₂ (hψq.trans h2.symm) (0, 1)
  -- the relation read in the chart
  have hrel : fderiv ℝ (fun y => fibreInv ψ (g₂ y)) (s, 0) (0, 1) =
      α • fderiv ℝ (fun y => fibreInv ψ (g₁ y)) (s, 0) (1, 0) +
        β • fderiv ℝ (fun y => fibreInv ψ (g₁ y)) (s, 0) (0, 1) := by
    apply hinj
    rw [A.map_add, A.map_smul, A.map_smul, ← e1, ← e2, ← e3]
    exact heq
  -- the velocity of the core read in the chart
  have hcore : ∀ Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ Z (s, 0) →
      fderiv ℝ Z (s, 0) (1, 0) = deriv (fun s' : ℝ => Z (s', 0)) s := by
    intro Z hZ
    have hι : HasDerivAt (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    exact (hZ.hasFDerivAt.comp_hasDerivAt s hι).deriv.symm
  have hT : fderiv ℝ (fun y => fibreInv ψ (g₁ y)) (s, 0) (1, 0) =
      fderiv ℝ (fun y => fibreInv ψ (g y)) (s, 0) (1, 0) := by
    rw [hcore _ (h.differentiableAt_fibreInv_comp hg₁ hx₁),
      hcore _ (h.differentiableAt_fibreInv_comp hg hx)]
    congr 1
    funext s'
    rw [h1 s']
  rw [sideDet, sideDet, hrel, hT, basisFun_det_add_smul]

/-- **The side determinant in a parametrisation which preserves the orientation.**  If near the
point `(s, 0)` the bands `g`, `g'` are `φ ∘ σ`, `φ ∘ σ'` for a map `φ` of Euclidean space which
is smooth and preserves the orientation at the point of the core, then the side determinant in
a fibre chart is a positive multiple of the determinant of the partial derivatives of `σ`,
`σ'`. -/
theorem IsFibreChart.exists_sideDet_eq_mul_of_lift (h : IsFibreChart o p e ψ)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {g g' : ℝ × ℝ → M} {s : ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ (σ (s, 0)))
    (hpres : (Manifold.Orientation.euclidean 3).PreservesAt o φ (σ (s, 0)))
    (hσ : DifferentiableAt ℝ σ (s, 0)) (hσ' : DifferentiableAt ℝ σ' (s, 0))
    (hσσ' : σ' (s, 0) = σ (s, 0)) (hg : g =ᶠ[𝓝 (s, 0)] fun q => φ (σ q))
    (hg' : g' =ᶠ[𝓝 (s, 0)] fun q => φ (σ' q)) (hx : φ (σ (s, 0)) ∈ range ψ) :
    ∃ κ : ℝ, 0 < κ ∧ sideDet ψ g g' s = κ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)] := by
  set q₀ : EuclideanSpace ℝ (Fin 3) := σ (s, 0) with hq₀
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ (φ q)
    with hτdef
  have hτsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ τ q₀ :=
    (h.contMDiffAt_fibreInv hx).comp q₀ hφ
  have hτd : DifferentiableAt ℝ τ q₀ := (hτsm.mdifferentiableAt (by simp)).differentiableAt
  have hev : φ =ᶠ[𝓝 q₀] ψ ∘ τ := by
    filter_upwards [hφ.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hx)] with q hq
    exact (h.apply_fibreInv hq).symm
  have hpresτ : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) τ q₀ :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := ψ) (o'' := o) (h.preserves (τ q₀))
      (hpres.congr_of_eventuallyEq hev) (h.contMDiff.mdifferentiable (by simp) (τ q₀))
      hτd.mdifferentiableAt
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hpresτ
  refine ⟨_, hpresτ, ?_⟩
  -- the bands read in the fibre chart
  have hY : (fun q => fibreInv ψ (g q)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => τ (σ q) := by
    filter_upwards [hg] with q hq
    rw [hq]
  have hY' : (fun q => fibreInv ψ (g' q)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => τ (σ' q) := by
    filter_upwards [hg'] with q hq
    rw [hq]
  have hd : fderiv ℝ (fun q => τ (σ q)) (s, 0) = (fderiv ℝ τ q₀).comp (fderiv ℝ σ (s, 0)) :=
    fderiv_comp (s, 0) hτd hσ
  have hd' : fderiv ℝ (fun q => τ (σ' q)) (s, 0) = (fderiv ℝ τ q₀).comp (fderiv ℝ σ' (s, 0)) := by
    have hτd' : DifferentiableAt ℝ τ (σ' (s, 0)) := by
      rw [hσσ']
      exact hτd
    have h0 : fderiv ℝ (fun q => τ (σ' q)) (s, 0) =
        (fderiv ℝ τ (σ' (s, 0))).comp (fderiv ℝ σ' (s, 0)) := fderiv_comp (s, 0) hτd' hσ'
    rw [h0, hσσ']
  have hvec : ![fderiv ℝ (fun q => fibreInv ψ (g q)) (s, 0) (1, 0),
      fderiv ℝ (fun q => fibreInv ψ (g q)) (s, 0) (0, 1),
      fderiv ℝ (fun q => fibreInv ψ (g' q)) (s, 0) (0, 1)] =
      ⇑(fderiv ℝ τ q₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)] := by
    rw [hY.fderiv_eq, hY'.fderiv_eq, hd, hd']
    funext j
    fin_cases j <;> simp
  rw [sideDet, hvec, Module.Basis.det_comp]
  congr 1
  exact (basisFun_det_apply_single_eq _).symm

end Fibred

end Skein
