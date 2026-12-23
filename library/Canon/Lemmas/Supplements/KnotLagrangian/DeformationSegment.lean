/-
The tori on the way from the shifted conormal of a knot to its Lagrangian.
-/
import Canon.Lemmas.Supplements.KnotLagrangian.ConifoldFamily
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd
import Canon.Lemmas.FurtherProofs.SkeinCount.SegmentLagrangian

/-!
# The tori of a deformation are Lagrangians of the knot

The Lagrangian of a knot in the resolved conifold is the last torus of a deformation of the shifted
conormal.  The other tori of the deformation are Lagrangians of the same knot for the Kähler forms
with a smaller area of the zero section.

## Main result

* `Supplements.exists_isConormalDeformation_segment`
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Real SkeinCount
open scoped ContDiff

namespace Supplements

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
  {δ : ℝ} {C : ℕ → ℝ} {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {u : ℝ}

/-- The first part of a deformation of the shifted conormal is a deformation for a form mixed with
that of the cone. -/
theorem isConormalDeformation_mix (h : IsConormalDeformation η γ δ C F)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    IsConormalDeformation (fun x => (1 - u) • coneForm + u • η x) γ δ C fun t => F (t * u) := by
  have ht : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * u ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ht.1 hu.1.le, mul_le_one₀ ht.2 hu.1.le hu.2⟩
  refine ⟨h.rate_pos, h.contDiff.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd), ?_,
    fun t h' => h.isProperSolidTorus _ (ht t h'), fun t h' => h.mem_cotangentSphere _ (ht t h'),
    fun t h' => ?_, fun k t h' => ?_⟩
  · simpa using h.isShiftedConormal
  · obtain ⟨h1, h2⟩ := h.isLagrangianImmersion _ (ht t h')
    refine ⟨h1, fun x => ⟨(h2 x).1, fun v => ?_⟩⟩
    obtain ⟨h3, h4⟩ := h.mem_cotangentSphere _ (ht t h') x
    rw [← (h2 x).2 v]
    simp only [Pi.add_apply, Pi.smul_apply, conifoldDiscrepancy_mix η u (mem_regularSet _ h3 h4),
      smul_smul]
  · simpa using h.norm_le k _ (ht t h')

/-- **The tori on the way are Lagrangians of the knot**: for `0 < u ≤ 1` the part of a deformation
up to the torus `F u` is a deformation of the shifted conormal for a Kähler form of the resolved
conifold whose zero section has `u` times the area. -/
theorem exists_isConormalDeformation_segment (hη : IsKahlerForm η)
    (hinf : IsAsymptoticToConeForm η) (h : IsConormalDeformation η γ δ C F)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : ∃ κ, IsKahlerForm κ ∧ IsAsymptoticToConeForm κ ∧
      zeroSectionArea κ = u * zeroSectionArea η ∧
        IsConormalDeformation κ γ δ C fun t => F (t * u) :=
  ⟨_, isKahlerForm_coneForm_add hη (sub_nonneg.2 hu.2) hu.1, isAsymptoticToConeForm_mix hη.1 hinf u,
    zeroSectionArea_mix η u, isConormalDeformation_mix h hu⟩

end Supplements
