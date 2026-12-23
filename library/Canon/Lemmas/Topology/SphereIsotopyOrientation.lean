/-
Isotopies of a sphere preserve orientation.
-/
import Canon.Lemmas.Topology.ConeExtension
import Mathlib.Topology.UnitInterval

/-!
# The end of an isotopy of a sphere preserves orientation

Let `h (·, t)`, `0 ≤ t ≤ 1`, be a continuous family of injective maps of the unit sphere of a
finite-dimensional real inner product space that starts at the identity.  The radial extensions of
these maps deform the radial extension of the last one to the identity through injective maps, so
the last map has local degree one at every point: its restriction to every open subset of the
sphere preserves orientation.

* `Sphere.isOrientationPreserving_of_isotopy`: the statement.
-/

open Metric Filter Topology Set

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map between subsets of the unit sphere, defined on an open subset, preserves orientation if
it is the restriction of the end of an isotopy of the sphere: a continuous family `h (·, t)`,
`0 ≤ t ≤ 1`, of injective maps of the sphere that starts at the identity. -/
theorem isOrientationPreserving_of_isotopy {U V : Set (sphere (0 : E) 1)} (hU : IsOpen U)
    {h : sphere (0 : E) 1 × unitInterval → sphere (0 : E) 1} (hc : Continuous h)
    (hinj : ∀ t, Function.Injective fun x => h (x, t)) (h0 : ∀ x, h (x, 0) = x)
    {f : U → V} (hf : ∀ p : U, (f p : sphere (0 : E) 1) = h (p, 1)) :
    IsOrientationPreserving f := by
  classical
  rw [isOrientationPreserving_iff_forall_coneExtension hU]
  intro x
  -- the central projection to the sphere
  set ν : E → sphere (0 : E) 1 := fun y =>
    if hy : y = 0 then (x : sphere (0 : E) 1) else ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩ with hν
  have hνcoe : ∀ y : E, y ≠ 0 → ((ν y : sphere (0 : E) 1) : E) = ‖y‖⁻¹ • y := by
    intro y hy
    simp [hν, hy]
  have hνcont : ContinuousOn ν {y : E | y ≠ 0} := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h2 : ContinuousOn (fun y : E => ‖y‖⁻¹ • y) {y : E | y ≠ 0} :=
      ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn
        fun y hy => norm_ne_zero_iff.2 hy) continuousOn_id
    exact h2.congr fun y hy => hνcoe y hy
  have hνsmul : ∀ (p : sphere (0 : E) 1) (s : ℝ), 0 < s → ν (s • (p : E)) = p := by
    intro p s hs
    have hp : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
    have hne : s • (p : E) ≠ 0 := smul_ne_zero hs.ne' (ne_zero_of_mem_unit_sphere p)
    apply Subtype.ext
    rw [hνcoe _ hne, norm_smul, hp, mul_one, Real.norm_of_nonneg hs.le, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  -- the radial extensions of the maps of the isotopy
  set G : unitInterval → E → E := fun t y => ‖y‖ • ((h (ν y, t) : sphere (0 : E) 1) : E) with hG
  have hGnorm : ∀ t y, ‖G t y‖ = ‖y‖ := by
    intro t y
    rw [hG, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
  have hGcont : ContinuousOn (fun p : unitInterval × E => G p.1 p.2)
      (univ ×ˢ {y : E | y ≠ 0}) := by
    have h1 : ContinuousOn (fun p : unitInterval × E => (ν p.2, p.1))
        (univ ×ˢ {y : E | y ≠ 0}) :=
      (hνcont.comp continuousOn_snd fun p hp => hp.2).prodMk continuousOn_fst
    exact (continuous_norm.comp continuous_snd).continuousOn.smul
      (continuous_subtype_val.comp_continuousOn (hc.comp_continuousOn h1))
  have hG0 : ∀ y : E, y ≠ 0 → G 0 y = y := by
    intro y hy
    rw [hG]
    simp only
    rw [h0, hνcoe y hy, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
  have hGinj : ∀ t (y y' : E), y ≠ 0 → y' ≠ 0 → G t y = G t y' → y = y' := by
    intro t y y' hy hy' hyy'
    have hn : ‖y‖ = ‖y'‖ := by rw [← hGnorm t y, ← hGnorm t y', hyy']
    have h1 : ((h (ν y, t) : sphere (0 : E) 1) : E) = (h (ν y', t) : sphere (0 : E) 1) := by
      have h2 : ‖y‖ • ((h (ν y, t) : sphere (0 : E) 1) : E) =
          ‖y‖ • ((h (ν y', t) : sphere (0 : E) 1) : E) := by
        have h5 : ‖y‖ • ((h (ν y, t) : sphere (0 : E) 1) : E) =
            ‖y'‖ • ((h (ν y', t) : sphere (0 : E) 1) : E) := hyy'
        rw [h5, hn]
      exact smul_right_injective E (norm_ne_zero_iff.2 hy) h2
    have h3 : ν y = ν y' := hinj t (Subtype.ext h1)
    have h4 := congrArg (fun p : sphere (0 : E) 1 => (p : E)) h3
    simp only [hνcoe y hy, hνcoe y' hy'] at h4
    rw [eq_norm_smul_of_eq hy rfl, eq_norm_smul_of_eq hy' rfl, h4, hn]
  -- near `x` the radial extension of `f` is the radial extension of the end of the isotopy
  have hev : coneExtension f =ᶠ[𝓝 ((x : sphere (0 : E) 1) : E)] G 1 := by
    refine coneExtension_eventuallyEq hU f (G 1) (fun p s hs => ?_) x
    have hp : ‖((p : sphere (0 : E) 1) : E)‖ = 1 := norm_eq_of_mem_sphere _
    rw [hG]
    simp only
    rw [hνsmul _ s hs, norm_smul, hp, mul_one, Real.norm_of_nonneg hs.le, hf]
  have hx0 : ((x : sphere (0 : E) 1) : E) ≠ 0 := ne_zero_of_mem_unit_sphere _
  have hxn : ‖((x : sphere (0 : E) 1) : E)‖ = 1 := norm_eq_of_mem_sphere _
  have hball : ∀ y ∈ ball ((x : sphere (0 : E) 1) : E) 1, y ≠ 0 := by
    intro y hy hy0
    rw [hy0, mem_ball, dist_comm, dist_zero_right, hxn] at hy
    exact lt_irrefl _ hy
  refine IsOrientationPreservingAt.congr ?_ hev.symm
  have hG1cont : ContinuousAt (G 1) ((x : sphere (0 : E) 1) : E) := by
    have h1 : ContinuousOn (G 1) {y : E | y ≠ 0} :=
      hGcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨mem_univ _, hy⟩
    exact h1.continuousAt (isOpen_ne.mem_nhds hx0)
  refine isOrientationPreservingAt_of_homotopy hG1cont one_pos
    (fun t y => G (projIcc 0 1 zero_le_one (1 - t)) y -
      G (projIcc 0 1 zero_le_one (1 - t)) ((x : sphere (0 : E) 1) : E)) ?_ ?_ ?_ ?_
  · have h1 : Continuous fun p : ℝ × E => (projIcc (0 : ℝ) 1 zero_le_one (1 - p.1), p.2) :=
      (continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk continuous_snd
    have h2 : ContinuousOn (fun p : ℝ × E => G (projIcc 0 1 zero_le_one (1 - p.1)) p.2)
        (Icc (0 : ℝ) 1 ×ˢ (ball ((x : sphere (0 : E) 1) : E) 1 \ {((x : sphere (0 : E) 1) : E)})) :=
      hGcont.comp h1.continuousOn fun p hp => ⟨mem_univ _, hball _ hp.2.1⟩
    have h3 : Continuous fun p : ℝ × E => (projIcc (0 : ℝ) 1 zero_le_one (1 - p.1),
        ((x : sphere (0 : E) 1) : E)) :=
      (continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk continuous_const
    have h4 : ContinuousOn (fun p : ℝ × E => G (projIcc 0 1 zero_le_one (1 - p.1))
        ((x : sphere (0 : E) 1) : E))
        (Icc (0 : ℝ) 1 ×ˢ (ball ((x : sphere (0 : E) 1) : E) 1 \ {((x : sphere (0 : E) 1) : E)})) :=
      hGcont.comp h3.continuousOn fun p _ => ⟨mem_univ _, hx0⟩
    exact h2.sub h4
  · intro y _
    have h1 : projIcc (0 : ℝ) 1 zero_le_one (1 - 0) = 1 := by
      rw [sub_zero]
      exact projIcc_right zero_le_one
    simp only [h1]
  · intro y hy
    have h1 : projIcc (0 : ℝ) 1 zero_le_one (1 - 1) = 0 := by
      rw [sub_self]
      exact projIcc_left zero_le_one
    simp only [h1]
    rw [hG0 y (hball y hy.1), hG0 _ hx0]
  · intro t _ y hy hzero
    exact hy.2 (hGinj _ y _ (hball y hy.1) hx0 (sub_eq_zero.1 hzero))

end Sphere
