/-
The boundary edge that arrives at a boundary puncture, in a smooth chart at the puncture.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.MirrorArc
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# The edge arriving at a boundary puncture

Let `ψ` be an orientation-preserving chart of an oriented surface at a boundary puncture
(`Skein.IsOrientedCorner`), defined on the half-plane `{x₀ ≥ 0}` without the origin.  The
boundary of the half-plane runs in the direction of decreasing `x₁`, so the half-line `x₀ = 0`,
`x₁ > 0` runs towards the origin: `ψ` carries it to the boundary edge that arrives at the
puncture.  Here this is proved in the form: the point `ψ (0, 1)` comes before every point
`ψ (0, t)`, `0 < t < 1`, in the direction of the boundary.

The chart of the surface at the boundary that shows it is `ψ` composed with the map
`(x₀, x₁) ↦ (x₀, π/2 + arctan (a x₁ + b))` of the half-plane, which is orientation-preserving,
misses the origin and carries the segment from `(0, -3)` to `(0, 3)` onto the segment from
`(0, t)` to `(0, 1)`.

Reversing the orientation of the surface reverses the direction of its boundary: a chart at the
boundary for the orientation `o`, composed with the reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the
half-plane, is a chart at the boundary for the opposite orientation.

## Main statements

* `Skein.boundaryPrecedes_of_isOrientedCorner`: the direction of the boundary along the edge
  that arrives at the puncture.
* `Skein.boundaryPrecedes_neg`: the direction of the boundary for the opposite orientation.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open Skein.HalfPlaneBoundary Skein.TwoPunctures Skein.PuncturedHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The edge arriving at a puncture.**  An orientation-preserving chart `ψ` of the oriented
surface `S` at a boundary puncture carries the half-line `x₀ = 0`, `x₁ > 0` along the direction
of the boundary: the point `ψ (0, 1)` comes before the point `ψ (0, t)` for `0 < t < 1`. -/
theorem boundaryPrecedes_of_isOrientedCorner {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) {w u : EuclideanHalfSpace 2}
    (hw0 : w.1 0 = 0) (hw1 : w.1 1 = 1) (hu0 : u.1 0 = 0) (hu : 0 < u.1 1) (hu1 : u.1 1 < 1) :
    BoundaryPrecedes o (ψ w) (ψ u) := by
  have hT1 : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨hsm, hpres, hcl, hbd, -⟩ := hψ
  set t : ℝ := u.1 1 with ht
  have hpi := Real.pi_pos
  -- the two parameters of the affine map
  set s₁ : ℝ := Real.tan (1 - Real.pi / 2) with hs₁
  set sₜ : ℝ := Real.tan (t - Real.pi / 2) with hsₜ
  have hlt : sₜ < s₁ :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [Real.two_le_pi])
      (by linarith)
  have ha : 0 < (s₁ - sₜ) / 6 := by linarith
  have harc₁ : Real.arctan s₁ = 1 - Real.pi / 2 :=
    Real.arctan_tan (by linarith) (by linarith [Real.two_le_pi])
  have harcₜ : Real.arctan sₜ = t - Real.pi / 2 :=
    Real.arctan_tan (by linarith) (by linarith [Real.two_le_pi])
  set φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    squash (Real.pi / 2) ∘ stretch ((s₁ - sₜ) / 6) ((s₁ + sₜ) / 2) with hφ
  have hstr := isOrientedHalfDisc_stretch ha ((s₁ + sₜ) / 2)
  have hφ0 : ∀ x, (φ x).1 0 = x.1 0 := fun x => by
    rw [hφ, Function.comp_apply, squash_val_zero, stretch_val_zero]
  have hφ1 : ∀ x, (φ x).1 1 =
      Real.pi / 2 + Real.arctan ((s₁ - sₜ) / 6 * x.1 1 + (s₁ + sₜ) / 2) := fun x => by
    rw [hφ, Function.comp_apply, squash_val_one, stretch_val_one]
  have hφpos : ∀ x, 0 < (φ x).1 1 := fun x => by
    rw [hφ1]
    linarith [Real.neg_pi_div_two_lt_arctan ((s₁ - sₜ) / 6 * x.1 1 + (s₁ + sₜ) / 2)]
  have hφne : ∀ x, φ x ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)) := fun x h0 => by
    have h1 := hφpos x
    rw [show φ x = 0 from h0] at h1
    exact lt_irrefl _ h1
  have hφsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ := (contMDiff_squash _).comp hstr.1
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have h1 := injective_squash _ hxy
    have h0 : x.1 0 = y.1 0 := by
      rw [← stretch_val_zero ((s₁ - sₜ) / 6) ((s₁ + sₜ) / 2) x, h1, stretch_val_zero]
    have h2 : (s₁ - sₜ) / 6 * x.1 1 + (s₁ + sₜ) / 2 = (s₁ - sₜ) / 6 * y.1 1 + (s₁ + sₜ) / 2 := by
      rw [← stretch_val_one, h1, stretch_val_one]
    exact ext_val h0 (mul_left_cancel₀ ha.ne' (add_right_cancel h2))
  have hφD : ∀ x ∈ standardHalfDisc, φ x ∈ standardHalfDisc \ {0} := by
    intro x hx
    refine ⟨fun k => ?_, hφne x⟩
    have hx1 := abs_le.1 (hx 1)
    fin_cases k
    · change |(φ x).1 0| ≤ 3
      rw [hφ0]
      exact hx 0
    · change |(φ x).1 1| ≤ 3
      rw [abs_of_pos (hφpos x), hφ1]
      have hle : (s₁ - sₜ) / 6 * x.1 1 + (s₁ + sₜ) / 2 ≤ s₁ := by nlinarith [hx1.2]
      have := Real.arctan_strictMono.monotone hle
      rw [harc₁] at this
      linarith
  have hφbpt : ∀ c : ℝ, φ (bpt c) =
      bpt (Real.pi / 2 + Real.arctan ((s₁ - sₜ) / 6 * c + (s₁ + sₜ) / 2)) := fun c => by
    have h := eq_bpt (x := φ (bpt c)) (by rw [hφ0, bpt_val_zero])
    rwa [hφ1, bpt_val_one] at h
  have hw : w = φ (bpt 3) := by
    rw [hφbpt, eq_bpt hw0, hw1]
    have h3 : (s₁ - sₜ) / 6 * 3 + (s₁ + sₜ) / 2 = s₁ := by ring
    rw [h3, harc₁, add_sub_cancel]
  have hu' : u = φ (bpt (-3)) := by
    rw [hφbpt, eq_bpt hu0]
    have h3 : (s₁ - sₜ) / 6 * (-3) + (s₁ + sₜ) / 2 = sₜ := by ring
    rw [h3, harcₜ, add_sub_cancel]
  refine ⟨ψ ∘ φ, ⟨hsm.comp_contMDiff hφsm hφne, fun x => ?_, ?_, fun x => ?_⟩,
    bpt 3, bpt_mem_standardHalfDisc (by norm_num), bpt (-3),
    bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero 3, bpt_val_zero (-3), ?_, ?_, ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (hpres (φ x) (hφne x)) ?_
      ((hsm.contMDiffAt (isOpen_compl_singleton.mem_nhds (hφne x))).mdifferentiableAt (by simp))
      (hφsm.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (preserves_squash _ _) (hstr.2.1 x)
      ((contMDiff_squash _).mdifferentiableAt (by simp)) (hstr.1.mdifferentiableAt (by simp))
  · intro x hx y hy hxy
    have h1 : (⟨φ x, hφD x hx⟩ : ↥(standardHalfDisc \ {0})) = ⟨φ y, hφD y hy⟩ :=
      hcl.injective hxy
    exact hφinj (congrArg Subtype.val h1)
  · rw [Function.comp_apply, hbd (φ x) (hφne x), hφ0]
  · rw [bpt_val_one, bpt_val_one]
    norm_num
  · rw [Function.comp_apply, ← hw]
  · rw [Function.comp_apply, ← hu']

/-- **The opposite orientation.**  Reversing the orientation of the surface reverses the
direction of its boundary: if the boundary point `v` comes before the boundary point `w` for
the orientation `o`, then `w` comes before `v` for the opposite orientation. -/
theorem boundaryPrecedes_neg {o : Manifold.Orientation I S} {v w : S}
    (h : BoundaryPrecedes o v w) : BoundaryPrecedes (-o) w v := by
  obtain ⟨ψ, ⟨hsm, hpres, hinj, hbd⟩, x, hxD, y, hyD, hx, hy, hyx, rfl, rfl⟩ := h
  have hD : ∀ z ∈ standardHalfDisc, mirror z ∈ standardHalfDisc := by
    intro z hz k
    fin_cases k
    · change |(mirror z).1 0| ≤ 3
      rw [mirror_val_zero]
      exact hz 0
    · change |(mirror z).1 1| ≤ 3
      rw [mirror_val_one, abs_neg]
      exact hz 1
  refine ⟨ψ ∘ mirror, ⟨hsm.comp contMDiff_mirror, fun z => ?_, ?_, fun z => ?_⟩,
    mirror y, hD y hyD, mirror x, hD x hxD, ?_, ?_, ?_, ?_, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hpres (mirror z)).neg
      (preserves_neg_mirror _ z) (hsm.mdifferentiableAt (by simp))
      (contMDiff_mirror.mdifferentiableAt (by simp))
  · intro a ha b hb hab
    exact mirror_injective (hinj (hD a ha) (hD b hb) hab)
  · rw [Function.comp_apply, hbd, mirror_val_zero]
  · rw [mirror_val_zero, hy]
  · rw [mirror_val_zero, hx]
  · rw [mirror_val_one, mirror_val_one]
    linarith
  · rw [Function.comp_apply, mirror_mirror]
  · rw [Function.comp_apply, mirror_mirror]

end Skein
