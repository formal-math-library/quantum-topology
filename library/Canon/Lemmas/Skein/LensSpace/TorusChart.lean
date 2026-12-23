/-
The torus chart of a presentation of a lens space.
-/
import Canon.Lemmas.Skein.LensSpace.TubeChart
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.CoverBand

/-!
# The torus chart of a presentation of a lens space

Let `π` present the oriented three-manifold `M` as the lens space `L(p, q)`
(`Skein.Lens.IsCover`).  The tube chart of `π` identifies the open solid torus with the
complement of the second core of `M`, and the shell identifies the thickened torus with the
complement of the core of the solid torus.  Their composite, the torus chart
`Skein.Lens.torusChart`, identifies the thickened torus with the complement of the two cores:
it is smooth, injective and orientation-preserving, and the levels `t ≤ 0` fill the first solid
torus minus its core.

The tube chart composed with the covering of the solid torus by `ℝ³` is a covering of the
complement of the second core with the multiples of one vector as periods
(`Skein.Lens.IsCover.isLatticeCover_tube`), in which the first core is the image of the first
coordinate axis.

## Main definitions and results

* `Skein.Lens.torusChart`, `Skein.Lens.IsCover.torusChart_eq`,
  `Skein.Lens.IsCover.contMDiff_torusChart`, `Skein.Lens.IsCover.injective_torusChart`,
  `Skein.Lens.IsCover.preserves_torusChart`, `Skein.Lens.IsCover.range_torusChart`.
* `Skein.Lens.IsCover.tubeChart_mem_solidA_iff`, `Skein.Lens.IsCover.torusChart_mem_solidA_iff`,
  `Skein.Lens.IsCover.torusChart_mem_solidB_iff`: the solid tori in the charts.
* `Skein.Lens.IsCover.isLatticeCover_tube`, `Skein.Lens.IsCover.image_tube_axis`.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-! ### The fibres of the covering of the solid torus -/

/-- Two points of `ℝ³` have the same image in the solid torus exactly when they differ by a
multiple of the period `2π / c` along the first axis. -/
theorem solidCover_eq_iff {c : ℝ} (hc : c ≠ 0) (s s' : EuclideanSpace ℝ (Fin 3)) :
    solidCover c s = solidCover c s' ↔
      s - s' ∈ AddSubgroup.zmultiples (EuclideanSpace.single (0 : Fin 3) (2 * Real.pi / c)) := by
  rw [solidCover_apply, solidCover_apply, AddSubgroup.mem_zmultiples_iff]
  simp only [Prod.mk.injEq, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨⟨k, hk⟩, h1⟩, h2⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    · have h0 : s 0 = s' 0 + k * (2 * Real.pi) / c := by
        field_simp
        linarith
      simp [h0]
      ring
    · simp [h1]
    · simp [h2]
  · rintro ⟨k, hk⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp at h0 h1 h2
    refine ⟨⟨⟨k, ?_⟩, by linarith⟩, by linarith⟩
    have h3 : s 0 = s' 0 + k * (2 * Real.pi / c) := by linarith
    rw [h3]
    field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The torus chart -/

/-- The torus chart of a presentation `π` of a lens space `L(p, q)`: the tube chart on the
shell of the solid torus.  The point `((l, m), t)` of the thickened torus goes to
`π ((a, a ^ q ξ) / ‖(a, a ^ q ξ)‖)` with `a ^ p = l` and `ξ = e^t · conj m`. -/
def torusChart (p : ℕ) (q : ℤ) (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (x : (Circle × Circle) × ℝ) : M :=
  tubeChart p q π (shell x)

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The torus chart may be computed with any `p`-th root of the first circle coordinate. -/
theorem torusChart_eq (h : IsCover p q o π) (hp : p ≠ 0) {a l : Circle} (hal : a ^ p = l)
    (m : Circle) (t : ℝ) :
    torusChart p q π ((l, m), t) =
      π (tubePoint q a ((Real.exp t : ℂ) * (starRingEnd ℂ) (m : ℂ))) := by
  rw [torusChart, ← shell_plane ((l, m), t)]
  exact h.tubeChart_eq hp hal _ _

/-- The torus chart is smooth. -/
theorem contMDiff_torusChart (h : IsCover p q o π) (hp : p ≠ 0) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ (torusChart p q π) :=
  (h.contMDiff_tubeChart hp).comp contMDiff_shell

/-- The torus chart is injective. -/
theorem injective_torusChart (h : IsCover p q o π) (hp : p ≠ 0) :
    Injective (torusChart p q π) :=
  (h.injective_tubeChart hp).comp injective_shell

/-- The torus chart carries the orientation of the thickened torus to the orientation of the
manifold. -/
theorem preserves_torusChart (h : IsCover p q o π) (hp : p ≠ 0) :
    (thickenedOrientation Surface.torusOrientation).Preserves o (torusChart p q π) := fun x =>
  (h.preserves_tubeChart hp (shell x)).comp (preserves_shell x)
    ((h.contMDiff_tubeChart hp).mdifferentiableAt (by simp))
    (contMDiff_shell.mdifferentiableAt (by simp))

/-- The range of the torus chart is the complement of the two cores. -/
theorem range_torusChart (h : IsCover p q o π) (hp : p ≠ 0) :
    range (torusChart p q π) = (coreA π ∪ coreB π)ᶜ := by
  have h1 : torusChart p q π = tubeChart p q π ∘ shell := rfl
  have h2 : {x : (Circle × ℝ) × ℝ | (x.1.2, x.2) ≠ (0, 0)} =
      {x : (Circle × ℝ) × ℝ | (x.1.2, x.2) = (0, 0)}ᶜ := rfl
  rw [h1, range_comp, range_shell, h2, image_compl_eq_range_sdiff_image (h.injective_tubeChart hp),
    h.range_tubeChart hp, h.image_tubeChart_core hp, sdiff_eq, compl_union, inter_comm]

/-! ### The solid tori in the charts -/

/-- A point of the tube chart lies in the first solid torus exactly when its plane coordinate
has norm at most one. -/
theorem tubeChart_mem_solidA_iff (h : IsCover p q o π) (x : (Circle × ℝ) × ℝ) :
    tubeChart p q π x ∈ solidA π ↔ ‖(⟨x.1.2, x.2⟩ : ℂ)‖ ≤ 1 := by
  rw [tubeChart, h.mem_solidA_iff, fstC_tubePoint, sndC_tubePoint]
  have hN := inv_sqrt_one_add_pos (⟨x.1.2, x.2⟩ : ℂ)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN, Circle.norm_coe,
    mul_one, one_mul]
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    have := mul_lt_mul_of_pos_left h2 hN
    rw [mul_one] at this
    exact absurd h1 (not_le.2 this)
  · intro h1
    calc (√(1 + ‖(⟨x.1.2, x.2⟩ : ℂ)‖ ^ 2))⁻¹ * ‖(⟨x.1.2, x.2⟩ : ℂ)‖
        ≤ (√(1 + ‖(⟨x.1.2, x.2⟩ : ℂ)‖ ^ 2))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hN.le
      _ = (√(1 + ‖(⟨x.1.2, x.2⟩ : ℂ)‖ ^ 2))⁻¹ := mul_one _

/-- A point of the tube chart lies in the second solid torus exactly when its plane coordinate
has norm at least one. -/
theorem tubeChart_mem_solidB_iff (h : IsCover p q o π) (x : (Circle × ℝ) × ℝ) :
    tubeChart p q π x ∈ solidB π ↔ 1 ≤ ‖(⟨x.1.2, x.2⟩ : ℂ)‖ := by
  rw [tubeChart, h.mem_solidB_iff, fstC_tubePoint, sndC_tubePoint]
  have hN := inv_sqrt_one_add_pos (⟨x.1.2, x.2⟩ : ℂ)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN, Circle.norm_coe,
    mul_one, one_mul]
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    have := mul_lt_mul_of_pos_left h2 hN
    rw [mul_one] at this
    exact absurd h1 (not_le.2 this)
  · intro h1
    calc (√(1 + ‖(⟨x.1.2, x.2⟩ : ℂ)‖ ^ 2))⁻¹
        = (√(1 + ‖(⟨x.1.2, x.2⟩ : ℂ)‖ ^ 2))⁻¹ * 1 := (mul_one _).symm
      _ ≤ (√(1 + ‖(⟨x.1.2, x.2⟩ : ℂ)‖ ^ 2))⁻¹ * ‖(⟨x.1.2, x.2⟩ : ℂ)‖ :=
        mul_le_mul_of_nonneg_left h1 hN.le

/-- The norm of the plane coordinate of a point of the shell is `e^t`. -/
theorem _root_.Skein.Lens.norm_shell_plane (x : (Circle × Circle) × ℝ) :
    ‖(⟨(shell x).1.2, (shell x).2⟩ : ℂ)‖ = Real.exp x.2 := by
  rw [shell_plane, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    RCLike.norm_conj, Circle.norm_coe, mul_one]

/-- The levels `t ≤ 0` of the torus chart fill the first solid torus, minus its core. -/
theorem torusChart_mem_solidA_iff (h : IsCover p q o π) (x : (Circle × Circle) × ℝ) :
    torusChart p q π x ∈ solidA π ↔ x.2 ≤ 0 := by
  rw [torusChart, h.tubeChart_mem_solidA_iff, norm_shell_plane, Real.exp_le_one_iff]

/-- The levels `0 ≤ t` of the torus chart fill the second solid torus, minus its core. -/
theorem torusChart_mem_solidB_iff (h : IsCover p q o π) (x : (Circle × Circle) × ℝ) :
    torusChart p q π x ∈ solidB π ↔ 0 ≤ x.2 := by
  rw [torusChart, h.tubeChart_mem_solidB_iff, norm_shell_plane, Real.one_le_exp_iff]

/-! ### The tube as a covering with periods -/

/-- The tube chart composed with the covering of the solid torus by `ℝ³` is smooth. -/
theorem contMDiff_tube (h : IsCover p q o π) (hp : p ≠ 0) (c : ℝ) :
    ContMDiff (𝓡 3) I ∞ (tubeChart p q π ∘ solidCover c) :=
  (h.contMDiff_tubeChart hp).comp (contMDiff_solidCover c)

/-- The tube chart composed with the covering of the solid torus by `ℝ³` preserves
orientation. -/
theorem preserves_tube (h : IsCover p q o π) (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) :
    (Manifold.Orientation.euclidean 3).Preserves o (tubeChart p q π ∘ solidCover c) := fun s =>
  (h.preserves_tubeChart hp (solidCover c s)).comp (preserves_solidCover hc s)
    ((h.contMDiff_tubeChart hp).mdifferentiableAt (by simp))
    ((contMDiff_solidCover c).mdifferentiableAt (by simp))

/-- The tube chart composed with the covering of the solid torus by `ℝ³` is a covering of the
complement of the second core, with periods the multiples of `2π / c` along the first axis. -/
theorem isLatticeCover_tube (h : IsCover p q o π) (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) :
    IsLatticeCover I (tubeChart p q π ∘ solidCover c)
      (AddSubgroup.zmultiples (EuclideanSpace.single (0 : Fin 3) (2 * Real.pi / c))) := by
  have hloc := isLocalDiffeomorph_of_preserves (h.contMDiff_tube hp c) (h.preserves_tube hp hc)
  refine ⟨h.contMDiff_tube hp c, fun s => ?_, fun s => ?_, fun s s' => ?_⟩
  · exact ((hloc s).mfderivToContinuousLinearEquiv (by simp)).injective
  · exact ((hloc s).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  · rw [← solidCover_eq_iff hc.ne']
    exact (h.injective_tubeChart hp).eq_iff

/-- In the covering of the tube, the first core is the image of the first coordinate axis. -/
theorem image_tube_axis (h : IsCover p q o π) (hp : p ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    (tubeChart p q π ∘ solidCover c) '' {s : EuclideanSpace ℝ (Fin 3) | s 1 = 0 ∧ s 2 = 0} =
      coreA π := by
  rw [image_comp, ← h.image_tubeChart_core hp]
  congr 1
  ext ⟨⟨l, v⟩, u⟩
  simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, hs⟩
    rw [solidCover_apply] at hs
    simp only [Prod.mk.injEq] at hs
    exact ⟨by rw [← hs.1.2, h1], by rw [← hs.2, h2]⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨s, hs⟩ := (hasSmoothSections_solidCover hc).surjective ((l, 0), 0)
    rw [solidCover_apply] at hs
    simp only [Prod.mk.injEq] at hs
    exact ⟨s, ⟨hs.1.2, hs.2⟩, by rw [solidCover_apply, hs.1.1, hs.1.2, hs.2]⟩

end IsCover

end Skein.Lens
