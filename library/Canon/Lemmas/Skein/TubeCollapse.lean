/-
The collapse of the complement of a tube to a point.
-/
import Canon.Lemmas.Skein.TwoCores.TubePush
import Canon.Lemmas.Topology.LineParity

/-!
# Collapsing the complement of a tube

Let `π : ℝ³ → M` be a tube around a circle `c` of a three-manifold.  The normal coordinates map the
range of `π` to the plane, and the rest of `M` is sent to the point at infinity: this is a
continuous map of `M` to the projective line whose only zeros are the points of `c`, and there it is
a submersion.  It is given here by a real function `a` and a complex function `b` with
`|b|² = a (1 - a)`: the point `w` of the plane has `a = |w|² / (1 + |w|²)` and `b = w / (1 + |w|²)`.

## Main results

* `Skein.isCompact_image_tube`: the points with bounded normal coordinates form a compact set.
* `Skein.IsLatticeCover.exists_collapse`: the collapse.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The points of a tube whose normal coordinates have absolute value at most `R` form a compact
set. -/
theorem isCompact_image_tube (hc : Continuous π)
    (hfib : ∀ x y, π x = π y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (R : ℝ) : IsCompact (π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| ≤ R ∧ |p 2| ≤ R}) := by
  have hset : π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| ≤ R ∧ |p 2| ≤ R} =
      (fun q : ℝ × ℝ × ℝ => π (q.1 • EuclideanSpace.single 0 1 + normalVec q.2)) ''
        (Icc 0 1 ×ˢ Icc (-R) R ×ˢ Icc (-R) R) := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨(Int.fract (p 0), p 1, p 2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        abs_le.1 hp1, abs_le.1 hp2⟩, (hfib _ _).2 ?_⟩
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊p 0⌋, ?_⟩
      ext j
      fin_cases j
      · simp [← Int.self_sub_floor]
      · simp
      · simp
    · rintro ⟨q, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨_, ⟨by simpa using abs_le.2 h1, by simpa using abs_le.2 h2⟩, rfl⟩
  rw [hset]
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (hc.comp ?_)
  unfold normalVec
  fun_prop

/-- **The collapse of the complement of a tube.**  Around the core of a tube of a Hausdorff
three-manifold there are continuous functions `a`, real, and `b`, complex, with
`|b|² = a (1 - a)`, such that `a` vanishes exactly on the core, and there `b` is a submersion. -/
theorem IsLatticeCover.exists_collapse [T2Space M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) :
    ∃ (a : M → ℝ) (b : M → ℂ), Continuous a ∧ Continuous b ∧
      (∀ x, Complex.normSq (b x) = a x * (1 - a x)) ∧
      (∀ x, a x = 0 ↔ x ∈ π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0}) ∧
      ∀ x, a x = 0 → MDifferentiableAt I 𝓘(ℝ, ℂ) b x ∧
        Surjective (mfderiv I 𝓘(ℝ, ℂ) b x) := by
  classical
  have hfib := hπ.2.2.2
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := hπ.isLocalDiffeomorphAt hE
  have hopen : IsOpen (range π) := IsLocalDiffeomorph.isOpen_range fun z => hloc z
  -- the normal coordinate as a complex number
  let w : M → ℂ := fun x => Complex.equivRealProdCLM.symm (tubeNormal π x)
  have hwπ : ∀ p, w (π p) = p 1 + p 2 * Complex.I := fun p => by
    simp [w, tubeNormal_apply hfib, Complex.equivRealProdCLM_symm_apply]
  have hw : ∀ z, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w (π z) := fun z =>
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt (x := tubeNormal π (π z))).comp
      (π z) (contMDiffAt_tubeNormal hfib hloc z)
  let q : M → ℝ := (range π).indicator fun x => (1 + Complex.normSq (w x))⁻¹
  have hden : ∀ x, 0 < 1 + Complex.normSq (w x) := fun x => by
    linarith [Complex.normSq_nonneg (w x)]
  have hqπ : ∀ x ∈ range π, q x = (1 + Complex.normSq (w x))⁻¹ := fun x hx =>
    indicator_of_mem hx _
  have hq0 : ∀ x ∉ range π, q x = 0 := fun x hx => indicator_of_notMem hx _
  have hqnn : ∀ x, 0 ≤ q x := fun x => indicator_nonneg (fun y _ => (inv_pos.2 (hden y)).le) x
  have hb : ∀ x, Complex.normSq (q x * w x) = (1 - q x) * (1 - (1 - q x)) := by
    intro x
    by_cases hx : x ∈ range π
    · have h := (hden x).ne'
      rw [Complex.normSq_mul, Complex.normSq_ofReal, hqπ x hx]
      field_simp
      ring
    · simp [hq0 x hx]
  -- off the tube the functions tend to their values at infinity
  have hqlim : ∀ x ∉ range π, Tendsto q (𝓝 x) (𝓝 0) := by
    intro x hx
    refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun y => hr.trans_le (hqnn y),
      fun r hr => ?_⟩
    have hK := (isCompact_image_tube hπ.1.continuous hfib (1 / r)).isClosed
    have hxK : x ∉ π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| ≤ 1 / r ∧ |p 2| ≤ 1 / r} :=
      fun h => hx (image_subset_range _ _ h)
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hyr : y ∈ range π
    · obtain ⟨p, rfl⟩ := hyr
      have hp : 1 / r < |p 1| ∨ 1 / r < |p 2| := by
        by_contra h
        rw [not_or, not_lt, not_lt] at h
        exact hy ⟨p, h, rfl⟩
      rw [hqπ _ ⟨p, rfl⟩, inv_lt_comm₀ (hden _) hr, hwπ, Complex.normSq_add_mul_I, ← one_div]
      rcases hp with h | h
      · nlinarith [sq_abs (p 1), sq_nonneg (p 2), sq_nonneg (|p 1| - 1)]
      · nlinarith [sq_abs (p 2), sq_nonneg (p 1), sq_nonneg (|p 2| - 1)]
    · rw [hq0 y hyr]
      exact hr
  have hqs : ∀ z, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ q (π z) := by
    intro z
    have h1 : ContDiff ℝ ∞ fun c : ℂ => (1 + Complex.normSq c)⁻¹ := by
      have h2 : ContDiff ℝ ∞ fun c : ℂ => 1 + Complex.normSq c := by
        have e : (fun c : ℂ => 1 + Complex.normSq c) = fun c : ℂ => 1 + ‖c‖ ^ 2 := by
          funext c
          rw [Complex.normSq_eq_norm_sq]
        rw [e]
        exact contDiff_const.add (contDiff_norm_sq ℝ)
      exact h2.inv fun c => by linarith [Complex.normSq_nonneg c] |> ne_of_gt
    refine (h1.contMDiff.contMDiffAt.comp (π z) (hw z)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨z, rfl⟩] with y hy using hqπ y hy
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range π
    · obtain ⟨z, rfl⟩ := hx
      exact (hqs z).continuousAt
    · rw [ContinuousAt, hq0 x hx]
      exact hqlim x hx
  have hbc : Continuous fun x => (q x : ℂ) * w x := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range π
    · obtain ⟨z, rfl⟩ := hx
      exact (Complex.continuous_ofReal.comp hqc).continuousAt.mul (hw z).continuousAt
    · rw [ContinuousAt, hq0 x hx, Complex.ofReal_zero, zero_mul]
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have h1 : Tendsto (fun y => √(q y * (1 - q y))) (𝓝 x) (𝓝 0) := by
        have h2 := ((hqlim x hx).mul ((hqlim x hx).const_sub 1)).sqrt
        simpa using h2
      refine h1.congr fun y => ?_
      rw [Complex.norm_def, hb]
      ring_nf
  have hzero : ∀ x, 1 - q x = 0 ↔
      x ∈ π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} := by
    intro x
    constructor
    · intro h
      have hx : x ∈ range π := by
        by_contra hx
        rw [hq0 x hx] at h
        norm_num at h
      obtain ⟨p, rfl⟩ := hx
      rw [hqπ _ ⟨p, rfl⟩, sub_eq_zero, eq_comm, inv_eq_one, add_eq_left, Complex.normSq_eq_zero,
        hwπ] at h
      exact ⟨p, ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩, rfl⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      rw [hqπ _ ⟨p, rfl⟩, hwπ, h1, h2]
      simp
  refine ⟨fun x => 1 - q x, fun x => q x * w x, continuous_const.sub hqc, hbc, hb, hzero,
    fun x hx => ?_⟩
  obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := (hzero x).1 hx
  have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun x => (q x : ℂ) * w x) (π p) :=
    ((hqs p).smul (hw p)).mdifferentiableAt (by simp)
  refine ⟨hd, fun c => ?_⟩
  -- the derivative in the normal directions
  have hq1 : q (π p) = 1 := (sub_eq_zero.1 hx).symm
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj 1) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 2)
  have hL : ∀ y, L y = w (π y) := fun y => by
    rw [hwπ]
    simp [L, mul_comm]
  have h3 : HasFDerivAt ((fun x => (q x : ℂ) * w x) ∘ π) L p := by
    have h4 := Complex.hasFDerivAt_mul_of_eq_zero (g := fun y => (q (π y) : ℂ)) L.hasFDerivAt
      (by rw [hL, hwπ, h1, h2]; simp)
      (Complex.continuous_ofReal.comp (hqc.comp hπ.1.continuous)).continuousAt
    rw [hq1, Complex.ofReal_one, one_smul] at h4
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [comp_apply, hL, mul_comm]
  have h5 := mfderiv_comp p hd (hπ.1.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, h3.fderiv] at h5
  refine ⟨mfderiv (𝓡 3) I π p (normalVec (c.re, c.im)), ?_⟩
  refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => T (normalVec (c.re, c.im)))
    h5).symm.trans ?_
  show L (normalVec (c.re, c.im)) = c
  rw [hL, hwπ, normalVec_apply_one, normalVec_apply_two]
  exact Complex.re_add_im c

end Skein
