/-
The local collar of a surface with edge, from a parametrisation by a half-plane.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The local collar of a parametrised surface with edge

Let a piece `F ∩ N` of a subset `F` of a normed space be parametrised by the part `y.1 ≥ 0` of an
open set `D` of the plane, by a smooth map `ι` with a continuous left inverse `π`, the points
with `y.1 = 0` forming the edge.  Let `h` be a function that vanishes on the edge and grows at a
positive rate in the inward direction at an edge point, and `lam` a function with nonzero
derivative along the edge there.  Then `(h, lam)` are coordinates of `F` near this edge point,
`F` being the part `h ≥ 0` (`Manifold.exists_localCollar_of_param`): by the inverse function
theorem `y ↦ (h (ι y), lam (ι y))` is a diffeomorphism near the edge point, and `h ∘ ι` has the
sign of the inward coordinate.
-/

open Set Function
open scoped ContDiff Topology

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The local collar of a parametrised surface with edge.**  Let `ι` be smooth on the open set
`D` of the plane with values in the open set `N`, with a left inverse `π` continuous on `N`, such
that `ι y` lies in `F` for `y ∈ D` with `0 ≤ y.1` and every point `x` of `F ∩ N` is `ι (π x)`
with `π x ∈ D` and `0 ≤ (π x).1`.  Let `h ∘ ι` and `lam ∘ ι` be smooth on `D`, let `h ∘ ι` vanish
at the points with `y.1 = 0`, and at such a point `a` let `h ∘ ι` have positive derivative in
the direction `(1, 0)` and `lam ∘ ι` nonzero derivative in the direction `(0, 1)`.  Then there
are an open neighbourhood `W ⊆ N` of `ι a`, an open set `O` of the plane and a smooth map `b` on
`O` with values in `W`, such that `h (b q) = q.1` and `lam (b q) = q.2`, the point `b q` lies in
`F` when `0 ≤ q.1`, and every point `x` of `F ∩ W` is `b (h x, lam x)`. -/
theorem exists_localCollar_of_param {F N : Set V} {D : Set (ℝ × ℝ)} {ι : ℝ × ℝ → V}
    {π : V → ℝ × ℝ} {h lam : V → ℝ} {a : ℝ × ℝ} (hDo : IsOpen D) (haD : a ∈ D) (ha : a.1 = 0)
    (hNo : IsOpen N) (hι : ContDiffOn ℝ ∞ ι D) (hιN : ∀ y ∈ D, ι y ∈ N) (hπ : ContinuousOn π N)
    (hπι : ∀ y ∈ D, π (ι y) = y) (hιF : ∀ y ∈ D, 0 ≤ y.1 → ι y ∈ F)
    (hFι : ∀ x ∈ F ∩ N, π x ∈ D ∧ 0 ≤ (π x).1 ∧ ι (π x) = x)
    (hh : ContDiffOn ℝ ∞ (fun y => h (ι y)) D) (hlam : ContDiffOn ℝ ∞ (fun y => lam (ι y)) D)
    (hedge : ∀ y ∈ D, y.1 = 0 → h (ι y) = 0)
    (hd1 : 0 < fderiv ℝ (fun y => h (ι y)) a (1, 0))
    (hd2 : fderiv ℝ (fun y => lam (ι y)) a (0, 1) ≠ 0) :
    ∃ (W : Set V) (O : Set (ℝ × ℝ)) (b : ℝ × ℝ → V),
      IsOpen W ∧ ι a ∈ W ∧ W ⊆ N ∧ IsOpen O ∧ ContDiffOn ℝ ∞ b O ∧
      (∀ q ∈ O, b q ∈ W ∧ h (b q) = q.1 ∧ lam (b q) = q.2 ∧ (0 ≤ q.1 → b q ∈ F)) ∧
      ∀ x ∈ F ∩ W, (h x, lam x) ∈ O ∧ b (h x, lam x) = x := by
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun y => (h (ι y), lam (ι y)) with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ D := hh.prodMk hlam
  set dH := fderiv ℝ (fun y => h (ι y)) a with hdH
  set dL := fderiv ℝ (fun y => lam (ι y)) a with hdL
  have hΨ1d : HasFDerivAt (fun y => h (ι y)) dH a :=
    ((hh.contDiffAt (hDo.mem_nhds haD)).differentiableAt (by simp)).hasFDerivAt
  have hΨ2d : HasFDerivAt (fun y => lam (ι y)) dL a :=
    ((hlam.contDiffAt (hDo.mem_nhds haD)).differentiableAt (by simp)).hasFDerivAt
  have hΨd : HasFDerivAt Ψ (dH.prod dL) a := hΨ1d.prodMk hΨ2d
  -- `h ∘ ι` vanishes along the edge, so its derivative along the edge vanishes
  have hdH2 : dH (0, 1) = 0 := by
    have hline : HasDerivAt (fun t : ℝ => a + t • ((0 : ℝ), (1 : ℝ))) ((0 : ℝ), (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ))).const_add a
    have hH' : HasFDerivAt (fun y => h (ι y)) dH (a + (0 : ℝ) • ((0 : ℝ), (1 : ℝ))) := by
      simpa using hΨ1d
    have hcomp := hH'.comp_hasDerivAt (0 : ℝ) hline
    have hzero : ((fun y => h (ι y)) ∘ fun t : ℝ => a + t • ((0 : ℝ), (1 : ℝ))) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 0, a + t • ((0 : ℝ), (1 : ℝ)) ∈ D :=
        hline.continuousAt (hDo.mem_nhds (by simpa using haD))
      filter_upwards [hmem] with t ht
      exact hedge _ ht (by simp [ha])
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := dH.prod dL with hA
  have hv : ∀ v : ℝ × ℝ, v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := fun v => by
    ext <;> simp
  have hA1 : ∀ v : ℝ × ℝ, (A v).1 = v.1 * dH (1, 0) := by
    intro v
    have h1 : (A v).1 = dH v := rfl
    rw [h1]
    conv_lhs => rw [hv v]
    rw [map_add, map_smul, map_smul, hdH2]
    simp
  have hA2 : ∀ v : ℝ × ℝ, (A v).2 = v.1 * dL (1, 0) + v.2 * dL (0, 1) := by
    intro v
    have h1 : (A v).2 = dL v := rfl
    rw [h1]
    conv_lhs => rw [hv v]
    rw [map_add, map_smul, map_smul]
    simp
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv0
    have h1 := hA1 v
    have h2 := hA2 v
    rw [hv0] at h1 h2
    have hv1 : v.1 = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hd1.ne'
    have hv2 : v.2 = 0 := by
      rw [hv1] at h2
      simp only [Prod.snd_zero, zero_mul, zero_add] at h2
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact h
      · exact absurd h hd2
    exact Prod.ext hv1 hv2
  let Ae : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hAinj).toContinuousLinearEquiv
  have hAe : (Ae : ℝ × ℝ →L[ℝ] ℝ × ℝ) = A := ContinuousLinearMap.ext fun v => rfl
  obtain ⟨Γ, haΓ, hΓD, hΓΨ, -, hΓsymm⟩ := exists_openPartialHomeomorph_contDiffOn hDo haD hΨs
    (A := Ae) (by rw [hAe]; exact hΨd)
  -- a ball around the edge point on which the inward derivative of `h ∘ ι` stays positive
  set P : ℝ × ℝ → ℝ := fun y => fderiv ℝ (fun y => h (ι y)) y ((1 : ℝ), (0 : ℝ)) with hP
  have hPc : ContinuousOn P D :=
    (hh.continuousOn_fderiv_of_isOpen hDo (by simp)).clm_apply continuousOn_const
  have hnhds : Γ.source ∩ (D ∩ P ⁻¹' Ioi 0) ∈ 𝓝 a :=
    Filter.inter_mem (Γ.open_source.mem_nhds haΓ)
      ((hPc.isOpen_inter_preimage hDo isOpen_Ioi).mem_nhds ⟨haD, hd1⟩)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set B : Set (ℝ × ℝ) := Metric.ball a r with hB
  have hBs : B ⊆ Γ.source := fun y hy => (hball hy).1
  have hBD : B ⊆ D := fun y hy => (hball hy).2.1
  -- on the ball, `h ∘ ι` is negative where the inward coordinate is
  have hsign : ∀ y ∈ B, 0 ≤ h (ι y) → 0 ≤ y.1 := by
    intro y hy hnn
    by_contra hneg
    push Not at hneg
    have hseg : ∀ t ∈ Icc y.1 0, (t, y.2) ∈ B := by
      intro t ht
      rw [hB, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hy ⊢
      refine ⟨?_, hy.2⟩
      have h1 := hy.1
      rw [Real.dist_eq, ha, sub_zero, abs_of_neg hneg] at h1
      show dist t a.1 < r
      rw [Real.dist_eq, ha, sub_zero, abs_of_nonpos ht.2]
      linarith [ht.1]
    set k : ℝ → ℝ := fun t => h (ι (t, y.2)) with hk
    have hkd : ∀ t ∈ Icc y.1 0, HasDerivAt k (P (t, y.2)) t := by
      intro t ht
      have hmem : (t, y.2) ∈ D := hBD (hseg t ht)
      have h1 : HasFDerivAt (fun y => h (ι y)) (fderiv ℝ (fun y => h (ι y)) (t, y.2)) (t, y.2) :=
        ((hh.contDiffAt (hDo.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (t, y.2)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y.2)
      exact h1.comp_hasDerivAt t h2
    have hmono : StrictMonoOn k (Icc y.1 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (hkd t ht).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc y.1 0 := ⟨ht.1.le, ht.2.le⟩
      rw [(hkd t ht').deriv]
      exact (hball (hseg t ht')).2.2
    have hk0 : k 0 = 0 := hedge _ (hBD (hseg 0 ⟨hneg.le, le_rfl⟩)) rfl
    have hlt := hmono ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
    rw [hk0] at hlt
    exact absurd hnn (not_le.2 hlt)
  -- the collar
  refine ⟨N ∩ π ⁻¹' B, Γ '' B, fun q => ι (Γ.symm q), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hπ.isOpen_inter_preimage hNo Metric.isOpen_ball
  · exact ⟨hιN a haD, by rw [mem_preimage, hπι a haD]; exact Metric.mem_ball_self hr⟩
  · exact fun x hx => hx.1
  · exact Γ.isOpen_image_of_subset_source Metric.isOpen_ball hBs
  · refine hι.comp (hΓsymm.mono ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact Γ.map_source (hBs hy)
    · rintro _ ⟨y, hy, rfl⟩
      show Γ.symm (Γ y) ∈ D
      rw [Γ.left_inv (hBs hy)]
      exact hBD hy
  · rintro _ ⟨y, hy, rfl⟩
    have hΓy : Γ y = (h (ι y), lam (ι y)) := hΓΨ y
    simp only [Γ.left_inv (hBs hy)]
    refine ⟨⟨hιN y (hBD hy), ?_⟩, ?_, ?_, ?_⟩
    · rw [mem_preimage, hπι y (hBD hy)]
      exact hy
    · rw [hΓy]
    · rw [hΓy]
    · intro hnn
      rw [hΓy] at hnn
      exact hιF y (hBD hy) (hsign y hy hnn)
  · rintro x ⟨hxF, hxN, hxB⟩
    obtain ⟨hxD, -, hιx⟩ := hFι x ⟨hxF, hxN⟩
    have hΓx : Γ (π x) = (h x, lam x) := by
      rw [hΓΨ]
      simp only [hΨ, hιx]
    refine ⟨⟨π x, hxB, hΓx⟩, ?_⟩
    show ι (Γ.symm (h x, lam x)) = x
    rw [← hΓx, Γ.left_inv (hBs hxB), hιx]

end Manifold
