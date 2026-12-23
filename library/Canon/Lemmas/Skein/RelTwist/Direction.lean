/-
The direction in which a band leaves its core, read in a thickening of another band with the
same core.
-/
import Canon.Lemmas.Skein.RelTwist.Self
import Canon.Lemmas.Skein.RelTwist.Frame
import Canon.Lemmas.Skein.RelTwist.Angle
import Canon.Lemmas.Skein.RelTwist.Tangent

/-!
# The direction of a band in a thickening along the core

Let `N` be a thickening along the whole core of a band `b` in an oriented three-manifold
(`Skein.RelTwist.IsCoreThickening`), and let `g` be a second band with the same core and the
same type.  Near the core `g` lifts through `N` (`Skein.RelTwist.exists_displacement`), and the
derivative of the lift across the core is a smooth field of vectors `(a s, x s, y s)` of `ℝ³`
along the core whose image under the differential of `N` is the derivative of `g` across the
core.  Its last two coordinates `(x s, y s)`, the direction in which `g` leaves the core, read
in the thickening, form a closed plane curve which avoids the origin.

The winding number of this curve about the origin is the relative twist of `g` against `b`:

## Main results

* `Skein.RelTwist.IsCoreThickening.exists_direction`: the direction of a band with the same core
  in a thickening: smooth, of period `2π`, nowhere zero.
* `Skein.exists_hasRelTwist`: two germs of families of bands with the same cores and the same
  types have a relative twist.
* `Skein.HasRelTwist.eq_of_direction`: the relative twist is the number of turns of the
  direction read in any one thickening along the core.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace RelTwist

/-- **The direction of a band in a thickening.**  Let `N` be a thickening along the core of the
band `b`, for the sign `ε = ±1`, and let `g` be a smooth map of the strip with the same core,
the same behaviour once around, and injective differential at the points of the core.  Then
there are functions `a`, `x`, `y` along the core such that the derivative of `g` across the core
at the parameter `s` is the image of the vector `(a s, x s, y s)` under the differential of `N`
at the point `(s, 0, 0)`; the three functions are smooth, and `x` and `y` have the period `2π`
and do not vanish together. -/
theorem IsCoreThickening.exists_direction {o : Manifold.Orientation I M} {b g : ℝ × ℝ → M}
    {ε : ℝ} {N : E3 → M} (hε : ε = 1 ∨ ε = -1) (hN : IsCoreThickening o b ε N)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (hcore : ∀ s, g (s, 0) = b (s, 0))
    (hgturn : ∀ s u, g (s + 2 * Real.pi, u) = g (s, ε * u))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0))) :
    ∃ a x y : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧
      (∀ s, x (s + 2 * Real.pi) = x s) ∧ (∀ s, y (s + 2 * Real.pi) = y s) ∧
      (∀ s, x s ≠ 0 ∨ y s ≠ 0) ∧
      ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        mfderiv (𝓡 3) I N !₂[s, 0, 0] (!₂[a s, x s, y s] : E3) := by
  obtain ⟨δ, D, hδ, hD, hD0, hDN, hDturn⟩ := exists_displacement hε hN.apply_turn
    hN.isLocalDiffeomorphAt hg (fun s => (hcore s).trans (hN.apply_planeIncl (s, 0)).symm) hgturn
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hDd : ∀ p : ℝ × ℝ, HasFDerivAt D (fderiv ℝ D p) p := fun p =>
    (hD.differentiable (by simp) p).hasFDerivAt
  set d : ℝ → E3 := fun s => fderiv ℝ D (s, 0) ((0, 1) : ℝ × ℝ) with hd
  have hdsm : ContDiff ℝ ∞ d :=
    (((contDiff_infty_iff_fderiv.1 hD).2).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  -- the differential of `g` at the core, through the lift
  have key : ∀ (s : ℝ) (v : ℝ × ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) v : E) =
      mfderiv (𝓡 3) I N (planeIncl (s, 0)) (planeIncl v + fderiv ℝ D (s, 0) v) := by
    intro s v
    set Λ : ℝ × ℝ → E3 := fun p => planeIncl p + D p with hΛ
    have hΛd : HasFDerivAt Λ (planeIncl + fderiv ℝ D (s, 0)) (s, 0) :=
      planeIncl.hasFDerivAt.add (hDd (s, 0))
    have hΛ0 : Λ (s, 0) = planeIncl (s, 0) := by simp [hΛ, hD0]
    have heq : g =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] N ∘ Λ := by
      have hopen : IsOpen {p : ℝ × ℝ | |p.2| < δ} :=
        isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
      have hmem : ((s, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | |p.2| < δ} := by simpa using hδ
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact (hDN p.1 p.2 (le_of_lt hp)).symm
    have hNd : MDifferentiableAt (𝓡 3) I N (Λ (s, 0)) := hN.contMDiff.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := I) ((s, 0) : ℝ × ℝ)
      (g := N) (f := Λ) hNd hΛd.differentiableAt.mdifferentiableAt
    rw [heq.mfderiv_eq, hcomp, mfderiv_eq_fderiv, hΛd.fderiv, hΛ0]
    rfl
  -- the lift does not move the core
  have hD1 : ∀ s, fderiv ℝ D (s, 0) ((1, 0) : ℝ × ℝ) = 0 := fun s => by
    have h1 : HasDerivAt (fun s' : ℝ => D (s', 0)) (fderiv ℝ D (s, 0) ((1, 0) : ℝ × ℝ)) s :=
      (hDd (s, 0)).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
    have h2 : (fun s' : ℝ => D (s', 0)) = fun _ => 0 := funext hD0
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const s 0)
  -- the last two coordinates of the derivative of the lift across the core are periodic
  have hper : ∀ j : Fin 3, j ≠ 0 → ∀ s, d (s + 2 * Real.pi) j = d s j := by
    intro j hj s
    have h1 : HasDerivAt (fun u : ℝ => D (s + 2 * Real.pi, u)) (d (s + 2 * Real.pi)) 0 :=
      (hDd (s + 2 * Real.pi, 0)).comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (s + 2 * Real.pi)).prodMk (hasDerivAt_id 0))
    have h2 : HasDerivAt (fun u : ℝ => D (s, ε * u)) (ε • d s) 0 := by
      have h3 : HasDerivAt (fun u : ℝ => ((s, ε * u) : ℝ × ℝ)) ((0, ε) : ℝ × ℝ) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) s).prodMk ((hasDerivAt_id (0 : ℝ)).const_mul ε)
      have e0 : ((s, ε * 0) : ℝ × ℝ) = (s, 0) := by rw [mul_zero]
      have h4 : HasFDerivAt D (fderiv ℝ D (s, 0)) (s, ε * 0) := by
        rw [e0]
        exact hDd (s, 0)
      have h5 := h4.comp_hasDerivAt (0 : ℝ) h3
      have e : ((0, ε) : ℝ × ℝ) = ε • ((0, 1) : ℝ × ℝ) := by simp
      rw [e, map_smul] at h5
      exact h5
    have hc : ∀ u, D (s + 2 * Real.pi, u) j = ε * D (s, ε * u) j := fun u => by
      rw [hDturn]
      fin_cases j
      · exact absurd rfl hj
      · simp [turnL]
      · simp [turnL]
    have h1' := (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h2' := ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      h2).const_mul ε
    have h3 : HasDerivAt (fun u : ℝ => D (s + 2 * Real.pi, u) j) (ε * (ε • d s) j) 0 := by
      have : (fun u : ℝ => D (s + 2 * Real.pi, u) j) = fun u => ε * D (s, ε * u) j := funext hc
      rw [this]
      exact h2'
    have h4 : d (s + 2 * Real.pi) j = ε * (ε • d s) j := HasDerivAt.unique h1' h3
    rw [h4, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hε2, one_mul]
  have hvec : ∀ s, planeIncl ((0, 1) : ℝ × ℝ) + d s = !₂[d s 0, 1 + d s 1, d s 2] := fun s => by
    ext j
    fin_cases j <;> simp
  -- the band `g` is immersed at the core
  have hne : ∀ s, 1 + d s 1 ≠ 0 ∨ d s 2 ≠ 0 := by
    intro s
    by_contra hxy
    obtain ⟨hx, hy⟩ := not_or.1 hxy
    set L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) with hL
    set LN : E3 →L[ℝ] E := mfderiv (𝓡 3) I N (planeIncl (s, 0)) with hLN
    have h1 : L ((0, 1) : ℝ × ℝ) = LN (planeIncl ((0, 1) : ℝ × ℝ) + d s) := key s (0, 1)
    have h2 : L ((1, 0) : ℝ × ℝ) = LN (planeIncl ((1, 0) : ℝ × ℝ)) := by
      have h := key s (1, 0)
      rw [hD1, add_zero] at h
      exact h
    have e : planeIncl ((0, 1) : ℝ × ℝ) + d s = d s 0 • planeIncl ((1, 0) : ℝ × ℝ) := by
      rw [hvec, not_not.1 hx, not_not.1 hy]
      ext j
      fin_cases j <;> simp
    have h3 : L ((0, 1) : ℝ × ℝ) = L (d s 0 • ((1, 0) : ℝ × ℝ)) := by
      rw [map_smul, h2, ← map_smul, ← e]
      exact h1
    have h4 := congrArg Prod.snd (hinj s h3)
    simp at h4
  have hmain : ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) : E) =
      mfderiv (𝓡 3) I N !₂[s, 0, 0] (!₂[d s 0, 1 + d s 1, d s 2] : E3) := fun s => by
    rw [key s (0, 1), hvec, planeIncl_mk]
  exact ⟨fun s => d s 0, fun s => 1 + d s 1, fun s => d s 2, contDiff_euclidean.1 hdsm 0,
    contDiff_const.add (contDiff_euclidean.1 hdsm 1), contDiff_euclidean.1 hdsm 2,
    fun s => congrArg (fun t => 1 + t) (hper 1 (by decide) s), fun s => hper 2 (by decide) s,
    hne, hmain⟩

end RelTwist

open RelTwist

variable {n : ℕ}

/-- **Existence of the relative twist** (FR-a).  Two germs of families of annuli and Möbius
bands in an oriented three-manifold with the same cores and the same types have a relative
twist: the bands of the second make a whole number of turns about each core relative to the
bands of the first. -/
theorem exists_hasRelTwist (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {b g : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandGerm I b) (hg : IsTwistedBandGerm I g)
    (hcore : ∀ i s, g i (s, 0) = b i (s, 0))
    (htype : Diagram.MarkedDiagram.SameType g b) : ∃ k, HasRelTwist o b g k := by
  have key : ∀ i, ∃ k : ℤ, ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ s, θ (s + 2 * Real.pi) = θ s + 2 * Real.pi * k) ∧
      ∀ s, (∃ N, IsThickeningAt o (b i) N s ∧ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            mfderiv (𝓡 3) I N !₂[s, 0, 0]
              (!₂[a, r * Real.cos (θ s), r * Real.sin (θ s)] : EuclideanSpace ℝ (Fin 3))) ∨
        ((∃ m : ℤ, θ s = 2 * Real.pi * m) ∧ ¬ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1, 0) : ℝ × ℝ) : E) -
              r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0, 1) : ℝ × ℝ) : E)) := by
    intro i
    obtain ⟨ε, N, hε, hbε, hN⟩ := hb.exists_isCoreThickening o hE i
    have hgε : ∀ s u, g i (s + 2 * Real.pi, u) = g i (s, ε * u) :=
      hb.apply_add_of_sameType hg htype hε hbε
    obtain ⟨a, x, y, -, hx, hy, hxT, hyT, hxy, hdir⟩ :=
      hN.exists_direction hε (hg.1 i) (hcore i) hgε (hg.2.2.1 i)
    obtain ⟨ρ, φ, k, -, hφ, hxe, hye, -, hφT⟩ := exists_polar_lift hx hy hxy hxT hyT
    refine ⟨k, φ, hφ.continuous, hφT, fun s => Or.inl ⟨N, hN.isThickeningAt s, a s,
      Real.exp (ρ s), Real.exp_pos _, ?_⟩⟩
    rw [hdir s, hxe s, hye s]
  choose k hk using key
  exact ⟨k, hk⟩

/-- **The relative twist is the winding of the direction in a thickening** (criterion).  Let the
bands of `g` make `k i` turns about the `i`-th core relative to the bands of `b`, and let `N` be
a thickening of `b i` at every parameter of its core.  If the derivative of `g i` across the
core is, at every parameter `s`, the image of `(a s, r s cos φ s, r s sin φ s)`, `r s > 0`,
under the differential of `N`, for a continuous angle `φ` which increases by `2π κ` once around,
then `κ = k i`. -/
theorem HasRelTwist.eq_of_direction {o : Manifold.Orientation I M} {b g : Fin n → ℝ × ℝ → M}
    {k : Fin n → ℤ} (h : HasRelTwist o b g k) (i : Fin n) {N : E3 → M}
    (hN : ∀ s, IsThickeningAt o (b i) N s) {a r φ : ℝ → ℝ} {κ : ℤ} (hφ : Continuous φ)
    (hper : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi * κ) (hr : ∀ s, 0 < r s)
    (hdir : ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
      mfderiv (𝓡 3) I N !₂[s, 0, 0]
        (!₂[a s, r s * Real.cos (φ s), r s * Real.sin (φ s)] : EuclideanSpace ℝ (Fin 3))) :
    κ = k i := by
  obtain ⟨θ, hθ, hθper, hθs⟩ := h i
  have hpi := Real.pi_pos
  -- the angle in `N` is never opposite to the angle of the relative twist
  have hne : ∀ (s : ℝ) (m : ℤ), φ s - θ s ≠ Real.pi + 2 * Real.pi * m := by
    intro s m hψ
    have hφs : φ s = θ s + Real.pi + m * (2 * Real.pi) := by linarith
    have hcos : Real.cos (φ s) = -Real.cos (θ s) := by
      rw [hφs, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have hsin : Real.sin (φ s) = -Real.sin (θ s) := by
      rw [hφs, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    rcases hθs s with ⟨N', hN', a', r', hr', hw⟩ | ⟨⟨m', hm'⟩, hgap⟩
    · refine (hN s).not_exists_neg_of_mfderiv_eq hN' hr' (hw.symm.trans (hdir s))
        ⟨r s, hr s, ?_, ?_⟩
      · rw [hcos, mul_neg]
      · rw [hsin, mul_neg]
    · have hcos' : Real.cos (θ s) = 1 := by
        rw [hm', show 2 * Real.pi * (m' : ℝ) = 0 + m' * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
      have hsin' : Real.sin (θ s) = 0 := by
        rw [hm', show 2 * Real.pi * (m' : ℝ) = 0 + m' * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_zero]
      refine hgap ⟨a s, r s, hr s, ?_⟩
      have e : (!₂[a s, r s * Real.cos (φ s), r s * Real.sin (φ s)] : E3) =
          planeIncl (a s • ((1, 0) : ℝ × ℝ) - r s • ((0, 1) : ℝ × ℝ)) := by
        rw [hcos, hsin, hcos', hsin']
        ext j
        fin_cases j <;> simp
      set L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) with hL
      have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
          L (a s • ((1, 0) : ℝ × ℝ) - r s • ((0, 1) : ℝ × ℝ)) := by
        rw [hdir s, e]
        exact (hN s).mfderiv_planeIncl _
      rw [h1, map_sub, map_smul, map_smul]
      rfl
  -- hence the difference of the two angles varies by less than a full turn
  have hlt : |φ (0 + 2 * Real.pi) - θ (0 + 2 * Real.pi) - (φ 0 - θ 0)| < 2 * Real.pi :=
    abs_sub_lt_two_pi (ψ := fun s => φ s - θ s) (hφ.sub hθ) hne (0 + 2 * Real.pi) 0
  rw [hper, hθper] at hlt
  have h2 : |((κ - k i : ℤ) : ℝ)| < 1 := by
    have e : φ 0 + 2 * Real.pi * κ - (θ 0 + 2 * Real.pi * k i) - (φ 0 - θ 0) =
        2 * Real.pi * ((κ - k i : ℤ) : ℝ) := by
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
    nlinarith [abs_nonneg ((κ - k i : ℤ) : ℝ)]
  have h3 : |κ - k i| < 1 := by exact_mod_cast h2
  have h4 := Int.abs_lt_one_iff.1 h3
  omega

end Skein
