/-
Threading along a band around the axis of a tube is threading along a curve of the torus shell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.TubeTwist

/-!
# Bands along the axis of a tube as curves of its torus shell

Let `π : ℝ³ → M` be a tube: a smooth immersion whose fibres are the cosets of the integer
translations along the first axis.  Every band modulo these translations whose core is the first
axis is, downstairs and up to isotopy, the image under the torus shell `Skein.KCF.shell π N` of
the vertical band over a curve of slope `(1, m)` of the torus, for any unit normal field `N`
along the axis and some integer `m`, the number of turns of the band with respect to `N`.
Hence threading a polynomial along the band is threading it along the image of that curve
(`Skein.KCF.exists_thread_eq_thread_shell`).

The band is first compared with a frame band of the flat band `(s, t) ↦ s e₀ + t N s`, turned
by the polar angle of the band; this angle is then replaced by the linear angle with the same
number of turns, and the frame band turned by a linear angle is a radial band, the image of a
slope curve of the shell.

## Main results

* `Skein.KCF.isBandFamilyMod_flatBand`, `Skein.KCF.unitNormal_flatBand`: the flat band in the
  directions of a unit normal field, and its unit normal.
* `Skein.KCF.shell_torusSlopeBand_one`: the shell carries the band over the curve of slope
  `(1, m)` to the radial band in the directions of the normal field turned `-m` times.
* `Skein.KCF.exists_thread_eq_thread_shell`: threading along a band around the axis.
-/

open scoped Manifold ContDiff InnerProductSpace
open Polynomial Set

noncomputable section

namespace Skein.KCF

/-! ### The flat band in the directions of a normal field -/

section Flat

variable {N : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The flat band `(s, t) ↦ s e₀ + t N s` in the directions of a unit normal field along the
axis is a band modulo the integer translations along the axis. -/
theorem isBandFamilyMod_flatBand (hN : IsAxisNormal N) :
    IsBandFamilyMod axisLattice fun _ : Fin 1 => radialBand (fun p : ℝ × ℝ => p.2) N :=
  isBandFamilyMod_radialBand contDiff_snd (fun _ _ => rfl)
    (fun s t => by
      have d : HasDerivAt (fun r : ℝ => ((s, r) : ℝ × ℝ).2) 1 t := hasDerivAt_id t
      rw [d.deriv]
      exact one_pos)
    hN.contDiff hN.periodic hN.apply_zero hN.ne_zero

/-- The core of the flat band is the first axis. -/
theorem flatBand_axis (N : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    radialBand (fun p : ℝ × ℝ => p.2) N (s, 0) = !₂[s, 0, 0] := by
  rw [axis_eq_smul]
  simp [radialBand]

/-- The vectors of a unit normal field along the axis have length `1`. -/
theorem IsAxisNormal.norm_eq_one (hN : IsAxisNormal N) (s : ℝ) : ‖N s‖ = 1 := by
  have h2 : ‖N s‖ ^ 2 = ⟪N s, N s⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
  rw [Knot.inner_eq_three, hN.apply_zero] at h2
  have h3 : ‖N s‖ ^ 2 = 1 := by
    rw [h2]
    linear_combination hN.sq_add_sq s
  have h4 : ‖N s‖ ^ 2 = 1 ^ 2 := by rw [h3, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h4

/-- The unit normal along the core of the flat band in the directions `N` is `N`. -/
theorem unitNormal_flatBand (hN : IsAxisNormal N) :
    unitNormal (radialBand (fun p : ℝ × ℝ => p.2) N) = N := by
  funext s
  have hsm : ContDiff ℝ ∞ (radialBand (fun p : ℝ × ℝ => p.2) N) :=
    contDiff_radialBand contDiff_snd hN.contDiff
  have hvel := coreVel_eq_of_axis hsm (flatBand_axis N) s
  have hfield : coreField (fun _ : Fin 1 => radialBand (fun p : ℝ × ℝ => p.2) N) 0 s = N s := by
    have d1 := hasDerivAt_snd_of_contDiff hsm s 0
    have d2 : HasDerivAt (fun r : ℝ => radialBand (fun p : ℝ × ℝ => p.2) N (s, r))
        ((1 : ℝ) • N s) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (N s)).const_add
        (s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
      exact this
    rw [one_smul] at d2
    exact d1.unique d2
  have hnormal : coreNormal (fun _ : Fin 1 => radialBand (fun p : ℝ × ℝ => p.2) N) 0 s = N s := by
    rw [coreNormal, hvel, hfield]
    refine Knot.normalPart_of_inner_eq_zero ?_
    rw [Knot.inner_eq_three]
    simp [hN.apply_zero]
  rw [unitNormal, hnormal, hN.norm_eq_one, inv_one, one_smul]

end Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Slope

variable {N : ℝ → EuclideanSpace ℝ (Fin 3)} {π : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold I ∞ M] in
/-- The torus shell carries the band over the curve of slope `(1, m)` of the torus to the radial
band of radius `exp t` in the directions of the normal field turned by `-m` full turns per
period. -/
theorem shell_torusSlopeBand_one (hπ : IsLatticeCover I π axisLattice) (hN : IsAxisNormal N)
    (m : ℤ) (p : ℝ × ℝ) :
    shell π N (torusSlopeBand 1 m p) =
      π (radialBand (fun q => Real.exp q.2) (fun s =>
        Knot.normalRot (EuclideanSpace.single 0 1) (N s) (-(2 * Real.pi * m * s))) p) := by
  have hpi := Real.pi_pos
  have e : torusSlopeBand 1 m p = SmoothCover.thickTorus
      ((2 * Real.pi * (1 : ℤ) * p.1, 2 * Real.pi * (m : ℤ) * p.1), p.2) := rfl
  have e1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * p.1 / (2 * Real.pi) = p.1 := by
    push_cast
    field_simp
  rw [e, shell_thickTorus hπ hN]
  simp only [shellLift, radialBand, e1]

end Slope

variable [T2Space M] {R : Type*} [CommRing R]

/-- **Bands around the axis of a tube are curves of its torus shell.**  Let `π : ℝ³ → M` be a
tube, with fibres the cosets of the integer translations along the first axis, `F` a band modulo
these translations whose core is the first axis, and `N` a unit normal field along the axis.
Then there is an integer `m` such that threading any polynomial along the image of `F` is
threading it along the image under the torus shell of the band over the curve of slope `(1, m)`
of the torus. -/
theorem exists_thread_eq_thread_shell (o : Manifold.Orientation I M) (A : Rˣ)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π axisLattice)
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsBandFamilyMod axisLattice fun _ : Fin 1 => F) (hax : ∀ s, F (s, 0) = !₂[s, 0, 0])
    {N : ℝ → EuclideanSpace ℝ (Fin 3)} (hN : IsAxisNormal N) :
    ∃ m : ℤ, ∀ P : R[X], threadFamily o A (fun _ : Fin 1 => P) (fun _ p => π (F p)) =
      threadFamily o A (fun _ : Fin 1 => P) (fun _ p => shell π N (torusSlopeBand 1 m p)) := by
  -- the flat band in the directions of `N`
  set F₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := radialBand (fun p : ℝ × ℝ => p.2) N with hF₀def
  have hF₀ : IsBandFamilyMod axisLattice fun _ : Fin 1 => F₀ := isBandFamilyMod_flatBand hN
  have hax₀ : ∀ s, F₀ (s, 0) = !₂[s, 0, 0] := flatBand_axis N
  have hν : unitNormal F₀ = N := unitNormal_flatBand hN
  obtain ⟨hnsm, hnpos, hnper⟩ := norm_coreNormal_axis hπ hF₀
  -- the polar angle of `F` with respect to the flat band
  have hcore : ∀ (i : Fin 1) (s : ℝ),
      (fun _ : Fin 1 => F) i (s, 0) = (fun _ : Fin 1 => F₀) i (s, 0) := fun _ s =>
    (hax s).trans (hax₀ s).symm
  obtain ⟨θ, k, hθ, hpos⟩ := hπ.exists_isAngleSystem_inner_pos hF₀ hF hcore
  obtain ⟨w, hw, hfr⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hF₀.isBandGermMod hθ
  have hFθ := hfr w hw le_rfl
  -- the linear angle with the same advance
  set θ₁ : ℝ → ℝ := fun s => 2 * Real.pi * (k 0 : ℝ) * s with hθ₁def
  have hθ₁sm : ContDiff ℝ ∞ θ₁ := contDiff_const.mul contDiff_id
  have hθ₁ : IsAngleSystem (fun _ : Fin 1 => θ₁) k :=
    ⟨fun _ => hθ₁sm, fun i τ => by
      rw [Subsingleton.elim i 0]
      simp only [hθ₁def]
      ring⟩
  have hV₁ : IsAxisNormal fun s => Knot.normalRot (EuclideanSpace.single 0 1) (N s) (θ₁ s) :=
    hN.normalRot hθ₁sm (k := k 0) fun s => by
      simp only [hθ₁def]
      ring
  -- the radius functions
  set ρw : ℝ × ℝ → ℝ := fun p => w * p.2 * ‖coreNormal (fun _ : Fin 1 => F₀) 0 p.1‖ with hρw
  have hρw_sm : ContDiff ℝ ∞ ρw :=
    (contDiff_const.mul contDiff_snd).mul (hnsm.comp contDiff_fst)
  have hρw_per : ∀ s t, ρw (s + 1, t) = ρw (s, t) := fun s t => by
    simp only [hρw, hnper]
  have hρw_d : ∀ s t, 0 < deriv (fun r => ρw (s, r)) t := fun s t => by
    have d : HasDerivAt (fun r : ℝ => w * r * ‖coreNormal (fun _ : Fin 1 => F₀) 0 s‖)
        (w * 1 * ‖coreNormal (fun _ : Fin 1 => F₀) 0 s‖) t :=
      ((hasDerivAt_id' t).const_mul w).mul_const _
    change 0 < deriv (fun r : ℝ => w * r * ‖coreNormal (fun _ : Fin 1 => F₀) 0 s‖) t
    rw [d.deriv, mul_one]
    exact mul_pos hw (hnpos s)
  have hρe_sm : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp q.2 :=
    Real.contDiff_exp.comp contDiff_snd
  have hρe_d : ∀ s t : ℝ, 0 < deriv (fun r => Real.exp ((s, r) : ℝ × ℝ).2) t := fun s t => by
    rw [(Real.hasDerivAt_exp t).deriv]
    exact Real.exp_pos t
  -- the frame band turned by the linear angle is a radial band
  have hF₁ : IsBandFamilyMod axisLattice (frameBand (fun _ : Fin 1 => F₀) w fun _ => θ₁) := by
    have e : (frameBand (fun _ : Fin 1 => F₀) w fun _ => θ₁) =
        fun _ : Fin 1 => radialBand ρw fun s =>
          Knot.normalRot (EuclideanSpace.single 0 1) (N s) (θ₁ s) := by
      funext i
      rw [Subsingleton.elim i 0, frameBand_eq_radialBand hF₀ hax₀, hν]
    rw [e]
    exact isBandFamilyMod_radialBand hρw_sm hρw_per hρw_d hV₁.contDiff hV₁.periodic
      hV₁.apply_zero hV₁.ne_zero
  refine ⟨-k 0, fun P => ?_⟩
  rw [← threadLink_link_eq o A hπ _ hF,
    threadLink_eq_of_isotopic o A _
      (hπ.isotopic_link_frameBand_of_inner_pos hF₀ hF hcore hθ hw hFθ hpos),
    threadLink_eq_of_isotopic o A _
      (hπ.isotopic_frameBand hF₀.isBandGermMod hθ hθ₁ hw hw hFθ hF₁),
    threadLink_link_eq o A hπ _ hF₁, frameBand_eq_radialBand hF₀ hax₀, hν,
    thread_radialBand_eq o A hπ _ hρw_sm hρe_sm hρw_per (fun _ _ => rfl) hρw_d hρe_d hV₁]
  congr 1
  funext _ p
  have e : ∀ s : ℝ, -(2 * Real.pi * ((-k 0 : ℤ) : ℝ) * s) = θ₁ s := fun s => by
    simp only [hθ₁def]
    push_cast
    ring
  rw [shell_torusSlopeBand_one hπ hN]
  simp only [e]

end Skein.KCF
