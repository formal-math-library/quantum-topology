/-
The twist formula in a tube: one full turn of the framing of a band along the axis of a tube.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadLink
import Canon.Lemmas.Skein.ChebyshevFrobenius.TubeMeridian
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.TorusShellTwist
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Torus.Covering
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.CurveLink

/-!
# The twist formula in a tube

A *tube* is a map `π : ℝ³ → M` into an oriented three-manifold which is a smooth immersion whose
fibres are the cosets of the integer translations along the first axis.  Let `F` be a band modulo
these translations whose core is the first axis.  Turning the framing of `F` by an angle which
advances by one full turn per period multiplies the threading of the Chebyshev polynomial `T_N`
along the band by `(-1) ^ N A ^ (N² + 2 N)`, when `A ^ (4 N) = 1` and `A⁴ - 1` acts injectively on
the skein module.

The proof embeds the thickened torus in the tube as a shell around the axis, adapted to the
normal of `F`: the curves of slope `(1, 0)` and `(1, -1)` of the shell are the band `F` pushed
off its core and the same band with one full turn, the meridian of slope `(0, 1)` bounds a disc
across the tube (`Skein.KCF.map_mul_torusThreaded_meridian_of_tube`), and the twist formula of the
torus shell (`Skein.thread_comp_torusSlopeBand_one_neg_one`) applies.

## Main definitions and results

* `Skein.KCF.axisLattice`: the integer translations along the first axis.
* `Skein.KCF.radialBand ρ V`: the band `(s, t) ↦ s e₀ + ρ (s, t) V s` along the first axis;
  `Skein.KCF.isBandFamilyMod_radialBand`: it is a band modulo the translations when `ρ` increases
  in `t` and `V` is a periodic field of nonzero vectors normal to the axis.
* `Skein.KCF.IsAxisNormal`: smooth periodic fields of unit vectors normal to the axis;
  `Skein.KCF.unitNormal F`: the one of a band `F` along the axis, and
  `Skein.KCF.frameBand_eq_radialBand`: the frame bands of `F` are radial bands in its directions.
* `Skein.KCF.shell π N`: the torus shell of the tube adapted to the field `N`; it is smooth,
  injective and orientation preserving (`Skein.KCF.contMDiff_shell`, `Skein.KCF.injective_shell`,
  `Skein.KCF.preserves_shell`) and kills the meridian (`Skein.KCF.map_shell_mul_meridian`).
* `Skein.KCF.thread_radialBand_eq`: threading along a radial band does not depend on the radius
  function.
* `Skein.KCF.thread_chebyshev_frameBand_of_isAngleSystem_one`: the twist formula in a tube.
-/

open scoped Manifold ContDiff InnerProductSpace
open Polynomial Set

noncomputable section

namespace Skein.KCF

/-- The group of the integer translations along the first axis of `ℝ³`: the fibres of a tube. -/
abbrev axisLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
  AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))

/-- A vector is an integer translation along the first axis when its first coordinate is an
integer and the other two vanish. -/
theorem mem_axisLattice_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ axisLattice ↔ ∃ k : ℤ, x 0 = k ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp, by simp, by simp⟩
  · rintro ⟨k, h0, h1, h2⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1, h2]

/-! ### Radial bands along the axis -/

/-- The radial band along the first axis with the radius function `ρ` in the directions `V`: the
point `(s, t)` goes to `s e₀ + ρ (s, t) V s`. -/
def radialBand (ρ : ℝ × ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  p.1 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) + ρ p • V p.1

/-- The first coordinate of a point of a radial band in directions normal to the axis. -/
theorem radialBand_apply_zero {ρ : ℝ × ℝ → ℝ} {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hV0 : ∀ s, V s 0 = 0) (p : ℝ × ℝ) : radialBand ρ V p 0 = p.1 := by
  simp [radialBand, hV0]

/-- The other coordinates of a point of a radial band. -/
theorem radialBand_apply_succ (ρ : ℝ × ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ)
    {i : Fin 3} (hi : i ≠ 0) : radialBand ρ V p i = ρ p * V p.1 i := by
  simp [radialBand, hi]

/-- A radial band is smooth when its radius function and its directions are. -/
theorem contDiff_radialBand {ρ : ℝ × ℝ → ℝ} {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : ContDiff ℝ ∞ ρ) (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (radialBand ρ V) :=
  (contDiff_fst.smul contDiff_const).add (hρ.smul (hV.comp contDiff_fst))

/-- A function of period `1` is unchanged by integer shifts. -/
theorem apply_add_intCast_of_period {X : Type*} {f : ℝ → X} (h : ∀ s, f (s + 1) = f s) (s : ℝ)
    (k : ℤ) : f (s + k) = f s := by
  have hp : Function.Periodic f 1 := h
  simpa using hp.int_mul k s

/-- **Radial bands are bands.**  Let `ρ` be a smooth function of the plane of period `1` in the
first variable whose derivative in the second variable is positive, and `V` a smooth field of
period `1` of nonzero vectors normal to the first axis.  Then the radial band
`(s, t) ↦ s e₀ + ρ (s, t) V s` is a band modulo the integer translations along the axis. -/
theorem isBandFamilyMod_radialBand {ρ : ℝ × ℝ → ℝ} {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : ContDiff ℝ ∞ ρ) (hρper : ∀ s t, ρ (s + 1, t) = ρ (s, t))
    (hρ' : ∀ s t, 0 < deriv (fun r => ρ (s, r)) t) (hV : ContDiff ℝ ∞ V)
    (hVper : ∀ s, V (s + 1) = V s) (hV0 : ∀ s, V s 0 = 0) (hVne : ∀ s, V s ≠ 0) :
    IsBandFamilyMod axisLattice fun _ : Fin 1 => radialBand ρ V := by
  have hsm := contDiff_radialBand hρ hV
  have hmono : ∀ s, StrictMono fun r => ρ (s, r) := fun s =>
    strictMono_of_deriv_pos fun t => hρ' s t
  refine ⟨fun _ => hsm, fun _ s t => ?_, fun _ s t _ => ?_, fun i j s t s' t' _ _ h => ?_⟩
  · have e : radialBand ρ V (s + 1, t) - radialBand ρ V (s, t) =
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      simp only [radialBand, hρper, hVper]
      module
    rw [e]
    exact AddSubgroup.mem_zmultiples _
  · have hG : DifferentiableAt ℝ (radialBand ρ V) (s, t) :=
      (hsm.differentiable (by simp)).differentiableAt
    have h0 : ∀ v : ℝ × ℝ, fderiv ℝ (radialBand ρ V) (s, t) v 0 = v.1 := by
      intro v
      have hc := ((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := radialBand ρ V (s, t))).comp (s, t)
          hG.hasFDerivAt
      have heq : ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘
          radialBand ρ V) = fun q : ℝ × ℝ => q.1 := funext fun q => radialBand_apply_zero hV0 q
      rw [heq] at hc
      have hu := hc.unique (hasFDerivAt_fst (p := (s, t)))
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) hu
      simpa using this
    have h1 : fderiv ℝ (radialBand ρ V) (s, t) (0, 1) = deriv (fun r => ρ (s, r)) t • V s := by
      have d1 := hasDerivAt_snd_of_contDiff hsm s t
      have hρs : DifferentiableAt ℝ (fun r => ρ (s, r)) t :=
        ((hρ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
      have d2 : HasDerivAt (fun r : ℝ => radialBand ρ V (s, r))
          (deriv (fun r => ρ (s, r)) t • V s) t :=
        (hρs.hasDerivAt.smul_const (V s)).const_add
          (s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
      exact d1.unique d2
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hx : x = 0 := by
      have := h0 (x, y)
      rw [hxy] at this
      simpa using this.symm
    have hxy' : ((x, y) : ℝ × ℝ) = y • ((0 : ℝ), (1 : ℝ)) := by simp [hx]
    rw [hxy', map_smul, h1, smul_smul] at hxy
    rcases smul_eq_zero.1 hxy with h | h
    · rcases mul_eq_zero.1 h with h | h
      · simp [hx, h]
      · exact absurd h (hρ' s t).ne'
    · exact absurd h (hVne s)
  · obtain ⟨k, hk0, hk1, hk2⟩ := mem_axisLattice_iff.1 h
    have hs : s = s' + k := by
      rw [PiLp.sub_apply, radialBand_apply_zero hV0, radialBand_apply_zero hV0] at hk0
      simp only at hk0
      linarith
    have hVs : V s = V s' := by rw [hs, apply_add_intCast_of_period hVper]
    have hρs : ρ (s, t) = ρ (s', t) := by
      rw [hs]
      exact apply_add_intCast_of_period (f := fun r => ρ (r, t)) (fun r => hρper r t) s' k
    have hcoord : ∀ i : Fin 3, (ρ (s', t) - ρ (s', t')) * V s' i = 0 := by
      intro i
      fin_cases i
      · simp [hV0]
      · rw [PiLp.sub_apply, radialBand_apply_succ _ _ _ (by decide),
          radialBand_apply_succ _ _ _ (by decide)] at hk1
        simp only [hVs, hρs] at hk1
        simp only [Fin.mk_one]
        linarith
      · rw [PiLp.sub_apply, radialBand_apply_succ _ _ _ (by decide),
          radialBand_apply_succ _ _ _ (by decide)] at hk2
        simp only [hVs, hρs] at hk2
        simp only [Fin.reduceFinMk]
        linarith
    have hρeq : ρ (s', t) = ρ (s', t') := by
      by_contra hne
      apply hVne s'
      ext i
      rcases mul_eq_zero.1 (hcoord i) with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · simpa using h
    refine ⟨Subsingleton.elim i j, (hmono s').injective hρeq, -k, ?_⟩
    rw [hs]
    push_cast
    ring

/-! ### Unit normal fields along the axis -/

/-- The rotation about the first axis, in coordinates. -/
theorem normalRot_axis (ν : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    Knot.normalRot (EuclideanSpace.single 0 1) ν θ =
      !₂[Real.cos θ * ν 0, Real.cos θ * ν 1 - Real.sin θ * ν 2,
        Real.cos θ * ν 2 + Real.sin θ * ν 1] := by
  ext i
  fin_cases i <;> simp [Knot.normalRot, Knot.normalQuarter, Knot.cross]
  ring

/-- Rotations about an axis commute with scalar multiplication. -/
theorem normalRot_smul (T ν : EuclideanSpace ℝ (Fin 3)) (c θ : ℝ) :
    Knot.normalRot T (c • ν) θ = c • Knot.normalRot T ν θ := by
  have h := Knot.normalQuarter_add_smul T ν 0 c 0
  simp only [zero_smul, add_zero] at h
  simp only [Knot.normalRot, h, smul_add, smul_smul]
  congr 1 <;> rw [mul_comm]

/-- The field `N` is a smooth field of period `1` of unit vectors normal to the first axis. -/
structure IsAxisNormal (N : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The field is smooth. -/
  contDiff : ContDiff ℝ ∞ N
  /-- The field has period `1`. -/
  periodic : ∀ s, N (s + 1) = N s
  /-- The vectors are normal to the first axis. -/
  apply_zero : ∀ s, N s 0 = 0
  /-- The vectors have length `1`. -/
  sq_add_sq : ∀ s, N s 1 ^ 2 + N s 2 ^ 2 = 1

/-- The vectors of a unit normal field do not vanish. -/
theorem IsAxisNormal.ne_zero {N : ℝ → EuclideanSpace ℝ (Fin 3)} (hN : IsAxisNormal N) (s : ℝ) :
    N s ≠ 0 := by
  intro h
  have := hN.sq_add_sq s
  rw [h] at this
  simp at this

/-- A unit normal field turned about the axis by a smooth angle which advances by full turns is
a unit normal field. -/
theorem IsAxisNormal.normalRot {N : ℝ → EuclideanSpace ℝ (Fin 3)} (hN : IsAxisNormal N)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi)) :
    IsAxisNormal fun s => Knot.normalRot (EuclideanSpace.single 0 1) (N s) (θ s) := by
  refine ⟨Knot.contDiff_normalRot contDiff_const hN.contDiff hθ fun _ => by simp, fun s => ?_,
    fun s => ?_, fun s => ?_⟩
  · rw [hN.periodic, hθk, Knot.normalRot_add_int_mul]
  · rw [normalRot_axis]
    simp [hN.apply_zero]
  · rw [normalRot_axis]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination (N s 1 ^ 2 + N s 2 ^ 2) * Real.cos_sq_add_sin_sq (θ s) + hN.sq_add_sq s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The unit normal along the core of the band `F`: the part of the derivative of `F` across
the core which is normal to the core, divided by its length. -/
def unitNormal (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖coreNormal (fun _ : Fin 1 => F) 0 s‖⁻¹ • coreNormal (fun _ : Fin 1 => F) 0 s

section Axis

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The points of the first axis as multiples of the first basis vector. -/
theorem axis_eq_smul (s : ℝ) :
    (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) =
      s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp

/-- The velocity of a core which is the first axis is the first basis vector. -/
theorem coreVel_eq_of_axis (hF : ContDiff ℝ ∞ F) (hax : ∀ s, F (s, 0) = !₂[s, 0, 0]) (s : ℝ) :
    coreVel (fun _ : Fin 1 => F) 0 s = EuclideanSpace.single 0 1 := by
  have d1 := hasDerivAt_core (b := fun _ : Fin 1 => F) (i := 0) hF s
  have e : (fun r : ℝ => F (r, 0)) =
      fun r : ℝ => r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) :=
    funext fun r => (hax r).trans (axis_eq_smul r)
  rw [e] at d1
  have d2 : HasDerivAt (fun r : ℝ => r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
      ((1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) s :=
    (hasDerivAt_id s).smul_const _
  rw [one_smul] at d2
  exact d1.unique d2

/-- The length of the normal along the core of a band along the axis is smooth, positive and of
period `1`. -/
theorem norm_coreNormal_axis {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π axisLattice)
    (hF : IsBandFamilyMod axisLattice fun _ : Fin 1 => F) :
    ContDiff ℝ ∞ (fun s => ‖coreNormal (fun _ : Fin 1 => F) 0 s‖) ∧
      (∀ s, 0 < ‖coreNormal (fun _ : Fin 1 => F) 0 s‖) ∧
      ∀ s, coreNormal (fun _ : Fin 1 => F) 0 (s + 1) = coreNormal (fun _ : Fin 1 => F) 0 s := by
  have hg := hF.isBandGermMod
  have hne : ∀ s, coreNormal (fun _ : Fin 1 => F) 0 s ≠ 0 := fun s =>
    coreNormal_ne_zero (hg.2.2.1 0 s)
  refine ⟨(contDiff_coreNormal (hg.1 0) (hg.2.2.1 0)).norm ℝ hne, fun s => norm_pos_iff.2 (hne s),
    fun s => ?_⟩
  unfold coreNormal
  rw [hπ.coreVel_add_one hg, hπ.coreField_add_one hg]

/-- The unit normal along the core of a band modulo the translations whose core is the first
axis is a unit normal field along the axis. -/
theorem isAxisNormal_unitNormal {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π axisLattice)
    (hF : IsBandFamilyMod axisLattice fun _ : Fin 1 => F) (hax : ∀ s, F (s, 0) = !₂[s, 0, 0]) :
    IsAxisNormal (unitNormal F) := by
  have hg := hF.isBandGermMod
  obtain ⟨hsm, hpos, hper⟩ := norm_coreNormal_axis hπ hF
  have h0 : ∀ s, coreNormal (fun _ : Fin 1 => F) 0 s 0 = 0 := by
    intro s
    have h := inner_coreNormal_coreVel (b := fun _ : Fin 1 => F) (i := 0) (hg.2.2.1 0 s)
    rw [coreVel_eq_of_axis (hg.1 0) hax, Knot.inner_eq_three] at h
    simpa using h
  refine ⟨(hsm.inv fun s => (hpos s).ne').smul (contDiff_coreNormal (hg.1 0) (hg.2.2.1 0)),
    fun s => ?_, fun s => ?_, fun s => ?_⟩
  · unfold unitNormal
    rw [hper]
  · simp [unitNormal, h0]
  · have hn : ‖unitNormal F s‖ = 1 := by
      rw [unitNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos s).ne']
    have h2 : ‖unitNormal F s‖ ^ 2 = ⟪unitNormal F s, unitNormal F s⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hn, Knot.inner_eq_three] at h2
    have h00 : unitNormal F s 0 = 0 := by simp [unitNormal, h0]
    rw [h00] at h2
    linarith

/-- **Frame bands along the axis are radial bands.**  The frame band of a band whose core is the
first axis, turned by the angle `θ`, is the radial band in the directions of the unit normal
turned by `θ`, with the radius `w t` times the length of the normal. -/
theorem frameBand_eq_radialBand (hF : IsBandFamilyMod axisLattice fun _ : Fin 1 => F)
    (hax : ∀ s, F (s, 0) = !₂[s, 0, 0]) (w : ℝ) (θ : ℝ → ℝ) :
    frameBand (fun _ : Fin 1 => F) w (fun _ => θ) 0 =
      radialBand (fun p => w * p.2 * ‖coreNormal (fun _ : Fin 1 => F) 0 p.1‖)
        fun s => Knot.normalRot (EuclideanSpace.single 0 1) (unitNormal F s) (θ s) := by
  have hg := hF.isBandGermMod
  funext p
  have hne : ‖coreNormal (fun _ : Fin 1 => F) 0 p.1‖ ≠ 0 :=
    norm_ne_zero_iff.2 (coreNormal_ne_zero (hg.2.2.1 0 p.1))
  simp only [frameBand, frameField, radialBand, unitNormal]
  rw [coreVel_eq_of_axis (hg.1 0) hax, hax, axis_eq_smul, normalRot_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ hne, mul_one]

end Axis

/-! ### The torus shell of a tube -/

section Shell

variable {N : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The shell of a tube upstairs, in the angles of the thickened torus: the point with angles
`(x, y)` and height `h` goes to the point of the tube at the position `x / 2π` along the axis,
at the distance `exp h` from the axis, in the direction of the normal `N` turned by the angle
`-y`. -/
def shellLift (N : ℝ → EuclideanSpace ℝ (Fin 3)) (q : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (q.1.1 / (2 * Real.pi)) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
    Real.exp q.2 •
      Knot.normalRot (EuclideanSpace.single 0 1) (N (q.1.1 / (2 * Real.pi))) (-q.1.2)

/-- The shell upstairs in coordinates. -/
theorem shellLift_eq (hN : IsAxisNormal N) (q : (ℝ × ℝ) × ℝ) :
    shellLift N q = !₂[q.1.1 / (2 * Real.pi),
      Real.exp q.2 * (Real.cos q.1.2 * N (q.1.1 / (2 * Real.pi)) 1 +
        Real.sin q.1.2 * N (q.1.1 / (2 * Real.pi)) 2),
      Real.exp q.2 * (Real.cos q.1.2 * N (q.1.1 / (2 * Real.pi)) 2 -
        Real.sin q.1.2 * N (q.1.1 / (2 * Real.pi)) 1)] := by
  ext i
  fin_cases i
  · simp [shellLift, normalRot_axis, hN.apply_zero]
  · simp [shellLift, normalRot_axis, hN.apply_zero]
  · simp [shellLift, normalRot_axis, hN.apply_zero]
    ring

/-- The shell upstairs is smooth. -/
theorem contDiff_shellLift (hN : IsAxisNormal N) : ContDiff ℝ ∞ (shellLift N) := by
  have hx : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.1 / (2 * Real.pi) :=
    (contDiff_fst.comp contDiff_fst).div_const _
  have hy : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => -q.1.2 := (contDiff_snd.comp contDiff_fst).neg
  exact (hx.smul contDiff_const).add ((Real.contDiff_exp.comp contDiff_snd).smul
    (Knot.contDiff_normalRot contDiff_const (hN.contDiff.comp hx) hy fun _ => by simp))

/-- Full turns of the two angles translate the shell upstairs along the axis. -/
theorem shellLift_add_int (hN : IsAxisNormal N) (x y h : ℝ) (m k : ℤ) :
    shellLift N ((x + m * (2 * Real.pi), y + k * (2 * Real.pi)), h) =
      shellLift N ((x, y), h) +
        (m : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  have hpi := Real.pi_pos
  have e1 : (x + m * (2 * Real.pi)) / (2 * Real.pi) = x / (2 * Real.pi) + m := by
    field_simp
  have e2 : -(y + k * (2 * Real.pi)) = -y + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  simp only [shellLift]
  rw [e1, e2, Knot.normalRot_add_int_mul, apply_add_intCast_of_period hN.periodic]
  module

/-- Two points whose images under the shell upstairs differ by an integer translation along the
axis have the same image in the thickened torus. -/
theorem thickTorus_eq_of_shellLift_sub_mem (hN : IsAxisNormal N) {q q' : (ℝ × ℝ) × ℝ}
    (h : shellLift N q - shellLift N q' ∈ axisLattice) :
    SmoothCover.thickTorus q = SmoothCover.thickTorus q' := by
  obtain ⟨⟨x, y⟩, t⟩ := q
  obtain ⟨⟨x', y'⟩, t'⟩ := q'
  have hpi := Real.pi_pos
  obtain ⟨k, h0, h1, h2⟩ := mem_axisLattice_iff.1 h
  rw [shellLift_eq hN, shellLift_eq hN] at h0 h1 h2
  simp at h0 h1 h2
  have hx : x / (2 * Real.pi) = x' / (2 * Real.pi) + k := by linarith
  have hNeq : N (x / (2 * Real.pi)) = N (x' / (2 * Real.pi)) := by
    rw [hx, apply_add_intCast_of_period hN.periodic]
  rw [hNeq] at h1 h2
  have hab := hN.sq_add_sq (x' / (2 * Real.pi))
  set a := N (x' / (2 * Real.pi)) 1 with ha
  set b := N (x' / (2 * Real.pi)) 2 with hb
  have hE := Real.exp_pos t
  have hE' := Real.exp_pos t'
  have hsq : Real.exp t ^ 2 = Real.exp t' ^ 2 := by
    have hp := Real.sin_sq_add_cos_sq y
    have hq := Real.sin_sq_add_cos_sq y'
    have e1 : Real.exp t * (Real.cos y * a + Real.sin y * b) =
        Real.exp t' * (Real.cos y' * a + Real.sin y' * b) := by linarith
    have e2 : Real.exp t * (Real.cos y * b - Real.sin y * a) =
        Real.exp t' * (Real.cos y' * b - Real.sin y' * a) := by linarith
    have l1 : Real.exp t ^ 2 = (Real.exp t * (Real.cos y * a + Real.sin y * b)) ^ 2 +
        (Real.exp t * (Real.cos y * b - Real.sin y * a)) ^ 2 := by
      linear_combination (-(Real.exp t ^ 2) * (a ^ 2 + b ^ 2)) * hp - Real.exp t ^ 2 * hab
    rw [l1, e1, e2]
    linear_combination (Real.exp t' ^ 2 * (a ^ 2 + b ^ 2)) * hq + Real.exp t' ^ 2 * hab
  have hexp : Real.exp t = Real.exp t' := by nlinarith
  have ht : t = t' := Real.exp_injective hexp
  have e1 : Real.cos y * a + Real.sin y * b = Real.cos y' * a + Real.sin y' * b := by
    have e : Real.exp t * (Real.cos y * a + Real.sin y * b) =
        Real.exp t' * (Real.cos y' * a + Real.sin y' * b) := by linarith
    rw [hexp] at e
    exact mul_left_cancel₀ hE'.ne' e
  have e2 : Real.cos y * b - Real.sin y * a = Real.cos y' * b - Real.sin y' * a := by
    have e : Real.exp t * (Real.cos y * b - Real.sin y * a) =
        Real.exp t' * (Real.cos y' * b - Real.sin y' * a) := by linarith
    rw [hexp] at e
    exact mul_left_cancel₀ hE'.ne' e
  have hc : Real.cos y = Real.cos y' := by
    linear_combination a * e1 + b * e2 + (Real.cos y' - Real.cos y) * hab
  have hs : Real.sin y = Real.sin y' := by
    linear_combination b * e1 - a * e2 + (Real.sin y' - Real.sin y) * hab
  have hyy : Circle.exp y = Circle.exp y' := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]
  have hxx : Circle.exp x = Circle.exp x' := by
    refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
    field_simp at hx
    linarith
  rw [SmoothCover.thickTorus_apply, SmoothCover.thickTorus_apply]
  simp only [hxx, hyy, ht]

variable {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The torus shell of the tube `π` adapted to the unit normal field `N`: the point
`((a, b), t)` of the thickened torus goes to the point of the tube whose position along the axis
is the argument of `a` over `2π`, at the distance `exp t` from the axis, in the direction of the
normal `N` turned by minus the argument of `b`.  So the curves of slope `(1, 0)` run along the
axis in the direction of `N`, the curve of slope `(0, 1)` is a meridian of the tube, and the
height of the thickened torus grows away from the axis. -/
def shell (π : EuclideanSpace ℝ (Fin 3) → M) (N : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : (Circle × Circle) × ℝ) : M :=
  π (shellLift N ((Complex.arg (x.1.1 : ℂ), Complex.arg (x.1.2 : ℂ)), x.2))

omit [IsManifold I ∞ M] in
/-- The torus shell in the angles of the thickened torus. -/
theorem shell_thickTorus (hπ : IsLatticeCover I π axisLattice) (hN : IsAxisNormal N)
    (q : (ℝ × ℝ) × ℝ) : shell π N (SmoothCover.thickTorus q) = π (shellLift N q) := by
  obtain ⟨⟨x, y⟩, t⟩ := q
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp y))
  rw [shell, hπ.2.2.2, SmoothCover.thickTorus_apply]
  simp only
  rw [hm, hk, shellLift_add_int hN, add_sub_cancel_left, mem_axisLattice_iff]
  exact ⟨m, by simp, by simp, by simp⟩

omit [IsManifold I ∞ M] in
/-- The torus shell is smooth. -/
theorem contMDiff_shell (hπ : IsLatticeCover I π axisLattice) (hN : IsAxisNormal N) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ (shell π N) := by
  have hsec : SmoothCover.HasSmoothSections 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ SmoothCover.thickTorus := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact SmoothCover.hasSmoothSections_torus.prodMap SmoothCover.hasSmoothSections_id
  refine hsec.contMDiff_of_comp ?_
  have e : shell π N ∘ SmoothCover.thickTorus = π ∘ shellLift N :=
    funext (shell_thickTorus hπ hN)
  rw [e]
  exact hπ.1.comp (contDiff_shellLift hN).contMDiff

/-- Every point of the thickened torus is the image of a point upstairs. -/
theorem exists_thickTorus_eq (x : (Circle × Circle) × ℝ) :
    ∃ q : (ℝ × ℝ) × ℝ, SmoothCover.thickTorus q = x := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1.1
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective x.1.2
  exact ⟨((θ, φ), x.2), by rw [SmoothCover.thickTorus_apply]; simp [hθ, hφ]⟩

omit [IsManifold I ∞ M] in
/-- The torus shell is injective. -/
theorem injective_shell (hπ : IsLatticeCover I π axisLattice) (hN : IsAxisNormal N) :
    Function.Injective (shell π N) := by
  intro x x' h
  obtain ⟨q, rfl⟩ := exists_thickTorus_eq x
  obtain ⟨q', rfl⟩ := exists_thickTorus_eq x'
  rw [shell_thickTorus hπ hN, shell_thickTorus hπ hN, hπ.2.2.2] at h
  exact thickTorus_eq_of_shellLift_sub_mem hN h

/-! ### Orientation -/

/-- The shell in the coordinates of the covering of the thickened torus by `ℝ³` and of the
tube. -/
def shellChart (N : ℝ → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  shellLift N ((Real.pi / 5 * p 0, Real.pi / 5 * p 1), p 2)

/-- The first coordinate of the shell in coordinates. -/
theorem shellChart_apply_zero (hN : IsAxisNormal N) (p : EuclideanSpace ℝ (Fin 3)) :
    shellChart N p 0 = p 0 / 10 := by
  have hpi := Real.pi_pos
  rw [shellChart, shellLift_eq hN]
  simp
  field_simp
  ring

/-- The second coordinate of the shell in coordinates. -/
theorem shellChart_apply_one (hN : IsAxisNormal N) (p : EuclideanSpace ℝ (Fin 3)) :
    shellChart N p 1 = Real.exp (p 2) * (Real.cos (Real.pi / 5 * p 1) * N (p 0 / 10) 1 +
      Real.sin (Real.pi / 5 * p 1) * N (p 0 / 10) 2) := by
  have hpi := Real.pi_pos
  have e : Real.pi / 5 * p 0 / (2 * Real.pi) = p 0 / 10 := by
    field_simp
    ring
  rw [shellChart, shellLift_eq hN]
  simp [e]

/-- The third coordinate of the shell in coordinates. -/
theorem shellChart_apply_two (hN : IsAxisNormal N) (p : EuclideanSpace ℝ (Fin 3)) :
    shellChart N p 2 = Real.exp (p 2) * (Real.cos (Real.pi / 5 * p 1) * N (p 0 / 10) 2 -
      Real.sin (Real.pi / 5 * p 1) * N (p 0 / 10) 1) := by
  have hpi := Real.pi_pos
  have e : Real.pi / 5 * p 0 / (2 * Real.pi) = p 0 / 10 := by
    field_simp
    ring
  rw [shellChart, shellLift_eq hN]
  simp [e]

/-- The shell in coordinates is smooth. -/
theorem contDiff_shellChart (hN : IsAxisNormal N) : ContDiff ℝ ∞ (shellChart N) := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact (contDiff_shellLift hN).comp
    (((contDiff_const.mul h0).prodMk (contDiff_const.mul h1)).prodMk h2)

omit [IsManifold I ∞ M] in
/-- The shell composed with the covering of the thickened torus is the tube composed with the
shell in coordinates. -/
theorem shell_comp_cover (hπ : IsLatticeCover I π axisLattice) (hN : IsAxisNormal N) :
    shell π N ∘ TorusChart.thickTorusCover = π ∘ shellChart N := by
  funext p
  have e : TorusChart.thickTorusCover p =
      SmoothCover.thickTorus ((Real.pi / 5 * p 0, Real.pi / 5 * p 1), p 2) := by
    simp [TorusChart.thickTorusCover, SmoothCover.thickTorus_apply]
  rw [Function.comp_apply, e, shell_thickTorus hπ hN]
  rfl

/-- The matrix of the derivative of the shell in coordinates. -/
def shellJacobian (N : ℝ → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 10, 0, 0;
    Real.exp (p 2) * (Real.cos (Real.pi / 5 * p 1) * deriv (fun r => N r 1) (p 0 / 10) +
        Real.sin (Real.pi / 5 * p 1) * deriv (fun r => N r 2) (p 0 / 10)) / 10,
      Real.exp (p 2) * (Real.pi / 5) * (Real.cos (Real.pi / 5 * p 1) * N (p 0 / 10) 2 -
        Real.sin (Real.pi / 5 * p 1) * N (p 0 / 10) 1),
      Real.exp (p 2) * (Real.cos (Real.pi / 5 * p 1) * N (p 0 / 10) 1 +
        Real.sin (Real.pi / 5 * p 1) * N (p 0 / 10) 2);
    Real.exp (p 2) * (Real.cos (Real.pi / 5 * p 1) * deriv (fun r => N r 2) (p 0 / 10) -
        Real.sin (Real.pi / 5 * p 1) * deriv (fun r => N r 1) (p 0 / 10)) / 10,
      -(Real.exp (p 2) * (Real.pi / 5) * (Real.cos (Real.pi / 5 * p 1) * N (p 0 / 10) 1 +
        Real.sin (Real.pi / 5 * p 1) * N (p 0 / 10) 2)),
      Real.exp (p 2) * (Real.cos (Real.pi / 5 * p 1) * N (p 0 / 10) 2 -
        Real.sin (Real.pi / 5 * p 1) * N (p 0 / 10) 1)]

/-- The determinant of the derivative of the shell in coordinates is positive. -/
theorem det_shellJacobian_pos (hN : IsAxisNormal N) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (shellJacobian N p).det := by
  have hpi := Real.pi_pos
  have hE := Real.exp_pos (p 2)
  have h : (shellJacobian N p).det = Real.pi / 50 * Real.exp (p 2) ^ 2 := by
    simp only [shellJacobian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi / 5 * p 1)
    have hab := hN.sq_add_sq (p 0 / 10)
    linear_combination (Real.pi / 50 * Real.exp (p 2) ^ 2 *
      (N (p 0 / 10) 1 ^ 2 + N (p 0 / 10) 2 ^ 2)) * hcs + (Real.pi / 50 * Real.exp (p 2) ^ 2) * hab
  rw [h]
  positivity

/-- The derivative of the shell in coordinates. -/
theorem hasFDerivAt_shellChart (hN : IsAxisNormal N) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (shellChart N)
      (Matrix.toLpLin 2 2 (shellJacobian N p)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h10 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0 / 10)
      ((1 / 10 : ℝ) •
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    (h0.const_mul (1 / 10 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by ring)
  have hNd : ∀ i : Fin 3, HasDerivAt (fun r => N r i) (deriv (fun r => N r i) (p 0 / 10))
      (p 0 / 10) := fun i =>
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      hN.contDiff).differentiable (by simp)).differentiableAt.hasDerivAt
  have ha := (hNd 1).comp_hasFDerivAt p h10
  have hb := (hNd 2).comp_hasFDerivAt p h10
  have hV : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => Real.pi / 5 * x 1)
      ((Real.pi / 5) •
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    h1.const_mul (Real.pi / 5)
  have hE := h2.exp
  have hC := hV.cos
  have hS := hV.sin
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [Fin.zero_eta, shellChart_apply_zero hN]
    refine h10.congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  · simp only [Fin.mk_one, shellChart_apply_one hN]
    refine (hE.fun_mul ((hC.fun_mul ha).fun_add (hS.fun_mul hb))).congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.reduceFinMk, shellChart_apply_two hN]
    refine (hE.fun_mul ((hC.fun_mul hb).fun_sub (hS.fun_mul ha))).congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring

/-- The determinant of the derivative of the shell in coordinates is positive. -/
theorem det_fderiv_shellChart_pos (hN : IsAxisNormal N) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (shellChart N) p).det := by
  rw [(hasFDerivAt_shellChart hN p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 (shellJacobian N p)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (shellJacobian N p) := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact det_shellJacobian_pos hN p

/-- The torus shell of an orientation-preserving tube carries the orientation of the thickened
torus to the orientation of the manifold. -/
theorem preserves_shell (hπ : IsLatticeCover I π axisLattice) (hN : IsAxisNormal N)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    (thickenedOrientation Surface.torusOrientation).Preserves o (shell π N) := by
  intro q
  obtain ⟨p, rfl⟩ := TorusChart.surjective_thickTorusCover q
  refine Manifold.Orientation.PreservesAt.of_comp_right (TorusChart.preserves_thickTorusCover p)
    ?_ ((contMDiff_shell hπ hN).mdifferentiableAt (by simp))
    (TorusChart.contMDiff_thickTorusCover.mdifferentiableAt (by simp))
  rw [shell_comp_cover hπ hN]
  exact Manifold.Orientation.PreservesAt.comp (ho (shellChart N p))
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_shellChart_pos hN p))
    (hπ.1.mdifferentiableAt (by simp))
    ((contDiff_shellChart hN).contMDiff.mdifferentiableAt (by simp))

end Shell

/-! ### The meridian relation -/

section Meridian

variable {N : ℝ → EuclideanSpace ℝ (Fin 3)} {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **The meridian relation for the torus shell of a tube.**  In the skein module of `M`,
applying the shell after multiplying on the right by the class of the curve of slope `(0, 1)` of
the torus is multiplying by `-(A² + A⁻²)`: the meridian, pushed towards the axis, bounds a disc
across the tube. -/
theorem map_shell_mul_meridian [T2Space M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M)
    (A : Rˣ)
    (hπ : IsLatticeCover I π axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (hN : IsAxisNormal N)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (shell π N)
        (x * torusThreaded R A (0, 1)) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (shell π N) x := by
  refine map_mul_torusThreaded_meridian_of_tube A hπ ho (contMDiff_shell hπ hN)
    (injective_shell hπ hN) (preserves_shell hπ hN ho)
    (image_meridian_eq_of_forall_exp (hN.sq_add_sq 0) fun φ t => ?_) (fun y hy => ?_) x
  · have e : (((1 : Circle), Circle.exp φ), t) = SmoothCover.thickTorus ((0, φ), t) := by
      rw [SmoothCover.thickTorus_apply]
      simp
    rw [e, shell_thickTorus hπ hN, shellLift_eq hN]
    congr 1
    ext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
      ring
  · obtain ⟨q, rfl⟩ := exists_thickTorus_eq y
    refine ⟨shellLift N q, shell_thickTorus hπ hN q, ?_⟩
    have h1 : 1 ≤ Real.exp q.2 := Real.one_le_exp (le_of_lt hy)
    have hc := Real.cos_sq_add_sin_sq q.1.2
    have hn := hN.sq_add_sq (q.1.1 / (2 * Real.pi))
    rw [shellLift_eq hN]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons]
    have e : (Real.exp q.2 * (Real.cos q.1.2 * N (q.1.1 / (2 * Real.pi)) 1 +
          Real.sin q.1.2 * N (q.1.1 / (2 * Real.pi)) 2)) ^ 2 +
        (Real.exp q.2 * (Real.cos q.1.2 * N (q.1.1 / (2 * Real.pi)) 2 -
          Real.sin q.1.2 * N (q.1.1 / (2 * Real.pi)) 1)) ^ 2 = Real.exp q.2 ^ 2 := by
      linear_combination (Real.exp q.2 ^ 2 * (N (q.1.1 / (2 * Real.pi)) 1 ^ 2 +
        N (q.1.1 / (2 * Real.pi)) 2 ^ 2)) * hc + Real.exp q.2 ^ 2 * hn
    rw [e]
    nlinarith

end Meridian

/-! ### The slope bands of the shell and the twist formula -/

section Twist

variable {N : ℝ → EuclideanSpace ℝ (Fin 3)} {π : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold I ∞ M] in
/-- The torus shell carries the band over the curve of slope `(1, 0)` of the torus to the radial
band of radius `exp t` in the directions of the normal field. -/
theorem shell_torusSlopeBand_one_zero (hπ : IsLatticeCover I π axisLattice)
    (hN : IsAxisNormal N) (p : ℝ × ℝ) :
    shell π N (torusSlopeBand 1 0 p) = π (radialBand (fun q => Real.exp q.2) N p) := by
  have hpi := Real.pi_pos
  have e : torusSlopeBand 1 0 p = SmoothCover.thickTorus
      ((2 * Real.pi * (1 : ℤ) * p.1, 2 * Real.pi * (0 : ℤ) * p.1), p.2) := rfl
  have e1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * p.1 / (2 * Real.pi) = p.1 := by
    push_cast
    field_simp
  rw [e, shell_thickTorus hπ hN]
  simp only [shellLift, radialBand, e1]
  simp [Knot.normalRot_zero]

omit [IsManifold I ∞ M] in
/-- The torus shell carries the band over the curve of slope `(1, -1)` of the torus to the
radial band of radius `exp t` in the directions of the normal field turned by one full turn per
period. -/
theorem shell_torusSlopeBand_one_neg_one (hπ : IsLatticeCover I π axisLattice)
    (hN : IsAxisNormal N) (p : ℝ × ℝ) :
    shell π N (torusSlopeBand 1 (-1) p) =
      π (radialBand (fun q => Real.exp q.2)
        (fun s => Knot.normalRot (EuclideanSpace.single 0 1) (N s) (2 * Real.pi * s)) p) := by
  have hpi := Real.pi_pos
  have e : torusSlopeBand 1 (-1) p = SmoothCover.thickTorus
      ((2 * Real.pi * (1 : ℤ) * p.1, 2 * Real.pi * (-1 : ℤ) * p.1), p.2) := rfl
  have e1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * p.1 / (2 * Real.pi) = p.1 := by
    push_cast
    field_simp
  have e2 : -(2 * Real.pi * ((-1 : ℤ) : ℝ) * p.1) = 2 * Real.pi * p.1 := by
    push_cast
    ring
  rw [e, shell_thickTorus hπ hN]
  simp only [shellLift, radialBand, e1, e2]

variable {R : Type*} [CommRing R]

/-- Threading along two radial bands in the same directions gives the same element: the convex
combinations of the radius functions are radius functions. -/
theorem thread_radialBand_eq [T2Space M] (o : Manifold.Orientation I M) (A : Rˣ)
    (hπ : IsLatticeCover I π axisLattice) (P : R[X]) {ρ₀ ρ₁ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ ρ₀) (h₁ : ContDiff ℝ ∞ ρ₁) (hper₀ : ∀ s t, ρ₀ (s + 1, t) = ρ₀ (s, t))
    (hper₁ : ∀ s t, ρ₁ (s + 1, t) = ρ₁ (s, t))
    (hd₀ : ∀ s t, 0 < deriv (fun r => ρ₀ (s, r)) t)
    (hd₁ : ∀ s t, 0 < deriv (fun r => ρ₁ (s, r)) t) {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hV : IsAxisNormal V) :
    threadFamily o A (fun _ : Fin 1 => P) (fun _ q => π (radialBand ρ₀ V q)) =
      threadFamily o A (fun _ : Fin 1 => P) (fun _ q => π (radialBand ρ₁ V q)) := by
  set G : ℝ → Fin 1 → ℝ × ℝ → M := fun u _ q =>
    π (radialBand (fun q => (1 - u) * ρ₀ q + u * ρ₁ q) V q) with hG
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2 := by
    intro i
    refine hπ.1.comp (ContDiff.contMDiff ?_)
    have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
    have hq : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2 := contDiff_snd
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    exact (hs.smul contDiff_const).add
      ((((contDiff_const.sub hu).mul (h₀.comp hq)).add (hu.mul (h₁.comp hq))).smul
        (hV.contDiff.comp hs))
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u) := by
    intro u hu
    refine hπ.isBandFamily (isBandFamilyMod_radialBand
      ((contDiff_const.mul h₀).add (contDiff_const.mul h₁)) (fun s t => ?_) (fun s t => ?_)
      hV.contDiff hV.periodic hV.apply_zero hV.ne_zero)
    · simp only [hper₀, hper₁]
    · have hdiff : ∀ {ρ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ ρ →
          HasDerivAt (fun r => ρ (s, r)) (deriv (fun r => ρ (s, r)) t) t := fun hρ =>
        ((hρ.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp)).differentiableAt.hasDerivAt
      have d : HasDerivAt (fun r => (1 - u) * ρ₀ (s, r) + u * ρ₁ (s, r))
          ((1 - u) * deriv (fun r => ρ₀ (s, r)) t + u * deriv (fun r => ρ₁ (s, r)) t) t :=
        ((hdiff h₀).const_mul (1 - u)).add ((hdiff h₁).const_mul u)
      rw [d.deriv]
      have ha := hd₀ s t
      have hb := hd₁ s t
      have e1 : 0 ≤ (1 - u) * deriv (fun r => ρ₀ (s, r)) t :=
        mul_nonneg (by linarith [hu.2]) ha.le
      have e2 : 0 ≤ u * deriv (fun r => ρ₁ (s, r)) t := mul_nonneg hu.1 hb.le
      rcases le_or_gt u (1 / 2) with h | h
      · have : 0 < (1 - u) * deriv (fun r => ρ₀ (s, r)) t := mul_pos (by linarith) ha
        linarith
      · have : 0 < u * deriv (fun r => ρ₁ (s, r)) t := mul_pos (by linarith) hb
        linarith
  have key := thread_const_eq_of_family o A P hsm hfam
  have e0 : G 0 = fun _ q => π (radialBand ρ₀ V q) := by
    funext _ q
    simp [hG, radialBand]
  have e1 : G 1 = fun _ q => π (radialBand ρ₁ V q) := by
    funext _ q
    simp [hG, radialBand]
  rw [e0, e1] at key
  exact key

variable [T2Space M]

/-- Threading along the framed link of a band modulo the translations is threading along the
image of the band. -/
theorem threadLink_link_eq (o : Manifold.Orientation I M) (A : Rˣ)
    (hπ : IsLatticeCover I π axisLattice) (P : R[X])
    {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod axisLattice b) :
    threadLink o A P (hπ.link hb) = threadFamily o A (fun _ : Fin 1 => P) (fun _ p => π (b 0 p)) := by
  rw [threadLink_eq o A P (hπ.isBandFamily hb) ((hπ.coe_link hb).trans (bandSet_comp π b).symm)]
  congr 1
  funext i p
  rw [Subsingleton.elim i 0]

end Twist

variable [T2Space M]

/-- **The twist formula in a tube.**  Let `π : ℝ³ → M` be an orientation-preserving tube, with
fibres the cosets of the integer translations along the first axis, and `F` a band modulo these
translations whose core is the first axis.  Threading `T_N` along the frame band of `F` turned by
an angle which advances by one full turn per period is `(-1) ^ N A ^ (N² + 2 N)` times threading
`T_N` along `F`, when `A ^ (4 N) = 1` and `A⁴ - 1` acts injectively on the skein module. -/
theorem thread_chebyshev_frameBand_of_isAngleSystem_one (o : Manifold.Orientation I M)
    {R : Type*} [CommRing R] (A : Rˣ) {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsBandFamilyMod axisLattice fun _ : Fin 1 => F) (hax : ∀ s, F (s, 0) = !₂[s, 0, 0])
    {θ : ℝ → ℝ} (hθ : IsAngleSystem (fun _ : Fin 1 => θ) fun _ => 1) {w : ℝ} (hw : 0 < w)
    (hFθ : IsBandFamilyMod axisLattice (frameBand (fun _ : Fin 1 => F) w fun _ => θ))
    {N : ℕ} (hN : (A : R) ^ (4 * N) = 1)
    (hreg : ∀ y : SkeinModule o R A, ((A : R) ^ 4 - 1) • y = 0 → y = 0) :
    threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N)
        (fun _ p => π (frameBand (fun _ : Fin 1 => F) w (fun _ => θ) 0 p)) =
      ((-1) ^ N * (A : R) ^ (N ^ 2 + 2 * N)) •
        threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => π (F p)) := by
  have hν : IsAxisNormal (unitNormal F) := isAxisNormal_unitNormal hπ hF hax
  obtain ⟨hnsm, hnpos, hnper⟩ := norm_coreNormal_axis hπ hF
  -- the radius functions
  set ρw : ℝ × ℝ → ℝ := fun p => w * p.2 * ‖coreNormal (fun _ : Fin 1 => F) 0 p.1‖ with hρw
  have hρw_sm : ContDiff ℝ ∞ ρw :=
    (contDiff_const.mul contDiff_snd).mul (hnsm.comp contDiff_fst)
  have hρw_per : ∀ s t, ρw (s + 1, t) = ρw (s, t) := fun s t => by
    simp only [hρw, hnper]
  have hρw_d : ∀ s t, 0 < deriv (fun r => ρw (s, r)) t := fun s t => by
    have d : HasDerivAt (fun r : ℝ => w * r * ‖coreNormal (fun _ : Fin 1 => F) 0 s‖)
        (w * 1 * ‖coreNormal (fun _ : Fin 1 => F) 0 s‖) t :=
      ((hasDerivAt_id' t).const_mul w).mul_const _
    change 0 < deriv (fun r : ℝ => w * r * ‖coreNormal (fun _ : Fin 1 => F) 0 s‖) t
    rw [d.deriv, mul_one]
    exact mul_pos hw (hnpos s)
  have hρe_sm : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp q.2 :=
    Real.contDiff_exp.comp contDiff_snd
  have hρe_d : ∀ s t : ℝ, 0 < deriv (fun r => Real.exp ((s, r) : ℝ × ℝ).2) t := fun s t => by
    rw [(Real.hasDerivAt_exp t).deriv]
    exact Real.exp_pos t
  -- the three fields of directions
  have hθ₁ : IsAngleSystem (fun _ : Fin 1 => fun s : ℝ => 2 * Real.pi * s) fun _ => 1 :=
    ⟨fun _ => contDiff_const.mul contDiff_id, fun _ τ => by push_cast; ring⟩
  have hV₁ : IsAxisNormal fun s =>
      Knot.normalRot (EuclideanSpace.single 0 1) (unitNormal F s) (2 * Real.pi * s) :=
    hν.normalRot (contDiff_const.mul contDiff_id) (k := 1) fun s => by push_cast; ring
  have hV₀ : (fun s => Knot.normalRot (EuclideanSpace.single 0 1) (unitNormal F s)
      ((fun _ : ℝ => (0 : ℝ)) s)) = unitNormal F := funext fun s => Knot.normalRot_zero _ _
  -- the frame bands are radial bands
  have hF₁ : IsBandFamilyMod axisLattice
      (frameBand (fun _ : Fin 1 => F) w fun _ => fun s : ℝ => 2 * Real.pi * s) := by
    have e : (frameBand (fun _ : Fin 1 => F) w fun _ => fun s : ℝ => 2 * Real.pi * s) =
        fun _ : Fin 1 => radialBand ρw fun s =>
          Knot.normalRot (EuclideanSpace.single 0 1) (unitNormal F s) (2 * Real.pi * s) := by
      funext i
      rw [Subsingleton.elim i 0, frameBand_eq_radialBand hF hax]
    rw [e]
    exact isBandFamilyMod_radialBand hρw_sm hρw_per hρw_d hV₁.contDiff hV₁.periodic
      hV₁.apply_zero hV₁.ne_zero
  have hF₀ : IsBandFamilyMod axisLattice
      (frameBand (fun _ : Fin 1 => F) w (0 : Fin 1 → ℝ → ℝ)) := by
    have e : (frameBand (fun _ : Fin 1 => F) w (0 : Fin 1 → ℝ → ℝ)) =
        fun _ : Fin 1 => radialBand ρw (unitNormal F) := by
      funext i
      rw [Subsingleton.elim i 0]
      exact (frameBand_eq_radialBand hF hax w fun _ => 0).trans (by rw [hV₀])
    rw [e]
    exact isBandFamilyMod_radialBand hρw_sm hρw_per hρw_d hν.contDiff hν.periodic
      hν.apply_zero hν.ne_zero
  -- the turned band is the curve of slope `(1, -1)` of the shell
  have hA : threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N)
        (fun _ p => π (frameBand (fun _ : Fin 1 => F) w (fun _ => θ) 0 p)) =
      threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N)
        (fun _ p => shell π (unitNormal F) (torusSlopeBand 1 (-1) p)) := by
    rw [← threadLink_link_eq o A hπ _ hFθ,
      threadLink_eq_of_isotopic o A _
        (hπ.isotopic_frameBand hF.isBandGermMod hθ hθ₁ hw hw hFθ hF₁),
      threadLink_link_eq o A hπ _ hF₁, frameBand_eq_radialBand hF hax,
      thread_radialBand_eq o A hπ _ hρw_sm hρe_sm hρw_per (fun _ _ => rfl) hρw_d hρe_d hV₁]
    congr 1
    funext _ p
    rw [shell_torusSlopeBand_one_neg_one hπ hν]
  -- the band itself is the curve of slope `(1, 0)` of the shell
  have hB : threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => π (F p)) =
      threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N)
        (fun _ p => shell π (unitNormal F) (torusSlopeBand 1 0 p)) := by
    have e : (fun _ p => π (frameBand (fun _ : Fin 1 => F) w (0 : Fin 1 → ℝ → ℝ) 0 p) :
        Fin 1 → ℝ × ℝ → M) = fun _ p => π (radialBand ρw (unitNormal F) p) := by
      funext _ p
      have := congrFun (frameBand_eq_radialBand hF hax w fun _ => 0) p
      rw [hV₀] at this
      exact congrArg π this
    rw [← threadLink_link_eq o A hπ _ hF,
      threadLink_eq_of_isotopic o A _ (hπ.isotopic_link_frameBand_zero hF hw hF₀),
      threadLink_link_eq o A hπ _ hF₀, e,
      thread_radialBand_eq o A hπ _ hρw_sm hρe_sm hρw_per (fun _ _ => rfl) hρw_d hρe_d hν]
    congr 1
    funext _ p
    rw [shell_torusSlopeBand_one_zero hπ hν]
  rw [hA, hB]
  exact thread_comp_torusSlopeBand_one_neg_one A o (contMDiff_shell hπ hν)
    (injective_shell hπ hν) (preserves_shell hπ hν ho)
    (map_shell_mul_meridian o A hπ ho hν) hN hreg

end Skein.KCF
