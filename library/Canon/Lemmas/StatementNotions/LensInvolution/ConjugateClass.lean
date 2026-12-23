/-
Euler structures of the lens spaces `L(p, 1)` that differ from their conjugates.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.RelativeHomotopy
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.BergerMetric
import Canon.Lemmas.Topology.SpinorTurn

/-!
# Euler structures of lens spaces that are not self-conjugate

The lens space `L(p, 1)` has a frame of vector fields, and the Hopf map gives a vector field in its
coordinates.  On the disc of the sphere with a real second coordinate this field has a lift to
spinors that is multiplied by `exp (2πi/p)` along a `p`-th part of the boundary, a lift of its
negative by the conjugate number.  A homotopy off a point from the field to its negative makes the
sums of the logarithms equal, so `p` divides two.

## Main results

* `StatementNotions.LensInvolution.dvd_two_of_homotopy_neg`: the argument on the disc.
* `StatementNotions.LensInvolution.exists_isLocalFrameOn`: the frame.
* `StatementNotions.LensInvolution.exists_conj_ne`: for `p ≥ 3` some class differs from its conjugate.
-/

open Set Metric PoleDegree EulerVect FloerAnalysis.SpinClass Manifold3
open scoped Real ComplexConjugate Manifold ContDiff Quaternion

noncomputable section

namespace StatementNotions.LensInvolution

/-- The logarithms of the factors by which a lift to spinors turns along the parts of the boundary
add up to those of any other lift, up to multiples of `2πi` for each part. -/
theorem exists_sum_log {p : ℕ} (hp : 0 < p) {f : ℂ → ℝ × ℂ} {s σ : ℂ → ℂ × ℂ}
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0) (hs : ContinuousOn s (closedBall 0 1))
    (hsp : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (s ζ) ∧ s ζ ≠ 0)
    (hσ : ContinuousOn σ (closedBall 0 1))
    (hσp : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (σ ζ) ∧ σ ζ ≠ 0) {c : ℂ}
    (hrot : ∀ θ, σ (rim (θ + 2 * π / p)) =
      (Complex.exp c * (σ (rim θ)).1, Complex.exp c * (σ (rim θ)).2))
    {L : ℝ → ℂ} (hL : Continuous L) (hLs : ∀ θ, s (rim (θ + 2 * π / p)) =
      (Complex.exp (L θ) * (s (rim θ)).1, Complex.exp (L θ) * (s (rim θ)).2)) :
    ∃ k : ℤ, ∑ j ∈ Finset.range p, L (j * (2 * π / p)) = p * (c + k * (2 * π * Complex.I)) := by
  have hν : ContinuousOn (fun ζ => spinorFactor (σ ζ) (s ζ)) (closedBall 0 1) :=
    continuousOn_spinorFactor hσ hs fun ζ hζ => (hσp ζ hζ).2
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuousOn_log_closedBall _ hν fun ζ hζ =>
    spinorFactor_ne_zero (h0 ζ hζ) (hσp ζ hζ).1 (hσp ζ hζ).2 (hsp ζ hζ).1 (hsp ζ hζ).2
  have hfac : ∀ θ, s (rim θ) =
      (Complex.exp (l (rim θ)) * (σ (rim θ)).1, Complex.exp (l (rim θ)) * (σ (rim θ)).2) :=
    fun θ => (eq_spinorFactor (h0 _ (rim_mem θ)) (hσp _ (rim_mem θ)).1 (hσp _ (rim_mem θ)).2
      (hsp _ (rim_mem θ)).1).trans (by rw [hexp _ (rim_mem θ)])
  have he : ∀ θ, Complex.exp (L θ) =
      Complex.exp (c + l (rim (θ + 2 * π / p)) - l (rim θ)) := fun θ => by
    have h1 := hLs θ
    rw [hfac, hfac θ, hrot] at h1
    have hne : Complex.exp (l (rim θ)) ≠ 0 := Complex.exp_ne_zero _
    rw [Complex.exp_sub, Complex.exp_add, eq_div_iff hne]
    by_cases h : (σ (rim θ)).1 = 0
    · have h2 : (σ (rim θ)).2 ≠ 0 := fun h2 => (hσp _ (rim_mem θ)).2 (Prod.ext h h2)
      refine mul_right_cancel₀ h2 ?_
      linear_combination -(congrArg Prod.snd h1)
    · refine mul_right_cancel₀ h ?_
      linear_combination -(congrArg Prod.fst h1)
  have hr : Continuous fun θ : ℝ => c + l (rim (θ + 2 * π / p)) - l (rim θ) := by
    have := continuous_rim
    fun_prop
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he 0)
  have hval : ∀ θ, L θ = c + l (rim (θ + 2 * π / p)) - l (rim θ) + k * (2 * π * Complex.I) :=
    fun θ => by linear_combination log_sub_eq hL hr he θ + hk
  refine ⟨k, ?_⟩
  have htel : ∑ j ∈ Finset.range p,
      (l (rim ((j + 1 : ℕ) * (2 * π / p))) - l (rim (j * (2 * π / p)))) = 0 := by
    rw [Finset.sum_range_sub fun j : ℕ => l (rim (j * (2 * π / p)))]
    have : (p : ℝ) * (2 * π / p) = 2 * π := by
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
    rw [this, rim_two_pi]
    simp
  calc ∑ j ∈ Finset.range p, L (j * (2 * π / p))
      = ∑ j ∈ Finset.range p, ((l (rim ((j + 1 : ℕ) * (2 * π / p))) - l (rim (j * (2 * π / p)))) +
          (c + k * (2 * π * Complex.I))) := Finset.sum_congr rfl fun j _ => by
        rw [hval]
        have : (j : ℝ) * (2 * π / p) + 2 * π / p = (j + 1 : ℕ) * (2 * π / p) := by
          push_cast
          ring
        rw [this]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, htel, zero_add, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]

/-- **A homotopy from a map of the disc to its negative.**  Let the maps agree on the boundary with
their turns by the `p`-th part of a circle, and let a lift of the first to spinors be multiplied by
`exp (2πi/p)` there.  Then `p` divides two. -/
theorem dvd_two_of_homotopy_neg {p : ℕ} (hp : 0 < p) {g : ℝ × ℂ → ℝ × ℂ}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ closedBall 0 1))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, g x ≠ 0)
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, g (t, rim (θ + 2 * π / p)) = g (t, rim θ))
    (hneg : ∀ ζ ∈ closedBall (0 : ℂ) 1, g (1, ζ) = -g (0, ζ)) {σ : ℂ → ℂ × ℂ}
    (hσ : ContinuousOn σ (closedBall 0 1))
    (hσp : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (g (0, ζ)) (σ ζ) ∧ σ ζ ≠ 0)
    (hrot : ∀ θ, σ (rim (θ + 2 * π / p)) = (Complex.exp (2 * π * Complex.I / p) * (σ (rim θ)).1,
      Complex.exp (2 * π * Complex.I / p) * (σ (rim θ)).2)) : (p : ℤ) ∣ 2 := by
  obtain ⟨s, hs, hsp⟩ := exists_spinor g hg h0
  -- a logarithm of the factors of the boundary
  let P : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hP : ∀ t, P t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hmem : ∀ t θ, (P t, rim θ) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun t θ =>
    ⟨hP t, rim_mem θ⟩
  have hsc : ∀ {τ : ℝ × ℝ → ℝ}, Continuous τ → Continuous fun q : ℝ × ℝ => s (P q.1, rim (τ q)) :=
    fun {τ} hτ => hs.comp_continuous ((hPc.comp continuous_fst).prodMk (continuous_rim.comp hτ))
      fun q => hmem _ _
  have hsp' : ∀ t θ, IsSpinor (g (P t, rim θ)) (s (P t, rim (θ + 2 * π / p))) := fun t θ => by
    rw [← hper _ (hP t) θ]
    exact (hsp _ (hmem t _)).1
  have hμ : Continuous fun q : ℝ × ℝ =>
      spinorFactor (s (P q.1, rim q.2)) (s (P q.1, rim (q.2 + 2 * π / p))) :=
    continuousOn_univ.1 (continuousOn_spinorFactor (hsc continuous_snd).continuousOn
      (hsc (by fun_prop)).continuousOn fun q _ => (hsp _ (hmem _ _)).2)
  obtain ⟨L, hL, hexp⟩ := CircleLog.exists_continuous_log _ hμ fun q =>
    spinorFactor_ne_zero (h0 _ (hmem _ _)) (hsp _ (hmem _ _)).1 (hsp _ (hmem _ _)).2 (hsp' _ _)
      (hsp _ (hmem _ _)).2
  have hfac : ∀ t θ, s (P t, rim (θ + 2 * π / p)) =
      (Complex.exp (L (t, θ)) * (s (P t, rim θ)).1, Complex.exp (L (t, θ)) * (s (P t, rim θ)).2) :=
    fun t θ => (eq_spinorFactor (h0 _ (hmem _ _)) (hsp _ (hmem _ _)).1 (hsp _ (hmem _ _)).2
      (hsp' t θ)).trans (by rw [hexp (t, θ)])
  -- the sums of the logarithms around the boundary
  let S : ℝ → ℂ := fun t => ∑ j ∈ Finset.range p, L (t, j * (2 * π / p))
  have hSc : Continuous S := continuous_finsetSum _ fun j _ =>
    hL.comp (continuous_id.prodMk continuous_const)
  have hS1 : ∀ t, Complex.exp (S t) = Complex.exp 0 := fun t => by
    have h : ∀ n : ℕ, s (P t, rim (n * (2 * π / p))) =
        (Complex.exp (∑ j ∈ Finset.range n, L (t, j * (2 * π / p))) * (s (P t, rim 0)).1,
          Complex.exp (∑ j ∈ Finset.range n, L (t, j * (2 * π / p))) * (s (P t, rim 0)).2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℝ) * (2 * π / p) = n * (2 * π / p) + 2 * π / p by push_cast; ring,
          hfac, ih, Finset.sum_range_succ, Complex.exp_add]
        exact Prod.ext (by ring) (by ring)
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := h p
    rw [mul_div_cancel₀ _ hp', rim_two_pi] at h1
    have h2 := congrArg (spinorFactor (s (P t, rim 0))) h1
    rw [spinorFactor_mul (hsp _ (hmem t 0)).2] at h2
    refine h2.symm.trans ?_
    simpa using spinorFactor_mul (hsp _ (hmem t 0)).2 1
  have hS : S 1 = S 0 := by
    have := log_sub_eq hSc continuous_const hS1 1
    linear_combination this
  have hP0 : P 0 = 0 := by simp [P]
  have hP1 : P 1 = 1 := by simp [P]
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun ζ => s (t, ζ)) (closedBall 0 1) := fun t ht =>
    hs.comp (by fun_prop) fun ζ hζ => ⟨ht, hζ⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨k, hk⟩ := exists_sum_log hp (f := fun ζ => g (0, ζ)) (s := fun ζ => s (0, ζ))
    (fun ζ hζ => h0 _ ⟨h01, hζ⟩) (hat 0 h01) (fun ζ hζ => hsp _ ⟨h01, hζ⟩) hσ hσp hrot
    (L := fun θ => L (0, θ)) (by fun_prop) fun θ => by simpa only [hP0] using hfac 0 θ
  obtain ⟨m, hm⟩ := exists_sum_log hp (f := fun ζ => g (1, ζ)) (s := fun ζ => s (1, ζ))
    (σ := fun ζ => orth (σ ζ)) (c := -(2 * π * Complex.I / p))
    (fun ζ hζ => h0 _ ⟨h11, hζ⟩) (hat 1 h11) (fun ζ hζ => hsp _ ⟨h11, hζ⟩)
    ((Complex.continuous_conj.comp_continuousOn hσ.snd).neg.prodMk
      (Complex.continuous_conj.comp_continuousOn hσ.fst))
    (fun ζ hζ => ⟨hneg ζ hζ ▸ (hσp ζ hζ).1.orth, orth_ne_zero (hσp ζ hζ).2⟩)
    (fun θ => by
      have hc : conj (Complex.exp (2 * π * Complex.I / p)) =
          Complex.exp (-(2 * π * Complex.I / p)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp [neg_div, map_ofNat]
      rw [hrot]
      simp only [orth, map_mul, hc]
      exact Prod.ext (by ring) rfl)
    (L := fun θ => L (1, θ)) (by fun_prop) fun θ => by simpa only [hP1] using hfac 1 θ
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h3 : (2 : ℂ) = p * (m - k) := by
    have h4 : p * (2 * π * Complex.I / p) = 2 * π * Complex.I := mul_div_cancel₀ _ hpc
    have h5 : S 0 = _ := hk
    have h6 : S 1 = _ := hm
    refine mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_
    linear_combination h6 - h5 - hS - 2 * h4
  exact ⟨m - k, by exact_mod_cast h3⟩

attribute [local instance] finrank_real_complexPlane_eq_three_add_one
  Quaternion.fact_finrank_eq_three_add_one

/-- A complex number of unit modulus as a unit quaternion. -/
def unitQuaternion : Circle →* Berger.S3 where
  toFun u := ⟨((u : ℂ) : ℍ[ℝ]), by
    have h := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simpa [sq] using h⟩
  map_one' := Subtype.ext Quaternion.coeComplex_one
  map_mul' u v := Subtype.ext (Quaternion.coeComplex_mul u v)

/-- The coordinates of a product with it. -/
theorem coord_unitQuaternion_mul (u : Circle) (x : Berger.S3) (y : Berger.S3) :
    y = unitQuaternion u * x ↔
      (⟨(y : ℍ[ℝ]).re, (y : ℍ[ℝ]).imI⟩ : ℂ) = u * ⟨(x : ℍ[ℝ]).re, (x : ℍ[ℝ]).imI⟩ ∧
        (⟨(y : ℍ[ℝ]).imJ, (y : ℍ[ℝ]).imK⟩ : ℂ) = u * ⟨(x : ℍ[ℝ]).imJ, (x : ℍ[ℝ]).imK⟩ := by
  have e : ((unitQuaternion u * x : Berger.S3) : ℍ[ℝ]) = ((u : ℂ) : ℍ[ℝ]) * x := rfl
  rw [Subtype.ext_iff, e, Quaternion.ext_iff, Complex.ext_iff, Complex.ext_iff]
  simp [and_assoc]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : ℕ} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- **A lens space `L(p, 1)` has a frame**, that of the fields of the unit quaternions which are
invariant under left translation. -/
theorem exists_isLocalFrameOn (h : IsLensSpaceProjection (𝓡 3) p 1 f) :
    ∃ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := by
  let D := unitSphereDiffeomorph.trans coordSphere.symm
  have heq : ∀ x y, (f ∘ D) x = (f ∘ D) y ↔
      ∃ γ ∈ (Subgroup.zpowers (Circle.exp (2 * π / p))).map unitQuaternion, y = γ * x := by
    intro x y
    refine (h.eq_iff_exists_zpow _ _).trans ?_
    simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff, exists_exists_eq_and, one_mul,
      coord_unitQuaternion_mul]
    rfl
  obtain ⟨τ, hτ, -⟩ := Berger.exists_framing_of_equivariant
    (Γ := (Subgroup.zpowers (Circle.exp (2 * π / p))).map unitQuaternion)
    (show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ D) from fun x =>
      IsLocalDiffeomorphAt.comp (𝓡 3) _ (D.isLocalDiffeomorph x) (h.1 _))
    (h.2.1.comp D.surjective) heq
    (B := fun x => (Berger.turnEquiv x).toLinearEquiv) Berger.contMDiff_turn
    fun γ _ x a => Berger.turn_mul γ x a
  exact ⟨_, hτ⟩

/-- The pair of coordinates of a point of the sphere. -/
private def coords (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ × ℂ :=
  ((x : EuclideanSpace ℂ (Fin 2)) 0, (x : EuclideanSpace ℂ (Fin 2)) 1)

private theorem continuous_coords : Continuous coords := by
  unfold coords
  fun_prop

private theorem coords_ne_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : coords x ≠ 0 := by
  intro h
  have h0 : (x : EuclideanSpace ℂ (Fin 2)) = 0 := by
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  exact ne_zero_of_mem_unit_sphere x h0

/-- A pair is a spinor of the image of the pole under its rotation. -/
private theorem isSpinor_rotation (s : ℂ × ℂ) : IsSpinor (spinorRotation s (1, 0)) s := by
  have h : IsSpinor ((1, 0) : ℝ × ℂ) (1, 0) := by simp [IsSpinor, len]
  simpa using FloerTheory.NegativeDefinite.isSpinor_spinorRotation h (by simp) s

/-- A common factor of modulus one does not change it. -/
private theorem rotation_smul (u : Circle) (s : ℂ × ℂ) :
    spinorRotation (u * s.1, u * s.2) (1, 0) = spinorRotation s (1, 0) := by
  have h : conj (u : ℂ) * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe]
    rfl
  refine Prod.ext ?_ ?_
  · simp [spinorRotation_apply]
  · simp [spinorRotation_apply]
    linear_combination (conj s.1 * s.2) * h

/-- The disc of the sphere with a real second coordinate. -/
private def disc (ζ : ℂ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk (2 * ζ / (1 + ‖ζ‖ ^ 2 : ℝ)) ((1 - ‖ζ‖ ^ 2) / (1 + ‖ζ‖ ^ 2) : ℝ) (by
    have : (1 + ‖ζ‖ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_pow, sq_abs, sq_abs]
    field_simp
    simp
    ring)

private theorem continuous_disc : Continuous disc := by
  have h : ∀ ζ : ℂ, (1 + ‖ζ‖ ^ 2 : ℝ) ≠ 0 := fun ζ => by positivity
  have h' : ∀ ζ : ℂ, ((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun ζ => Complex.ofReal_ne_zero.2 (h ζ)
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact (by fun_prop : Continuous fun ζ : ℂ => 2 * ζ).div (by fun_prop) h'
  · exact Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ζ : ℂ => 1 - ‖ζ‖ ^ 2).div
      (by fun_prop) h)

private theorem coords_disc_rim (θ : ℝ) : coords (disc (rim θ)) = (rim θ, 0) := by
  refine Prod.ext ?_ ?_
  · simp [coords, disc, norm_rim]
    norm_num
  · simp [coords, disc, norm_rim]

/-- Some point of a lens space is off the disc. -/
private theorem exists_forall_disc_ne (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p) :
    ∃ x₀, ∀ ζ ∈ closedBall (0 : ℂ) 1, f (disc ζ) ≠ x₀ := by
  refine ⟨f (ComplexSphere.mk 0 (Circle.exp (π / p)) (by
    rw [norm_zero, Circle.norm_coe]; norm_num)), fun ζ _ he => ?_⟩
  obtain ⟨k, h0, h1⟩ := (h.eq_iff_exists_zpow _ _).1 he
  rw [one_mul] at h1
  have h2 : (disc ζ : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
    have h3 : (0 : ℂ) = (Circle.exp (2 * π / p) ^ k : Circle) *
        (disc ζ : EuclideanSpace ℂ (Fin 2)) 0 := h0
    exact (mul_eq_zero.1 h3.symm).resolve_left (Circle.coe_ne_zero _)
  have hζ : ζ = 0 := by
    have h3 : (2 * ζ / (1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) = 0 := h2
    have h4 : ((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by positivity : (1 + ‖ζ‖ ^ 2 : ℝ) ≠ 0)
    simpa using (div_eq_zero_iff.1 h3).resolve_right h4
  subst hζ
  have h3 : (Circle.exp (π / p) : ℂ) = (Circle.exp (2 * π / p) ^ k : Circle) * 1 := by
    refine h1.trans (congrArg _ ?_)
    simp [disc]
  have h4 : Circle.exp (π / p) = Circle.exp (2 * π / p) ^ k := Circle.ext (h3.trans (mul_one _))
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h5 : Circle.exp (π / p) ^ p = (Circle.exp (2 * π / p) ^ k) ^ p := congrArg (· ^ p) h4
  rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hp', ← zpow_natCast, zpow_comm,
    zpow_natCast, Circle.exp_two_pi_div_pow_self, one_zpow] at h5
  exact Circle.exp_pi_ne_one h5

/-- **A criterion for a class to differ from its conjugate.** -/
private theorem conj_mk_ne [ConnectedSpace M] [TopologicalSpace.MetrizableSpace M]
    {L : ∀ y : M, TangentSpace (𝓡 3) y →ₗ[ℝ] ℝ × ℂ}
    (hL : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ y, Function.Injective (L y)) (hp : 3 ≤ p) {D : ℂ → M} (hD : Continuous D) {x₀ : M}
    (hx₀ : ∀ ζ ∈ closedBall (0 : ℂ) 1, D ζ ≠ x₀) (hDr : ∀ θ, D (rim (θ + 2 * π / p)) = D (rim θ))
    {u : ∀ y : M, TangentSpace (𝓡 3) y} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    {σ : ℂ → ℂ × ℂ} (hσ : Continuous σ)
    (hσp : ∀ ζ, IsSpinor (L (D ζ) (u (D ζ))) (σ ζ) ∧ σ ζ ≠ 0)
    (hrot : ∀ θ, σ (rim (θ + 2 * π / p)) = (Complex.exp (2 * π * Complex.I / p) * (σ (rim θ)).1,
      Complex.exp (2 * π * Complex.I / p) * (σ (rim θ)).2)) :
    (SmoothEulerStructure.mk u hu).conj ≠ .mk u hu := fun heq => by
  rw [SmoothEulerStructure.conj_mk_eq_mk_neg hu] at heq
  have hh : SmoothEulerStructure.Homologous (𝓡 3) u fun y => -u y := Quotient.exact heq.symm
  obtain ⟨F, hF, hF0, hF01⟩ := hh x₀
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hF hF0 hF01
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, D ζ ∈ univ \ {x₀} := fun ζ hζ => ⟨mem_univ _, hx₀ ζ hζ⟩
  -- the coordinates of the homotopy
  let R : ℝ × M → ℝ × ℂ := fun q => L q.2 (F q.1 q.2)
  have hR : ContinuousOn R (Icc 0 1 ×ˢ (univ \ {x₀})) := hL.comp_continuousOn hF
  have hR1 : ∀ ζ ∈ closedBall (0 : ℂ) 1, R (1, D ζ) = -R (0, D ζ) := fun ζ hζ => by
    show L _ (F 1 (D ζ)) = -L _ (F 0 (D ζ))
    rw [(hF01 _ (hmem ζ hζ)).1, (hF01 _ (hmem ζ hζ)).2, map_neg]
  have h2 : (p : ℤ) ∣ 2 := dvd_two_of_homotopy_neg (g := fun q => R (q.1, D q.2)) (by omega)
    (hR.comp (continuous_fst.prodMk (hD.comp continuous_snd)).continuousOn fun q hq =>
      ⟨hq.1, hmem _ hq.2⟩)
    (fun q hq h0 => (hF0 q.1 hq.1 _ (hmem _ hq.2)).1 (hLi _ (h0.trans (map_zero _).symm)))
    (fun t _ θ => congrArg (fun y => R (t, y)) (hDr θ)) hR1 hσ.continuousOn (fun ζ hζ => by
      show IsSpinor (L _ (F 0 (D ζ))) _ ∧ _
      rw [(hF01 _ (hmem ζ hζ)).1]
      exact hσp ζ) hrot
  have := Int.le_of_dvd two_pos h2
  omega

/-- **A class that differs from its conjugate** on the lens spaces `L(p, 1)` with `p ≥ 3`. -/
theorem exists_conj_ne [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [TopologicalSpace.MetrizableSpace M] (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 3 ≤ p) :
    ∃ s : SmoothEulerStructure (𝓡 3) M, s.conj ≠ s := by
  obtain ⟨e, he⟩ := exists_isLocalFrameOn h
  -- the field with the coordinates of the Hopf map
  have hf : ∀ x y, f x = f y →
      spinorRotation (coords x) (1, 0) = spinorRotation (coords y) (1, 0) := by
    intro x y hxy
    obtain ⟨k, h0, h1⟩ := (h.eq_iff_exists_zpow x y).1 hxy
    rw [one_mul] at h1
    rw [← rotation_smul (Circle.exp (2 * π / p) ^ k) (coords x)]
    exact congrArg (fun s => spinorRotation s (1, 0)) (Prod.ext h0.symm h1.symm)
  let c : M → ℝ × ℂ := fun y => spinorRotation (coords (Function.surjInv h.2.1 y)) (1, 0)
  have hcf : ∀ x, c (f x) = spinorRotation (coords x) (1, 0) := fun x =>
    hf _ _ (Function.surjInv_eq h.2.1 (f x))
  have hc : Continuous c := by
    refine (h.1.isOpenMap.isQuotientMap h.1.contMDiff.continuous h.2.1).continuous_iff.2 ?_
    rw [show c ∘ f = fun x => spinorRotation (coords x) (1, 0) from funext hcf]
    have h1 : ContinuousOn (fun x => spinorRotation (coords x)) univ :=
      continuousOn_spinorRotation continuous_coords.continuousOn
    exact (continuousOn_univ.1 h1).clm_apply continuous_const
  have hc0 : ∀ y, c y ≠ 0 := fun y h0 => by
    have h1 := injective_spinorRotation (coords_ne_zero _) (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h1)
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun y => frameVector e y (c y) :=
    ⟨continuousOn_univ.1 (continuousOn_frameVector he continuousOn_id hc.continuousOn),
      fun y => frameVector_ne_zero he (hc0 y), fun y hy => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
        exact absurd hy (notMem_empty y)⟩
  have hrim : ∀ θ, coords (disc (rim (θ + 2 * π / p))) =
      (Complex.exp (2 * π * Complex.I / p) * (coords (disc (rim θ))).1,
        Complex.exp (2 * π * Complex.I / p) * (coords (disc (rim θ))).2) := fun θ => by
    rw [coords_disc_rim, coords_disc_rim, mul_zero]
    refine Prod.ext (?_ : rim _ = _ * rim θ) rfl
    rw [rim, rim, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨x₀, hx₀⟩ := exists_forall_disc_ne h (by omega)
  refine ⟨_, conj_mk_ne (continuous_frameMap he) (injective_frameMap he) hp
    (h.1.contMDiff.continuous.comp continuous_disc) hx₀ (fun θ => ?_) hu
    (σ := fun ζ => coords (disc ζ)) (continuous_coords.comp continuous_disc) (fun ζ => ?_)
    fun θ => ?_⟩
  · refine ((h.eq_iff_exists_zpow (disc (rim θ)) _).2 ⟨1, ?_, ?_⟩).symm
    · refine (congrArg Prod.fst (hrim θ)).trans (congrArg (· * _) ?_)
      rw [zpow_one, Circle.coe_exp]
      congr 1
      push_cast
      ring
    · exact (congrArg Prod.snd (coords_disc_rim _)).trans
        (by rw [show (disc (rim θ) : EuclideanSpace ℂ (Fin 2)) 1 = 0 from
          congrArg Prod.snd (coords_disc_rim θ), mul_zero])
  · rw [frameMap_apply, frameCoord_frameVector, Function.comp_apply, hcf]
    exact ⟨isSpinor_rotation _, coords_ne_zero _⟩
  · exact hrim θ

end StatementNotions.LensInvolution

end
