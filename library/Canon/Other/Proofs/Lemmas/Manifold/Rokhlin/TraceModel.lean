import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.Ball
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The models of the trace of integral surgery

A two-handle `ℂ × ℂ` away from its cocore `z = 0` is a product of a tube and a line, by
`(z, w) ↦ ((z / |z|, |z| w), |w|² - |z|²)`; away from its core it is the exchanged tube, with the
opposite height. Four-space away from the origin is the three-sphere times a line, by the
logarithm of the norm. Finitely many handles are placed in disjoint balls of four-space.

## Main definitions

* `Canon.RokhlinTrace.handleChart`, `Canon.RokhlinTrace.polarChart`;
* `Canon.RokhlinTrace.Handles n`, with `slot`, `handleCoord` and `handlePoint`.
-/

noncomputable section

open Set Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.RokhlinTrace

open SpinBall

/-- The direction of a complex number is smooth away from zero. -/
theorem contMDiffOn_circleDir : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ circleDir {0}ᶜ := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : U ↦ ‖(z : ℂ)‖⁻¹ • (z : ℂ) := fun z ↦
    contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul
      contDiffAt_id).contMDiffAt
  have h : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ fun z : U ↦ circleDir z :=
    (hU.codRestrict_sphere fun z ↦ by
      simp [show (z : ℂ) ≠ 0 from z.2]).congr fun z ↦ Subtype.ext (by
        show (circleDir (z : ℂ) : ℂ) = ‖(z : ℂ)‖⁻¹ • (z : ℂ)
        rw [circleDir_coe (show (z : ℂ) ≠ 0 from z.2), Complex.real_smul, Complex.ofReal_inv])
  exact fun z hz ↦ (contMDiffAt_subtype_iff.1 (h ⟨z, hz⟩)).contMDiffWithinAt

/-! ### The two-handle -/

/-- The tube point and the height of a point of a two-handle. -/
def handleTube (p : ℂ × ℂ) : (Circle × ℂ) × ℝ :=
  ((circleDir p.1, (‖p.1‖ : ℂ) * p.2), ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)

/-- The radius in the core at a tube point and a height. -/
def coreRadius (q : (Circle × ℂ) × ℝ) : ℝ :=
  Real.sqrt ((-q.2 + Real.sqrt (q.2 ^ 2 + 4 * ‖q.1.2‖ ^ 2)) / 2)

/-- The point of the handle at a tube point and a height. -/
def handleUntube (q : (Circle × ℂ) × ℝ) : ℂ × ℂ :=
  ((coreRadius q : ℂ) * q.1.1, ((coreRadius q)⁻¹ : ℝ) * q.1.2)

/-- The tube points and heights off the half-line above the core of the tube. -/
def handleTarget : Set ((Circle × ℂ) × ℝ) :=
  {q | q.1.2 ≠ 0 ∨ q.2 < 0}

theorem isOpen_handleTarget : IsOpen handleTarget :=
  (isOpen_ne.preimage (continuous_snd.comp continuous_fst)).union
    (isOpen_lt continuous_snd continuous_const)

/-- The square under the root in `coreRadius` is positive on the target. -/
theorem inner_sq_pos {q : (Circle × ℂ) × ℝ} (hq : q ∈ handleTarget) :
    0 < q.2 ^ 2 + 4 * ‖q.1.2‖ ^ 2 ∧ 0 < (-q.2 + Real.sqrt (q.2 ^ 2 + 4 * ‖q.1.2‖ ^ 2)) / 2 := by
  rcases hq with h | h
  · have hn := norm_pos_iff.2 h
    refine ⟨by positivity, ?_⟩
    have : |q.2| < Real.sqrt (q.2 ^ 2 + 4 * ‖q.1.2‖ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
    linarith [le_abs_self q.2]
  · refine ⟨by nlinarith [sq_pos_of_neg h, sq_nonneg ‖q.1.2‖], ?_⟩
    have := Real.sqrt_nonneg (q.2 ^ 2 + 4 * ‖q.1.2‖ ^ 2)
    linarith

theorem coreRadius_pos {q : (Circle × ℂ) × ℝ} (hq : q ∈ handleTarget) : 0 < coreRadius q :=
  Real.sqrt_pos.2 (inner_sq_pos hq).2

theorem handleTube_mem {p : ℂ × ℂ} (hp : p.1 ≠ 0) : handleTube p ∈ handleTarget := by
  rcases eq_or_ne p.2 0 with h | h
  · refine .inr ?_
    simp [handleTube, h, hp]
  · exact .inl (mul_ne_zero (by simpa using hp) h)

theorem coreRadius_handleTube (p : ℂ × ℂ) : coreRadius (handleTube p) = ‖p.1‖ := by
  have h : (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) ^ 2 + 4 * (‖p.1‖ * ‖p.2‖) ^ 2 =
      (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2) ^ 2 := by ring
  simp only [coreRadius, handleTube, norm_mul, Complex.norm_real, norm_norm]
  rw [h, Real.sqrt_sq (by positivity),
    show (-(‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) + (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2)) / 2 = ‖p.1‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

theorem handleUntube_handleTube {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    handleUntube (handleTube p) = p := by
  refine Prod.ext ?_ ?_
  · simp only [handleUntube, coreRadius_handleTube]
    exact norm_mul_circleDir p.1
  · simp only [handleUntube, coreRadius_handleTube]
    simp only [handleTube, Complex.ofReal_inv]
    rw [inv_mul_cancel_left₀ (by simpa using hp)]

theorem handleTube_handleUntube {q : (Circle × ℂ) × ℝ} (hq : q ∈ handleTarget) :
    handleTube (handleUntube q) = q := by
  have hs := coreRadius_pos hq
  obtain ⟨h₁, h₂⟩ := inner_sq_pos hq
  have hsq : coreRadius q ^ 2 = (-q.2 + Real.sqrt (q.2 ^ 2 + 4 * ‖q.1.2‖ ^ 2)) / 2 :=
    Real.sq_sqrt h₂.le
  have hn : ‖(coreRadius q : ℂ) * q.1.1‖ = coreRadius q := by
    simp [Circle.norm_coe, abs_of_pos hs]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact circleDir_mul hs _
  · simp only [handleTube, handleUntube, hn, Complex.ofReal_inv]
    rw [mul_inv_cancel_left₀ (by simpa using hs.ne')]
  · simp only [handleTube, handleUntube, hn]
    have key : ‖q.1.2‖ ^ 2 = coreRadius q ^ 2 * (coreRadius q ^ 2 + q.2) := by
      rw [hsq]
      nlinarith [Real.sq_sqrt h₁.le]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hs, mul_pow, inv_pow,
      key, inv_mul_cancel_left₀ (pow_ne_zero 2 hs.ne')]
    ring

/-- The two-handle off its cocore as a tube times a line. -/
def handleChart : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
    (ℂ × ℂ) ((Circle × ℂ) × ℝ) ∞ where
  toFun := handleTube
  invFun := handleUntube
  source := {p | p.1 ≠ 0}
  target := handleTarget
  map_source' _ hp := handleTube_mem hp
  map_target' q hq := by
    show ((coreRadius q : ℂ) * q.1.1 : ℂ) ≠ 0
    simp [(coreRadius_pos hq).ne']
  left_inv' _ hp := handleUntube_handleTube hp
  right_inv' _ hq := handleTube_handleUntube hq
  open_source := isOpen_ne.preimage continuous_fst
  open_target := isOpen_handleTarget
  contMDiffOn_toFun := by
    intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 1) ∞ (fun p : ℂ × ℂ ↦ circleDir p.1) p :=
      (contMDiffOn_circleDir.contMDiffAt (isOpen_compl_singleton.mem_nhds hp)).comp p
        contDiff_fst.contMDiff.contMDiffAt
    have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ (‖p.1‖ : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p ((contDiffAt_fst).norm ℝ hp)
    exact (h1.prodMk (hn.mul contDiffAt_snd).contMDiffAt).prodMk
      ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)).contMDiff.contMDiffAt
  contMDiffOn_invFun := by
    intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    have ha : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun q : (Circle × ℂ) × ℝ ↦ (q.2, q.1.2)) q :=
      contMDiffAt_snd.prodMk_space (contMDiffAt_snd.comp q contMDiffAt_fst)
    obtain ⟨h₁, h₂⟩ := inner_sq_pos hq
    have hr : ContDiffAt ℝ ∞
        (fun x : ℝ × ℂ ↦ Real.sqrt ((-x.1 + Real.sqrt (x.1 ^ 2 + 4 * ‖x.2‖ ^ 2)) / 2))
        (q.2, q.1.2) :=
      ((contDiffAt_fst.neg.add (((contDiffAt_fst.pow 2).add
        (contDiffAt_const.mul ((contDiffAt_snd (𝕜 := ℝ)).norm_sq ℝ))).sqrt h₁.ne')).div_const
          2).sqrt h₂.ne'
    have hs : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ coreRadius q :=
      ContMDiffAt.comp (g := fun x : ℝ × ℂ ↦
        Real.sqrt ((-x.1 + Real.sqrt (x.1 ^ 2 + 4 * ‖x.2‖ ^ 2)) / 2)) q hr.contMDiffAt ha
    have hcs := Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp q hs
    have hsi := Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp q
      ((contDiffAt_inv ℝ (coreRadius_pos hq).ne').contMDiffAt.comp q hs)
    have hb : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun q : (Circle × ℂ) × ℝ ↦ (q.1.1 : ℂ)) q :=
      have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      contMDiff_coe_sphere.contMDiffAt.comp q (contMDiffAt_fst.comp q contMDiffAt_fst)
    exact (((contDiff_mul.contMDiff).contMDiffAt).comp q (hcs.prodMk_space hb)).prodMk_space
      (((contDiff_mul.contMDiff).contMDiffAt).comp q
        (hsi.prodMk_space (contMDiffAt_snd.comp q contMDiffAt_fst)))

/-! ### Four-space in polar coordinates -/

/-- Four-space off the origin is the sphere times a line. -/
def polarChart : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, V) (SphereThree × ℝ) V ∞ where
  toFun p := Real.exp p.2 • (p.1 : V)
  invFun x := (Ball.direction x, Real.log ‖x‖)
  source := univ
  target := {0}ᶜ
  map_source' p _ := smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere p.1)
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    have hn : ‖Real.exp p.2 • (p.1 : V)‖ = Real.exp p.2 := by simp [norm_smul]
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [Ball.coe_direction (smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere p.1)),
        hn, inv_smul_smul₀ (Real.exp_pos _).ne']
    · rw [hn, Real.log_exp]
  right_inv' x hx := by
    have hx : x ≠ 0 := hx
    rw [Ball.coe_direction hx, Real.exp_log (norm_pos_iff.2 hx),
      smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
  open_source := isOpen_univ
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun := by
    have : Fact (finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn
  contMDiffOn_invFun := Ball.contMDiffOn_direction.prodMk fun x hx ↦
    (((contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.2 hx)).contMDiffAt).contMDiffWithinAt

theorem norm_polarChart (p : SphereThree × ℝ) : ‖polarChart p‖ = Real.exp p.2 := by
  show ‖Real.exp p.2 • (p.1 : V)‖ = _
  simp [norm_smul]

/-! ### Finitely many handles -/

variable (n : ℕ)

/-- The centre of the ball of a handle. -/
def handleCentre (i : Fin n) : V :=
  (3 * (i : ℕ) : ℝ) • EuclideanSpace.single 0 1

theorem dist_handleCentre {i j : Fin n} (h : i ≠ j) :
    2 < dist (handleCentre n i) (handleCentre n j) := by
  have hij : (1 : ℝ) ≤ |(i : ℝ) - (j : ℕ)| := by
    have : (1 : ℤ) ≤ |(i : ℤ) - (j : ℕ)| :=
      Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_iff.2 h))
    exact_mod_cast this
  rw [dist_eq_norm, handleCentre, handleCentre, ← sub_smul, norm_smul,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_pos (three_pos (α := ℝ))]
  linarith

/-- The disjoint union of `n` two-handles, as balls in four-space. -/
def Handles : TopologicalSpace.Opens V :=
  ⟨⋃ i, ball (handleCentre n i) 1, isOpen_iUnion fun _ ↦ isOpen_ball⟩

variable {n}

/-- The handle of a point. -/
def slot (b : Handles n) : Fin n :=
  (mem_iUnion.1 b.2).choose

theorem mem_ball_slot (b : Handles n) : (b : V) ∈ ball (handleCentre n (slot b)) 1 :=
  (mem_iUnion.1 b.2).choose_spec

theorem slot_eq_of_mem {b : Handles n} {i : Fin n} (h : (b : V) ∈ ball (handleCentre n i) 1) :
    slot b = i := by
  by_contra hne
  have := dist_triangle_left (handleCentre n (slot b)) (handleCentre n i) (b : V)
  linarith [dist_handleCentre n hne, mem_ball.1 h, mem_ball.1 (mem_ball_slot b)]

theorem eventually_slot_eq (b : Handles n) : ∀ᶠ c in 𝓝 b, slot c = slot b := by
  filter_upwards [(isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_slot b)]
    with c hc using slot_eq_of_mem hc

/-- An identification of `ℂ × ℂ` with four-space. -/
def pairEquiv : (ℂ × ℂ) ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])

/-- The point of a handle with given coordinates. -/
def handlePoint (i : Fin n) (p : ℂ × ℂ) : Handles n :=
  ⟨OpenPartialHomeomorph.univBall (handleCentre n i) 1 (pairEquiv p), mem_iUnion.2 ⟨i, by
    have h := (OpenPartialHomeomorph.univBall (handleCentre n i) 1).map_source
      (x := pairEquiv p) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ one_pos] at h⟩⟩

/-- The coordinates of a point in its handle. -/
def handleCoord (b : Handles n) : ℂ × ℂ :=
  pairEquiv.symm ((OpenPartialHomeomorph.univBall (handleCentre n (slot b)) 1).symm b)

theorem slot_handlePoint (i : Fin n) (p : ℂ × ℂ) : slot (handlePoint i p) = i := by
  refine slot_eq_of_mem ?_
  have h := (OpenPartialHomeomorph.univBall (handleCentre n i) 1).map_source
    (x := pairEquiv p) (by simp)
  rwa [OpenPartialHomeomorph.univBall_target _ one_pos] at h

theorem handleCoord_handlePoint (i : Fin n) (p : ℂ × ℂ) : handleCoord (handlePoint i p) = p := by
  rw [handleCoord, slot_handlePoint]
  simp only [handlePoint]
  rw [OpenPartialHomeomorph.left_inv _ (by simp), pairEquiv.symm_apply_apply]

theorem handlePoint_handleCoord (b : Handles n) : handlePoint (slot b) (handleCoord b) = b := by
  refine Subtype.ext ?_
  simp only [handlePoint, handleCoord, ContinuousLinearEquiv.apply_symm_apply]
  exact OpenPartialHomeomorph.right_inv _
    (by rw [OpenPartialHomeomorph.univBall_target _ one_pos]; exact mem_ball_slot b)

theorem handleCoord_injective {b c : Handles n} (hs : slot b = slot c)
    (h : handleCoord b = handleCoord c) : b = c := by
  rw [← handlePoint_handleCoord b, ← handlePoint_handleCoord c, hs, h]

theorem contMDiff_handlePoint (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) ∞ (handlePoint i) := by
  have hc : ContDiff ℝ ∞ (fun p ↦ OpenPartialHomeomorph.univBall (handleCentre n i) 1
      (pairEquiv p)) :=
    OpenPartialHomeomorph.contDiff_univBall.comp pairEquiv.contDiff
  exact fun p ↦ ((Handles n).isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
    (hc.continuous.subtype_mk _).continuousAt hc.contMDiff.contMDiffAt

theorem contMDiff_handleCoord : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ × ℂ) ∞ (handleCoord (n := n)) := by
  intro b
  have h : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ × ℂ) ∞ (fun c : Handles n ↦ pairEquiv.symm
      ((OpenPartialHomeomorph.univBall (handleCentre n (slot b)) 1).symm c)) b :=
    contMDiffAt_subtype_iff.2 (pairEquiv.symm.contDiff.contDiffAt.comp _
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_slot b)))).contMDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_slot_eq b] with c hc
  rw [handleCoord, hc]

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_handleCoord :
    IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, ℂ × ℂ) ∞ (handleCoord (n := n)) := fun b ↦
  ⟨{ toFun := handleCoord
     invFun := handlePoint (slot b)
     source := {c | slot c = slot b}
     target := univ
     map_source' := fun _ _ ↦ mem_univ _
     map_target' := fun p _ ↦ slot_handlePoint _ p
     left_inv' := fun c (hc : slot c = slot b) ↦ hc ▸ handlePoint_handleCoord c
     right_inv' := fun p _ ↦ handleCoord_handlePoint _ p
     open_source := isOpen_iff_mem_nhds.2 fun c (hc : slot c = slot b) ↦ by
       filter_upwards [eventually_slot_eq c] with d hd using hd.trans hc
     open_target := isOpen_univ
     contMDiffOn_toFun := contMDiff_handleCoord.contMDiffOn
     contMDiffOn_invFun := (contMDiff_handlePoint (slot b)).contMDiffOn },
    show slot b = slot b from rfl, fun _ _ ↦ rfl⟩

end Canon.RokhlinTrace

end
