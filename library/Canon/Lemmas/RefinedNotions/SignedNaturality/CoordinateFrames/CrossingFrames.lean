/-
Standard frames of two tori at a common point, with their angles.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateFrames
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.PrescribedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.TurnPaths

/-!
# Frames at the crossings

At a common point of the tori of two families of circles each circle of the one crosses one of the
other.  The velocities of the first family, scaled to the lengths of the others, are the velocities
of the second in another order, turned by the angles between them.  A path of matrices, one for each
permutation, brings them into the first order, up to a sign of the first of them that makes the
change positive.  So the frames depend on the permutation and the ratios of the velocities alone,
and the angles and the paths are smooth in the ratios.

## Main definitions

* `RefinedNotions.SignedNaturality.IsCrossingFrame`: angles and paths of matrices to standard frames.
* `RefinedNotions.SignedNaturality.standardFrame`: those of a permutation and ratios.
* `RefinedNotions.SignedNaturality.crossingFrame`: those of a common point.

## Main results

* `RefinedNotions.SignedNaturality.isCrossingFrame`: the frames at a common point are standard.
-/

open Set HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}

/-- Two paths `A 0` and `A 1` of invertible matrices lead from the identity to matrices that make
the velocities of the families `a` and `b` frames at the common point `x` of their tori which differ
by the rotation with the angles `φ`. -/
structure IsCrossingFrame (a b : Fin d → Circle → S) (x : SymmetricProductSpace S d)
    (φ : Fin d → ℝ) (A : Fin 2 → ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  isGeneric : IsGeneric φ
  contDiff : ∀ m i j, ContDiff ℝ ∞ fun t => A m t i j
  det_ne_zero : ∀ m t, (A m t).det ≠ 0
  start : ∀ m, A m 0 = 1
  rotation : ∀ v, torusFrame a (torusParam a x) (A 0 1) v =
    torusFrame b (torusParam b x) (A 1 1) (TR.endRotation φ 1 v)

/-- The angles and the paths for a permutation and the ratios of the velocities. -/
def standardFrame (π : Equiv.Perm (Fin d)) (ρ : Fin d → ℂ) :
    (Fin d → ℝ) × (Fin 2 → ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  (fun k => Complex.arg (evenSign π k * ρ k),
    ![fun t => Matrix.diagonal fun k => Real.exp (-(t * Real.log ‖ρ k‖)), turnPath π])

/-- The circle `b j` crosses `a (π j)` at the common point `x`, for the permutation `π`. -/
def crossingPerm (a b : Fin d → Circle → S) (x : SymmetricProductSpace S d) :
    Equiv.Perm (Fin d) :=
  Classical.epsilon fun π => ∀ j, b j (torusParam b x j) = a (π j) (torusParam a x (π j))

/-- The ratios of the velocities at a common point. -/
def crossingRatio (a b : Fin d → Circle → S) (x : SymmetricProductSpace S d) (k : Fin d) : ℂ :=
  velocity (a k) (torusParam a x k) /
    velocity (b ((crossingPerm a b x).symm k)) (torusParam b x ((crossingPerm a b x).symm k))

/-- The angles and the paths of matrices at the common point `x` of the tori of `a` and `b`. -/
def crossingFrame (a b : Fin d → Circle → S) (x : SymmetricProductSpace S d) :
    (Fin d → ℝ) × (Fin 2 → ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  standardFrame (crossingPerm a b x) (crossingRatio a b x)

/-- At a common point of the tori the circles cross in pairs. -/
theorem crossingPerm_spec (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (j : Fin d) :
    b j (torusParam b x j) = a (crossingPerm a b x j) (torusParam a x (crossingPerm a b x j)) := by
  refine Classical.epsilon_spec (p := fun π : Equiv.Perm (Fin d) =>
    ∀ j, b j (torusParam b x j) = a (π j) (torusParam a x (π j))) ?_ j
  obtain ⟨σa, hσa⟩ := exists_param_of_mem_torus hx.1
  obtain ⟨σb, hσb⟩ := exists_param_of_mem_torus hx.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (fun j => a j (σa j))
    fun j => b j (σb j)).1 (hσa.trans hσb.symm)
  refine ⟨π, fun j => ?_⟩
  rw [← hσa, torusParam_apply ha, hσa, ← hσb, torusParam_apply hb]
  exact congrFun hπ j

/-- The circles cross transversally, so the ratios are not real. -/
theorem im_crossingRatio_ne_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (k : Fin d) :
    (crossingRatio a b x k).im ≠ 0 := by
  have h := crossingPerm_spec ha hb hx ((crossingPerm a b x).symm k)
  rw [Equiv.apply_symm_apply] at h
  exact (Index.im_div_ne_zero (hab k _ _ _ h.symm)).1

/-- **The frames are standard.** -/
theorem isCrossingFrame (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    IsCrossingFrame a b x (crossingFrame a b x).1 (crossingFrame a b x).2 := by
  set π := crossingPerm a b x with hπ
  set ρ := crossingRatio a b x with hρ
  have him := im_crossingRatio_ne_zero ha hb hab hx
  have hρ0 : ∀ k, ρ k ≠ 0 := fun k h => him k (by rw [← hρ, h, Complex.zero_im])
  have hε := evenSign_eq_or π
  obtain ⟨ht, ht0, ht1, htd⟩ := turnPath_spec π
  refine ⟨fun k n h => him k ?_, Fin.forall_fin_two.2 ⟨fun i j => ?_, ht⟩,
    Fin.forall_fin_two.2 ⟨fun t => ?_, htd⟩, Fin.forall_fin_two.2 ⟨?_, ht0⟩, fun v => ?_⟩
  · have h1 := Complex.norm_mul_sin_arg (evenSign π k * ρ k)
    change Complex.arg (evenSign π k * ρ k) = _ at h
    rw [h, Real.sin_int_mul_pi, mul_zero, Complex.im_ofReal_mul] at h1
    rcases hε k with e | e <;> simpa [e] using h1.symm
  · simp only [crossingFrame, standardFrame, Matrix.cons_val_zero, Matrix.diagonal_apply]
    split_ifs
    · exact (contDiff_id.mul contDiff_const).neg.exp
    · exact contDiff_const
  · simp only [crossingFrame, standardFrame, Matrix.cons_val_zero, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (Real.exp_pos _).ne'
  · simp [crossingFrame, standardFrame]
  · set σa := torusParam a x
    set σb := torusParam b x
    set P : Fin d → S := fun j => a j (σa j)
    have hP : (fun j => b j (σb j)) = P ∘ π := funext fun j => crossingPerm_spec ha hb hx j
    rw [torusFrame_apply, torusFrame_apply, torusVector, torusVector, hP,
      ← quotientDeriv_comp_perm (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
        SymmetricProductSpace.mk_eq_mk_iff P π]
    congr 1
    funext j
    have hB : turnPath π 1 = (Matrix.diagonal (evenSign π)).submatrix π id := ht1
    simp only [crossingFrame, standardFrame, Matrix.cons_val_zero, Matrix.cons_val_one, ← hπ, hB,
      Function.comp_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, TR.endRotation_apply,
      Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (π j) (fun k _ hk => by simp [Ne.symm hk]) (by simp),
      Finset.sum_eq_single (π j) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp only [if_true]
    have hvb : velocity (b j) (σb j) ≠ 0 := hb.velocity_ne_zero j _
    have hr : ρ (π j) * velocity (b j) (σb j) = velocity (a (π j)) (σa (π j)) := by
      simp only [hρ, crossingRatio, ← hπ, Equiv.symm_apply_apply]
      exact div_mul_cancel₀ _ hvb
    have he := Complex.norm_mul_exp_arg_mul_I (evenSign π (π j) * ρ (π j))
    have hn : ‖(evenSign π (π j) : ℂ) * ρ (π j)‖ = ‖ρ (π j)‖ := by
      rcases hε (π j) with e | e <;> simp [e]
    have hn0 : (‖ρ (π j)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hρ0 _)
    have h2 : (evenSign π (π j) : ℂ) * evenSign π (π j) = 1 := by
      rcases hε (π j) with e | e <;> simp [e]
    rw [hn] at he
    rw [← hr, one_mul, Real.exp_neg, Real.exp_log (norm_pos_iff.2 (hρ0 _)), Complex.ofReal_inv,
      Complex.ofReal_one, mul_one]
    change _ = (evenSign π (π j) : ℂ) * (Complex.exp (Complex.arg (evenSign π (π j) * ρ (π j)) *
      Complex.I) * v (π j)) * velocity (b j) (σb j)
    rw [← inv_mul_cancel_left₀ hn0 (Complex.exp _), he]
    linear_combination (-((‖ρ (π j)‖ : ℂ)⁻¹ * ρ (π j) * v (π j) * velocity (b j) (σb j))) * h2

end RefinedNotions.SignedNaturality

end
