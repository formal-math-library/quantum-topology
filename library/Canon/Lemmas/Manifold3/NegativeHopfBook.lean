/-
The open book of the negative Hopf link in the three-sphere.
-/
import Canon.Lemmas.Manifold3.SphereOpenBook

/-!
# The open book of the negative Hopf link

The two great circles `z₂ = 0` and `z₁ = 0` of the three-sphere, the first one counterclockwise
and the second one clockwise, form the negative Hopf link.  It is the binding of an open book whose
angle is the direction of `conj z₁ * z₂`.

* `Manifold3.SphereBook.isOpenBook_negHopf`: this is an open book.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.SphereBook

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The product of the second complex coordinate with the conjugate of the first. -/
def negHopfFun (y : E4) : ℂ := starRingEnd ℂ (Knot.OpenBook.z₁ y) * Knot.OpenBook.z₂ y

/-- On the tube of the first circle the function is a positive multiple of the disc coordinate. -/
theorem exists_negHopfFun_tubeFun (t : ℝ) (w : ℂ) : ∃ c : ℝ, 0 < c ∧
    negHopfFun (Knot.SphereTube.tubeFun 1 (t, Knot.radialShrink 1 w)) = (c : ℂ) * w := by
  have he : starRingEnd ℂ (Complex.exp (t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  have hr := inv_pos.2 (Knot.SphereTube.rho_pos (t, Knot.radialShrink 1 w))
  have hw : Knot.radialShrink 1 w = (((Real.sqrt (1 + 1 * Complex.normSq w))⁻¹ : ℝ) : ℂ) * w :=
    Complex.real_smul
  refine ⟨_, mul_pos (mul_pos hr hr) (inv_pos.2 (Real.sqrt_pos.2 (show 0 < 1 + 1 *
    Complex.normSq w by have := Complex.normSq_nonneg w; linarith))), ?_⟩
  rw [negHopfFun, (z_tubeFun _ _).1, (z_tubeFun _ _).2, Knot.SphereTube.twist, map_mul,
    Complex.conj_ofReal]
  generalize (Knot.SphereTube.rho (t, Knot.radialShrink 1 w))⁻¹ = r
  rw [hw]
  push_cast
  rw [one_mul]
  linear_combination (r : ℂ) * r * ((√(1 + 1 * Complex.normSq w) : ℝ) : ℂ)⁻¹ * w * he

/-- Exchanging the two planes conjugates the function. -/
theorem negHopfFun_swapPairs (y : E4) :
    negHopfFun (Manifold.swapPairs y) = starRingEnd ℂ (negHopfFun y) := by
  rw [negHopfFun, (Knot.HopfBook.z_swapPairs _).1, (Knot.HopfBook.z_swapPairs _).2, negHopfFun,
    map_mul, Complex.conj_conj, mul_comm]

/-- The tubes of the two circles of the negative Hopf link in which the angle is that of the disc
coordinate. -/
def negHopfTube : Knot.Tube (Knot.HopfBook.link (-1)) :=
  let T := shrinkTube (Knot.SphereTube.tube 1)
  let T' := (moveTube T (move Manifold.swapPairs)).rev
  { toFun := fun i => if i = 0 then T 0 else T' 0
    contMDiff' := fun i => by
      fin_cases i
      · exact T.contMDiff 0
      · exact T'.contMDiff 0
    periodic' := fun i t w => by
      fin_cases i
      · exact T.periodic 0 t w
      · exact T'.periodic 0 t w
    mfderiv_injective' := fun i p => by
      fin_cases i
      · exact T.mfderiv_injective 0 p
      · exact T'.mfderiv_injective 0 p
    core' := fun i t => by
      apply Subtype.ext
      rw [Knot.HopfBook.link_apply]
      fin_cases i
      · show Knot.SphereTube.tubeFun 1 (t, Knot.radialShrink 1 0) = _
        rw [Knot.radialShrink_zero, Knot.SphereTube.tubeFun_zero]
        simp [Knot.HopfBook.curve]
      · show Manifold.swapPairs (Knot.SphereTube.tubeFun 1
          (-t, Knot.radialShrink 1 (starRingEnd ℂ 0))) = _
        rw [map_zero, Knot.radialShrink_zero, Knot.SphereTube.tubeFun_zero,
          Manifold.swapPairs_apply]
        simp [Knot.HopfBook.curve]
    injective' := fun i j s t w w' h => by
      have hz : ∀ p q, Knot.SphereTube.tubeFun 1 p =
          Manifold.swapPairs (Knot.SphereTube.tubeFun 1 q) → ‖p.2‖ < 1 → ‖q.2‖ < 1 → False := by
        intro p q e hp1 hq1
        have e1 := congrArg (fun y => ‖Knot.OpenBook.z₁ y‖) e
        have e2 := congrArg (fun y => ‖Knot.OpenBook.z₂ y‖) e
        simp only [Knot.HopfBook.z_swapPairs, z_tubeFun, norm_mul, Complex.norm_real,
          Complex.norm_exp_ofReal_mul_I, Knot.SphereTube.norm_twist, mul_one,
          Real.norm_of_nonneg (inv_pos.2 (Knot.SphereTube.rho_pos _)).le] at e1 e2
        have hp := inv_pos.2 (Knot.SphereTube.rho_pos p)
        have hq := inv_pos.2 (Knot.SphereTube.rho_pos q)
        nlinarith [norm_nonneg p.2, norm_nonneg q.2]
      have hlt : ∀ v : ℂ, ‖Knot.radialShrink 1 v‖ < 1 := fun v => by
        have := Knot.mul_normSq_radialShrink_lt zero_le_one v
        rw [one_mul, Complex.normSq_eq_norm_sq] at this
        nlinarith [norm_nonneg (Knot.radialShrink 1 v)]
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, (T.injective (i := 0) (j := 0) h).2⟩
      · exact (hz _ _ (congrArg Subtype.val h) (hlt _) (hlt _)).elim
      · exact (hz _ _ (congrArg Subtype.val h).symm (hlt _) (hlt _)).elim
      · exact ⟨rfl, (T'.injective (i := 0) (j := 0) h).2⟩ }

/-- The negative Hopf link with annular pages is an open book. -/
theorem isOpenBook_negHopf :
    IsSupportingOpenBook.IsOpenBook (Manifold.sphereOrientation 3) (Knot.HopfBook.link (-1))
      (direction negHopfFun) :=
  isOpenBook_direction (Knot.HopfBook.link (-1)) negHopfFun
    (by
      have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : E4 => ((y i : ℝ) : ℂ) := fun i =>
        Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id i)
      exact (Complex.conjCLE.contDiff.comp ((h 0).add ((h 1).mul contDiff_const))).mul
        ((h 2).add ((h 3).mul contDiff_const)))
    (fun x => by
      rw [negHopfFun, mul_eq_zero, map_eq_zero, ← mul_eq_zero]
      exact (Set.ext_iff.1 (Knot.HopfBook.carrier_link (-1)) x).symm)
    (turn (LinearIsometryEquiv.refl ℝ E4) 0 1) (contDiff_turn _ 0 1) (norm_turn _ 0 1)
    (turn_zero _ 0 1) (turn_add _ 0 1)
    (fun s y => by
      simp only [negHopfFun, turn, LinearIsometryEquiv.coe_refl, id]
      rw [show (LinearIsometryEquiv.refl ℝ E4).symm y = y from rfl]
      apply Complex.ext <;>
        simp [rotatePlanes, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im] <;> ring)
    negHopfTube
    (fun i => by
      have h := preserves_shrinkTube _ 0 (Knot.SphereTube.preserves_sphereOrientation 1 0)
      fin_cases i
      · exact h
      · exact Knot.Tube.rev_preserves
          (T := moveTube (shrinkTube (Knot.SphereTube.tube 1)) (move Manifold.swapPairs))
          (preserves_sphereDiffeomorph_comp Manifold.swapPairs det_swapPairs_pos h
            (((shrinkTube (Knot.SphereTube.tube 1)).contMDiff_self 0).mdifferentiable (by simp))))
    fun i t w _ => by
      fin_cases i
      · exact exists_negHopfFun_tubeFun t w
      · obtain ⟨c, hc, h⟩ := exists_negHopfFun_tubeFun (-t) (starRingEnd ℂ w)
        refine ⟨c, hc, ?_⟩
        show negHopfFun (Manifold.swapPairs (Knot.SphereTube.tubeFun 1
          (-t, Knot.radialShrink 1 (starRingEnd ℂ w)))) = _
        rw [negHopfFun_swapPairs, h, map_mul, Complex.conj_ofReal, Complex.conj_conj]

end Manifold3.SphereBook
