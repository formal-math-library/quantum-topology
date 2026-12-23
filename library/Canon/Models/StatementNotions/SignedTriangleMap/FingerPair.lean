/-
The discs between a circle of the Clifford torus and its finger.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality.Sanity
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTopGenerator
import Canon.Lemmas.HeegaardFloer.Conjugation.StripTransversality
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle
import Canon.Models.StatementNotions.SignedTriangleMap.BigonPair

/-!
# The discs of the finger moves

Two antiholomorphic maps carry the meridian and the sine wave over it to the longitude and its
finger, and a third one carries these to the finger of the meridian and the meridian.  So for the
complex structure both pairs have two bigons and no other discs of index one, and their discs are
cut out transversally.

## Main results

* `StatementNotions.exists_isBigonPair_finger`: the longitude and its finger.
* `StatementNotions.exists_isBigonPair_finger'`: the finger of the meridian and the meridian.
* `StatementNotions.isTransverseStripFamily_finger`: the discs of both pairs are transverse.
-/

open scoped Manifold ContDiff Real
open Metric Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerTheory.FingerTriangle
open FloerAnalysis.CliffordFinger TorusSphereMaps
open FloerAnalysis.SineBigon (wave upperGen mem_range_flat mem_range_wave)

noncomputable section

namespace StatementNotions

/-- The first antiholomorphic map exchanges the meridian and the wave. -/
theorem isConjugateCurves_shiftedSwap :
    IsConjugateCurves shiftedSwap (range ∘ TorusSlopes.flat) (range ∘ wave 1)
      (fun k => shiftedSwap '' range (wave 1 k))
      fun k => shiftedSwap '' range (TorusSlopes.flat k) :=
  ⟨isAntiBiholomorphic_shiftedSwap_heightFlip.1, ⟨Equiv.refl _, fun _ => rfl⟩,
    ⟨Equiv.refl _, fun _ => rfl⟩, isClosed_flat_wave.1, isClosed_flat_wave.2,
    fun i j e => absurd (Subsingleton.elim i j) e, fun i j e => absurd (Subsingleton.elim i j) e⟩

/-- The second one carries their images to the longitude and its finger. -/
theorem isConjugateCurves_heightFlip :
    IsConjugateCurves heightFlip (fun k => shiftedSwap '' range (wave 1 k))
      (fun k => shiftedSwap '' range (TorusSlopes.flat k)) (range ∘ upperCircle)
      (range ∘ finger) :=
  ⟨isAntiBiholomorphic_shiftedSwap_heightFlip.2,
    ⟨Equiv.refl _, fun k => (image_flat_wave k).1.symm⟩,
    ⟨Equiv.refl _, fun k => (image_flat_wave k).2.symm⟩,
    fun k => shiftedSwap.isClosed_image.2 (isClosed_flat_wave.2 k),
    fun k => shiftedSwap.isClosed_image.2 (isClosed_flat_wave.1 k),
    fun i j e => absurd (Subsingleton.elim (α := Fin 1) i j) e,
    fun i j e => absurd (Subsingleton.elim (α := Fin 1) i j) e⟩

/-- The exchange of the angles carries these to the finger of the meridian and the meridian. -/
theorem isConjugateCurves_swap :
    IsConjugateCurves swap.toHomeomorph (range ∘ upperCircle) (range ∘ finger) (range ∘ finger')
      (range ∘ lowerCircle) :=
  ⟨isAntiBiholomorphic_swap, ⟨Equiv.refl _, fun k => range_comp swap (finger k)⟩,
    ⟨Equiv.refl _, fun k => (congrArg range (funext fun _ => rfl :
      lowerCircle k = swap ∘ upperCircle k)).trans (range_comp _ _)⟩,
    fun k => (isCompact_range (isCurveFamily_upper.continuous k)).isClosed,
    fun k => (isCompact_range (isCurveFamily_finger.continuous k)).isClosed,
    isCurveFamily_upper.disjoint, isCurveFamily_finger.disjoint⟩

/-- The complex structure is transverse for a pair of families of curves as soon as it is for a
pair that it is conjugate to. -/
theorem isTransverseStripFamily_conj {h : AngleTorus ≃ₜ AngleTorus}
    {a b a' b' : Fin 1 → Set AngleTorus} (H : IsConjugateCurves h a b a' b')
    (ht : IsTransverseStripFamily
      (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1)) (torus a)
      (torus b)) :
    IsTransverseStripFamily
      (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1)) (torus a')
      (torus b') := by
  have hI := (ContinuationSanity.isAlmostComplexFamily_const_iff (complexStructurePath (d := 1)
    (SymmetricProductSpace AngleTorus 1))).2 ComplexStructurePath.isAlmostComplexPath_smul_I
  exact isTransverseStripFamily_of_intertwines (Φ := symDiffeomorph H.anti 1)
    (K := fun _ _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
    (fun _ _ _ p v => symDeriv_smul_I H.anti p v) hI hI H.image_upper H.image_lower ht

/-- The pair of the meridian and the wave is transverse. -/
theorem isTransverseStripFamily_wave :
    IsTransverseStripFamily
      (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
      (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) := by
  have h := (StripTransversalitySanity.isTransverseStripFamily_const_iff SymmetricProductSpace.mk _
    _ _).2 fun x hx y hy => SphereCircle.complexPath_mem_genericPaths.2.2 ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨ha, hb⟩ := FurtherTheory.OrientationSystems.SphereCircle.curves_eq SphereCircle.base
  rw [← ha, ← hb]
  exact h

/-- **The discs of the finger moves are transverse** for the complex structure. -/
theorem isTransverseStripFamily_finger :
    IsTransverseStripFamily
        (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
        (torus (range ∘ upperCircle)) (torus (range ∘ finger)) ∧
      IsTransverseStripFamily
        (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
        (torus (range ∘ finger')) (torus (range ∘ lowerCircle)) := by
  have h := isTransverseStripFamily_conj isConjugateCurves_heightFlip
    (isTransverseStripFamily_conj isConjugateCurves_shiftedSwap isTransverseStripFamily_wave)
  exact ⟨h, isTransverseStripFamily_conj isConjugateCurves_swap h⟩

/-- The point `(π + 1 / 2, 0)` between the longitude and its finger. -/
def fingerPoint : AngleTorus := AngleTorus.mk (Circle.exp (π + 1 / 2)) 1

/-- It is off the meridian, the longitude and the finger. -/
theorem fingerPoint_notMem (k : Fin 1) : fingerPoint ∉ range (lowerCircle k) ∧
    fingerPoint ∉ range (upperCircle k) ∧ fingerPoint ∉ range (finger k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have := eq_of_exp_eq (a := π) (b := 0) (by
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
      ((congrArg Prod.snd hu).trans Circle.exp_zero.symm)
    linarith [Real.pi_pos]
  · rintro ⟨u, hu⟩
    have := eq_of_exp_eq (a := π) (b := π + 1 / 2) (by
      rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]) (congrArg Prod.fst hu)
    linarith
  · rintro ⟨u, hu⟩
    obtain rfl : u = 1 := congrArg Prod.snd hu
    have := eq_of_exp_eq (a := fingerHeight 1 ((1 : Circle) : ℂ)) (b := π + 1 / 2) (by
      rw [abs_lt]; constructor <;> simp [fingerHeight] <;> linarith [Real.pi_gt_three])
      (congrArg Prod.fst hu)
    simp [fingerHeight] at this

/-- **The longitude and its finger** have two bigons for the complex structure and no other discs
of index one, the first crossing being the one at the angle `π / 2`. -/
theorem exists_isBigonPair_finger :
    ∃ (y : SymmetricProductSpace AngleTorus 1) (φ : Bool → WhitneyClass
      (torus (range ∘ upperCircle)) (torus (range ∘ finger)) thetaCorner y) (O : _),
      IsBigonPair (range ∘ upperCircle) (range ∘ finger) point fingerPoint φ O := by
  have hoff : ∀ q : AngleTorus, q ∉ range (TorusSlopes.flat 0) → q ∉ range (wave 1 0) →
      q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) := fun q h1 h2 => by
    rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h <;> obtain rfl := Subsingleton.elim k 0
    exacts [h1 hk, h2 hk]
  have him : ∀ u : Circle, (u : ℂ).im ≤ 1 := fun u =>
    (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u) |>.trans' (le_abs_self _)
  have harg : Complex.arg (Circle.exp (1 / 2)) = 1 / 2 :=
    Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hpi : Complex.arg (Circle.exp π) = π := Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl
  have hpi' : Circle.exp π = (Circle.exp π)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have him' : (Circle.exp (π / 2) : ℂ).im = 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  have hflat : AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (1 / 2)) ∉
      range (TorusSlopes.flat 0) := fun h => by
    have h1 := harg.symm.trans (congrArg (fun u : Circle => Complex.arg u) (mem_range_flat.1 h))
    norm_num at h1
  have hwave : AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (1 / 2)) ∉ range (wave 1 0) :=
    fun h => by
      have h1 := harg.symm.trans (congrArg (fun u : Circle => Complex.arg u) (mem_range_wave.1 h))
      rw [show ((AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (1 / 2))).1 : ℂ).im = 1 from him',
        Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])] at h1
      norm_num at h1
  obtain ⟨O, h⟩ := exists_isBigonPair_wave (a := range ∘ TorusSlopes.flat) (b := range ∘ wave 1) rfl
    rfl (z := antipode)
    (w := AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (1 / 2)))
    (hoff _ (fun h => notMem_of_snd_eq rfl 0 (Or.inl h)) fun h => notMem_of_snd_eq rfl 0 (Or.inr h))
    (fun h => by linarith [hpi.ge.trans_lt (h.2.trans_le (him _)), Real.pi_gt_three])
    (fun h => by linarith [(hpi' ▸ hpi).ge.trans_lt (h.2.trans_le (him _)), Real.pi_gt_three])
    (hoff _ hflat hwave)
    ⟨harg.symm ▸ one_half_pos, harg.trans_lt (him'.symm ▸ one_half_lt_one)⟩
  have h' := (h.conj isConjugateCurves_shiftedSwap).conj isConjugateCurves_heightFlip
  have hx : symHomeomorph heightFlip 1 (symHomeomorph shiftedSwap 1 upperGen.1) = thetaCorner := by
    refine (congrArg _ (symHomeomorph_mk _ _)).trans ((symHomeomorph_mk _ _).trans ?_)
    refine congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext ?_ ?_)
    · exact mul_one (Circle.exp π)
    · show Circle.exp (π / 2) * (Circle.exp 0)⁻¹ = Circle.exp (π / 2)
      rw [Circle.exp_zero, inv_one, mul_one]
  have hz : heightFlip (shiftedSwap antipode) = point := by
    refine Prod.ext ?_ ?_
    · show Circle.exp π * Circle.exp π = 1
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    · show Circle.exp (π / 2) * (Circle.exp π)⁻¹ = Circle.exp (-(π / 2))
      rw [← Circle.exp_neg, ← Circle.exp_add]
      congr 1
      ring
  have hw : heightFlip (shiftedSwap (AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (1 / 2)))) =
      fingerPoint :=
    Prod.ext (Circle.exp_add π (1 / 2)).symm (mul_inv_cancel (Circle.exp (π / 2)))
  rw [hz, hw] at h'
  have key : ∀ x, x = thetaCorner → ∀ (y : SymmetricProductSpace AngleTorus 1)
      (φ : Bool → WhitneyClass (torus (range ∘ upperCircle)) (torus (range ∘ finger)) x y) (O : _),
      IsBigonPair (range ∘ upperCircle) (range ∘ finger) point fingerPoint φ O →
        ∃ (y : SymmetricProductSpace AngleTorus 1) (φ : Bool → WhitneyClass
          (torus (range ∘ upperCircle)) (torus (range ∘ finger)) thetaCorner y) (O : _),
          IsBigonPair (range ∘ upperCircle) (range ∘ finger) point fingerPoint φ O := by
    rintro _ rfl y φ O h
    exact ⟨y, φ, O, h⟩
  exact key _ hx _ _ _ h'

/-- **The finger of the meridian and the meridian** likewise. -/
theorem exists_isBigonPair_finger' :
    ∃ (y : SymmetricProductSpace AngleTorus 1) (φ : Bool → WhitneyClass (torus (range ∘ finger'))
      (torus (range ∘ lowerCircle)) lowerThetaCorner y) (O : _),
      IsBigonPair (range ∘ finger') (range ∘ lowerCircle) (swap point) (swap fingerPoint) φ O := by
  obtain ⟨y, φ, O, h⟩ := exists_isBigonPair_finger
  have key : ∀ x, x = lowerThetaCorner → ∀ (y : SymmetricProductSpace AngleTorus 1)
      (φ : Bool → WhitneyClass (torus (range ∘ finger')) (torus (range ∘ lowerCircle)) x y) (O : _),
      IsBigonPair (range ∘ finger') (range ∘ lowerCircle) (swap point) (swap fingerPoint) φ O →
        ∃ (y : SymmetricProductSpace AngleTorus 1) (φ : Bool →
          WhitneyClass (torus (range ∘ finger')) (torus (range ∘ lowerCircle)) lowerThetaCorner y)
          (O : _), IsBigonPair (range ∘ finger') (range ∘ lowerCircle) (swap point)
            (swap fingerPoint) φ O := by
    rintro _ rfl y φ O h
    exact ⟨y, φ, O, h⟩
  exact key _ (symHomeomorph_single _) _ _ _ (h.conj isConjugateCurves_swap)

end StatementNotions

end
