/-
The vanishing classes of two Morse coordinates of one function.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.MorseTransition
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.LogLocus

/-!
# Two Morse coordinates

Let `G (x, z)` be a change of the coordinate `z` which keeps the sum of squares and vanishes on
`z = 0`.  It is joined to the orthogonal matrix `P`, its derivative in `z` at the origin, through
maps keeping the sum of squares.  So the vanishing classes of two coordinates differ by the
determinant of `P`.

## Main results

* `FarTopology.SkeinFloer.MorseBott.exists_contracting_homotopy`.
* `FarTopology.SkeinFloer.splitOfComplex`: complex vectors as pairs of real ones.
* `FarTopology.SkeinFloer.exists_det_vanishingClass`: the sign.
-/

open AlgebraicTopology Metric Matrix Set Filter Topology
open scoped Matrix

universe w

noncomputable section

namespace FarTopology.SkeinFloer

namespace MorseBott

variable {k m : ℕ}

open scoped Matrix.Norms.Operator in
/-- **The contracting homotopy of a transition.** -/
theorem exists_contracting_homotopy {r : ℝ} (hr : 0 < r)
    {G : (Fin k → ℂ) × (Fin m → ℂ) → Fin m → ℂ} (hG : ∀ p ∈ ball 0 r, AnalyticAt ℂ G p)
    (hG0 : ∀ p : (Fin k → ℂ) × (Fin m → ℂ), p ∈ ball 0 r → p.2 = 0 → G p = 0)
    (hsq : ∀ p : (Fin k → ℂ) × (Fin m → ℂ),
      p ∈ ball 0 r → ∑ i, G p i ^ 2 = ∑ i, p.2 i ^ 2) :
    ∃ (P : Matrix (Fin m) (Fin m) ℂ) (H : ℝ × ((Fin k → ℂ) × (Fin m → ℂ)) → Fin m → ℂ),
      Pᵀ * P = 1 ∧ ContinuousOn H (Icc 0 1 ×ˢ ball 0 r) ∧
      (∀ p ∈ ball 0 r, H (1, p) = G p ∧ H (0, p) = P *ᵥ p.2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∑ i, H (t, p) i ^ 2 = ∑ i, p.2 i ^ 2) ∧
      ∀ v, fderiv ℂ G 0 (0, v) = P *ᵥ v := by
  obtain ⟨A, hAan, hGA, hnorm, horth⟩ := exists_transition_matrix hr hG hG0 hsq
  have hsmul : ∀ p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, ∀ t ∈ Icc (0 : ℝ) 1,
      (t : ℂ) • p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r := fun p hp t ht => by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hp
  refine ⟨A 0, fun q => A ((q.1 : ℂ) • q.2) *ᵥ q.2.2, horth 0 (mem_ball_self hr), ?_,
    fun p hp => ⟨by simpa using (hGA p hp).symm, by simp, fun t ht => ?_⟩, fun v => ?_⟩
  · rintro ⟨t, p⟩ ⟨ht, hp⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hA' : ContinuousAt (fun q : ℝ × ((Fin k → ℂ) × (Fin m → ℂ)) => A ((q.1 : ℂ) • q.2))
        (t, p) :=
      (hAan _ (hsmul p hp t ht)).continuousAt.comp_of_eq
        (f := fun q : ℝ × ((Fin k → ℂ) × (Fin m → ℂ)) => (q.1 : ℂ) • q.2) (by fun_prop) rfl
    have hmv : Continuous fun X : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) => X.1 *ᵥ X.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hmv.continuousAt.comp (hA'.prodMk (continuousAt_snd.comp continuousAt_snd))
  · have hp' : (((t : ℂ) • p.1, p.2) : (Fin k → ℂ) × (Fin m → ℂ)) ∈ ball 0 r := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp ⊢
      refine ⟨lt_of_le_of_lt ?_ hp.1, hp.2⟩
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact hnorm _ hp' t ht
  · let Λ : Matrix (Fin m) (Fin m) ℂ →L[ℂ] (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
      LinearMap.toContinuousLinearMap
        (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.mulVecBilin ℂ ℂ)
    have hd := Λ.hasFDerivAt_of_bilinear (hAan 0 (mem_ball_self hr)).differentiableAt.hasFDerivAt
      (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin k → ℂ) (F := Fin m → ℂ) (p := 0))
    have he : G =ᶠ[𝓝 0] fun p => Λ (A p) p.2 :=
      eventually_of_mem (ball_mem_nhds 0 hr) fun p hp => hGA p hp
    rw [(hd.congr_of_eventuallyEq he).fderiv]
    simp [Λ, ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]
    rfl

end MorseBott

variable {d : ℕ}

/-- A complex vector as the pair of its real and imaginary parts. -/
def splitOfComplex (v : Fin (d + 1) → ℂ) : SplitCoord d :=
  (WithLp.toLp 2 fun i => (v i).re, WithLp.toLp 2 fun i => (v i).im)

/-- The quadratic function of the pair is the sum of the squares. -/
theorem splitSquare_splitOfComplex (v : Fin (d + 1) → ℂ) :
    splitSquare (splitOfComplex v) = ∑ i, v i ^ 2 := by
  rw [splitSquare_eq_sum]
  rfl

/-- The action of a matrix on pairs is that on complex vectors. -/
theorem splitMulVec_splitOfComplex (P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (v : Fin (d + 1) → ℂ) : splitMulVec P (splitOfComplex v) = splitOfComplex (P *ᵥ v) :=
  rfl

/-- The passage to pairs is continuous. -/
theorem continuous_splitOfComplex : Continuous (splitOfComplex (d := d)) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Complex.continuous_re.comp (continuous_apply i))).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      Complex.continuous_im.comp (continuous_apply i)))

/-- **Two Morse coordinates have vanishing classes which differ by the determinant** of the
orthogonal derivative of the transition. -/
theorem exists_det_vanishingClass {k : ℕ} {r : ℝ} (hr : 0 < r)
    {G : (Fin k → ℂ) × (Fin (d + 1) → ℂ) → Fin (d + 1) → ℂ}
    (hG : ∀ p ∈ ball 0 r, AnalyticAt ℂ G p)
    (hG0 : ∀ p : (Fin k → ℂ) × (Fin (d + 1) → ℂ), p ∈ ball 0 r → p.2 = 0 → G p = 0)
    (hsq : ∀ p : (Fin k → ℂ) × (Fin (d + 1) → ℂ),
      p ∈ ball 0 r → ∑ i, G p i ^ 2 = ∑ i, p.2 i ^ 2) :
    ∃ P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ, P ∈ complexOrthogonalSet (Fin (d + 1)) ∧
      (∀ v, fderiv ℂ G 0 (0, v) = P *ᵥ v) ∧
      ∀ (R : Type w) [CommRing R] (U : Type) [TopologicalSpace U] (f : U → ℂ) (S : Set U)
        (c : C(S, (Fin k → ℂ) × (Fin (d + 1) → ℂ))) (y y' : C(S, SplitCoord d))
        (hy : ∀ u, splitSquare (y u) = f u) (hy' : ∀ u, splitSquare (y' u) = f u),
        (∀ u, c u ∈ ball (0 : (Fin k → ℂ) × (Fin (d + 1) → ℂ)) r) →
        (∀ u, y u = splitOfComplex (c u).2) → (∀ u, y' u = splitOfComplex (G (c u))) →
        (P.det = 1 → vanishingClass R y' hy' - vanishingClass R y hy ∈
          pointClasses R (logLocus f S) d) ∧
        (P.det = -1 → vanishingClass R y' hy' + vanishingClass R y hy ∈
          pointClasses R (logLocus f S) d) := by
  obtain ⟨P, H, hP, hHc, hH, hd⟩ := MorseBott.exists_contracting_homotopy hr hG hG0 hsq
  refine ⟨P, hP, hd, ?_⟩
  intro R _ U _ f S c y y' hy hy' hc hyc hy'c
  let y₀ : C(S, SplitCoord d) :=
    ⟨fun u => splitMulVec P (y u),
      continuous_splitMulVec.comp (continuous_const.prodMk y.continuous)⟩
  have hy₀ : ∀ u, splitSquare (y₀ u) = f u := fun u => (splitSquare_splitMulVec hP _).trans (hy u)
  have hcont : Continuous fun q : unitInterval × S => H ((q.1 : ℝ), c q.2) :=
    hHc.comp_continuous (by fun_prop) fun q => ⟨q.1.2, hc q.2⟩
  let K : C(unitInterval × S, SplitCoord d) :=
    ⟨fun q => splitOfComplex (H ((q.1 : ℝ), c q.2)), continuous_splitOfComplex.comp hcont⟩
  have hK : ∀ t u, splitSquare (K (t, u)) = f u := fun t u => by
    rw [← hy u, hyc u]
    simp only [K, ContinuousMap.coe_mk, splitSquare_splitOfComplex]
    exact (hH _ (hc u)).2.2 t t.2
  have heq : vanishingClass R y₀ hy₀ = vanishingClass R y' hy' :=
    vanishingClass_eq_of_homotopy K hK y₀ y' hy₀ hy'
      (fun u => by simp [K, y₀, hyc u, splitMulVec_splitOfComplex, (hH _ (hc u)).2.1])
      (fun u => by simp [K, hy'c u, (hH _ (hc u)).1])
  rw [← heq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using vanishingClass_matrix hP (1 : R) (Or.inl ⟨h, rfl⟩) y y₀ hy hy₀ fun _ => rfl
  · simpa using vanishingClass_matrix hP (-1 : R) (Or.inr ⟨h, rfl⟩) y y₀ hy hy₀ fun _ => rfl

end FarTopology.SkeinFloer
