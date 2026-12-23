/-
The top generators over the integers of a circle of the standard torus and its finger.
-/
import Canon.Models.FurtherNotions.GenusOneTriangles.GenericTop
import Canon.Models.StatementNotions.SignedTriangleMap.FingerPair

/-!
# Top generators over the integers

A circle of the standard torus and its finger have two crossings, and classes of index one lead
from the one of them to the other.  So for every path of structures and every system of
orientations a top generator over the integers is the first crossing, up to sign.

## Main results

* `FurtherNotions.SignedEdges.exists_eq_single_finger`: the longitude and its finger.
* `FurtherNotions.SignedEdges.exists_eq_single_finger'`: the finger of the meridian and the meridian.
-/

open scoped Manifold ContDiff Real
open Metric Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis StatementNotions
open FloerTheory.FingerTriangle
open FloerAnalysis.CliffordFinger TorusSphereMaps
open FloerAnalysis.SineBigon (wave upperGen)
open AnalyticDiagram.integralHomology (count)
open FarFloer.ContactIndependence (IsIntegralTopGenerator nearlySymmetricFor
  signedNonPositiveDifferential)

noncomputable section

namespace FurtherNotions.SignedEdges

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The generators of `a` and `b` are torsion, and there is at most one besides `x`. -/
structure HasTwoCrossings (a b : Fin d → Set S) (z : S) (x : SymmetricProductSpace S d) : Prop where
  /-- All are torsion. -/
  torsion (q : ↥(torus a ∩ torus b)) : IsTorsionGenerator a b z q
  /-- There is one besides `x`. -/
  unique (q q' : ↥(torus a ∩ torus b)) : q.1 ≠ x → q'.1 ≠ x → q = q'

variable {a b : Fin d → Set S} {z w : S} {x y : SymmetricProductSpace S d}

/-- The crossings of conjugate curves. -/
theorem HasTwoCrossings.conj {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S' d)] {h : S ≃ₜ S'}
    {a' b' : Fin d → Set S'} (H : IsConjugateCurves h a b a' b') (P : HasTwoCrossings a b z x) :
    HasTwoCrossings a' b' (h z) (symHomeomorph h d x) where
  torsion q := by
    obtain ⟨q, rfl⟩ := H.generatorEquiv.surjective q
    exact (isTorsionGenerator_iff H z q).2 (P.torsion q)
  unique q q' hq hq' := by
    obtain ⟨q, rfl⟩ := H.generatorEquiv.surjective q
    obtain ⟨q', rfl⟩ := H.generatorEquiv.surjective q'
    exact congrArg _ (P.unique q q' (fun e => hq (congrArg (symHomeomorph h d) e))
      fun e => hq' (congrArg (symHomeomorph h d) e))

variable {φ : Bool → WhitneyClass (torus a) (torus b) x y}
  {O : Bool → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : CoherentOrientation 𝒥 (torus a) (torus b)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- The degree drops by one from the first crossing to the second. -/
theorem degree_sub (P : IsBigonPair a b z w φ O) (h2 : HasTwoCrossings a b z x)
    {M : ↥(torus a ∩ torus b) → ℤ} (hM : IsTorsionDegree a b z M) (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) : M ⟨x, hx⟩ - M ⟨y, hy⟩ = 1 :=
  hM ⟨x, hx⟩ ⟨y, hy⟩ (h2.torsion _) (h2.torsion _) (φ true) 1 0 ((P.index true 1).2 rfl)
    ((P.multiplicity true 0).2 rfl)

/-- Discs are counted from the first crossing to the second alone, at level difference zero. -/
theorem count_eq_zero (P : IsBigonPair a b z w φ O) (h2 : HasTwoCrossings a b z x)
    {M : ↥(torus a ∩ torus b) → ℤ} (hM : IsTorsionDegree a b z M) (q q' : ↥(torus a ∩ torus b))
    (W : WhitneyClass (torus a) (torus b) q.1 q'.1 →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ) {n : ℤ}
    (h : ¬ (q.1 = x ∧ q'.1 = y ∧ n = 0)) :
    count SymmetricProductSpace.mk a b z J q.1 q'.1 W n = 0 := by
  classical
  unfold count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun hc => h ?_
  obtain ⟨hq, hq'⟩ := P.eq_of_index q.2 q'.2 ψ ((hc.1 1).2 rfl)
  refine ⟨hq, hq', ?_⟩
  have h3 := hM q q' (h2.torsion _) (h2.torsion _) ψ 1 n ((hc.1 1).2 rfl) ((hc.2 n).2 rfl)
  have h4 := degree_sub P h2 hM (hq ▸ q.2) (hq' ▸ q'.2)
  have h5 : q = ⟨x, hq ▸ q.2⟩ := Subtype.ext hq
  have h6 : q' = ⟨y, hq' ▸ q'.2⟩ := Subtype.ext hq'
  rw [h5, h6] at h3
  omega

/-- The differential over the integers sends the first crossing to a multiple of the second, and
the others to zero. -/
theorem exists_differential_single (P : IsBigonPair a b z w φ O) (h2 : HasTwoCrossings a b z x)
    {M : ↥(torus a ∩ torus b) → ℤ} (hM : IsTorsionDegree a b z M) (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) :
    ∃ N : ℤ, ∀ i r, signedNonPositiveDifferential a b z o J (Finsupp.single (⟨x, hx⟩, i) r) =
        Finsupp.single (⟨y, hy⟩, i) (r * N) ∧
      ∀ q : ↥(torus a ∩ torus b), q.1 ≠ x →
        signedNonPositiveDifferential a b z o J (Finsupp.single (q, i) r) = 0 := by
  refine ⟨count SymmetricProductSpace.mk a b z J x y (fun ψ V => o.diskSign (x := ⟨x, hx⟩)
    (y := ⟨y, hy⟩) J ψ V) 0, fun i r => ⟨?_, fun q hq => ?_⟩⟩ <;>
    unfold signedNonPositiveDifferential levelDifferential <;>
    rw [Finsupp.linearCombination_single]
  · rw [finsum_eq_single _ (⟨y, hy⟩, i)]
    · simp
    · rintro ⟨q, j⟩ hne
      refine Finsupp.single_eq_zero.2 (count_eq_zero P h2 hM ⟨x, hx⟩ q _ fun h => hne ?_)
      exact Prod.ext (Subtype.ext h.2.1) (Subtype.ext (sub_eq_zero.1 h.2.2).symm)
  · refine (congrArg (r • ·) (finsum_eq_zero_of_forall_eq_zero fun p => ?_)).trans (smul_zero r)
    exact Finsupp.single_eq_zero.2 (count_eq_zero P h2 hM q p.1 _ fun h => hq h.1)

/-- **A top generator over the integers is the first crossing**, up to sign. -/
theorem exists_eq_single (P : IsBigonPair a b z w φ O) (h2 : HasTwoCrossings a b z x)
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (h : IsIntegralTopGenerator a b z B o J θ) :
    ∃ ε : ℤˣ, θ = Finsupp.single (⟨x, hx⟩, ⟨0, self_mem_Iic⟩) (ε : ℤ) := by
  obtain ⟨-, -, M, e, hM, hhom, hcyc, hinf, hgen, hmax⟩ := h
  obtain ⟨N, hN⟩ := exists_differential_single (o := o) (J := J) P h2 hM hx hy
  have hdeg := degree_sub P h2 hM hx hy
  have hθ : θ ≠ 0 := fun h0 => one_ne_zero (hinf 1 (by rw [h0, smul_zero]; exact zero_mem _))
  have hyx : y ≠ x := by
    rintro rfl
    exact one_ne_zero ((sub_self _).symm.trans hdeg).symm
  have hor : ∀ q : ↥(torus a ∩ torus b), q = ⟨x, hx⟩ ∨ q = ⟨y, hy⟩ := fun q =>
    (eq_or_ne q.1 x).imp Subtype.ext fun h => h2.unique _ _ h hyx
  -- there is one term
  obtain ⟨⟨q, i⟩, hp⟩ := Finsupp.support_nonempty_iff.2 hθ
  have hone : θ.support ⊆ {(q, i)} := fun p' hp' => by
    have h3 := (hhom _ hp).2.trans (hhom p' hp').2.symm
    obtain ⟨q', i'⟩ := p'
    refine Finset.mem_singleton.2 ?_
    rcases hor q with rfl | rfl <;> rcases hor q' with rfl | rfl <;> simp only at h3
    · exact Prod.ext rfl (Subtype.ext (show (i' : ℤ) = i by omega))
    · omega
    · omega
    · exact Prod.ext rfl (Subtype.ext (show (i' : ℤ) = i by omega))
  obtain ⟨k, rfl⟩ := Finsupp.support_subset_singleton'.1 hone
  have hk : k ≠ 0 := fun h0 => hθ (by rw [h0, Finsupp.single_zero])
  have he := (hhom _ hp).2
  simp only at he
  -- nothing is counted
  obtain rfl : N = 0 := by
    rcases hor q with rfl | rfl
    · rw [(hN i k).1, Finsupp.single_eq_zero] at hcyc
      exact (mul_eq_zero.1 hcyc).resolve_left hk
    · refine hinf N ⟨Finsupp.single (⟨x, hx⟩, i) k, (hN i k).1.trans ?_⟩
      rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
  have hd : signedNonPositiveDifferential a b z o J = 0 := Finsupp.lhom_ext fun p r => by
    obtain ⟨q', i'⟩ := p
    rcases hor q' with rfl | rfl
    · rw [(hN i' r).1, mul_zero, Finsupp.single_zero, LinearMap.zero_apply]
    · exact (hN i' r).2 _ hyx
  rw [hd, LinearMap.range_zero] at hgen hmax
  have hhom₀ : ∀ e', M ⟨x, hx⟩ = e' → FarFloer.ContactIndependence.IsHomogeneousTorsionChain a b z M
      e' (Finsupp.single (⟨x, hx⟩, ⟨0, self_mem_Iic⟩) 1) := fun e' he' p hp' => by
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp'
    subst hp'
    exact ⟨h2.torsion _, by simpa using he'⟩
  have hi : (i : ℤ) ≤ 0 := i.2
  have hle : M ⟨x, hx⟩ ≤ e := not_lt.1 fun hlt => one_ne_zero (Finsupp.single_eq_zero.1
    ((Submodule.mem_bot ℤ).1 (hmax _ _ hlt (hhom₀ _ rfl) rfl)))
  obtain rfl : q = ⟨x, hx⟩ := (hor q).resolve_right fun h => by
    rw [h] at he
    omega
  obtain rfl : i = ⟨0, self_mem_Iic⟩ := Subtype.ext (show (i : ℤ) = 0 by omega)
  obtain ⟨k', hk'⟩ := hgen _ (hhom₀ e (by simpa using he)) rfl
  have h1 : (1 : ℤ) = k' * k := by
    have := DFunLike.congr_fun (sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 hk'))
      (⟨x, hx⟩, ⟨0, self_mem_Iic⟩)
    simpa using this
  exact ⟨⟨k, k', by rw [mul_comm, h1], h1.symm⟩, rfl⟩

/-- The crossings of the meridian and the sine wave. -/
theorem hasTwoCrossings_wave :
    HasTwoCrossings (range ∘ TorusSlopes.flat) (range ∘ wave 1) antipode upperGen.1 where
  torsion q φ μ n hμ hn := by
    rw [(SineBigon.isMaslovIndex_iff_height q q φ μ).1 hμ, SineBigon.multiplicity_outerPoint_eq_zero
      q q φ ((hasClassMultiplicity_antipode_iff φ n).1 hn)]
    simp
  unique q q' hq hq' := by
    rw [(SineBigon.eq_upperGen_or_eq_lowerGen q).resolve_left fun h => hq (congrArg _ h),
      (SineBigon.eq_upperGen_or_eq_lowerGen q').resolve_left fun h => hq' (congrArg _ h)]

/-- The crossings of the longitude and its finger. -/
theorem hasTwoCrossings_finger :
    HasTwoCrossings (range ∘ upperCircle) (range ∘ finger) point thetaCorner := by
  have h := (hasTwoCrossings_wave.conj isConjugateCurves_shiftedSwap).conj
    isConjugateCurves_heightFlip
  have hx : symHomeomorph heightFlip 1 (symHomeomorph shiftedSwap 1 upperGen.1) = thetaCorner := by
    refine (congrArg _ (symHomeomorph_mk _ _)).trans ((symHomeomorph_mk _ _).trans ?_)
    refine congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext (mul_one _) ?_)
    show Circle.exp (π / 2) * (Circle.exp 0)⁻¹ = Circle.exp (π / 2)
    rw [Circle.exp_zero, inv_one, mul_one]
  rwa [hx, show heightFlip (shiftedSwap antipode) = point from
    GenusOneTriangles.quarterTurn_antipode] at h

/-- The crossings of the finger of the meridian and the meridian. -/
theorem hasTwoCrossings_finger' : HasTwoCrossings (range ∘ finger') (range ∘ lowerCircle)
    (swap point) lowerThetaCorner := by
  have h := hasTwoCrossings_finger.conj isConjugateCurves_swap
  rwa [show symHomeomorph swap.toHomeomorph 1 thetaCorner = lowerThetaCorner from
    symHomeomorph_single _] at h

variable {B : Set AngleTorus} {V : Set (SymmetricProductSpace AngleTorus 1)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
  {J₁ : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}

/-- **The longitude and its finger**: up to sign their crossing next to the bigons is the only top
generator over the integers, for every path and system of orientations. -/
theorem exists_eq_single_finger {o : CoherentOrientation (nearlySymmetricFor V g)
      (torus (range ∘ upperCircle)) (torus (range ∘ finger))}
    (hθ : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger)) {θ}
    (h : IsIntegralTopGenerator (range ∘ upperCircle) (range ∘ finger) point B o J₁ θ) :
    ∃ ε : ℤˣ, θ = Finsupp.single (⟨thetaCorner, hθ⟩, ⟨0, self_mem_Iic⟩) (ε : ℤ) := by
  obtain ⟨y, φ, O, P⟩ := exists_isBigonPair_finger
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep (φ true)
  exact exists_eq_single P hasTwoCrossings_finger hθ hu.mem_inter.2 h

/-- **The finger of the meridian and the meridian** likewise. -/
theorem exists_eq_single_finger' {o : CoherentOrientation (nearlySymmetricFor V g)
      (torus (range ∘ finger')) (torus (range ∘ lowerCircle))}
    (hθ : lowerThetaCorner ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle)) {θ}
    (h : IsIntegralTopGenerator (range ∘ finger') (range ∘ lowerCircle) (swap point) B o J₁ θ) :
    ∃ ε : ℤˣ, θ = Finsupp.single (⟨lowerThetaCorner, hθ⟩, ⟨0, self_mem_Iic⟩) (ε : ℤ) := by
  obtain ⟨y, φ, O, P⟩ := exists_isBigonPair_finger'
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep (φ true)
  exact exists_eq_single P hasTwoCrossings_finger' hθ hu.mem_inter.2 h

end FurtherNotions.SignedEdges

end
