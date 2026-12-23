/-
Two cones that meet in a point, as a symplectic quotient by `SL₂`.
-/
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.Hamiltonian.Scaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Existence
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Capping
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwoPlane
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Transport

/-!
# Two cones that meet in a point

The group `SL₂` acts on four symplectic planes.  Where its moment map vanishes, the determinant of
the first two vectors and that of the last two have the same square.  So the symplectic quotient is
reducible at the origin, and it is not normal.

## Main definitions

* `Supplements.Hamiltonian.planesTo`, `Supplements.Hamiltonian.planesFrom`: two symplectic
  planes as a correspondence from the trivial group to `SL₂` and back.

## Main results

* `Supplements.Hamiltonian.exists_not_isDomain_localization`: their composite is not normal.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianWitness PoissonPlane
open FurtherTheorems.MooreTachikawa GarsideBaxter.MooreTachikawa
open ComplexAlgebraicGroup (specialLinear)
open LaurentPolynomial (T)
open MvPolynomial (X)

namespace Supplements.Hamiltonian

/-- The action of `SL₂` on two planes. -/
def planesAction : HamiltonianAction (planePoisson.tensorProduct planePoisson) (specialLinear 2) :=
  slPlaneAction.tensor slPlaneAction

/-- The dilations of two planes. -/
def planesScaling : Scaling (planePoisson.tensorProduct planePoisson) :=
  (planeScaling 1 1 rfl).prod (planeScaling 1 1 rfl)

theorem planesAction_comoment (η : (specialLinear 2).LieAlg) : planesAction.comoment η =
    slPlaneAction.comoment η ⊗ₜ[ℂ] (1 : Plane ℂ) + (1 : Plane ℂ) ⊗ₜ slPlaneAction.comoment η :=
  rfl

/-- Dilations commute with `SL₂`. -/
theorem planesScaling_act_act (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (g : (specialLinear 2).Point)
    (x : Plane ℂ ⊗[ℂ] Plane ℂ) :
    planesScaling.act t (planesAction.act g x) = planesAction.act g (planesScaling.act t x) := by
  have h : ∀ p, (planeScaling 1 1 rfl).act t (slPlaneAction.act g p) =
      slPlaneAction.act g ((planeScaling 1 1 rfl).act t p) := fun p ↦ by
    rw [planeScaling_act, planeScaling_act, weightAct_slPlaneAction]
  rw [planesScaling, planesAction, Scaling.prod_act, HamiltonianAction.tensor_act]
  refine DFunLike.congr_fun (f := (Algebra.TensorProduct.map _ _).comp
    (Algebra.TensorProduct.map _ _)) (g := (Algebra.TensorProduct.map _ _).comp
      (Algebra.TensorProduct.map _ _)) (Algebra.TensorProduct.ext' fun p q ↦ ?_) x
  simp [h]

/-- The moment map is quadratic. -/
theorem planesScaling_comoment (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (η : (specialLinear 2).LieAlg) :
    planesScaling.act t (planesAction.comoment η) = t (T 2) • planesAction.comoment η := by
  have h : (planeScaling 1 1 rfl).act t (slPlaneAction.comoment η) =
      t (T 2) • slPlaneAction.comoment η :=
    (planeScaling_act _ _ _).trans (weightAct_slPlaneComoment t η)
  rw [planesScaling, Scaling.prod_act, planesAction_comoment]
  simp [h, smul_tmul']

/-- Two symplectic planes as a correspondence to `SL₂`. -/
def planesTo : Correspondence trivialGroup (specialLinear 2) where
  carrier := Plane ℂ ⊗[ℂ] Plane ℂ
  poisson := planePoisson.tensorProduct planePoisson
  isSymplectic := isHolomorphicSymplecticVariety_plane.tensorProduct
    isHolomorphicSymplecticVariety_plane
  isHolonomic := isHolonomic_plane.tensorProduct isHolonomic_plane
  source := trivialAction _ trivialGroup
  target := planesAction
  act_comm k g x := by rw [trivialAction_act, trivialAction_act]
  source_comoment k η := trivialAction_act _ _ _
  target_comoment g ξ := map_zero _
  scaling := planesScaling
  scale_source t k x := by rw [trivialAction_act, trivialAction_act]
  scale_target := planesScaling_act_act
  scale_source_comoment t ξ := (map_zero _).trans (smul_zero _).symm
  scale_target_comoment := planesScaling_comoment

/-- Two symplectic planes as a correspondence from `SL₂`. -/
def planesFrom : Correspondence (specialLinear 2) trivialGroup where
  carrier := Plane ℂ ⊗[ℂ] Plane ℂ
  poisson := planePoisson.tensorProduct planePoisson
  isSymplectic := planesTo.isSymplectic
  isHolonomic := planesTo.isHolonomic
  source := planesAction
  target := trivialAction _ trivialGroup
  act_comm g k x := by rw [trivialAction_act, trivialAction_act]
  source_comoment g ξ := map_zero _
  target_comoment k η := trivialAction_act _ _ _
  scaling := planesScaling
  scale_source := planesScaling_act_act
  scale_target t k x := by rw [trivialAction_act, trivialAction_act]
  scale_source_comoment := planesScaling_comoment
  scale_target_comoment t ξ := (map_zero _).trans (smul_zero _).symm

/-- The functions on four planes. -/
abbrev FourPlanes : Type := (Plane ℂ ⊗[ℂ] Plane ℂ) ⊗[ℂ] (Plane ℂ ⊗[ℂ] Plane ℂ)

/-- A homomorphism after a product of two homomorphisms. -/
theorem comp_productMap {A B C D : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D] (φ : C →ₐ[ℂ] D) (f : A →ₐ[ℂ] C)
    (g : B →ₐ[ℂ] C) : φ.comp (Algebra.TensorProduct.productMap f g) =
      Algebra.TensorProduct.productMap (φ.comp f) (φ.comp g) :=
  Algebra.TensorProduct.ext' fun a b ↦ by simp

/-- The restriction of functions on the plane to the line through a vector. -/
def vectorLine (v : Fin 2 → ℂ) : Plane ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun i ↦ v i • Polynomial.X

/-- The restriction of functions on four planes to the line through four vectors. -/
def lineValue (v : Fin 4 → Fin 2 → ℂ) : FourPlanes →ₐ[ℂ] Polynomial ℂ :=
  Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.productMap (vectorLine (v 0)) (vectorLine (v 1)))
    (Algebra.TensorProduct.productMap (vectorLine (v 2)) (vectorLine (v 3)))

/-- The value of a function on four planes at the origin. -/
def originValue : FourPlanes →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.productMap (MvPolynomial.aeval 0) (MvPolynomial.aeval 0))
    (Algebra.TensorProduct.productMap (MvPolynomial.aeval 0) (MvPolynomial.aeval 0))

/-- The line through a point starts in the origin. -/
theorem aeval_lineValue (v : Fin 4 → Fin 2 → ℂ) :
    (Polynomial.aeval (0 : ℂ)).comp (lineValue v) = originValue := by
  have h : ∀ w, (Polynomial.aeval (0 : ℂ)).comp (vectorLine w) = MvPolynomial.aeval 0 := fun w ↦
    MvPolynomial.algHom_ext fun i ↦ by simp [vectorLine]
  simp only [lineValue, originValue, comp_productMap, h]

/-- A quadratic form, summed over the four planes. -/
def sumPlanes (q : Plane ℂ) : FourPlanes :=
  (q ⊗ₜ 1 + 1 ⊗ₜ q) ⊗ₜ 1 + 1 ⊗ₜ (q ⊗ₜ 1 + 1 ⊗ₜ q)

/-- The ideal of the functions on four planes that vanish where the moment map does. -/
def fourIdeal : Ideal FourPlanes :=
  Ideal.radical (Ideal.span (Set.range fun η : (specialLinear 2).LieAlg ↦
    sumPlanes (slPlaneAction.comoment η)))

/-- The moment map vanishes on the line through a point at which it does. -/
theorem fourIdeal_le (v : Fin 4 → Fin 2 → ℂ) (hv : ∀ i j, ∑ k, v k i * v k j = 0) :
    fourIdeal ≤ RingHom.ker (lineValue v) := by
  refine (Ideal.IsRadical.radical_le_iff (RingHom.ker_isPrime _).isRadical).2 (Ideal.span_le.2 ?_)
  rintro _ ⟨η, rfl⟩
  have hq : ∀ q, lineValue v (sumPlanes q) = ∑ k, vectorLine (v k) q := fun q ↦ by
    simp [sumPlanes, lineValue, Fin.sum_univ_four, add_assoc]
  have h : ∀ i j, ∑ k, vectorLine (v k) (X i * X j) = 0 := fun i j ↦ by
    have := congrArg (fun c : ℂ ↦ c • (Polynomial.X * Polynomial.X : Polynomial ℂ)) (hv i j)
    simpa [vectorLine, Finset.sum_smul, smul_smul, mul_comm] using this
  obtain ⟨M, hM⟩ : ∃ M, slPlaneAction.comoment η = (2 : ℂ)⁻¹ • quadraticForm M := ⟨_, rfl⟩
  refine (congrArg (fun q ↦ lineValue v (sumPlanes q)) hM).trans ((hq _).trans ?_)
  rw [quadraticForm_apply]
  simp only [map_smul, map_add, map_sub, pow_two, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, h, smul_zero, sub_zero, add_zero]

/-- The determinant of the first two vectors. -/
def detFirst : FourPlanes := twoPlaneDet ⊗ₜ 1

/-- The determinant of the last two vectors. -/
def detLast : FourPlanes := 1 ⊗ₜ twoPlaneDet

theorem lineValue_detFirst (v : Fin 4 → Fin 2 → ℂ) : lineValue v detFirst =
    (v 0 0 * v 1 1 - v 0 1 * v 1 0) • Polynomial.X ^ 2 := by
  simp only [detFirst, lineValue, twoPlaneDet, vectorLine, map_sub, map_one, mul_one,
    Algebra.TensorProduct.productMap_apply_tmul, MvPolynomial.aeval_X, smul_mul_smul_comm,
    ← pow_two, sub_smul]

theorem lineValue_detLast (v : Fin 4 → Fin 2 → ℂ) : lineValue v detLast =
    (v 2 0 * v 3 1 - v 2 1 * v 3 0) • Polynomial.X ^ 2 := by
  simp only [detLast, lineValue, twoPlaneDet, vectorLine, map_sub, map_one, one_mul,
    Algebra.TensorProduct.productMap_apply_tmul, MvPolynomial.aeval_X, smul_mul_smul_comm,
    ← pow_two, sub_smul]

/-- The two determinants have the same square where the moment map vanishes. -/
theorem mul_mem_fourIdeal : (detFirst + detLast) * (detFirst - detLast) ∈ fourIdeal := by
  have hm : ∀ (η : SlTwo.Lie) (p : Plane ℂ), (2 : ℂ)⁻¹ • quadraticForm (SlTwo.mat η) = p →
      sumPlanes p ∈ fourIdeal := by
    rintro η _ rfl
    exact Ideal.le_radical (Ideal.subset_span ⟨η, rfl⟩)
  have he := hm ((2 : ℂ) • SlTwo.tangentE) (X 1 * X 1) (by
    simp [SlTwo.mat_e, quadraticForm_apply, pow_two])
  have hf := hm ((-2 : ℂ) • SlTwo.tangentF) (X 0 * X 0) (by
    simp [SlTwo.mat_f, quadraticForm_apply, pow_two])
  have hh := hm SlTwo.tangentH (X 0 * X 1) (by
    simp [SlTwo.mat_h, quadraticForm_apply, ← two_smul ℂ, smul_smul])
  let L : Plane ℂ ⊗[ℂ] Plane ℂ →ₐ[ℂ] FourPlanes := Algebra.TensorProduct.includeLeft
  let R : Plane ℂ ⊗[ℂ] Plane ℂ →ₐ[ℂ] FourPlanes := Algebra.TensorProduct.includeRight
  let l : Plane ℂ →ₐ[ℂ] Plane ℂ ⊗[ℂ] Plane ℂ := Algebra.TensorProduct.includeLeft
  let r : Plane ℂ →ₐ[ℂ] Plane ℂ ⊗[ℂ] Plane ℂ := Algebra.TensorProduct.includeRight
  have hs : ∀ p, sumPlanes p = L (l p + r p) + R (l p + r p) := fun p ↦ rfl
  have hd : twoPlaneDet = l (X 0) * r (X 1) - l (X 1) * r (X 0) := by simp [twoPlaneDet, l, r]
  have h1 : detFirst = L twoPlaneDet := rfl
  have h2 : detLast = R twoPlaneDet := rfl
  have h : (detFirst + detLast) * (detFirst - detLast) =
      (L (l (X 0) * l (X 0)) + L (r (X 0) * r (X 0))) * sumPlanes (X 1 * X 1) +
        -(R (l (X 1) * l (X 1)) + R (r (X 1) * r (X 1))) * sumPlanes (X 0 * X 0) +
          (R (l (X 0) * l (X 1) + r (X 0) * r (X 1)) - L (l (X 0) * l (X 1) + r (X 0) * r (X 1))) *
            sumPlanes (X 0 * X 1) := by
    rw [h1, h2, hd, hs, hs, hs]
    simp only [map_mul, map_add, map_sub]
    ring
  exact h ▸ fourIdeal.add_mem (fourIdeal.add_mem (Ideal.mul_mem_left _ _ he)
    (Ideal.mul_mem_left _ _ hf)) (Ideal.mul_mem_left _ _ hh)

/-- The group fixes the determinants. -/
theorem mem_invariants_det (z : FourPlanes) (hz : z = detFirst ∨ z = detLast) :
    z ∈ planesTo.invariants planesFrom := by
  refine Correspondence.mem_invariants.2 fun g ↦ ?_
  have h : planesAction.act g twoPlaneDet = twoPlaneDet :=
    (DFunLike.congr_fun (slPlaneAction.tensor_act slPlaneAction g) _).trans (map_twoPlaneDet g)
  have h1 : Algebra.TensorProduct.map (planesAction.act g) (planesAction.act g) z = z := by
    rcases hz with rfl | rfl
    · rw [detFirst, Algebra.TensorProduct.map_tmul, h, map_one]
    · rw [detLast, Algebra.TensorProduct.map_tmul, h, map_one]
  exact h1

/-- **A symplectic quotient that is not normal.**  The symplectic quotient of four planes by `SL₂`
has a point at which its local ring has zero divisors. -/
theorem exists_not_isDomain_localization {Z : Correspondence trivialGroup trivialGroup}
    (h : planesTo.IsComposite planesFrom Z) : ∃ (m : Ideal Z.carrier) (_ : m.IsMaximal),
      ¬ IsDomain (Localization.AtPrime m) := by
  obtain ⟨π, hπ⟩ := h
  let S := planesTo.invariants planesFrom
  have hk : ∀ z : S, π z = 0 ↔ z.1 ∈ fourIdeal := hπ.eq_zero_iff
  let o : S →+* ℂ := (originValue.comp S.val).toRingHom
  have ho : ∀ v, (∀ i j, ∑ k, v k i * v k j = 0) → ∀ z : S, lineValue v z.1 = 0 → o z = 0 :=
    fun v hv z hz ↦ (DFunLike.congr_fun (aeval_lineValue v) z.1).symm.trans
      ((congrArg (Polynomial.aeval 0) hz).trans (map_zero _))
  have hle : RingHom.ker π.toRingHom ≤ RingHom.ker o := fun z hz ↦
    ho 0 (by simp) z (fourIdeal_le 0 (by simp) ((hk z).1 hz))
  let χ : Z.carrier →+* ℂ := π.toRingHom.liftOfSurjective hπ.surjective ⟨o, hle⟩
  have hχ : ∀ z, χ (π z) = o z := fun z ↦
    π.toRingHom.liftOfRightInverse_comp_apply _ _ ⟨o, hle⟩ z
  have hm : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective χ fun c ↦
    ⟨π (algebraMap ℂ S c), (hχ _).trans (originValue.commutes c)⟩
  refine ⟨RingHom.ker χ, hm, fun hd ↦ ?_⟩
  let a : S := ⟨detFirst, mem_invariants_det _ (.inl rfl)⟩
  let b : S := ⟨detLast, mem_invariants_det _ (.inr rfl)⟩
  -- a function that does not vanish on a line through the origin is no zero divisor there
  have key : ∀ (z : S) (v : Fin 4 → Fin 2 → ℂ), (∀ i j, ∑ k, v k i * v k j = 0) →
      lineValue v z.1 ≠ 0 →
        algebraMap Z.carrier (Localization.AtPrime (RingHom.ker χ)) (π z) ≠ 0 := by
    intro z v hv hz h0
    obtain ⟨⟨s, hs⟩, h1⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker χ).primeCompl _ _).1 h0
    obtain ⟨s, rfl⟩ := hπ.surjective s
    refine hs ((hχ s).trans (ho v hv s ?_))
    have h2 : lineValue v (s.1 * z.1) = 0 :=
      fourIdeal_le v hv ((hk (s * z)).1 ((map_mul π s z).trans h1))
    exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans h2)).resolve_right hz
  refine mul_ne_zero (key (a + b) ![![1, 0], ![0, 1], ![0, Complex.I], ![Complex.I, 0]] ?_ ?_)
    (key (a - b) ![![1, 0], ![0, 1], ![Complex.I, 0], ![0, Complex.I]] ?_ ?_) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
  · show lineValue _ (detFirst + detLast) ≠ 0
    rw [map_add, lineValue_detFirst, lineValue_detLast]
    simp [← two_mul]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
  · show lineValue _ (detFirst - detLast) ≠ 0
    rw [map_sub, lineValue_detFirst, lineValue_detLast]
    simp [← two_mul]
  · rw [← map_mul, ← map_mul, (hk _).2 mul_mem_fourIdeal, map_zero]

end Supplements.Hamiltonian
