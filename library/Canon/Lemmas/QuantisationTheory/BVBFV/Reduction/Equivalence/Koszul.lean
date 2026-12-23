/-
The homotopy of the restriction to a smaller space of residual fields.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.ResidualOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Scaling

/-!
# The restriction along a reduction as a homotopy equivalence

Past the exponential of the free action the Laplacian of a space of residual fields is a second
derivative plus the derivation by the differential.  For the second derivative of the image of a
reduction, functionals of the larger space restrict to those of the smaller one.  The pullback along
the adjoint projection is a section of the restriction, and a contraction tensor of the complement
gives a homotopy between their composite and the identity: the derivation by the homotopy of the
complement, divided by the number of complementary coordinates.  All three commute with the boundary
operator up to sign.

## Main definitions

* `QuantisationTheory.BVBFV.projectionMatrix`: the projection to the smaller space.
* `QuantisationTheory.BVBFV.koszulHomotopy`: the homotopy.

## Main results

* `QuantisationTheory.BVBFV.comap_componentMatrix_projectionMatrix`: the section.
* `QuantisationTheory.BVBFV.twistedLaplacian_koszulHomotopy`: **the homotopy for the Laplacian.**
* `QuantisationTheory.BVBFV.boundaryOperator_koszulHomotopy`: it anticommutes with `Ω`.
* `QuantisationTheory.BVBFV.master_koszulHomotopy`: the homotopy for sums of their multiples.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}

/-! ### Matrices -/

/-- The projection of a space of residual fields to a smaller one, adjoint to the reduction. -/
def projectionMatrix (W W' : ResidualSpace P) (ι : Type) [Fintype ι]
    (M : Bool → W'.Res → W.Res → ℝ) : Matrix (Bool × ι × W.Res) (Bool × ι × W'.Res) ℝ :=
  pairingMatrix (ι := ι) n W.deg * (reductionMatrix W W' ι M)ᵀ * pairingMatrix (ι := ι) n W'.deg

/-- The projection to the image of a reduction. -/
def imageMatrix (W W' : ResidualSpace P) (ι : Type) [Fintype ι]
    (M : Bool → W'.Res → W.Res → ℝ) : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  projectionMatrix W W' ι M * reductionMatrix W W' ι M

/-- The homotopy of the complement of a reduction with the contraction tensor `c`. -/
def homotopyMatrix (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  (-1 : ℝ) ^ (n + 1) • (pairingMatrix (ι := ι) n W.deg * c * parityMatrix W ι)

/-- **The reduction is a section of the projection.** -/
theorem reductionMatrix_mul_projectionMatrix (hM : IsResidualReduction W W' M) :
    reductionMatrix W W' ι M * projectionMatrix W W' ι M = 1 := by
  have h : reductionMatrix W W' ι M * pairingMatrix (ι := ι) n W.deg *
      (reductionMatrix W W' ι M)ᵀ = pairingMatrix n W'.deg := by
    ext x x'
    rw [← coordinatePairing_image hM x x', ← pairingMatrix_apply_pairing]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  rw [projectionMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, pairingMatrix_mul_self]

/-- The homotopy vanishes on the image of the reduction. -/
theorem reductionMatrix_mul_homotopyMatrix (hc : IsHomotopyTensor W W' M c) :
    reductionMatrix W W' ι M * homotopyMatrix c = 0 := by
  rw [homotopyMatrix, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.image,
    Matrix.zero_mul, smul_zero]

/-- **The homotopy of the complement.** -/
theorem differentialMatrix_homotopyMatrix (hc : IsHomotopyTensor W W' M c) :
    differentialMatrix W ι * homotopyMatrix c + homotopyMatrix c * differentialMatrix W ι =
      1 - imageMatrix W W' ι M := by
  set Q := pairingMatrix (ι := ι) n W.deg
  set S := parityMatrix W ι
  set A := actionMatrix W ι
  have hQ : Q * Q = 1 := pairingMatrix_mul_self _ _
  have hS : S * S = 1 := parityMatrix_mul_self
  have hc₀ : S * c = c * S := by simpa using parityMatrix_mul_of_degree (d := 0) hc.homogeneous
  have hsign : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h₁ : S * A * Q * (Q * c * S) = A * c := by
    rw [show S * A * Q * (Q * c * S) = S * A * (Q * Q) * (c * S) by simp only [Matrix.mul_assoc],
      hQ, Matrix.mul_one, ← hc₀, show S * A = A * S from parityMatrix_mul_actionMatrix,
      show A * S * (S * c) = A * (S * S) * c by simp only [Matrix.mul_assoc], hS, Matrix.mul_one]
  have h₂ : Q * c * S * (S * A * Q) = Q * (c * A * Q) := by
    rw [show Q * c * S * (S * A * Q) = Q * c * (S * S) * (A * Q) by simp only [Matrix.mul_assoc],
      hS, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [differentialMatrix, homotopyMatrix, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, smul_smul, smul_smul, hsign, one_smul, one_smul, h₁, h₂,
    show A * c = Q * (Q * A * c) by simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul],
    ← Matrix.mul_add, hc.homotopy, Matrix.mul_sub, hQ, imageMatrix, projectionMatrix]
  simp only [Matrix.mul_assoc, Q]

/-- The projection keeps degrees. -/
theorem projectionMatrix_eq_zero (hM : IsResidualReduction W W' M) {y : Bool × ι × W.Res}
    {x : Bool × ι × W'.Res} (h : coordinateDegree W'.deg x ≠ coordinateDegree W.deg y) :
    projectionMatrix W W' ι M y x = 0 := by
  simp only [projectionMatrix, Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply,
    Matrix.of_apply]
  refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases h₁ : coordinateDegree W.deg y + coordinateDegree W.deg z = -1
  swap; · rw [pairingMatrix_eq_zero y z h₁, zero_mul, zero_mul]
  by_cases h₂ : coordinateDegree W.deg z = coordinateDegree W'.deg x'
  swap; · rw [reductionMatrix_eq_zero hM h₂, mul_zero, zero_mul]
  rw [pairingMatrix_eq_zero x' x (by omega), mul_zero]

theorem reductionMatrix_mul_imageMatrix (hM : IsResidualReduction W W' M) :
    reductionMatrix W W' ι M * imageMatrix W W' ι M = reductionMatrix W W' ι M := by
  rw [imageMatrix, ← Matrix.mul_assoc, reductionMatrix_mul_projectionMatrix hM, Matrix.one_mul]

theorem imageMatrix_mul_self (hM : IsResidualReduction W W' M) :
    imageMatrix W W' ι M * imageMatrix W W' ι M = imageMatrix W W' ι M := by
  rw [show imageMatrix W W' ι M * imageMatrix W W' ι M = projectionMatrix W W' ι M *
    (reductionMatrix W W' ι M * imageMatrix W W' ι M) from Matrix.mul_assoc _ _ _,
    reductionMatrix_mul_imageMatrix hM, imageMatrix]

theorem imageMatrix_eq_zero (hM : IsResidualReduction W W' M) (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg z ≠ coordinateDegree W.deg y) : imageMatrix W W' ι M y z = 0 := by
  rw [imageMatrix, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : coordinateDegree W'.deg x = coordinateDegree W.deg y
  · exact mul_eq_zero_of_right _ (reductionMatrix_eq_zero hM (hx.symm ▸ h))
  · rw [projectionMatrix_eq_zero hM hx, zero_mul]

/-- The projection to the image commutes with the differential. -/
theorem imageMatrix_mul_differentialMatrix (hc : IsHomotopyTensor W W' M c) :
    imageMatrix W W' ι M * differentialMatrix W ι =
      differentialMatrix W ι * imageMatrix W W' ι M := by
  have h := differentialMatrix_homotopyMatrix hc
  have h₁ := congrArg (· * differentialMatrix W ι) h
  have h₂ := congrArg (differentialMatrix W ι * ·) h
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    differentialMatrix_mul_self, Matrix.mul_zero, add_zero] at h₁
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    differentialMatrix_mul_self, Matrix.zero_mul, zero_add] at h₂
  rw [Matrix.mul_assoc] at h₂
  exact sub_right_injective (h₁.symm.trans h₂)

/-- **The projection carries the differential of the smaller space to that of the larger one.** -/
theorem projectionMatrix_mul_differentialMatrix (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c) :
    projectionMatrix W W' ι M * differentialMatrix W' ι =
      differentialMatrix W ι * projectionMatrix W W' ι M := by
  have h := congrArg (· * projectionMatrix W W' ι M) (imageMatrix_mul_differentialMatrix hc)
  simp only [imageMatrix, Matrix.mul_assoc, reductionMatrix_mul_projectionMatrix hM,
    Matrix.mul_one] at h
  rw [← h, ← Matrix.mul_assoc (reductionMatrix W W' ι M), componentMatrix_mul_differentialMatrix hM,
    Matrix.mul_assoc (differentialMatrix W' ι), reductionMatrix_mul_projectionMatrix hM,
    Matrix.mul_one]

/-- The homotopy raises degrees by one. -/
theorem homotopyMatrix_eq_zero (hc : IsHomotopyTensor W W' M c) {y z : Bool × ι × W.Res}
    (h : coordinateDegree W.deg z ≠ coordinateDegree W.deg y + 1) : homotopyMatrix c y z = 0 := by
  rw [homotopyMatrix, Matrix.smul_apply, parityMatrix, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_eq_zero fun w _ => ?_, zero_mul, smul_zero]
  by_cases h₁ : coordinateDegree W.deg y + coordinateDegree W.deg w = -1
  swap; · rw [pairingMatrix_eq_zero y w h₁, zero_mul]
  rw [hc.homogeneous w z (by omega), mul_zero]

/-! ### Fields -/

variable {F : List (W.gaugeData.variables ι).Point → StateRing} {s s' : ℤ}

/-- The matrix of a composite of linear fields. -/
theorem HasMatrix.composeField {L : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s}
    {D : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s'}
    {A B : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ} (hL : HasMatrix L A)
    (hD : HasMatrix D B) : HasMatrix (composeField L D) (A * B) := by
  intro φ hφ x v
  have h : ∀ y, ((D.apply (coordinatePoint W y)).map φ).sum =
      ∑ z, B y z • φ (coordinatePoint W z) := fun y => (hD φ hφ y 1).trans (one_smul ℝ _)
  rw [apply_composeField, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine (hL (fun y => ((D.apply y).map φ).sum) (fun y v => (hD φ hφ y v).trans
    (congrArg (v • ·) (h y).symm)) x v).trans (congrArg (v • ·) ?_)
  simp only [h, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The derivations by two fields on residual coordinates add up to that by a field whose matrix is
the sum of theirs. -/
theorem derivation_add_derivation {s₁ s₂ s₃ : ℤ}
    {L₁ : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s₁}
    {L₂ : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s₂}
    {L₃ : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s₃}
    {A₁ A₂ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ} (h₁₃ : s₁ = s₃) (h₂₃ : s₂ = s₃)
    (h₁ : HasMatrix L₁ A₁) (h₂ : HasMatrix L₂ A₂) (h₃ : HasMatrix L₃ (A₁ + A₂))
    (k₁ : MovesResidual L₁) (k₂ : MovesResidual L₂) (k₃ : MovesResidual L₃)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    derivation L₁ F + derivation L₂ F = derivation L₃ F := by
  subst h₁₃ h₂₃
  funext l
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    have hx : ((L₁.apply x).map fun y => F (y :: l)).sum +
          ((L₂.apply x).map fun y => F (y :: l)).sum =
        ((L₃.apply x).map fun y => F (y :: l)).sum := by
      by_cases hb : CompositeIndex.block? x.1 = none
      · obtain ⟨x | a, v⟩ := x
        · obtain ⟨v, rfl⟩ : ∃ v₀ : ℝ, v₀ = v := ⟨v, rfl⟩
          refine (congrArg₂ (· + ·) (h₁.sum_apply hF x v l) (h₂.sum_apply hF x v l)).trans
            (Eq.trans ?_ (h₃.sum_apply hF x v l).symm)
          simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
        · exact absurd hb (Option.some_ne_none _)
      · rw [k₁.2 x hb, k₂.2 x hb, k₃.2 x hb]
        simp
    have ih' := ih (insertion_mem hF x)
    rw [Pi.add_apply] at ih' ⊢
    rw [derivation_cons, derivation_cons, derivation_cons, ← ih', ← hx, mul_add]
    abel

/-- A linear field given by a matrix moves residual coordinates only. -/
theorem movesResidual_linearField (A : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (d : ℤ) :
    MovesResidual (linearField A d) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x | a, v⟩ y hy
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 he
      rfl
    · exact absurd hy List.not_mem_nil
  · rintro ⟨x | a, v⟩ h
    · exact absurd rfl h
    · rfl

omit [Fintype ι] in
/-- So do composites. -/
theorem MovesResidual.composeField
    {L : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s}
    {D : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s'}
    (hL : MovesResidual L) (hD : MovesResidual D) : MovesResidual (composeField L D) := by
  refine ⟨fun x y hy => ?_, fun x hx => ?_⟩
  · rw [apply_composeField] at hy
    obtain ⟨z, -, hy⟩ := List.mem_flatMap.1 hy
    exact hD.1 z y hy
  · rw [apply_composeField, hL.2 x hx, List.flatMap_nil]

/-- The homotopy as a linear field. -/
theorem hasMatrix_homotopyMatrix (hc : IsHomotopyTensor W W' M c) :
    HasMatrix (linearField (homotopyMatrix c) 1) (homotopyMatrix c) :=
  hasMatrix_linearField fun _ _ => homotopyMatrix_eq_zero hc

/-- **The derivations by the differential and by the homotopy** anticommute to the derivation that
counts the coordinates of the complement. -/
theorem derivation_homotopyMatrix (hM : IsResidualReduction W W' M) (hc : IsHomotopyTensor W W' M c)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    derivation (residualDifferential W ι) (derivation (linearField (homotopyMatrix c) 1) F) +
      derivation (linearField (homotopyMatrix c) 1) (derivation (residualDifferential W ι) F) =
      derivation (linearField (1 - imageMatrix W W' ι M) 0) F := by
  have hK := hasMatrix_homotopyMatrix hc
  have hQ : MovesResidual (residualDifferential W ι) :=
    (isResidualField_residualDifferential W ι).apply
  rw [derivation_anticommutator odd_one odd_neg_one]
  refine derivation_add_derivation (by norm_num) (by norm_num)
    (hasMatrix_residualDifferential.composeField hK)
    (hK.composeField hasMatrix_residualDifferential) ?_
    (hQ.composeField (movesResidual_linearField _ _))
    ((movesResidual_linearField _ _).composeField hQ) (movesResidual_linearField _ _) hF
  rw [differentialMatrix_homotopyMatrix hc]
  exact hasMatrix_linearField fun y z h => complement_eq_zero (imageMatrix_eq_zero hM) y z
    (by rwa [add_zero] at h)

/-! ### The Laplacian past the exponential of the free action -/

variable {b : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}

theorem twistedLaplacian_smul (a : StateRing)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    twistedLaplacian W b (a • F) = a • twistedLaplacian W b F := by
  simp only [twistedLaplacian, secondOrder_smul, derivation_smul, smul_add, smul_comm a]

/-- The Laplacian keeps formal functionals. -/
theorem twistedLaplacian_mem (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    twistedLaplacian W b F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (secondOrder_mem hF))
    (Submodule.smul_mem _ _ (derivation_mem _ hF))

/-- **Substitutions that commute with the differentials** carry one Laplacian to the other. -/
theorem comap_twistedLaplacian {B : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ}
    (hB : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → B x y = 0)
    (hD : Matrix.of B * differentialMatrix W ι = differentialMatrix W' ι * Matrix.of B)
    {b' : Matrix (Bool × ι × W'.Res) (Bool × ι × W'.Res) ℝ}
    (hb : (Matrix.of B)ᵀ * b' * Matrix.of B = b)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    comap (substitutionMap B) (twistedLaplacian W b F) =
      twistedLaplacian W' b' (comap (substitutionMap B) F) := by
  rw [twistedLaplacian, comap_add, comap_smul, comap_smul, ← hb, ← Matrix.smul_mul,
    ← Matrix.mul_smul, comap_secondOrder hB hF, comap_residualDifferential hB hD hF,
    twistedLaplacian]

/-! ### The homotopy -/

/-- The homotopy of the complement of a reduction on functionals: the derivation by that of the
complement, divided by the number of complementary coordinates. -/
def koszulHomotopy (W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  constantCoefficient ((-1) ^ n * Complex.I) (-1) •
    divideByNumber (imageMatrix W W' ι M) (derivation (linearField (homotopyMatrix c) 1) F)

/-- The image of the pairing of the smaller space. -/
abbrev imageTensor (W W' : ResidualSpace P) (ι : Type) [Fintype ι]
    (M : Bool → W'.Res → W.Res → ℝ) : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  (reductionMatrix W W' ι M)ᵀ * pairingMatrix (ι := ι) n W'.deg * reductionMatrix W W' ι M

/-- The tensor of the image is orthogonal to the homotopy. -/
theorem imageTensor_mul_homotopyMatrix (hc : IsHomotopyTensor W W' M c) :
    imageTensor W W' ι M * homotopyMatrix c = 0 ∧
      (homotopyMatrix c)ᵀ * imageTensor W W' ι M = 0 := by
  have h := reductionMatrix_mul_homotopyMatrix hc
  constructor
  · rw [imageTensor, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have h' := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul, Matrix.transpose_zero] at h'
    rw [imageTensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h', Matrix.zero_mul, Matrix.zero_mul]

/-- **The Laplacian and the derivation by the homotopy** anticommute to a multiple of the derivation
that counts the coordinates of the complement. -/
theorem twistedLaplacian_derivation (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    twistedLaplacian W (imageTensor W W' ι M) (derivation (linearField (homotopyMatrix c) 1) F) +
      derivation (linearField (homotopyMatrix c) 1) (twistedLaplacian W (imageTensor W W' ι M) F) =
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 •
        derivation (linearField (1 - imageMatrix W W' ι M) 0) F := by
  have hK := hasMatrix_homotopyMatrix hc
  have hb : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ -1 →
      ((2⁻¹ : ℝ) • imageTensor W W' ι M) y z = 0 := fun y z h => by
    rw [Matrix.smul_apply, imageTensor, pairingMatrix_image_eq_zero hM y z h, smul_zero]
  have h := secondOrder_derivation odd_one hK hF hb
  rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, (imageTensor_mul_homotopyMatrix hc).1,
    (imageTensor_mul_homotopyMatrix hc).2, smul_zero, Matrix.mul_zero, add_zero] at h
  have h0 : secondOrder (0 : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) F = 0 := by
    funext l
    simp [secondOrder]
  rw [h0, zero_add, show koszulSign StateRing 1 (-1) = -1 by simp [koszulSign], neg_one_smul] at h
  rw [← derivation_homotopyMatrix hM hc hF, twistedLaplacian, twistedLaplacian, h, derivation_add,
    derivation_smul, derivation_smul, smul_add, smul_neg]
  abel

/-- The Laplacian commutes with the substitutions that scale the complement. -/
theorem comap_scaling_twistedLaplacian (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (s : ℝ) :
    comap (substitutionMap (scalingMatrix (imageMatrix W W' ι M) s))
        (twistedLaplacian W (imageTensor W W' ι M) F) =
      twistedLaplacian W (imageTensor W W' ι M)
        (comap (substitutionMap (scalingMatrix (imageMatrix W W' ι M) s)) F) := by
  refine comap_twistedLaplacian (scalingMatrix_eq_zero (imageMatrix_eq_zero hM) s) ?_ ?_ hF
  · show scalingMatrix _ s * _ = _ * scalingMatrix _ s
    simp only [scalingMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      imageMatrix_mul_differentialMatrix hc]
  · have hR : reductionMatrix W W' ι M * scalingMatrix (imageMatrix W W' ι M) s =
        reductionMatrix W W' ι M := by
      rw [scalingMatrix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
        reductionMatrix_mul_imageMatrix hM, sub_self, smul_zero, add_zero]
    have hR' := congrArg Matrix.transpose hR
    rw [Matrix.transpose_mul] at hR'
    show (scalingMatrix _ s)ᵀ * imageTensor W W' ι M * scalingMatrix _ s = _
    rw [imageTensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR',
      Matrix.mul_assoc _ (reductionMatrix W W' ι M), hR]

/-- **The homotopy for the Laplacian:** the restriction to the smaller space, followed by the
pullback along the projection, is homotopic to the identity. -/
theorem twistedLaplacian_koszulHomotopy (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    twistedLaplacian W (imageTensor W W' ι M) (koszulHomotopy W' M c F) +
      koszulHomotopy W' M c (twistedLaplacian W (imageTensor W W' ι M) F) =
      F - comap (substitutionMap (projectionMatrix W W' ι M))
        (comap (substitutionMap (componentMatrix ι M)) F) := by
  have hK : derivation (linearField (homotopyMatrix c) 1) F ∈
    formalFunctionals (W.gaugeData.variables ι) StateRing := derivation_mem _ hF
  have hsign : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [koszulHomotopy, koszulHomotopy, twistedLaplacian_smul,
    (hasCombinations_twistedLaplacian _).divideByNumber_comm (imageMatrix_mul_self hM)
      (imageMatrix_eq_zero hM) (fun s => (comap_scaling_twistedLaplacian hM hc hK s).symm) hK
      (twistedLaplacian_mem hK), ← smul_add, ← divideByNumber_add,
    twistedLaplacian_derivation hM hc hF, divideByNumber_smul, smul_smul,
    divideByNumber_derivation (imageMatrix_mul_self hM) (imageMatrix_eq_zero hM) hF,
    comap_comap_substitutionMap (fun _ _ => reductionMatrix_eq_zero hM)
      (fun _ _ => projectionMatrix_eq_zero hM) hF, constantCoefficient_mul, neg_add_cancel,
    show (-1 : ℂ) ^ n * Complex.I * ((-1) ^ (n + 1) * Complex.I) = 1 by
      linear_combination (-((-1 : ℂ) ^ n * (-1) ^ n)) * Complex.I_mul_I + hsign,
    constantCoefficient_one_zero, one_smul]
  rfl

/-- **The homotopy anticommutes with the boundary operator.** -/
theorem boundaryOperator_koszulHomotopy (hn : n ≠ 0) (V : Interaction n P.M ι)
    (hM : IsResidualReduction W W' M)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hΩ : boundaryOperator V W.gaugeData P.boundaryOrientation F ∈
      formalFunctionals (W.gaugeData.variables ι) StateRing) :
    boundaryOperator V W.gaugeData P.boundaryOrientation (koszulHomotopy W' M c F) =
      -koszulHomotopy W' M c (boundaryOperator V W.gaugeData P.boundaryOrientation F) := by
  have hK : derivation (linearField (homotopyMatrix c) 1) F ∈
    formalFunctionals (W.gaugeData.variables ι) StateRing := derivation_mem _ hF
  have h : boundaryOperator V W.gaugeData P.boundaryOrientation
      (derivation (linearField (homotopyMatrix c) 1) F) =
      (-1 : StateRing) • derivation (linearField (homotopyMatrix c) 1)
        (boundaryOperator V W.gaugeData P.boundaryOrientation F) := funext fun l =>
    (FurtherTheorems.BVBFVGluing.boundaryOperator_odd_derivation P.isClopen_aPart odd_one hF
      (movesResidual_linearField _ _) l).trans (neg_one_mul _).symm
  rw [koszulHomotopy, koszulHomotopy, StateScaling.boundaryOperator_smul,
    (hasCombinations_boundaryOperator P.boundaryOrientation hn P.isClopen_aPart).divideByNumber_comm
      (imageMatrix_mul_self hM) (imageMatrix_eq_zero hM) (fun s => boundaryOperator_comap (W' := W)
        _ V P.boundaryOrientation hn W.propagator _) hK (by
          rw [h]; exact Submodule.smul_mem _ _ (derivation_mem _ hΩ)), h, divideByNumber_smul,
    smul_comm, neg_one_smul]

theorem koszulHomotopy_add (F G : List (W.gaugeData.variables ι).Point → StateRing) :
    koszulHomotopy W' M c (F + G) = koszulHomotopy W' M c F + koszulHomotopy W' M c G := by
  simp only [koszulHomotopy, derivation_add, divideByNumber_add, smul_add]

theorem koszulHomotopy_smul (a : StateRing)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    koszulHomotopy W' M c (a • F) = a • koszulHomotopy W' M c F := by
  simp only [koszulHomotopy, derivation_smul, divideByNumber_smul, smul_comm a]

/-- **The homotopy for the operator of the master equation**, with any multiple of the boundary
operator. -/
theorem master_koszulHomotopy (hn : n ≠ 0) (V : Interaction n P.M ι)
    (hM : IsResidualReduction W W' M) (hc : IsHomotopyTensor W W' M c)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hΩ : boundaryOperator V W.gaugeData P.boundaryOrientation F ∈
      formalFunctionals (W.gaugeData.variables ι) StateRing) (t : StateRing) :
    twistedLaplacian W (imageTensor W W' ι M) (koszulHomotopy W' M c F) +
        t • boundaryOperator V W.gaugeData P.boundaryOrientation (koszulHomotopy W' M c F) +
        koszulHomotopy W' M c (twistedLaplacian W (imageTensor W W' ι M) F +
          t • boundaryOperator V W.gaugeData P.boundaryOrientation F) =
      F - comap (substitutionMap (projectionMatrix W W' ι M))
        (comap (substitutionMap (componentMatrix ι M)) F) := by
  rw [koszulHomotopy_add, koszulHomotopy_smul, boundaryOperator_koszulHomotopy hn V hM hF hΩ,
    ← twistedLaplacian_koszulHomotopy hM hc hF, smul_neg]
  abel

/-! ### The section -/

/-- **The restriction is a left inverse of the pullback along the projection.** -/
theorem comap_componentMatrix_projectionMatrix (hM : IsResidualReduction W W' M)
    {G : List (W'.gaugeData.variables ι).Point → StateRing}
    (hG : G ∈ formalFunctionals (W'.gaugeData.variables ι) StateRing) :
    comap (substitutionMap (componentMatrix ι M))
      (comap (substitutionMap (projectionMatrix W W' ι M)) G) = G := by
  rw [comap_comap_substitutionMap (fun _ _ => projectionMatrix_eq_zero hM)
    (fun _ _ => reductionMatrix_eq_zero hM) hG]
  exact (congrArg (fun B : Matrix _ _ ℝ => comap (substitutionMap B) G)
    (reductionMatrix_mul_projectionMatrix hM)).trans (comap_substitutionMap_one hG)

/-- The restriction carries the Laplacian of the image to that of the smaller space. -/
theorem comap_componentMatrix_twistedLaplacian (hM : IsResidualReduction W W' M)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    comap (substitutionMap (componentMatrix ι M)) (twistedLaplacian W (imageTensor W W' ι M) F) =
      twistedLaplacian W' (pairingMatrix (ι := ι) n W'.deg)
        (comap (substitutionMap (componentMatrix ι M)) F) :=
  comap_twistedLaplacian (fun _ _ => reductionMatrix_eq_zero hM)
    (componentMatrix_mul_differentialMatrix hM)
    rfl hF

/-- The pullback carries the Laplacian of the smaller space to that of the image. -/
theorem comap_projectionMatrix_twistedLaplacian (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c) {G : List (W'.gaugeData.variables ι).Point → StateRing}
    (hG : G ∈ formalFunctionals (W'.gaugeData.variables ι) StateRing) :
    comap (substitutionMap (projectionMatrix W W' ι M))
        (twistedLaplacian W' (pairingMatrix (ι := ι) n W'.deg) G) =
      twistedLaplacian W (imageTensor W W' ι M)
        (comap (substitutionMap (projectionMatrix W W' ι M)) G) := by
  refine comap_twistedLaplacian (fun _ _ => projectionMatrix_eq_zero hM)
    (projectionMatrix_mul_differentialMatrix hM hc) ?_ hG
  have h := reductionMatrix_mul_projectionMatrix (ι := ι) hM
  have h' := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h'
  show (projectionMatrix W W' ι M)ᵀ * imageTensor W W' ι M * projectionMatrix W W' ι M = _
  rw [imageTensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h',
    Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

/-! ### Properties of the homotopy -/

/-- **The homotopy keeps the functionals with boundedly many residual fields.** -/
theorem koszulHomotopy_mem_boundedFunctionals (hM : IsResidualReduction W W' M)
    (hF : F ∈ boundedFunctionals W ι) : koszulHomotopy W' M c F ∈ boundedFunctionals W ι :=
  Submodule.smul_mem _ _ (divideByNumber_mem_boundedFunctionals (imageMatrix_mul_self hM)
    (imageMatrix_eq_zero hM) (MovesResidual.derivation_mem (movesResidual_linearField _ _) hF))

/-- **The homotopy has degree minus one.** -/
theorem hasDegree_koszulHomotopy {d : ℤ} (hF : HasDegree d F) :
    HasDegree (d - 1) (koszulHomotopy W' M c F) :=
  (hasDegree_divideByNumber (hasDegree_derivation _ hF)).smul _

end QuantisationTheory.BVBFV
