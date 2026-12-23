import Canon.NumberTheory.Automorphic.ArithmeticSubgroup
import Canon.AlgebraicGeometry.HodgeStructure.MumfordTate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination

open MvPolynomial IsDedekindDomain Module.Free TensorProduct

set_option quotPrecheck false in
local notation "Ẑ" => ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ

noncomputable section

namespace Matrix.GeneralLinearGroup.AlgebraicSubgroup

/-- `GL_n`: no equations. -/
def generalLinear (n : ℕ) : AlgebraicSubgroup n where
  equations := ∅
  one_mem := by intro A _ _; simp [zeroLocus]
  mul_mem := by intro A _ _ g h _ _; simp [zeroLocus]
  inv_mem := by intro A _ _ g _; simp [zeroLocus]

/-- The equations `X_{ij} = δ_{ij}` of the trivial group. -/
def trivialEquations (n : ℕ) : Set (MvPolynomial (Fin n × Fin n) ℚ) :=
  Set.range fun ij : Fin n × Fin n => X ij - C ((1 : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2)

theorem mem_zeroLocus_trivial {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin n) A} :
    g ∈ zeroLocus (trivialEquations n) A ↔ g = 1 := by
  have h1 : ∀ i j : Fin n, algebraMap ℚ A ((1 : Matrix (Fin n) (Fin n) ℚ) i j) =
      (1 : Matrix (Fin n) (Fin n) A) i j := by
    intro i j; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  simp only [zeroLocus, trivialEquations, Set.mem_ofPred_eq, Set.forall_mem_range, Prod.forall,
    map_sub, aeval_X, aeval_C, sub_eq_zero, h1, Matrix.GeneralLinearGroup.ext_iff, Units.val_one]

/-- The trivial group `{1} ⊆ GL_n`. -/
def trivialGroup (n : ℕ) : AlgebraicSubgroup n where
  equations := trivialEquations n
  one_mem := by intro A _ _; exact mem_zeroLocus_trivial.2 rfl
  mul_mem := by
    intro A _ _ g h hg hh
    rw [mem_zeroLocus_trivial] at hg hh ⊢; rw [hg, hh, one_mul]
  inv_mem := by
    intro A _ _ g hg
    rw [mem_zeroLocus_trivial] at hg ⊢; rw [hg, inv_one]

theorem mem_points_trivial {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin n) A} :
    g ∈ (trivialGroup n).points A ↔ g = 1 :=
  mem_zeroLocus_trivial

/-- The equation `det X - 1` of `SL_n`. -/
def detEquation (n : ℕ) : MvPolynomial (Fin n × Fin n) ℚ :=
  (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) ℚ)).det - 1

theorem mem_zeroLocus_det {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin n) A} :
    g ∈ zeroLocus {detEquation n} A ↔ (g : Matrix (Fin n) (Fin n) A).det = 1 := by
  have h : (aeval fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) A) ij.1 ij.2).mapMatrix
      (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) ℚ)) = g := by
    ext i j; simp
  simp only [zeroLocus, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, detEquation, map_sub,
    map_one, sub_eq_zero, AlgHom.map_det, h]

/-- `SL_n = {det = 1} ⊆ GL_n`. -/
def specialLinear (n : ℕ) : AlgebraicSubgroup n where
  equations := {detEquation n}
  one_mem := by intro A _ _; rw [mem_zeroLocus_det, Units.val_one, Matrix.det_one]
  mul_mem := by
    intro A _ _ g h hg hh
    rw [mem_zeroLocus_det] at hg hh ⊢; rw [Units.val_mul, Matrix.det_mul, hg, hh, one_mul]
  inv_mem := by
    intro A _ _ g hg
    rw [mem_zeroLocus_det] at hg ⊢
    have := congrArg Matrix.det (congrArg Units.val (mul_inv_cancel g))
    rwa [Units.val_mul, Matrix.det_mul, hg, one_mul, Units.val_one, Matrix.det_one] at this

theorem mem_points_specialLinear {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]
    {g : GL (Fin n) A} :
    g ∈ (specialLinear n).points A ↔ (g : Matrix (Fin n) (Fin n) A).det = 1 :=
  mem_zeroLocus_det

theorem mem_zeroLocus_borel {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin 2) A} :
    g ∈ zeroLocus {X (1, 0)} A ↔ (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := by
  simp only [zeroLocus, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, aeval_X]

/-- The upper triangular Borel subgroup `B = {X₁₀ = 0} ⊆ GL_2`. -/
def borel : AlgebraicSubgroup 2 where
  equations := {X (1, 0)}
  one_mem := by intro A _ _; rw [mem_zeroLocus_borel]; simp
  mul_mem := by
    intro A _ _ g h hg hh
    rw [mem_zeroLocus_borel] at hg hh ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem := by
    intro A _ _ g hg
    rw [mem_zeroLocus_borel] at hg ⊢
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [hg]

/-- The equations of `SO(2)`. -/
def so2Equations : Set (MvPolynomial (Fin 2 × Fin 2) ℚ) :=
  {X (0, 0) - X (1, 1), X (0, 1) + X (1, 0), X (0, 0) ^ 2 + X (1, 0) ^ 2 - 1}

theorem mem_zeroLocus_so2 {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin 2) A} :
    g ∈ zeroLocus so2Equations A ↔
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 - (g : Matrix (Fin 2) (Fin 2) A) 1 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 1 + (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) A) 1 0 ^ 2 - 1 = 0 := by
  simp only [zeroLocus, so2Equations, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_sub, map_add, map_pow, map_one, aeval_X]

/-- `SO(2) ⊆ GL_2`, the rotations. -/
def so2 : AlgebraicSubgroup 2 where
  equations := so2Equations
  one_mem := by intro A _ _; rw [mem_zeroLocus_so2]; simp
  mul_mem := by
    intro A _ _ g h hg hh
    rw [mem_zeroLocus_so2] at hg hh ⊢
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨h1, h2, h3⟩ := hh
    have e1 : (g : Matrix (Fin 2) (Fin 2) A) 1 1 = (g : Matrix (Fin 2) (Fin 2) A) 0 0 :=
      (sub_eq_zero.1 g1).symm
    have e2 : (g : Matrix (Fin 2) (Fin 2) A) 0 1 = -(g : Matrix (Fin 2) (Fin 2) A) 1 0 :=
      eq_neg_of_add_eq_zero_left g2
    have f1 : (h : Matrix (Fin 2) (Fin 2) A) 1 1 = (h : Matrix (Fin 2) (Fin 2) A) 0 0 :=
      (sub_eq_zero.1 h1).symm
    have f2 : (h : Matrix (Fin 2) (Fin 2) A) 0 1 = -(h : Matrix (Fin 2) (Fin 2) A) 1 0 :=
      eq_neg_of_add_eq_zero_left h2
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e1, e2, f1, f2]
    refine ⟨by ring, by ring, ?_⟩
    linear_combination ((h : Matrix (Fin 2) (Fin 2) A) 0 0 ^ 2 +
      (h : Matrix (Fin 2) (Fin 2) A) 1 0 ^ 2) * g3 + h3
  inv_mem := by
    intro A _ _ g hg
    rw [mem_zeroLocus_so2] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    have hdet : (g : Matrix (Fin 2) (Fin 2) A).det = 1 := by
      rw [Matrix.det_fin_two]
      linear_combination h3 - (g : Matrix (Fin 2) (Fin 2) A) 0 0 * h1 -
        (g : Matrix (Fin 2) (Fin 2) A) 1 0 * h2
    rw [Matrix.coe_units_inv, Matrix.inv_def, hdet, Ring.inverse_one, one_smul,
      Matrix.adjugate_fin_two]
    change (g : Matrix (Fin 2) (Fin 2) A) 1 1 - (g : Matrix (Fin 2) (Fin 2) A) 0 0 = 0 ∧
      -(g : Matrix (Fin 2) (Fin 2) A) 0 1 + -(g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 1 1 ^ 2 + (-(g : Matrix (Fin 2) (Fin 2) A) 1 0) ^ 2 - 1 = 0
    refine ⟨by linear_combination -h1, by linear_combination -h2, ?_⟩
    linear_combination h3 - ((g : Matrix (Fin 2) (Fin 2) A) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) A) 1 1) * h1

theorem mem_points_so2 {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin 2) A} :
    g ∈ so2.points A ↔
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 - (g : Matrix (Fin 2) (Fin 2) A) 1 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 1 + (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) A) 1 0 ^ 2 - 1 = 0 :=
  mem_zeroLocus_so2

/-- The rotation `[[a, -b], [b, a]]` for `a² + b² = 1`, with inverse `[[a, b], [-b, a]]`. -/
def rotation {A : Type} [CommRing A] (a b : A) (h : a ^ 2 + b ^ 2 = 1) : GL (Fin 2) A :=
  ⟨!![a, -b; b, a], !![a, b; -b, a], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h⟩

theorem rotation_mem {A : Type} [CommRing A] [Algebra ℚ A] (a b : A) (h : a ^ 2 + b ^ 2 = 1) :
    rotation a b h ∈ so2.points A := by
  rw [mem_points_so2]
  refine ⟨?_, ?_, ?_⟩ <;> simp [rotation]
  linear_combination h

/-- The unit circle `{(a, b) | a² + b² = 1}`. -/
def unitCircle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

theorem isCompact_unitCircle : IsCompact unitCircle := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)).subset fun p hp => ?_
  have hp : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
  exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.1]⟩,
    ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.1]⟩⟩

theorem continuous_rotation_unitCircle :
    Continuous fun p : unitCircle => rotation p.1.1 p.1.2 p.2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp [rotation] <;> fun_prop

/-- Points are functorial along `ℚ`-algebra maps. -/
theorem map_mem_points {n : ℕ} (G : AlgebraicSubgroup n) {A B : Type} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) {g : GL (Fin n) A} :
    g ∈ G.points A → Matrix.GeneralLinearGroup.map (φ : A →+* B) g ∈ G.points B := by
  intro hg f hf
  have e : (aeval fun ij : Fin n × Fin n =>
      ((Matrix.GeneralLinearGroup.map (φ : A →+* B) g : GL (Fin n) B) :
        Matrix (Fin n) (Fin n) B) ij.1 ij.2) =
      φ.comp (aeval fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) A) ij.1 ij.2) := by
    rw [comp_aeval]; rfl
  change aeval _ f = 0
  rw [e, AlgHom.comp_apply, hg f hf, map_zero]

/-- Points are reflected along injective `ℚ`-algebra maps. -/
theorem mem_points_of_map_mem {n : ℕ} (G : AlgebraicSubgroup n) {A B : Type} [CommRing A]
    [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (hφ : Function.Injective φ)
    {g : GL (Fin n) A} :
    Matrix.GeneralLinearGroup.map (φ : A →+* B) g ∈ G.points B → g ∈ G.points A := by
  intro hg f hf
  have e : (aeval fun ij : Fin n × Fin n =>
      ((Matrix.GeneralLinearGroup.map (φ : A →+* B) g : GL (Fin n) B) :
        Matrix (Fin n) (Fin n) B) ij.1 ij.2) =
      φ.comp (aeval fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) A) ij.1 ij.2) := by
    rw [comp_aeval]; rfl
  have h := hg f hf
  change aeval _ f = 0 at h
  rw [e, AlgHom.comp_apply] at h
  exact hφ (h.trans (map_zero φ).symm)

/-- The source's example: `SL₂ = {det = 1} ⊆ GL_2` over `ℚ` with its standard
embedding (Milne, *Introduction to Shimura varieties*, p. 42; Clay Math. Proc. 4, §4, p. 295). -/
def slTwo : AlgebraicSubgroup 2 :=
  specialLinear 2

/-- For `G = SL₂` with its standard embedding, `Γ(N)` is the classical `Γ(N) ⊆ SL₂(ℤ)`
(Mathlib's `CongruenceSubgroup.Gamma N`), for every `N` (`Γ(0) = {1}` on both sides). -/
theorem principalCongruenceSubgroup_specialLinear_two (N : ℕ) :
    (specialLinear 2).principalCongruenceSubgroup N =
      (CongruenceSubgroup.Gamma N).map (Matrix.SpecialLinearGroup.toGL.comp
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ))) := by
  ext g
  simp only [principalCongruenceSubgroup, Subgroup.mem_inf,
    Matrix.GeneralLinearGroup.principalCongruenceSubgroup, Subgroup.mem_map, MonoidHom.mem_ker,
    MonoidHom.coe_comp, Function.comp_apply, mem_points_specialLinear]
  constructor
  · rintro ⟨hdet, u, hu, rfl⟩
    have hq : (Int.castRingHom ℚ) (u : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [RingHom.map_det]; exact hdet
    have hu1 : (u : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simpa using hq
    refine ⟨⟨u, hu1⟩, ?_, ?_⟩
    · refine CongruenceSubgroup.Gamma_mem'.2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
      have := congrArg (fun x : GL (Fin 2) (ZMod N) => (x : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) hu
      simp [Matrix.GeneralLinearGroup.map_apply] at this
      exact this
    · exact Matrix.GeneralLinearGroup.ext fun i j => rfl
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨(Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ).2,
      Matrix.SpecialLinearGroup.toGL γ, ?_, ?_⟩
    · refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) (ZMod N) =>
        (x : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) (CongruenceSubgroup.Gamma_mem'.1 hγ)
      simpa [Matrix.GeneralLinearGroup.map_apply] using this
    · exact Matrix.GeneralLinearGroup.ext fun i j => rfl

/-- Degenerate level `N = 1`: `Γ(1) = G(ℚ) ∩ GL_n(ℤ) = G(ℤ)`. -/
theorem principalCongruenceSubgroup_one {n : ℕ} (G : AlgebraicSubgroup n) :
    G.principalCongruenceSubgroup 1 = G.points ℚ ⊓ integralSubgroup n := by
  have hker : (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod 1))).ker = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [MonoidHom.mem_ker]
    exact Units.ext (Matrix.ext fun i j => Subsingleton.elim _ _)
  rw [principalCongruenceSubgroup, Matrix.GeneralLinearGroup.principalCongruenceSubgroup, hker,
    ← MonoidHom.range_eq_map, Matrix.GeneralLinearGroup.integralSubgroup]

/-- The embedding is read with `X_{ij}` the `(i, j)` entry: `[[1, 1], [0, 1]] ∈ B(ℚ)` for the upper
triangular Borel `B = {X₁₀ = 0}`. -/
theorem upperRightHom_one_mem_borel : upperRightHom (1 : ℚ) ∈ borel.points ℚ :=
  mem_zeroLocus_borel.2 (by simp)

section Agreement

variable {n : ℕ}

/-- The standard basis `1 ⊗ eᵢ` of `A ⊗ ℚⁿ`. -/
abbrev stdBasisTensor (n : ℕ) (A : Type) [CommRing A] [Algebra ℚ A] :
    Module.Basis (Fin n) A (A ⊗[ℚ] (Fin n → ℚ)) :=
  Algebra.TensorProduct.basis A (Pi.basisFun ℚ (Fin n))

/-- `GL_n(A) ≃ GL(A ⊗ ℚⁿ)`: a matrix acts in the basis `1 ⊗ eᵢ`. -/
def glEquiv (n : ℕ) (A : Type) [CommRing A] [Algebra ℚ A] :
    GL (Fin n) A ≃* LinearMap.GeneralLinearGroup A (A ⊗[ℚ] (Fin n → ℚ)) :=
  Units.mapEquiv (Matrix.toLinAlgEquiv (stdBasisTensor n A)).toMulEquiv

/-- The `(i, j)` standard-basis entry `(P X Q)ᵢⱼ` as a polynomial in the entries `X` in the chosen
basis, `P`, `Q` the change-of-basis matrices. -/
def stdEntry (n : ℕ) (ij : Fin n × Fin n) :
    MvPolynomial (ChooseBasisIndex ℚ (Fin n → ℚ) × ChooseBasisIndex ℚ (Fin n → ℚ)) ℚ :=
  ∑ l, (∑ m, C (LinearMap.toMatrix (chooseBasis ℚ (Fin n → ℚ)) (Pi.basisFun ℚ (Fin n))
      LinearMap.id ij.1 m) * X (m, l)) *
    C (LinearMap.toMatrix (Pi.basisFun ℚ (Fin n)) (chooseBasis ℚ (Fin n → ℚ)) LinearMap.id l ij.2)

theorem aeval_coord_stdEntry (A : Type) [CommRing A] [Algebra ℚ A]
    (h : LinearMap.GeneralLinearGroup A (A ⊗[ℚ] (Fin n → ℚ))) (ij : Fin n × Fin n) :
    aeval (LinearMap.GeneralLinearGroup.coord A h) (stdEntry n ij) =
      LinearMap.toMatrix (stdBasisTensor n A) (stdBasisTensor n A)
        (h : Module.End A (A ⊗[ℚ] (Fin n → ℚ))) ij.1 ij.2 := by
  have e : (h : Module.End A (A ⊗[ℚ] (Fin n → ℚ))) =
      ((LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)).baseChange A ∘ₗ
        (h : Module.End A (A ⊗[ℚ] (Fin n → ℚ)))) ∘ₗ
          (LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)).baseChange A := by
    rw [LinearMap.baseChange_id, LinearMap.id_comp, LinearMap.comp_id]
  conv_rhs => rw [e]
  rw [LinearMap.toMatrix_comp (v₂ := Algebra.TensorProduct.basis A (chooseBasis ℚ (Fin n → ℚ))),
    LinearMap.toMatrix_comp (v₂ := Algebra.TensorProduct.basis A (chooseBasis ℚ (Fin n → ℚ))),
    LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange]
  simp only [Matrix.mul_apply, Matrix.map_apply, stdEntry, map_sum, map_mul, aeval_C, aeval_X,
    LinearMap.GeneralLinearGroup.coord, LinearMap.toMatrix_apply]

theorem glEquiv_toMatrix (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin n) A) :
    LinearMap.toMatrix (stdBasisTensor n A) (stdBasisTensor n A)
      ((glEquiv n A g : LinearMap.GeneralLinearGroup A _) : Module.End A _) = g := by
  change LinearMap.toMatrix _ _ (Matrix.toLin _ _ (g : Matrix (Fin n) (Fin n) A)) = _
  exact LinearMap.toMatrix_toLin _ _ _

theorem mem_zeroLocus_bind₁_stdEntry (S : Set (MvPolynomial (Fin n × Fin n) ℚ)) (A : Type)
    [CommRing A] [Algebra ℚ A] (h : LinearMap.GeneralLinearGroup A (A ⊗[ℚ] (Fin n → ℚ))) :
    h ∈ LinearMap.GeneralLinearGroup.zeroLocus (Fin n → ℚ) (bind₁ (stdEntry n) '' S) A ↔
      (glEquiv n A).symm h ∈ zeroLocus S A := by
  have hc : (fun ij => aeval (LinearMap.GeneralLinearGroup.coord A h) (stdEntry n ij)) =
      fun ij => (((glEquiv n A).symm h : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) ij.1 ij.2 := by
    funext ij
    rw [aeval_coord_stdEntry, ← glEquiv_toMatrix A ((glEquiv n A).symm h),
      MulEquiv.apply_symm_apply]
  simp only [LinearMap.GeneralLinearGroup.zeroLocus, zeroLocus, Set.mem_ofPred_eq,
    Set.forall_mem_image, aeval_bind₁, hc]

/-- `G ⊆ GL_n` as an algebraic subgroup of `GL(ℚⁿ)` in the sense of
`Canon.AlgebraicGeometry.HodgeStructure.MumfordTate`: its equations with the standard-basis
entries substituted by their expressions `P X Q` in the entries in the chosen basis. -/
def toLinearAlgebraicSubgroup (G : AlgebraicSubgroup n) :
    LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ (Fin n → ℚ) where
  equations := bind₁ (stdEntry n) '' G.equations
  one_mem A _ _ := (mem_zeroLocus_bind₁_stdEntry _ A _).2 (by rw [map_one]; exact G.one_mem A)
  mul_mem A _ _ _ _ hg hh := (mem_zeroLocus_bind₁_stdEntry _ A _).2 (by
    rw [map_mul]
    exact G.mul_mem A ((mem_zeroLocus_bind₁_stdEntry _ A _).1 hg)
      ((mem_zeroLocus_bind₁_stdEntry _ A _).1 hh))
  inv_mem A _ _ _ hg := (mem_zeroLocus_bind₁_stdEntry _ A _).2 (by
    rw [map_inv]; exact G.inv_mem A ((mem_zeroLocus_bind₁_stdEntry _ A _).1 hg))

/-- Agreement: the `A`-points of `G` and of `G.toLinearAlgebraicSubgroup` correspond under
`GL_n(A) ≃ GL(A ⊗ ℚⁿ)`. -/
theorem glEquiv_mem_points_toLinearAlgebraicSubgroup_iff (G : AlgebraicSubgroup n) (A : Type)
    [CommRing A] [Algebra ℚ A] (g : GL (Fin n) A) :
    glEquiv n A g ∈ G.toLinearAlgebraicSubgroup.points A ↔ g ∈ G.points A :=
  (mem_zeroLocus_bind₁_stdEntry _ A _).trans (by rw [MulEquiv.symm_apply_apply]; rfl)

/-- The entry `(Q X P)ₘₗ` in the chosen basis as a polynomial in the standard-basis entries. -/
def basisEntry (n : ℕ)
    (ml : ChooseBasisIndex ℚ (Fin n → ℚ) × ChooseBasisIndex ℚ (Fin n → ℚ)) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ j, (∑ i, C (LinearMap.toMatrix (Pi.basisFun ℚ (Fin n)) (chooseBasis ℚ (Fin n → ℚ))
      LinearMap.id ml.1 i) * X (i, j)) *
    C (LinearMap.toMatrix (chooseBasis ℚ (Fin n → ℚ)) (Pi.basisFun ℚ (Fin n)) LinearMap.id j ml.2)

theorem aeval_basisEntry (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin n) A)
    (ml : ChooseBasisIndex ℚ (Fin n → ℚ) × ChooseBasisIndex ℚ (Fin n → ℚ)) :
    aeval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) A) ij.1 ij.2) (basisEntry n ml) =
      LinearMap.GeneralLinearGroup.coord A (glEquiv n A g) ml := by
  have e : ((glEquiv n A g : LinearMap.GeneralLinearGroup A _) : Module.End A _) =
      ((LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)).baseChange A ∘ₗ
        ((glEquiv n A g : LinearMap.GeneralLinearGroup A _) : Module.End A _)) ∘ₗ
          (LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)).baseChange A := by
    rw [LinearMap.baseChange_id, LinearMap.id_comp, LinearMap.comp_id]
  rw [LinearMap.GeneralLinearGroup.coord, ← LinearMap.toMatrix_apply, e,
    LinearMap.toMatrix_comp (v₂ := stdBasisTensor n A),
    LinearMap.toMatrix_comp (v₂ := stdBasisTensor n A),
    LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange, glEquiv_toMatrix]
  simp only [Matrix.mul_apply, Matrix.map_apply, basisEntry, map_sum, map_mul, aeval_C, aeval_X]

/-- An algebraic subgroup `H ⊆ GL(ℚⁿ)` of `Canon.AlgebraicGeometry.HodgeStructure.MumfordTate` as
an `AlgebraicSubgroup n`: its equations with the entries in the chosen basis substituted by
`Q X P`. -/
def ofLinearAlgebraicSubgroup (H : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ (Fin n → ℚ)) :
    AlgebraicSubgroup n :=
  have key : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin n) A),
      g ∈ zeroLocus (bind₁ (basisEntry n) '' H.equations) A ↔ glEquiv n A g ∈ H.points A := by
    intro A _ _ g
    have hc : (fun ml => aeval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) A) ij.1 ij.2)
        (basisEntry n ml)) = LinearMap.GeneralLinearGroup.coord A (glEquiv n A g) :=
      funext (aeval_basisEntry A g)
    simp only [zeroLocus, Set.mem_ofPred_eq, Set.forall_mem_image, aeval_bind₁, hc]
    rfl
  { equations := bind₁ (basisEntry n) '' H.equations
    one_mem := fun A _ _ => (key A 1).2 (by rw [map_one]; exact (H.points A).one_mem)
    mul_mem := fun A _ _ _ _ hg hh => (key A _).2 (by
      rw [map_mul]; exact (H.points A).mul_mem ((key A _).1 hg) ((key A _).1 hh))
    inv_mem := fun A _ _ _ hg => (key A _).2 (by
      rw [map_inv]; exact (H.points A).inv_mem ((key A _).1 hg)) }

/-- Agreement, converse direction: the `A`-points of `H` and of `ofLinearAlgebraicSubgroup H`
correspond under `GL_n(A) ≃ GL(A ⊗ ℚⁿ)`. -/
theorem mem_points_ofLinearAlgebraicSubgroup_iff
    (H : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ (Fin n → ℚ)) (A : Type) [CommRing A]
    [Algebra ℚ A] (g : GL (Fin n) A) :
    g ∈ (ofLinearAlgebraicSubgroup H).points A ↔ glEquiv n A g ∈ H.points A := by
  have hc : (fun ml => aeval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) A) ij.1 ij.2)
      (basisEntry n ml)) = LinearMap.GeneralLinearGroup.coord A (glEquiv n A g) :=
    funext (aeval_basisEntry A g)
  change g ∈ zeroLocus (bind₁ (basisEntry n) '' H.equations) A ↔ _
  simp only [zeroLocus, Set.mem_ofPred_eq, Set.forall_mem_image, aeval_bind₁, hc]
  rfl

/-- The two carriers have the same groups of points: for every `A`, `G` and
`ofLinearAlgebraicSubgroup (toLinearAlgebraicSubgroup G)` have the same `A`-points. -/
theorem points_ofLinearAlgebraicSubgroup_toLinearAlgebraicSubgroup (G : AlgebraicSubgroup n)
    (A : Type) [CommRing A] [Algebra ℚ A] :
    (ofLinearAlgebraicSubgroup G.toLinearAlgebraicSubgroup).points A = G.points A := by
  ext g
  rw [mem_points_ofLinearAlgebraicSubgroup_iff, glEquiv_mem_points_toLinearAlgebraicSubgroup_iff]

/-- Agreement (row 3): `AlgebraicSubgroup n` and `LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ
(Fin n → ℚ)` describe the same algebraic subgroups of `GL_n`: `toLinearAlgebraicSubgroup` and
`ofLinearAlgebraicSubgroup` transport the equations along the change of basis, the `A`-points
correspond under `GL_n(A) ≃ GL(A ⊗ ℚⁿ)` (`glEquiv`), and both round trips keep the points. -/
theorem algebraicSubgroup_agreement (A : Type) [CommRing A] [Algebra ℚ A] :
    (∀ (G : AlgebraicSubgroup n) (g : GL (Fin n) A),
      glEquiv n A g ∈ G.toLinearAlgebraicSubgroup.points A ↔ g ∈ G.points A) ∧
    (∀ (H : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ (Fin n → ℚ)) (g : GL (Fin n) A),
      g ∈ (ofLinearAlgebraicSubgroup H).points A ↔ glEquiv n A g ∈ H.points A) ∧
    (∀ G : AlgebraicSubgroup n,
      (ofLinearAlgebraicSubgroup G.toLinearAlgebraicSubgroup).points A = G.points A) ∧
    (∀ H : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ (Fin n → ℚ),
      (ofLinearAlgebraicSubgroup H).toLinearAlgebraicSubgroup.points A = H.points A) := by
  refine ⟨fun G g => glEquiv_mem_points_toLinearAlgebraicSubgroup_iff G A g,
    fun H g => mem_points_ofLinearAlgebraicSubgroup_iff H A g,
    fun G => points_ofLinearAlgebraicSubgroup_toLinearAlgebraicSubgroup G A, fun H => ?_⟩
  ext h
  rw [← MulEquiv.apply_symm_apply (glEquiv n A) h,
    glEquiv_mem_points_toLinearAlgebraicSubgroup_iff, mem_points_ofLinearAlgebraicSubgroup_iff]

end Agreement

/-- Degenerate case: the trivial group is of compact type and of noncompact type. -/
theorem trivialGroup_isCompactType_and_isNoncompactType (n : ℕ) :
    (trivialGroup n).IsCompactType ∧ (trivialGroup n).IsNoncompactType := by
  refine ⟨((Set.finite_singleton 1).subset fun g hg => mem_points_trivial.1 hg).isCompact, ?_⟩
  intro H hle _ hinf _
  exact hinf ((Set.finite_singleton 1).subset fun g hg => mem_points_trivial.1 (hle ℂ hg))

/-- `SL₂` is not of compact type, since `SL₂(ℝ) ∋ diag(t, t⁻¹)` is unbounded. -/
theorem not_isCompactType_specialLinear_two : ¬ (specialLinear 2).IsCompactType := by
  intro hK
  have hφ : Continuous fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
    Units.continuous_val.matrix_elem 0 0
  obtain ⟨M, hM⟩ := (hK.image hφ).bddAbove
  have ht : (max M 0 + 1 : ℝ) ≠ 0 := ne_of_gt (by linarith [le_max_right M 0])
  let x : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨!![max M 0 + 1, 0; 0, (max M 0 + 1)⁻¹], by simp [Matrix.det_fin_two_of, ht]⟩
  have hx : Matrix.SpecialLinearGroup.toGL x ∈ (specialLinear 2).points ℝ :=
    mem_points_specialLinear.2 x.2
  have h := hM ⟨_, hx, rfl⟩
  change max M 0 + 1 ≤ M at h
  linarith [le_max_left M 0]

/-- `SO(2)` (`SO(2)(ℝ)` the circle) is of compact type. -/
theorem isCompactType_so2 : so2.IsCompactType := by
  have hset : (so2.points ℝ : Set (GL (Fin 2) ℝ)) =
      Set.range fun p : unitCircle => rotation p.1.1 p.1.2 p.2 := by
    ext g
    constructor
    · intro hg
      obtain ⟨h1, h2, h3⟩ := mem_points_so2.1 hg
      refine ⟨⟨((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0),
        (by linear_combination h3 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 = 1)⟩, ?_⟩
      refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [rotation] <;>
        first | linear_combination h2 | linear_combination -h2 | linear_combination h1
    · rintro ⟨p, rfl⟩
      exact rotation_mem _ _ _
  have : CompactSpace unitCircle := isCompact_iff_compactSpace.1 isCompact_unitCircle
  rw [IsCompactType, hset]
  exact isCompact_range continuous_rotation_unitCircle

/-- Non-instance: `SO(2)` is not of noncompact type (it is a normal subgroup of itself of
positive dimension whose real points are compact). -/
theorem not_isNoncompactType_so2 : ¬ so2.IsNoncompactType := by
  intro h
  have hinj : Set.InjOn (fun θ : ℝ => rotation (Real.cos θ : ℂ) (Real.sin θ : ℂ)
      (by exact_mod_cast Real.cos_sq_add_sin_sq θ)) (Set.Icc 0 Real.pi) := by
    intro x hx y hy hxy
    have := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hxy
    simp [rotation] at this
    exact Real.injOn_cos hx hy (by exact_mod_cast this)
  have hinf : (so2.points ℂ : Set (GL (Fin 2) ℂ)).Infinite := by
    refine (Set.Infinite.image hinj (Set.Icc_infinite Real.pi_pos)).mono ?_
    rintro _ ⟨θ, -, rfl⟩
    exact rotation_mem _ _ _
  refine h so2 (by intro A _ _; exact le_rfl) ?_ hinf isCompactType_so2
  intro A _ _ g hg k hk
  exact (so2.points A).mul_mem ((so2.points A).mul_mem hg hk) ((so2.points A).inv_mem hg)

/-- A nonzero real scalar in `GL₁(ℝ)`. -/
def gl1Unit (t : ℝ) (ht : t ≠ 0) : GL (Fin 1) ℝ :=
  ⟨!![t], !![t⁻¹], by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ht],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ht]⟩

/-- `GL₁ = 𝔾_m` is of noncompact type. A normal `H` with `H(ℂ)` infinite
has equations vanishing on infinitely many `x ∈ ℂ`, hence identically, so `H(ℝ) = ℝˣ` is not
compact; the finite `μ₂` (compact real points) does not count. -/
theorem isNoncompactType_generalLinear_one : (generalLinear 1).IsNoncompactType := by
  intro H _ _ hinf hcpt
  let φ : MvPolynomial (Fin 1 × Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ := aeval fun _ => Polynomial.X
  have hev : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin 1) A)
      (f : MvPolynomial (Fin 1 × Fin 1) ℚ),
      aeval (fun ij : Fin 1 × Fin 1 => (g : Matrix (Fin 1) (Fin 1) A) ij.1 ij.2) f
        = Polynomial.aeval ((g : Matrix (Fin 1) (Fin 1) A) 0 0) (φ f) := by
    intro A _ _ g f
    have e : (aeval fun ij : Fin 1 × Fin 1 => (g : Matrix (Fin 1) (Fin 1) A) ij.1 ij.2) =
        (Polynomial.aeval ((g : Matrix (Fin 1) (Fin 1) A) 0 0)).comp φ := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      fin_cases i; fin_cases j; simp [φ]
    rw [e]; rfl
  have hzero : ∀ f ∈ H.equations, φ f = 0 := by
    intro f hf
    apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [Polynomial.map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Set.InjOn (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
        (H.points ℂ) := by
      intro a _ b _ hab
      ext i j
      fin_cases i; fin_cases j; exact hab
    refine Set.Infinite.mono ?_ (hinf.image hinj)
    rintro _ ⟨g, hg, rfl⟩
    have h0 := hg f hf
    change aeval _ f = 0 at h0
    rw [hev] at h0
    change Polynomial.eval _ _ = 0
    rw [Polynomial.eval_map_algebraMap]
    exact h0
  have hall : ∀ g : GL (Fin 1) ℝ, g ∈ H.points ℝ := by
    intro g f hf
    rw [hev, hzero f hf, map_zero]
  have hc : Continuous fun g : GL (Fin 1) ℝ => (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    Units.continuous_val.matrix_elem 0 0
  obtain ⟨b, hb⟩ := (hcpt.image hc).bddAbove
  have hpos : |b| + 1 ≠ 0 := by positivity
  have := hb (Set.mem_image_of_mem _ (hall (gl1Unit (|b| + 1) hpos)))
  have hb1 : |b| + 1 ≤ b := by simpa [gl1Unit] using this
  linarith [le_abs_self b]

/-- Degenerate level `m = 0`: `K_0 = {1}` (congruence modulo `0` is equality). -/
theorem adelicPrincipalCongruenceSubgroup_zero {n : ℕ} (G : AlgebraicSubgroup n) :
    G.adelicPrincipalCongruenceSubgroup 0 = ⊥ := by
  have hinj : Function.Injective (Ideal.Quotient.mk (Ideal.span {((0 : ℕ) : Ẑ)})) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker]; simp
  have hker : (Matrix.GeneralLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (Ideal.span {((0 : ℕ) : Ẑ)}))).ker = ⊥ := by
    rw [MonoidHom.ker_eq_bot_iff]
    intro a b hab
    refine Matrix.GeneralLinearGroup.ext fun i j => hinj ?_
    have := congrArg (fun x : GL (Fin n) (Ẑ ⧸ Ideal.span {((0 : ℕ) : Ẑ)}) =>
      (x : Matrix (Fin n) (Fin n) (Ẑ ⧸ Ideal.span {((0 : ℕ) : Ẑ)})) i j) hab
    simpa only [Matrix.GeneralLinearGroup.map_apply] using this
  rw [adelicPrincipalCongruenceSubgroup, hker, Subgroup.map_bot, inf_bot_eq]

/-- Degenerate level `m = 1`: `K_1 = G(𝔸_f) ∩ GL_n(Ẑ)`. -/
theorem adelicPrincipalCongruenceSubgroup_one {n : ℕ} (G : AlgebraicSubgroup n) :
    G.adelicPrincipalCongruenceSubgroup 1 = G.points (FiniteAdeleRing ℤ ℚ) ⊓
      (Matrix.GeneralLinearGroup.map (n := Fin n)
        (FiniteAdeleRing.structureRingHom ℤ ℚ)).range := by
  have hQ : Ideal.span {((1 : ℕ) : Ẑ)} = ⊤ := by rw [Nat.cast_one, Ideal.span_singleton_one]
  have : Subsingleton (Ẑ ⧸ Ideal.span {((1 : ℕ) : Ẑ)}) := Ideal.Quotient.subsingleton_iff.2 hQ
  have hker : (Matrix.GeneralLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (Ideal.span {((1 : ℕ) : Ẑ)}))).ker = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [MonoidHom.mem_ker]
    exact Units.ext (Matrix.ext fun i j => Subsingleton.elim _ _)
  rw [adelicPrincipalCongruenceSubgroup, hker, ← MonoidHom.range_eq_map]

/-- `Γ(N)` has finite index in `GL_n(ℤ)`, `N ≥ 1`. -/
theorem relIndex_principalCongruenceSubgroup_ne_zero {n N : ℕ} (hN : 0 < N) :
    (Matrix.GeneralLinearGroup.principalCongruenceSubgroup n N).relIndex
      (integralSubgroup n) ≠ 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  set f := Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℚ)
  set ρ := Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod N))
  have hf : Function.Injective f := fun a b hab => Units.ext (Matrix.ext fun i j =>
    Int.cast_injective (congrArg (fun x : GL (Fin n) ℚ => x i j) hab))
  have hZ : integralSubgroup n = Subgroup.map f ⊤ := MonoidHom.range_eq_map f
  have hP : Matrix.GeneralLinearGroup.principalCongruenceSubgroup n N =
      Subgroup.map f ρ.ker := rfl
  rw [hZ, hP, Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_top_right,
    Subgroup.index_ker]
  have : Finite (GL (Fin n) (ZMod N)) :=
    Finite.of_injective (fun u : GL (Fin n) (ZMod N) => (u : Matrix (Fin n) (Fin n) (ZMod N)))
      fun _ _ h => Units.ext h
  exact Nat.card_pos.ne'

/-- `Γ(N)` is commensurable with `G(ℤ) = G(ℚ) ∩ GL_n(ℤ)`, `N ≥ 1`. -/
theorem commensurable_principalCongruenceSubgroup {n : ℕ} (G : AlgebraicSubgroup n) {N : ℕ}
    (hN : 0 < N) :
    (G.principalCongruenceSubgroup N).Commensurable (G.points ℚ ⊓ integralSubgroup n) := by
  refine ⟨?_, ?_⟩
  · change (G.points ℚ ⊓ Matrix.GeneralLinearGroup.principalCongruenceSubgroup n N).relIndex
      (G.points ℚ ⊓ integralSubgroup n) ≠ 0
    rw [inf_comm (G.points ℚ), inf_comm (G.points ℚ)]
    exact Subgroup.relIndex_inter_ne_zero (relIndex_principalCongruenceSubgroup_ne_zero hN) _
  · change (G.points ℚ ⊓ integralSubgroup n).relIndex
      (G.points ℚ ⊓ Matrix.GeneralLinearGroup.principalCongruenceSubgroup n N) ≠ 0
    have hle : Matrix.GeneralLinearGroup.principalCongruenceSubgroup n N ≤ integralSubgroup n :=
      Subgroup.map_le_range _ _
    rw [Subgroup.relIndex_eq_one.mpr (inf_le_inf_left _ hle)]
    exact one_ne_zero

/-- Characterisation (Deligne 1.7): `Γ` is a congruence subgroup iff it is arithmetic and contains
some `Γ(N)`, `N ≥ 1`. -/
theorem isCongruenceSubgroup_iff {n : ℕ} (G : AlgebraicSubgroup n)
    (Γ : Subgroup (GL (Fin n) ℚ)) :
    G.IsCongruenceSubgroup Γ ↔ IsArithmeticSubgroup (G.points ℚ) Γ ∧
      ∃ N : ℕ, 0 < N ∧ G.principalCongruenceSubgroup N ≤ Γ := by
  constructor
  · rintro ⟨hle, N, hN, hsub, hidx⟩
    have hsub' : G.principalCongruenceSubgroup N ≤ Γ := hsub
    have h1 : Γ.Commensurable (G.principalCongruenceSubgroup N) :=
      ⟨by rw [Subgroup.relIndex_eq_one.mpr hsub']; exact one_ne_zero, hidx⟩
    exact ⟨⟨hle, h1.trans (commensurable_principalCongruenceSubgroup G hN)⟩, N, hN, hsub⟩
  · rintro ⟨⟨hle, hcomm⟩, N, hN, hsub⟩
    exact ⟨hle, N, hN, hsub,
      ((commensurable_principalCongruenceSubgroup G hN).trans hcomm.symm).1⟩

/-- `Γ(N)` is a congruence subgroup for every `N ≥ 1`. -/
theorem isCongruenceSubgroup_principalCongruenceSubgroup {n : ℕ} (G : AlgebraicSubgroup n)
    {N : ℕ} (hN : 0 < N) : G.IsCongruenceSubgroup (G.principalCongruenceSubgroup N) :=
  ⟨inf_le_left, N, hN, le_rfl, by
    change (G.principalCongruenceSubgroup N).relIndex (G.principalCongruenceSubgroup N) ≠ 0
    rw [Subgroup.relIndex_self]; exact one_ne_zero⟩

/-- `G(ℤ) = G(ℚ) ∩ GL_n(ℤ)` is a congruence subgroup (it contains `Γ(1)`). -/
theorem isCongruenceSubgroup_integralPoints {n : ℕ} (G : AlgebraicSubgroup n) :
    G.IsCongruenceSubgroup (G.points ℚ ⊓ integralSubgroup n) :=
  (isCongruenceSubgroup_iff G _).2 ⟨⟨inf_le_left, Subgroup.Commensurable.refl _⟩, 1, one_pos,
    inf_le_inf_left _ (Subgroup.map_le_range _ _)⟩

/-- Non-instance: a congruence subgroup lies in `G(ℚ)`; `GL₁(ℚ)` is not one for the trivial
group (it contains `Γ(N) = {1}` but `-1 ∉ G(ℚ)`). -/
theorem not_isCongruenceSubgroup_top_trivialGroup :
    ¬ (trivialGroup 1).IsCongruenceSubgroup ⊤ := by
  rintro ⟨hle, -⟩
  have h := mem_points_trivial.1 (hle (Subgroup.mem_top (-1 : GL (Fin 1) ℚ)))
  have h00 := congrArg (fun x : GL (Fin 1) ℚ => (x : Matrix (Fin 1) (Fin 1) ℚ) 0 0) h
  norm_num at h00

/-- Agreement (row 3) with Mathlib's `CongruenceSubgroup.IsCongruenceSubgroup` on the overlap
`G = SL₂`: `Γ ≤ SL₂(ℤ)` is a congruence subgroup of `SL₂(ℚ)` (through `SL₂(ℤ) ↪ GL₂(ℚ)`) iff it
contains some `Γ(N)`, `N ≠ 0`. -/
theorem isCongruenceSubgroup_specialLinear_two_map_iff
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    (specialLinear 2).IsCongruenceSubgroup (Γ.map (Matrix.SpecialLinearGroup.toGL.comp
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)))) ↔
      CongruenceSubgroup.IsCongruenceSubgroup Γ := by
  set φ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) ℚ :=
    Matrix.SpecialLinearGroup.toGL.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ))
  have hφ : Function.Injective φ := fun a b hab => Subtype.ext (Matrix.ext fun i j =>
    Int.cast_injective (congrArg (fun x : GL (Fin 2) ℚ => (x : Matrix (Fin 2) (Fin 2) ℚ) i j) hab))
  have hΓN (N : ℕ) : (specialLinear 2).points ℚ ⊓
      Matrix.GeneralLinearGroup.principalCongruenceSubgroup 2 N =
      (CongruenceSubgroup.Gamma N).map φ :=
    principalCongruenceSubgroup_specialLinear_two N
  constructor
  · rintro ⟨-, N, hN, hsub, -⟩
    rw [hΓN] at hsub
    exact ⟨N, hN.ne', (Subgroup.map_le_map_iff_of_injective hφ).1 hsub⟩
  · rintro ⟨N, hN, hsub⟩
    have : NeZero N := ⟨hN⟩
    refine ⟨?_, N, Nat.pos_of_ne_zero hN, ?_, ?_⟩
    · rintro _ ⟨γ, -, rfl⟩
      exact mem_points_specialLinear.2 (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ).2
    · rw [hΓN]; exact Subgroup.map_mono hsub
    · rw [hΓN, Subgroup.relIndex_map_map_of_injective _ _ hφ]
      have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := CongruenceSubgroup.Gamma N) (K := Γ)
      exact Subgroup.relIndex_ne_zero

/-- Degenerate case: the trivial group has the congruence subgroup property. -/
theorem hasCongruenceSubgroupProperty_trivialGroup (n : ℕ) :
    (trivialGroup n).HasCongruenceSubgroupProperty := by
  intro Γ hΓ
  refine (isCongruenceSubgroup_iff _ Γ).2 ⟨hΓ, 1, one_pos, fun g hg => ?_⟩
  rw [mem_points_trivial.1 (Subgroup.mem_inf.1 hg).1]
  exact Γ.one_mem

/-- `Γ(3) = {1}` in `GL₁(ℚ)`: `GL₁(ℤ) = {±1}` and `-1 ≢ 1 mod 3`. -/
theorem generalLinear_one_principalCongruenceSubgroup_three :
    Matrix.GeneralLinearGroup.principalCongruenceSubgroup 1 3 = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨u, hu, rfl⟩
  rw [Subgroup.mem_bot]
  have hu0 : (((u : Matrix (Fin 1) (Fin 1) ℤ) 0 0 : ℤ) : ZMod 3) = 1 := by
    have := congrArg (fun x : GL (Fin 1) (ZMod 3) => (x : Matrix (Fin 1) (Fin 1) (ZMod 3)) 0 0)
      (MonoidHom.mem_ker.1 hu)
    simpa [Matrix.GeneralLinearGroup.map_apply] using this
  have hunit : (u : Matrix (Fin 1) (Fin 1) ℤ) 0 0 * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 1 := by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ => M 0 0) u.mul_inv
    simpa [Matrix.mul_apply] using this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with h | h
  · refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.GeneralLinearGroup.map_apply, h]
    simp
  · rw [h] at hu0
    exact absurd hu0 (by decide)

/-- Test case: `GL₁ = 𝔾_m` has the congruence subgroup property, since all its arithmetic
subgroups contain `Γ(3) = {1}`. -/
theorem hasCongruenceSubgroupProperty_generalLinear_one :
    (generalLinear 1).HasCongruenceSubgroupProperty := by
  intro Γ hΓ
  refine (isCongruenceSubgroup_iff _ Γ).2 ⟨hΓ, 3, by norm_num, fun g hg => ?_⟩
  have h3 := (Subgroup.mem_inf.1 hg).2
  rw [generalLinear_one_principalCongruenceSubgroup_three, Subgroup.mem_bot] at h3
  rw [h3]
  exact Γ.one_mem

/-- A rational number whose image in `𝔸_f` lies in `Ẑ` is an integer. -/
theorem exists_intCast_eq_of_structureRingHom_eq (z : Ẑ) (q : ℚ)
    (h : FiniteAdeleRing.structureRingHom ℤ ℚ z = algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) :
    ∃ m : ℤ, (m : ℚ) = q := by
  obtain ⟨m, hm⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ℤ) ℚ q fun v => by
    have hv := congrArg (fun a : FiniteAdeleRing ℤ ℚ => a v) h
    simp only [FiniteAdeleRing.algebraMap_apply] at hv
    have hz : Valued.v ((FiniteAdeleRing.structureRingHom ℤ ℚ z) v) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).1 (z v).2
    rwa [hv, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hz
  exact ⟨m, by rw [← hm, eq_intCast]⟩

/-- The place `2` of `ℚ`. -/
def placeTwo : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two, by simp⟩

instance : Nontrivial (FiniteAdeleRing ℤ ℚ) :=
  ⟨⟨0, 1, fun h => zero_ne_one (α := placeTwo.adicCompletion ℚ)
    (congrArg (fun a : FiniteAdeleRing ℤ ℚ => a placeTwo) h)⟩⟩

/-- An integer whose image in `Ẑ` lies in `NẐ`, `N ≥ 1`, is divisible by `N`. -/
theorem dvd_of_structureRingHom_eq {N : ℕ} (hN : 0 < N) (z : Ẑ) (m : ℤ)
    (h : FiniteAdeleRing.structureRingHom ℤ ℚ z = (m : FiniteAdeleRing ℤ ℚ))
    (hz : z ∈ Ideal.span {(N : Ẑ)}) : (N : ℤ) ∣ m := by
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hu : IsUnit (N : FiniteAdeleRing ℤ ℚ) := by
    simpa using (isUnit_iff_ne_zero.2 hN').map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
  have hw : FiniteAdeleRing.structureRingHom ℤ ℚ w =
      algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((m : ℚ) / N) := by
    refine (hu.mul_left_inj).1 ?_
    rw [map_mul, map_natCast] at h
    rw [h, ← map_natCast (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)), ← map_mul, div_mul_cancel₀ _ hN',
      map_intCast]
  obtain ⟨t, ht⟩ := exists_intCast_eq_of_structureRingHom_eq w _ hw
  refine ⟨t, ?_⟩
  have : (m : ℚ) = N * t := by rw [ht, mul_div_cancel₀ _ hN']
  exact_mod_cast this

theorem map_eq_one_iff {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map f u = 1 ↔
      ∀ i j, f ((u : Matrix (Fin n) (Fin n) R) i j) = f ((1 : Matrix (Fin n) (Fin n) R) i j) := by
  have h1 : ∀ i j, (1 : Matrix (Fin n) (Fin n) S) i j = f ((1 : Matrix (Fin n) (Fin n) R) i j) := by
    intro i j; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  simp only [Matrix.GeneralLinearGroup.ext_iff, Matrix.GeneralLinearGroup.map_apply,
    Units.val_one, h1]

/-- Deligne 1.7: `Γ(N) = G(ℚ) ∩ K_N` under the diagonal `G(ℚ) → G(𝔸_f)`, `N ≥ 1`. -/
theorem principalCongruenceSubgroup_eq_comap_adelicPrincipalCongruenceSubgroup {n : ℕ}
    (G : AlgebraicSubgroup n) {N : ℕ} (hN : 0 < N) :
    G.principalCongruenceSubgroup N =
      (G.adelicPrincipalCongruenceSubgroup N).comap
        (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))) := by
  have hδ : ∀ i j : Fin n, ((1 : Matrix (Fin n) (Fin n) Ẑ) i j) =
      (((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : Ẑ) := by
    intro i j; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hZ : ∀ a b : ℤ, Int.castRingHom (ZMod N) a = Int.castRingHom (ZMod N) b ↔
      (N : ℤ) ∣ a - b := by
    intro a b
    rw [eq_intCast, eq_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  ext g
  simp only [principalCongruenceSubgroup, adelicPrincipalCongruenceSubgroup, Subgroup.mem_inf,
    Subgroup.mem_comap, Matrix.GeneralLinearGroup.principalCongruenceSubgroup, Subgroup.mem_map,
    MonoidHom.mem_ker, map_eq_one_iff, hZ, Ideal.Quotient.eq]
  constructor
  · rintro ⟨hG, u, hu, rfl⟩
    refine ⟨map_mem_points G (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)) hG,
      Matrix.GeneralLinearGroup.map (Int.castRingHom Ẑ) u, fun i j => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hu i j
      rw [Matrix.GeneralLinearGroup.map_apply, hδ, eq_intCast, ← Int.cast_sub, ht, Int.cast_mul,
        Int.cast_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      simp only [Matrix.GeneralLinearGroup.map_apply, eq_intCast, map_intCast]
  · rintro ⟨hG, k, hk, hkg⟩
    have hent : ∀ (k : GL (Fin n) Ẑ) (g : GL (Fin n) ℚ),
        Matrix.GeneralLinearGroup.map (FiniteAdeleRing.structureRingHom ℤ ℚ) k =
          Matrix.GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) g →
          ∀ i j, ∃ m : ℤ, (m : ℚ) = (g : Matrix (Fin n) (Fin n) ℚ) i j := by
      intro k g h i j
      refine exists_intCast_eq_of_structureRingHom_eq ((k : Matrix (Fin n) (Fin n) Ẑ) i j) _ ?_
      have := congrArg
        (fun x : GL (Fin n) (FiniteAdeleRing ℤ ℚ) =>
        (x : Matrix (Fin n) (Fin n) (FiniteAdeleRing ℤ ℚ)) i j) h
      simpa only [Matrix.GeneralLinearGroup.map_apply] using this
    choose M hM using hent k g hkg
    choose M' hM' using hent k⁻¹ g⁻¹ (by rw [map_inv, map_inv, hkg])
    have hMg : (Int.castRingHom ℚ).mapMatrix (Matrix.of M) = (g : Matrix (Fin n) (Fin n) ℚ) :=
      Matrix.ext fun i j => hM i j
    have hMg' : (Int.castRingHom ℚ).mapMatrix (Matrix.of M') = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ) :=
      Matrix.ext fun i j => hM' i j
    have hcast : Function.Injective ((Int.castRingHom ℚ).mapMatrix :
        Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ) :=
      fun a b hab => Matrix.ext fun i j => Int.cast_injective (congrArg (· i j) hab)
    have h1 : Matrix.of M * Matrix.of M' = 1 :=
      hcast (by rw [map_mul, map_one, hMg, hMg', Units.mul_inv])
    have h2 : Matrix.of M' * Matrix.of M = 1 :=
      hcast (by rw [map_mul, map_one, hMg, hMg', Units.inv_mul])
    refine ⟨mem_points_of_map_mem G (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ))
      (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)).injective hG, ⟨Matrix.of M, Matrix.of M', h1, h2⟩,
      fun i j => ?_, Matrix.GeneralLinearGroup.ext fun i j => hM i j⟩
    refine dvd_of_structureRingHom_eq hN
      ((k : Matrix (Fin n) (Fin n) Ẑ) i j - (1 : Matrix (Fin n) (Fin n) Ẑ) i j) _ ?_ (hk i j)
    have := congrArg
      (fun x : GL (Fin n) (FiniteAdeleRing ℤ ℚ) =>
        (x : Matrix (Fin n) (Fin n) (FiniteAdeleRing ℤ ℚ)) i j) hkg
    simp only [Matrix.GeneralLinearGroup.map_apply] at this
    rw [map_sub, this, hδ, map_intCast, ← hM i j, map_intCast, Int.cast_sub]
    rfl

/-- Level `m ≥ 2`, for `GL₁`: `-1 ∈ K_2` and `-1 ∉ K_3` (`-1 ≡ 1 mod 2`, `-1 ≢ 1 mod 3`). -/
theorem neg_one_mem_adelicPrincipalCongruenceSubgroup_two_not_three :
    (-1 : GL (Fin 1) (FiniteAdeleRing ℤ ℚ)) ∈
        (generalLinear 1).adelicPrincipalCongruenceSubgroup 2 ∧
      (-1 : GL (Fin 1) (FiniteAdeleRing ℤ ℚ)) ∉
        (generalLinear 1).adelicPrincipalCongruenceSubgroup 3 := by
  have hneg : Matrix.GeneralLinearGroup.map (n := Fin 1) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
      (-1) = -1 := by
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    simp [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply]
  have hmem : ∀ N : ℕ, 0 < N → ((-1 : GL (Fin 1) (FiniteAdeleRing ℤ ℚ)) ∈
      (generalLinear 1).adelicPrincipalCongruenceSubgroup N ↔
        (-1 : GL (Fin 1) ℚ) ∈ (generalLinear 1).principalCongruenceSubgroup N) := by
    intro N hN
    rw [principalCongruenceSubgroup_eq_comap_adelicPrincipalCongruenceSubgroup _ hN,
      Subgroup.mem_comap, hneg]
  refine ⟨(hmem 2 two_pos).2 ⟨fun f hf => absurd hf (Set.notMem_empty f), -1, ?_, ?_⟩,
    fun h => ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker]
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [Matrix.GeneralLinearGroup.map_apply]
  · refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    simp [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply]
  · have h3 := (Subgroup.mem_inf.1 ((hmem 3 (by norm_num)).1 h)).2
    rw [generalLinear_one_principalCongruenceSubgroup_three, Subgroup.mem_bot] at h3
    have h00 := congrArg (fun x : GL (Fin 1) ℚ => (x : Matrix (Fin 1) (Fin 1) ℚ) 0 0) h3
    norm_num at h00

end Matrix.GeneralLinearGroup.AlgebraicSubgroup
