import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Distinction
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Norm.Defs

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
open scoped RestrictedProduct

noncomputable section

namespace DistinctionSanity

/-- `𝔾_m = GL_1` as an algebraic subgroup of itself (no equations). -/
def gm : Matrix.GeneralLinearGroup.AlgebraicSubgroup 1 where
  equations := ∅
  one_mem := by
    intros; simp only [Matrix.GeneralLinearGroup.zeroLocus, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.ofPred_true, Set.mem_univ]
  mul_mem := by
    intros; simp only [Matrix.GeneralLinearGroup.zeroLocus, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.ofPred_true, Set.mem_univ]
  inv_mem := by
    intros; simp only [Matrix.GeneralLinearGroup.zeroLocus, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.ofPred_true, Set.mem_univ]

/-- The `1 × 1` matrix `(w)` of a unit `w`. -/
def glOneOf {R : Type*} [CommRing R] (w : Rˣ) : GL (Fin 1) R :=
  Units.map (Matrix.scalar (Fin 1) : R →+* Matrix (Fin 1) (Fin 1) R).toMonoidHom w

/-- The component at `v` of a finite idèle, as a unit of `ℚ_v`. -/
def unitAt (u : (FiniteAdeleRing ℤ ℚ)ˣ) (v : HeightOneSpectrum ℤ) : (v.adicCompletion ℚ)ˣ :=
  ⟨(u : FiniteAdeleRing ℤ ℚ) v, (↑u⁻¹ : FiniteAdeleRing ℤ ℚ) v,
    congrArg (fun a : FiniteAdeleRing ℤ ℚ => a v) u.mul_inv,
    congrArg (fun a : FiniteAdeleRing ℤ ℚ => a v) u.inv_mul⟩

/-- The absolute value `ℚ^× → ℝ_{>0}`. -/
def ratAbs : ℚˣ →* {x : ℝ // 0 < x} where
  toFun a := ⟨|((a : ℚ) : ℝ)|, abs_pos.2 (Rat.cast_ne_zero.2 a.ne_zero)⟩
  map_one' := Subtype.ext (by simp [Positive.val_one])
  map_mul' a b := Subtype.ext (by simp [Positive.val_mul, abs_mul])

/-- The quasi-character `a ↦ a` of `ℚ^×`. -/
def ratChar : ℚˣ →* ℂˣ := Units.map (Rat.castHom ℂ).toMonoidHom

/-- The nontrivial character `a ↦ a` of `ℤ^× = {±1}`. -/
def intChar : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

/-- The evaluation `𝔸_f → ℚ_v` at a finite prime `v`. -/
def evalAt (v : HeightOneSpectrum ℤ) : FiniteAdeleRing ℤ ℚ →+* v.adicCompletion ℚ :=
  RestrictedProduct.evalRingHom (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ) v

instance : DiscreteMeasurableSpace ℤˣ :=
  ⟨fun s => MeasurableSpace.measurableSet_comap.2
    ⟨Units.val '' s, trivial, Units.val_injective.preimage_image s⟩⟩

instance : DiscreteMeasurableSpace ℚˣ :=
  ⟨fun s => MeasurableSpace.measurableSet_comap.2
    ⟨Units.val '' s, trivial, Units.val_injective.preimage_image s⟩⟩

theorem glOne_val_mul_inv {R : Type*} [CommRing R] (u : GL (Fin 1) R) :
    u.val 0 0 * u.inv 0 0 = 1 := by
  have h := congrFun (congrFun u.val_inv 0) 0
  rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h

theorem glOne_inv_mul_val {R : Type*} [CommRing R] (u : GL (Fin 1) R) :
    u.inv 0 0 * u.val 0 0 = 1 := by
  have h := congrFun (congrFun u.inv_val 0) 0
  rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h

theorem glOne_mul_apply {R : Type*} [CommRing R] (a b : GL (Fin 1) R) :
    (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem glOneOf_val {R : Type*} [CommRing R] (w : Rˣ) (i j : Fin 1) : (glOneOf w).val i j = w := by
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  show Matrix.scalar (Fin 1) (w : R) 0 0 = w
  simp

theorem glOneOf_inv {R : Type*} [CommRing R] (w : Rˣ) (i j : Fin 1) :
    (glOneOf w).inv i j = ↑w⁻¹ := by
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  show Matrix.scalar (Fin 1) ((w⁻¹ : Rˣ) : R) 0 0 = ↑w⁻¹
  simp

theorem det_glOneOf {R : Type*} [CommRing R] (w : Rˣ) :
    Matrix.GeneralLinearGroup.det (glOneOf w) = w := by
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  show Matrix.det (Matrix.scalar (Fin 1) (w : R)) = w
  rw [Matrix.det_fin_one]
  simp

theorem gm_mem_points (R : Type) [CommRing R] [Algebra ℚ R] (g : GL (Fin 1) R) :
    g ∈ gm.points R := by
  intro f hf
  exact absurd hf (Set.notMem_empty f)

theorem map_mem_points {n : ℕ} (G : Matrix.GeneralLinearGroup.AlgebraicSubgroup n)
    {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (f : A →+* B)
    {g : GL (Fin n) A} (hg : g ∈ G.points A) :
    Matrix.GeneralLinearGroup.map f g ∈ G.points B := by
  intro p hp
  have h := congrArg f.toRatAlgHom (hg p hp)
  rwa [MvPolynomial.comp_aeval_apply, map_zero] at h

theorem matrix_ext_evalAt {n : ℕ} {P Q : Matrix (Fin n) (Fin n) (FiniteAdeleRing ℤ ℚ)}
    (h : ∀ v, P.map (evalAt v) = Q.map (evalAt v)) : P = Q :=
  Matrix.ext fun i j => FiniteAdeleRing.ext ℚ fun v => congrFun (congrFun (h v) i) j

/-- `𝔾_m(𝔸_f) = 𝔸_f^×`; the finite adèlic points of `GL_1` are the finite idèles, as
groups, by `g ↦ (g_v)_v` (the matrix entry at each prime). -/
theorem gm_finiteAdelicPoints_mulEquiv_units :
    ∃ e : gm.FiniteAdelicPoints ≃* (FiniteAdeleRing ℤ ℚ)ˣ,
      ∀ g v, (e g : FiniteAdeleRing ℤ ℚ) v = (g v).1.val 0 0 := by
  refine ⟨
    { toFun := fun g =>
        ⟨RestrictedProduct.mk (fun v => (g v).1.val 0 0) (g.2.mono fun v hv => (hv 0 0).1),
         RestrictedProduct.mk (fun v => (g v).1.inv 0 0) (g.2.mono fun v hv => (hv 0 0).2),
         FiniteAdeleRing.ext ℚ fun v => by
           show (g v).1.val 0 0 * (g v).1.inv 0 0 = 1
           exact glOne_val_mul_inv _,
         FiniteAdeleRing.ext ℚ fun v => by
           show (g v).1.inv 0 0 * (g v).1.val 0 0 = 1
           exact glOne_inv_mul_val _⟩
      invFun := fun u =>
        RestrictedProduct.mk (fun v => ⟨glOneOf (unitAt u v), gm_mem_points _ _⟩)
          (((u : FiniteAdeleRing ℤ ℚ).2.and (↑u⁻¹ : FiniteAdeleRing ℤ ℚ).2).mono
            fun v hv i j => ⟨by rw [glOneOf_val]; exact hv.1, by rw [glOneOf_inv]; exact hv.2⟩)
      left_inv := fun g => RestrictedProduct.ext (h := fun v => Subtype.ext <| Units.ext <|
        Matrix.ext fun i j => by
          obtain rfl := Subsingleton.elim i 0
          obtain rfl := Subsingleton.elim j 0
          exact glOneOf_val _ 0 0)
      right_inv := fun u => Units.ext <| FiniteAdeleRing.ext ℚ fun v => glOneOf_val _ 0 0
      map_mul' := fun g h => Units.ext <| FiniteAdeleRing.ext ℚ fun v =>
        glOne_mul_apply (g v).1 (h v).1 }, fun g v => rfl⟩

/-- Characterisation, easiest instance: `𝔾_m(ℤ_v) = ℤ_v^×`; the `1 × 1` matrix `(u)` is an
integral point at `v` exactly when `u` is a unit of `ℤ_v`. -/
theorem gm_integralPoints_iff (v : HeightOneSpectrum ℤ) (u : (v.adicCompletion ℚ)ˣ) :
    (⟨glOneOf u, gm_mem_points _ _⟩ : gm.points (v.adicCompletion ℚ)) ∈ gm.integralPoints v ↔
      u ∈ (Submonoid.ofClass (v.adicCompletionIntegers ℚ)).units := by
  rw [Submonoid.mem_units_iff]
  constructor
  · intro h
    have h1 := (h 0 0).1
    have h2 := (h 0 0).2
    rw [glOneOf_val] at h1
    rw [glOneOf_inv] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ i j
    exact ⟨by rw [glOneOf_val]; exact h1, by rw [glOneOf_inv]; exact h2⟩

/-- The component at `v` of a point of `G(𝔸_f) ⊆ GL_n(𝔸_f)`, a point of `G(ℚ_v)`. -/
def pointsAt {n : ℕ} (G : Matrix.GeneralLinearGroup.AlgebraicSubgroup n)
    (v : HeightOneSpectrum ℤ) : G.points (FiniteAdeleRing ℤ ℚ) →* G.points (v.adicCompletion ℚ) :=
  ((Matrix.GeneralLinearGroup.map (evalAt v)).comp (G.points _).subtype).codRestrict _
    fun g => map_mem_points G _ g.2

/-- `G.points 𝔸_f → G.FiniteAdelicPoints`, `g ↦ (g_v)_v`: a matrix over `𝔸_f` has entries, and
the entries of its inverse, in `ℤ_v` for almost all `v`. -/
def toFiniteAdelicPoints {n : ℕ} (G : Matrix.GeneralLinearGroup.AlgebraicSubgroup n) :
    G.points (FiniteAdeleRing ℤ ℚ) →* G.FiniteAdelicPoints where
  toFun g := RestrictedProduct.mk (fun v => pointsAt G v g)
    ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      (g.1.val i j).2.and (g.1.inv i j).2).mono fun _ hv i j => hv i j)
  map_one' := RestrictedProduct.ext (h := fun v => map_one (pointsAt G v))
  map_mul' g h := RestrictedProduct.ext (h := fun v => map_mul (pointsAt G v) g h)

/-- Agreement (characterisation 1): for every `G ↪ GL_n`, the restricted product `G(𝔸_f)` is the
group `G.points 𝔸_f ⊆ GL_n(𝔸_f)` the library uses elsewhere, by the isomorphism whose matrix has
`v`-component `g_v` (entry by entry). -/
theorem finiteAdelicPoints_mulEquiv_points {n : ℕ}
    (G : Matrix.GeneralLinearGroup.AlgebraicSubgroup n) :
    ∃ e : G.FiniteAdelicPoints ≃* G.points (FiniteAdeleRing ℤ ℚ),
      ∀ g v i j, ((e g : GL (Fin n) (FiniteAdeleRing ℤ ℚ)) i j : FiniteAdeleRing ℤ ℚ) v =
        (g v).1.val i j := by
  have hbij : Function.Bijective (toFiniteAdelicPoints G) := by
    constructor
    · intro g h hgh
      refine Subtype.ext <| Units.ext <| matrix_ext_evalAt fun v => ?_
      exact congrArg (fun x : G.FiniteAdelicPoints => (x v).1.val) hgh
    · intro x
      let M : Matrix (Fin n) (Fin n) (FiniteAdeleRing ℤ ℚ) := fun i j =>
        RestrictedProduct.mk (fun v => (x v).1.val i j) (x.2.mono fun _ hv => (hv i j).1)
      let N : Matrix (Fin n) (Fin n) (FiniteAdeleRing ℤ ℚ) := fun i j =>
        RestrictedProduct.mk (fun v => (x v).1.inv i j) (x.2.mono fun _ hv => (hv i j).2)
      have hM v : M.map (evalAt v) = (x v).1.val := rfl
      have hN v : N.map (evalAt v) = (x v).1.inv := rfl
      let U : GL (Fin n) (FiniteAdeleRing ℤ ℚ) :=
        ⟨M, N, matrix_ext_evalAt fun v => by
          rw [Matrix.map_mul, hM, hN, Matrix.map_one _ (map_zero _) (map_one _)]
          exact (x v).1.val_inv,
          matrix_ext_evalAt fun v => by
          rw [Matrix.map_mul, hM, hN, Matrix.map_one _ (map_zero _) (map_one _)]
          exact (x v).1.inv_val⟩
      have hU : U ∈ G.points (FiniteAdeleRing ℤ ℚ) := by
        intro p hp
        refine FiniteAdeleRing.ext ℚ fun v => ?_
        have h := MvPolynomial.comp_aeval_apply (R := ℚ)
          (fun ij : Fin n × Fin n => M ij.1 ij.2) (evalAt v).toRatAlgHom p
        exact h.trans ((x v).2 p hp)
      exact ⟨⟨U, hU⟩, RestrictedProduct.ext (h := fun v => Subtype.ext <| Units.ext rfl)⟩
  refine ⟨(MulEquiv.ofBijective _ hbij).symm, fun g v i j => ?_⟩
  exact congrArg (fun x : G.FiniteAdelicPoints => (x v).1.val i j)
    ((MulEquiv.ofBijective _ hbij).apply_symm_apply g)

/-- Degenerate case `n = 0`: `GL_0` is trivial, so `G(𝔸_f)` is the trivial group. -/
theorem finiteAdelicPoints_subsingleton_zero (G : Matrix.GeneralLinearGroup.AlgebraicSubgroup 0) :
    Subsingleton G.FiniteAdelicPoints :=
  ⟨fun _ _ => RestrictedProduct.ext (h := fun _ => Subtype.ext (Subsingleton.elim _ _))⟩

/-- For `ℂ/ℝ` with the basis `1, i`, the torus embedding sends `i` to the rotation
`!![0, -1; 1, 0]` (column `j` is the coordinate vector of `i · b j`). -/
theorem ellipticTorusEmbedding_I :
    (Algebra.ellipticTorusEmbedding Complex.basisOneI (Units.mk0 Complex.I Complex.I_ne_zero) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.ellipticTorusEmbedding, Algebra.leftMulMatrix_eq_repr_mul]

/-- Characterisation: the determinant of the image of `γ` is the norm `N_{E/F}(γ) = γγ̄`. -/
theorem det_ellipticTorusEmbedding {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b : Module.Basis (Fin 2) F E) (γ : Eˣ) :
    (Algebra.ellipticTorusEmbedding b γ : Matrix (Fin 2) (Fin 2) F).det = Algebra.norm F (γ : E) :=
  (Algebra.norm_eq_matrix_det b γ).symm

/-- Degenerate case, the base field: `c ∈ F^× ⊆ E^×` goes to the scalar matrix `c · 1`. -/
theorem ellipticTorusEmbedding_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b : Module.Basis (Fin 2) F E) (c : Fˣ) :
    (Algebra.ellipticTorusEmbedding b (Units.map (algebraMap F E).toMonoidHom c) :
      Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) (c : F) :=
  (Algebra.leftMulMatrix b).commutes (c : F)

/-- Agreement: the embedding is `Units.map` of Mathlib's left-multiplication matrix
`Algebra.leftMulMatrix b`. -/
theorem ellipticTorusEmbedding_eq_unitsMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b : Module.Basis (Fin 2) F E) :
    Algebra.ellipticTorusEmbedding b = Units.map (Algebra.leftMulMatrix b).toMonoidHom :=
  rfl

/-- `|−2|^2 = 4` for `a ↦ |a|^s` on `ℚ^×`. -/
theorem absPowCharacter_ratAbs_neg_two :
    (ratAbs.absPowCharacter 2 (Units.mk0 (-2) (by norm_num)) : ℂ) = 4 := by
  show (((ratAbs (Units.mk0 (-2) (by norm_num)) : ℝ) : ℂ) ^ (2 : ℂ)) = 4
  have h : ((ratAbs (Units.mk0 (-2 : ℚ) (by norm_num)) : ℝ)) = 2 := by
    show |(((-2 : ℚ)) : ℝ)| = 2
    norm_num
  rw [h, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  norm_num

/-- Characterisation: `|a|^1 = |a|`. -/
theorem absPowCharacter_one {M : Type*} [Monoid M] (ν : M →* {x : ℝ // 0 < x}) (a : M) :
    (ν.absPowCharacter 1 a : ℂ) = ((ν a : ℝ) : ℂ) := by
  show (((ν a : ℝ) : ℂ) ^ (1 : ℂ)) = _
  exact Complex.cpow_one _

/-- Degenerate case `s = 0`: `a ↦ |a|^0` is the trivial character. -/
theorem absPowCharacter_zero {M : Type*} [Monoid M] (ν : M →* {x : ℝ // 0 < x}) :
    ν.absPowCharacter 0 = 1 :=
  MonoidHom.ext fun _ => Units.ext <| Complex.cpow_zero _

/-- On `GL_1(ℚ) × GL_1(ℚ)` with `χ = 1`, `η(a) = a`, `s₀ = 3/2`:
`χ_{s₀}(6, 2) = |6/2|^1 · η(2) = 6`. -/
theorem friedbergJacquetCharacter_six_two :
    (Matrix.GeneralLinearGroup.friedbergJacquetCharacter ratAbs 1 ratChar (3 / 2)
      (glOneOf (Units.mk0 (6 : ℚ) (by norm_num)), glOneOf (Units.mk0 (2 : ℚ) (by norm_num))) :
        ℂ) = 6 := by
  simp only [Matrix.GeneralLinearGroup.friedbergJacquetCharacter, MonoidHom.mul_apply,
    MonoidHom.comp_apply, MonoidHom.div_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, det_glOneOf,
    MonoidHom.one_apply, mul_one, Units.val_mul, MonoidHom.absPowCharacter, MonoidHom.coe_mk,
    OneHom.coe_mk, Units.val_mk0]
  have h1 : ((ratAbs (Units.mk0 (6 : ℚ) (by norm_num) / Units.mk0 (2 : ℚ) (by norm_num)) : ℝ))
      = 3 := by
    show |((((Units.mk0 (6 : ℚ) (by norm_num) / Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ)) : ℝ)|
      = 3
    rw [Units.val_div_eq_div_val]
    norm_num
  have h2 : ((ratChar (Units.mk0 (2 : ℚ) (by norm_num)) : ℂ)) = 2 := by
    show (((2 : ℚ)) : ℂ) = 2
    norm_num
  rw [h1, h2]
  norm_num [Complex.cpow_one]

/-- Characterisation: on the diagonal `GL_n ⊆ H`, `χ_{s₀}(q, q) = η(det q)`. -/
theorem friedbergJacquetCharacter_diag {n : ℕ} {A : Type*} [CommRing A]
    (ν : Aˣ →* {x : ℝ // 0 < x}) (χ η : Aˣ →* ℂˣ) (s₀ : ℂ) (q : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.friedbergJacquetCharacter ν χ η s₀ (q, q) =
      η (Matrix.GeneralLinearGroup.det q) := by
  simp [Matrix.GeneralLinearGroup.friedbergJacquetCharacter]

/-- Degenerate case `n = 0`: `det = 1` on `GL_0`, so `χ_{s₀}` is the trivial character. -/
theorem friedbergJacquetCharacter_zero {A : Type*} [CommRing A] (ν : Aˣ →* {x : ℝ // 0 < x})
    (χ η : Aˣ →* ℂˣ) (s₀ : ℂ) :
    Matrix.GeneralLinearGroup.friedbergJacquetCharacter (n := 0) ν χ η s₀ = 1 :=
  MonoidHom.ext fun q => by rw [Subsingleton.elim q 1, map_one, MonoidHom.one_apply]

/-- Test, easiest instance: on the compact group `ℤ^× = {±1}` (trivial absolute value, counting
measure) the integral vanishes identically for the nontrivial `η(a) = a`. -/
theorem zetaTypeIntegral_intChar_eq_zero (F₁ : ℝ → ℂ) (s : ℂ) :
    zetaTypeIntegral (1 : ℤˣ →* {x : ℝ // 0 < x}) intChar F₁ Measure.count s = 0 := by
  rw [zetaTypeIntegral, integral_count, Fintype.sum_eq_add 1 (-1) (by decide)
    fun x hx => ((Int.units_eq_one_or x).elim hx.1 hx.2).elim]
  simp [intChar, MonoidHom.absPowCharacter, Positive.val_one]

/-- Non-vanishing: for `η = 1 = |·|^0` on `ℤ^×` the integral is `2 F₁(1)`. -/
theorem zetaTypeIntegral_one (F₁ : ℝ → ℂ) (s : ℂ) :
    zetaTypeIntegral (1 : ℤˣ →* {x : ℝ // 0 < x}) 1 F₁ Measure.count s = 2 * F₁ 1 := by
  rw [zetaTypeIntegral, integral_count, Fintype.sum_eq_add 1 (-1) (by decide)
    fun x hx => ((Int.units_eq_one_or x).elim hx.1 hx.2).elim]
  simp [MonoidHom.absPowCharacter, Positive.val_one]
  ring

/-- Characterisation: against the point mass at `2 ∈ ℚ^×` (with `|·|`, `η = 1`, `F₁ = 1`) the
integral is `|2|^s = 2^s`. -/
theorem zetaTypeIntegral_dirac_two (s : ℂ) :
    zetaTypeIntegral ratAbs 1 (fun _ => 1) (Measure.dirac (Units.mk0 (2 : ℚ) (by norm_num))) s =
      (2 : ℂ) ^ s := by
  rw [zetaTypeIntegral, integral_dirac]
  have h : ((ratAbs (Units.mk0 (2 : ℚ) (by norm_num)) : ℝ)) = 2 := by
    show |(((2 : ℚ)) : ℝ)| = 2
    norm_num
  simp only [MonoidHom.mul_apply, MonoidHom.one_apply, mul_one]
  show (((ratAbs (Units.mk0 (2 : ℚ) (by norm_num)) : ℝ) : ℂ) ^ s) = _
  rw [h, Complex.ofReal_ofNat]

end DistinctionSanity

end
