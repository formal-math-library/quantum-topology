import Canon.AlgebraicTopology.KTheory.Global.Clifford
import Canon.Models.FockSpaceReal.RealPowers
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Hilbert completions of the symmetric algebras of `ℝ` and `ℝ²`

To complete `Sym(V_ℂ)` it is enough to give a Hilbert space together with a linear map of dense
range under which powers of real vectors have the prescribed inner products. Since these powers
span, the isometries of `V` then act in exactly one compatible way; the action is constructed in
`SymmetricAlgebra.actOfInnerPow`.

* The line: `fockReal` is `ℓ²(ℕ)`, where `xⁿ` is sent to `√(n!) eₙ`.
* The plane: `fockR2` is the completed tensor square of `ℓ²(ℕ)`, and the dense map comes from
  `Sym(ℂ²) → Sym(ℂ) ⊗ Sym(ℂ)`. That this is a product of two copies of `fockReal` is witnessed by
  `u2`, which includes the algebraic tensor square, and `kappa2`, which tensors operators.

The file closes with a computation of the functional calculus of the Clifford algebra of the line.
-/

open scoped TensorProduct
open scoped ZeroAtInfty
open UniformSpace

noncomputable section

namespace SymmetricAlgebra

variable {V : Type}
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- An isometry of `V`, complexified and extended multiplicatively to `Sym(V_ℂ)`. -/
def realMap (r : V ≃ₗᵢ[ℝ] V) : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) →ₐ[ℂ]
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  lift <| ι ℂ _ ∘ₗ r.toLinearEquiv.toLinearMap.baseChange ℂ

/-- On the `n`-th power of a real vector, `realMap r` applies `r` to the vector. -/
theorem realMap_realPow (r : V ≃ₗᵢ[ℝ] V) (c : V × ℕ) :
    realMap r (realPow V c) = realPow V (r c.1, c.2) := by
  simp [realMap, realPow]

/-- A linear map on `Sym(V_ℂ)` is determined by its values on powers of real vectors. -/
theorem linearMap_ext_realPow {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f f' : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) →ₗ[ℂ] M}
    (agree : ∀ c, f (realPow V c) = f' (realPow V c)) : f = f' := by
  apply LinearMap.ext_on (span_realPow V)
  rintro _ ⟨c, rfl⟩
  exact agree c

/-- A product of isometries induces the composite endomorphism. -/
theorem realMap_mul (r s : V ≃ₗᵢ[ℝ] V)
    (z : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)) :
    realMap (r * s) z = realMap r (realMap s z) := by
  have same := linearMap_ext_realPow (f := (realMap (r * s)).toLinearMap)
    (f' := (realMap r).toLinearMap ∘ₗ (realMap s).toLinearMap)
    fun c => by simp [realMap_realPow]
  exact LinearMap.congr_fun same z

/-- The trivial isometry acts trivially on `Sym(V_ℂ)`. -/
theorem realMap_one (z : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)) :
    realMap (1 : V ≃ₗᵢ[ℝ] V) z = z := by
  have same := linearMap_ext_realPow (f := (realMap (1 : V ≃ₗᵢ[ℝ] V)).toLinearMap)
    (f' := LinearMap.id) fun c => by simp [realMap_realPow]
  exact LinearMap.congr_fun same z

/-- If two linear maps from `Sym(V_ℂ)` to inner product spaces induce the same inner products
between powers of real vectors, they induce the same inner products everywhere. -/
theorem inner_eq_of_realPow {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (a : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) →ₗ[ℂ] A)
    (b : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) →ₗ[ℂ] B)
    (hpow : ∀ c d, inner ℂ (a (realPow V c)) (a (realPow V d)) =
      inner ℂ (b (realPow V c)) (b (realPow V d)))
    (s t : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)) : inner ℂ (a s) (a t) = inner ℂ (b s) (b t) := by
  -- With the first argument fixed, it suffices to test the second one on powers.
  have free : ∀ w, (∀ c, inner ℂ (a w) (a (realPow V c)) = inner ℂ (b w) (b (realPow V c))) →
      ∀ z, inner ℂ (a w) (a z) = inner ℂ (b w) (b z) := by
    intro w hw z
    have values := LinearMap.congr_fun (linearMap_ext_realPow
      (f := (innerSL ℂ (a w)).toLinearMap ∘ₗ a)
      (f' := (innerSL ℂ (b w)).toLinearMap ∘ₗ b) hw) z
    exact values
  -- Conjugate symmetry reduces the remaining test to the same statement.
  refine free s (fun c => ?_) t
  rw [← inner_conj_symm, free (realPow V c) (hpow c) s, inner_conj_symm]

variable {K : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (j : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) →ₗ[ℂ] K)
  (hj : DenseRange j)
  (hpow : ∀ (a b : V) (k l : ℕ),
    inner ℂ (j (ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k)) (j (ι ℂ _ ((1 : ℂ) ⊗ₜ b) ^ l)) =
      if k = l then (k.factorial : ℂ) * (inner ℝ a b : ℂ) ^ k else 0)

include hj hpow

/-- The unitary operator on the Hilbert space that continues `realMap r`. -/
def extendRealMap (r : V ≃ₗᵢ[ℝ] V) : K ≃ₗᵢ[ℂ] K :=
  (LinearEquiv.refl ℂ <| SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)).extendOfIsometry
    j (j ∘ₗ (realMap r).toLinearMap) hj
    (by
      refine hj.mono ?_
      rintro _ ⟨w, rfl⟩
      refine ⟨realMap r⁻¹ w, congrArg j ?_⟩
      simp [← realMap_mul, realMap_one])
    fun w => by
      have unitary := inner_eq_of_realPow j (j ∘ₗ (realMap r).toLinearMap) (fun c d => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, realMap_realPow]
        simp only [realPow, hpow, LinearIsometryEquiv.inner_map_map]) w w
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), unitary]
      rfl

/-- On the image of `Sym(V_ℂ)`, the extended operator is given by `realMap r`. -/
theorem extendRealMap_apply (r : V ≃ₗᵢ[ℝ] V)
    (z : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)) :
    extendRealMap j hj hpow r (j z) = j (realMap r z) :=
  LinearEquiv.extendOfIsometry_eq ..

/-- The unitary representation of the isometry group of `V` on a Hilbert space in which
`Sym(V_ℂ)` sits densely, with the inner products that a completion must have. -/
def actOfInnerPow :
    (V ≃ₗᵢ[ℝ] V) →* (K ≃ₗᵢ[ℂ] K) where
  toFun := extendRealMap j hj hpow
  map_one' := by
    refine LinearIsometryEquiv.ext (congrFun (hj.equalizer
      (LinearIsometryEquiv.continuous _) continuous_id (funext fun w => ?_)))
    simp [realMap_one, extendRealMap_apply]
  map_mul' r s := by
    refine LinearIsometryEquiv.ext (congrFun (hj.equalizer
      (LinearIsometryEquiv.continuous _) (LinearIsometryEquiv.continuous _)
      (funext fun w => ?_)))
    simp [realMap_mul, extendRealMap_apply]

/-- A dense linear map into a Hilbert space, with the required inner products of powers, makes
that space a completion of `Sym(V_ℂ)`. -/
def completionOfInnerPow : HilbertCompletion V :=
  { carrier := K
    emb := j
    denseRange := hj
    inner_pow := hpow
    act := actOfInnerPow j hj hpow
    act_pow := fun r a k => (extendRealMap_apply j hj hpow r _).trans
      (congrArg j (realMap_realPow r (a, k))) }

end SymmetricAlgebra

namespace FockSpaceReal

/-! ### The completion for `ℝ` -/

/-- Square-summable complex sequences indexed by `ℕ`. -/
abbrev L2 : Type :=
  lp (fun _ : ℕ => ℂ) 2

/-- The complex-linear map on `ℂ ⊗ ℝ` taking `1 ⊗ 1` to the variable `X`. -/
def toX :
    ℂ ⊗[ℝ] ℝ →ₗ[ℂ] Polynomial ℂ :=
  LinearMap.toSpanSingleton ℝ _ Polynomial.X |>.liftBaseChange ℂ

/-- Elements of `Sym(ℂ ⊗ ℝ)` read as polynomials in one variable. -/
def symToPoly :
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) →ₐ[ℂ] Polynomial ℂ :=
  SymmetricAlgebra.lift toX

/-- The linear map from polynomials to `ℓ²(ℕ)` with `Xⁿ ↦ √(n!) eₙ`. -/
def polyToL2 :
    Polynomial ℂ →ₗ[ℂ] L2 :=
  Polynomial.lsum fun d =>
    LinearMap.toSpanSingleton ℂ L2
      (lp.single (E := fun _ : ℕ => ℂ) 2 d ((Real.sqrt d.factorial : ℝ) : ℂ))

/-- The map from the symmetric algebra of the line to `ℓ²(ℕ)`, by way of polynomials. -/
def fockEmb :
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) →ₗ[ℂ] L2 :=
  polyToL2 ∘ₗ symToPoly.toLinearMap

/-- As a polynomial, the degree-one element attached to `a : ℝ` is `a X`. -/
theorem symToPoly_ι (a : ℝ) : symToPoly (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a)) =
    Polynomial.monomial 1 (a : ℂ) := by
  rw [symToPoly, SymmetricAlgebra.lift_ι_apply, toX]
  rw [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.toSpanSingleton_apply]
  rw [Polynomial.X, Polynomial.smul_monomial, Complex.real_smul, mul_one]

/-- `fockEmb` takes the `k`-th power of `a` to `aᵏ √(k!) eₖ`. -/
theorem fockEmb_pow (a : ℝ) (k : ℕ) : fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k) =
    lp.single (E := fun _ : ℕ => ℂ) 2 k
      ((a : ℂ) ^ k * (Real.sqrt k.factorial : ℝ)) := by
  have poly : symToPoly (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k) =
      Polynomial.monomial k ((a : ℂ) ^ k) := by
    rw [map_pow, symToPoly_ι, Polynomial.monomial_pow, one_mul]
  simp only [fockEmb, polyToL2, LinearMap.comp_apply, AlgHom.toLinearMap_apply, poly,
    Polynomial.lsum_apply]
  rw [Polynomial.sum_monomial_index _ _ (by simp)]
  rw [LinearMap.toSpanSingleton_apply, ← lp.single_smul, smul_eq_mul]

/-- Only the zero sequence is orthogonal to every value of `fockEmb`. -/
theorem eq_zero_of_orthogonal_fockEmb {s : L2}
    (perp : ∀ z, inner ℂ (fockEmb z) s = 0) : s = 0 := by
  refine lp.ext (funext fun d => ?_)
  have entry := perp (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ (1 : ℝ)) ^ d)
  rw [fockEmb_pow, lp.inner_single_left] at entry
  simpa [Real.sqrt_eq_zero', d.factorial_pos.not_ge, d.factorial_ne_zero] using entry

/-- `fockEmb` has dense range, its orthogonal complement being zero. -/
theorem denseRange_fockEmb :
    DenseRange fockEmb := by
  rw [DenseRange, ← LinearMap.coe_range]
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  rw [Submodule.eq_bot_iff]
  intro s hs
  exact eq_zero_of_orthogonal_fockEmb fun z => hs _ ⟨z, rfl⟩

/-- Powers of different degrees are orthogonal in `ℓ²(ℕ)`, and in degree `k` the inner product
is `k! ⟨a, b⟩ᵏ`. -/
theorem inner_fockEmb_pow (a b : ℝ) (k l : ℕ) :
    inner ℂ (fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k))
        (fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ b) ^ l)) =
      if k = l then (k.factorial : ℂ) * (inner ℝ a b : ℂ) ^ k else 0 := by
  have root (d : ℕ) : ((Real.sqrt d.factorial : ℝ) : ℂ) ^ 2 = d.factorial :=
    calc ((Real.sqrt d.factorial : ℝ) : ℂ) ^ 2
        = ((Real.sqrt d.factorial ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
      _ = ((d.factorial : ℝ) : ℂ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = d.factorial := Complex.ofReal_natCast _
  rw [fockEmb_pow a, fockEmb_pow b]
  rw [lp.inner_single_left, lp.single_apply]
  obtain rfl | off := eq_or_ne k l
  · simp only [if_true, Pi.single_eq_same, map_mul, map_pow, RCLike.inner_apply,
      RCLike.conj_to_real, Complex.conj_ofReal, Complex.ofReal_mul, ← root]
    ring
  · rw [if_neg off, Pi.single_eq_of_ne off, inner_zero_right]

/-- The completed symmetric algebra of the line, realised on `ℓ²(ℕ)`. -/
def fockReal :
    SymmetricAlgebra.HilbertCompletion ℝ :=
  SymmetricAlgebra.completionOfInnerPow
    fockEmb denseRange_fockEmb inner_fockEmb_pow

/-! ### The completion for `ℝ²` -/

/-- The completed tensor product of `ℓ²(ℕ)` with itself. -/
abbrev L22 : Type :=
  Completion (L2 ⊗[ℂ] L2)

/-- The isometric map from the algebraic tensor square to its completion. -/
def u2 :
    L2 ⊗[ℂ] L2 →ₗᵢ[ℂ] L22 :=
  Completion.toComplₗᵢ

/-- The algebraic tensor square is dense in the completed one. -/
theorem denseRange_u2 :
    DenseRange u2 :=
  Completion.denseRange_coe

/-- The elementary tensor `eₖ ⊗ eₗ` in the completion. -/
def basis2 (k l : ℕ) : L22 :=
  u2 (lp.single 2 k 1 ⊗ₜ lp.single 2 l 1)

/-- The tensor `e₁ ⊗ e₁` is `basis2 1 1`, and it does not vanish. -/
theorem u2_single_one_one :
    u2 (lp.single 2 1 1 ⊗ₜ lp.single 2 1 1) = basis2 1 1 ∧
      basis2 1 1 ≠ 0 :=
  ⟨rfl, norm_ne_zero_iff.1 (by simp [basis2, lp.norm_single])⟩

/-- The bounded operator `S ⊗ T` on the completed tensor square. -/
def tensorOp (S T : L2 →L[ℂ] L2) :
    L22 →L[ℂ] L22 :=
  (TensorProduct.mapL S T).completion

/-- `S ⊗ T` sends `f ⊗ g` to `S f ⊗ T g`. -/
theorem tensorOp_u2 (S T : L2 →L[ℂ] L2) (f g : L2) :
    tensorOp S T (u2 (f ⊗ₜ g)) = u2 (S f ⊗ₜ T g) :=
  ContinuousLinearMap.completion_apply_coe ..

/-- A bounded operator on `L22` is determined by its values on pure tensors. -/
theorem ext_u2 {A B : L22 →L[ℂ] L22}
    (agree : ∀ f g, A (u2 (f ⊗ₜ g)) = B (u2 (f ⊗ₜ g))) : A = B := by
  have onTensors (w : L2 ⊗[ℂ] L2) : A (u2 w) = B (u2 w) := by
    induction w with
    | zero => simp
    | tmul f g => exact agree f g
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  exact ContinuousLinearMap.ext (congrFun
    (denseRange_u2.equalizer A.continuous B.continuous (funext onTensors)))

/-- The tensor product of operators, as a bilinear map. -/
def kappa2 :
    (L2 →L[ℂ] L2) →ₗ[ℂ]
      (L2 →L[ℂ] L2) →ₗ[ℂ] (L22 →L[ℂ] L22) :=
  LinearMap.mk₂ ℂ tensorOp
    (fun _ _ _ => ext_u2 fun _ _ => by simp [tensorOp_u2, TensorProduct.add_tmul])
    (fun _ _ _ => ext_u2 fun _ _ => by simp [tensorOp_u2, ← TensorProduct.smul_tmul'])
    (fun _ _ _ => ext_u2 fun _ _ => by simp [tensorOp_u2, TensorProduct.tmul_add])
    (fun _ _ _ => ext_u2 fun _ _ => by simp [tensorOp_u2, TensorProduct.tmul_smul])

/-- The value of `kappa2 S T` at `f ⊗ g` is `S f ⊗ T g`. -/
theorem kappa2_u2 (S T : L2 →L[ℂ] L2) (f g : L2) :
    kappa2 S T (u2 (f ⊗ₜ g)) = u2 (S f ⊗ₜ T g) :=
  tensorOp_u2 S T f g

/-- The complexified `k`-th coordinate function of the plane, with values in degree one of the
symmetric algebra of the line. -/
def coord (k : Fin 2) : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℂ]
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) :=
  SymmetricAlgebra.ι ℂ _ ∘ₗ
    (EuclideanSpace.projₗ (𝕜 := ℝ) k).baseChange ℂ

/-- The algebra map `Sym(ℂ²) → Sym(ℂ) ⊗ Sym(ℂ)` that separates the two coordinates. -/
def symSplit :
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) →ₐ[ℂ]
      SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) ⊗[ℂ]
        SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) :=
  SymmetricAlgebra.lift <|
    Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ coord 0
      + Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ coord 1

/-- The map from the symmetric algebra of the plane to the completed tensor square: separate the
coordinates, then apply `fockEmb` in each factor. -/
def emb2 :
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) →ₗ[ℂ] L22 :=
  u2.toLinearMap ∘ₗ
    TensorProduct.map fockEmb fockEmb ∘ₗ
      symSplit.toLinearMap

/-- `symSplit` takes a vector `a` of the plane to `a₀ ⊗ 1 + 1 ⊗ a₁`. -/
theorem symSplit_ι (a : EuclideanSpace ℝ (Fin 2)) :
    symSplit (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a)) =
      SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a 0) ⊗ₜ 1 + 1 ⊗ₜ
        SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a 1) := by
  simp [symSplit, coord]

/-- The binomial expansion of `emb2` on the `k`-th power of a vector of the plane. -/
theorem emb2_pow (a : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    emb2 (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k) =
      ∑ c ∈ Finset.antidiagonal k, (k.choose c.1 : ℂ) •
        u2 (fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a 0) ^ c.1) ⊗ₜ
          fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a 1) ^ c.2)) := by
  -- Elements of different tensor factors commute, so the binomial theorem applies.
  have comm (x y : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ)) :
      Commute (x ⊗ₜ 1 : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) ⊗[ℂ] SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ))
        (1 ⊗ₜ y) := by
    simp [Commute, SemiconjBy]
  have binom (x y : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ)) (d : ℕ) := (comm x y).add_pow' d
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, emb2, symSplit_ι, map_pow,
    binom, map_sum, map_nsmul]
  simp [Nat.cast_smul_eq_nsmul]

/-- Powers of plane vectors have the inner products required of a completion. -/
theorem inner_emb2_pow (a b : EuclideanSpace ℝ (Fin 2)) (k l : ℕ) :
    inner ℂ (emb2 (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k))
        (emb2 (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ b) ^ l)) =
      if k = l then (k.factorial : ℂ) * (inner ℝ a b : ℂ) ^ k else 0 := by
  -- Distinct pairs of exponents differ in one of the two factors.
  have differ {c d : ℕ × ℕ} (ne : d ≠ c) : d.1 ≠ c.1 ∨ d.2 ≠ c.2 :=
    (Classical.em (d.1 = c.1)).symm.imp_right fun h₁ h₂ => ne (Prod.ext h₁ h₂)
  rw [emb2_pow a, emb2_pow b]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_natCast,
    LinearIsometry.inner_map_map, TensorProduct.inner_tmul, inner_fockEmb_pow]
  obtain rfl | off := eq_or_ne k l
  · -- Equal degrees: only the diagonal terms survive, and they form a binomial expansion.
    have axes : inner ℝ a b = inner ℝ (a 0) (b 0) + inner ℝ (a 1) (b 1) := by
      simp [Fin.sum_univ_two, PiLp.inner_apply]
    rw [if_pos rfl, axes, Complex.ofReal_add, (Commute.all _ _).add_pow', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_eq_single_of_mem c hc]
    · have total : c.1 + c.2 = k := Finset.mem_antidiagonal.1 hc
      subst total
      have count := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right c.1 c.2)
      rw [Nat.add_sub_cancel_left] at count
      simp only [if_true, nsmul_eq_mul, ← count, Nat.cast_mul]
      ring
    · intro d _ hd
      rcases differ hd with h | h <;> simp [h]
  · -- Different degrees: no pair of exponents can match in both factors.
    rw [if_neg off]
    refine Finset.sum_eq_zero fun c hc =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd => ?_)
    have sumC := Finset.mem_antidiagonal.1 hc
    have sumD := Finset.mem_antidiagonal.1 hd
    have ne : d ≠ c := by
      rintro rfl
      omega
    rcases differ ne with h | h <;> simp [h]

/-- The isometric inclusion of the line as the axis of the plane with index `k`. -/
def inclR2 (k : Fin 2) :
    ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single k 1)
  norm_map' a := by
    simp [norm_smul]

/-- Vectors on different axes are orthogonal. -/
theorem inner_inclR2 (a b : ℝ) :
    inner ℝ (inclR2 0 a) (inclR2 1 b) = 0 := by
  simp [PiLp.inner_apply, inclR2]

/-- The two axes together span the plane: each vector is a sum of one vector from each. -/
theorem exists_inclR2_add (a : EuclideanSpace ℝ (Fin 2)) :
    ∃ s t, inclR2 0 s + inclR2 1 t = a :=
  ⟨a 0, a 1, PiLp.ext fun k => by fin_cases k <;> simp [inclR2]⟩

/-- Multiplying powers taken on the two axes gives the tensor product of the corresponding powers
on the line. -/
theorem u2_emb2 (a b : ℝ) (k l : ℕ) :
    u2 (fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k) ⊗ₜ
        fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ b) ^ l)) =
      emb2 (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ inclR2 0 a) ^ k *
        SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ inclR2 1 b) ^ l) := by
  simp only [emb2, symSplit_ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    map_pow]
  simp [inclR2]

/-- The map `emb2` has dense range in the Hilbert tensor square. -/
theorem denseRange_emb2 :
    DenseRange emb2 := by
  have spanned (z : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ)) :
      z ∈ Submodule.span ℂ (Set.range (SymmetricAlgebra.realPow ℝ)) := by
    rw [SymmetricAlgebra.span_realPow]
    trivial
  -- Tensors of elements of the symmetric algebra of the line are already in the range.
  have pairs (y z : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ)) :
      u2 (fockEmb y ⊗ₜ fockEmb z) ∈ LinearMap.range emb2 := by
    have inY := spanned y
    have inZ := spanned z
    induction inY, inZ using Submodule.span_induction₂ with
    | mem_mem _ _ isPow isPow' =>
      obtain ⟨c, rfl⟩ := isPow
      obtain ⟨d, rfl⟩ := isPow'
      exact ⟨_, (u2_emb2 c.1 d.1 c.2 d.2).symm⟩
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ left right =>
      rw [map_add, TensorProduct.add_tmul, map_add]
      exact Submodule.add_mem _ left right
    | add_right _ _ _ _ _ _ left right =>
      rw [map_add, TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ left right
    | smul_left _ _ _ _ _ old =>
      rw [map_smul, ← TensorProduct.smul_tmul', map_smul]
      exact Submodule.smul_mem _ _ old
    | smul_right _ _ _ _ _ old =>
      rw [map_smul, TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem _ _ old
  -- By continuity, every pure tensor is in the closure of the range.
  have closed := Submodule.isClosed_topologicalClosure (LinearMap.range emb2)
  have cont : Continuous fun c : L2 × L2 => u2 (c.1 ⊗ₜ c.2) :=
    u2.continuous.comp <|
      (TensorProduct.mkL ℂ L2 L2).continuous₂
  have simple : ∀ f g : L2, u2 (f ⊗ₜ g) ∈ (LinearMap.range emb2).topologicalClosure :=
    fun f g => denseRange_fockEmb.induction_on₂ (closed.preimage cont)
      (fun y z => by exact Submodule.le_topologicalClosure _ (pairs y z)) f g
  have tensors : ∀ w : L2 ⊗[ℂ] L2,
      u2 w ∈ (LinearMap.range emb2).topologicalClosure := by
    intro w
    induction w with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul f g => exact simple f g
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
  intro s
  rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
  exact denseRange_u2.induction_on s closed tensors

/-- The completion of the symmetric algebra of the plane carried by the Hilbert tensor square. -/
def fockR2 :
    SymmetricAlgebra.HilbertCompletion (EuclideanSpace ℝ (Fin 2)) :=
  SymmetricAlgebra.completionOfInnerPow
    emb2 denseRange_emb2 inner_emb2_pow

/-- In terms of the two completions, `u2` takes a tensor of powers on the line to the product of
the powers on the two axes. -/
theorem u2_pow (a b : ℝ) (k l : ℕ) :
    u2 (fockReal.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ a) ^ k) ⊗ₜ
        fockReal.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ b) ^ l)) =
      fockR2.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ inclR2 0 a) ^ k *
        SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ inclR2 1 b) ^ l) :=
  u2_emb2 a b k l

/-! ### The Clifford algebra of the line -/

section Grading

open ComplexCliffordAlgebra

variable {V : Type}
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The functional calculus intertwines the reflection `t ↦ -t` of functions with the grading of
the Clifford algebra. -/
theorem functionalCalculus_grading (a : V) (g : C₀(ℝ, ℂ)) :
    grading V (functionalCalculus V a g) =
      functionalCalculus V a (ZeroAtInftyContinuousMap.negGrading g) := by
  have odd (b : V) :
      grading V (ComplexCliffordAlgebra.ι V b) = -ComplexCliffordAlgebra.ι V b := by
    simp [grading, ComplexCliffordAlgebra.ι, TensorProduct.tmul_neg]
  change grading V
      (_ • 1 + _ • ComplexCliffordAlgebra.ι V _) =
    ((g (-‖a‖) + g (- -‖a‖)) / 2) • 1 +
      ((g (-‖a‖) - g (- -‖a‖)) / 2) • ComplexCliffordAlgebra.ι V _
  rw [map_add, map_smul, map_smul, map_one, odd, neg_neg]
  module

/-- The Clifford generator of the unit vector `1 : ℝ` is an involution. -/
theorem ι_one_mul_self : ComplexCliffordAlgebra.ι ℝ 1 *
    ComplexCliffordAlgebra.ι ℝ 1 = 1 := by
  have isOne : euclideanForm ℝ (1 : ℝ) = 1 :=
    calc euclideanForm ℝ (1 : ℝ)
        = ‖(1 : ℝ)‖ ^ 2 := real_inner_self_eq_norm_sq (1 : ℝ)
      _ = 1 := by simp
  simp [ComplexCliffordAlgebra.ι, CliffordAlgebra.ι_sq_scalar, isOne,
    Algebra.TensorProduct.one_def]

/-- At the unit vector of the line, the functional calculus is given by the even and odd parts of
the function at `1`. -/
theorem functionalCalculus_one (g : C₀(ℝ, ℂ)) :
    functionalCalculus ℝ 1 g =
      ((g 1 + g (-1)) / 2) • 1 + ((g 1 - g (-1)) / 2) • ComplexCliffordAlgebra.ι ℝ 1 := by
  change ((g ‖(1 : ℝ)‖ + g (-‖(1 : ℝ)‖)) / 2) • 1 +
    ((g ‖(1 : ℝ)‖ - g (-‖(1 : ℝ)‖)) / 2) •
      ComplexCliffordAlgebra.ι ℝ (‖(1 : ℝ)‖⁻¹ • (1 : ℝ)) = _
  simp

/-- Subtracting the value at the reflected function leaves a multiple of the Clifford
generator. -/
theorem functionalCalculus_one_sub_negGrading (g : C₀(ℝ, ℂ)) :
    functionalCalculus ℝ 1 g - functionalCalculus ℝ 1 (ZeroAtInftyContinuousMap.negGrading g) =
      (g 1 - g (-1)) • ComplexCliffordAlgebra.ι ℝ 1 := by
  rw [functionalCalculus_one g, functionalCalculus_one]
  change _ - (((g (-1) + g (- -1)) / 2) • _ + ((g (-1) - g (- -1)) / 2) • _) = _
  simp only [neg_neg]
  module

end Grading

end FockSpaceReal
