import Canon.Lemmas.FieldTheory.AlgebraicClosureTransfer
import Canon.Lemmas.FrobeniusSchur.RotationOrder
import Canon.Lemmas.ModularData.Cauchy.Assembly
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.PremodularData

/-!
# The Cauchy theorem for modular categories: the primes of the global dimension

Let `C` be a modular category over an algebraically closed field `k` of characteristic zero,
with twist `θ`, and let `N` be a natural number with `θ_a ^ N = 1` for every class `a` of simple
objects (for instance the order of the T-matrix, the Frobenius–Schur exponent).  Then the global
dimension `D² = ∑ d_a²` divides a power of `N` in the ring of algebraic integers
(`TensorCat.IsModular.exists_isIntegral_pow_div_premodularDim`): the prime ideals dividing the
global dimension divide `N`.  This is the direction of the Cauchy theorem of Bruillard, Ng,
Rowell and Wang that bounds the global dimension by the level.

The numbers of the category are algebraic (`TensorCat.IsRibbon.exists_algebraic_isPremodularData`),
and an embedding of the field of the algebraic elements of `k` in `ℂ` carries them to complex
modular data.  There the global dimension is invertible modulo every prime `p` not dividing `N`
(`ModularData.exists_isIntegral_sum_dim_sq_mul_sub_one_div_prime`), from the formula of Bantay
for the Frobenius–Schur indicators `ν_p` of the simple objects
(`FrobeniusSchur.premodularDim_mul_indicator`) and the fact that the rotation operator on
`Hom(𝟙, V^{⊗p})` has order dividing `p`
(`FrobeniusSchur.isIntegral_indicator_sub_classPowLeft_div`).  The embedding preserves and
reflects integrality over `ℤ`, so the divisibility holds in `k`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **The Cauchy theorem for modular categories, the direction bounding the dimension.** If the
`N`-th powers of the twists of all simple objects of a modular category over an algebraically
closed field of characteristic zero are `1`, then the global dimension `∑ d_a²` divides a power
of `N` in the ring of algebraic integers. -/
theorem IsModular.exists_isIntegral_pow_div_premodularDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    {N : ℕ} (hN : ∀ a : SimpleClass C, twistScalar k θ a.out ^ N = 1) :
    ∃ e : ℕ, IsIntegral ℤ ((N : k) ^ e / premodularDim k θ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact ⟨1, by simpa using isIntegral_zero⟩
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨hfin, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass C)
  -- the numbers of the category are algebraic; an embedding carries them to complex numbers
  obtain ⟨d, t, S, hd, ht, -, hdata, hdet⟩ := hr.exists_algebraic_isPremodularData k
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  let φ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hdataC := hdata.map (φ : algebraicClosure ℚ k →+* ℂ)
  have hdetC : IsUnit (S.map (φ : algebraicClosure ℚ k →+* ℂ)).det := by
    have h1 := (hdet h).map (φ : algebraicClosure ℚ k →+* ℂ)
    rwa [RingHom.map_det] at h1
  -- the global dimension
  have hDk : ((∑ x, d x ^ 2 : algebraicClosure ℚ k) : k) = premodularDim k θ := by
    rw [h.1.premodularDim_eq_sum k]
    simp [hd]
  have hD0 : (∑ x, d x ^ 2 : algebraicClosure ℚ k) ≠ 0 := fun h0 =>
    h.premodularDim_ne_zero k (by rw [← hDk, h0]; rfl)
  -- the dimensions lie in the field of the `N`-th roots of unity
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hNpos.ne'
  have : NeZero N := ⟨hNpos.ne'⟩
  have hdK : ∀ a : SimpleClass C, φ (d a) ∈
      IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / N)} := by
    intro a
    have hord : orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out) ∣ N :=
      orderOf_dvd_of_pow_eq_one ((twistMatrix_pow_eq_one_iff k θ N).mpr hN)
    have hord0 : orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out) ≠ 0 :=
      fun h0 => hNpos.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hord))
    have hmem := h.ribbonScalarDim_mem_adjoin k a
    rw [← hd a] at hmem
    refine (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.algHom_mem_adjoin_of_mem_adjoin (algebraicClosure ℚ k) φ
        (T := {z : ℂ | z ^ N = 1}) ?_ ?_ hmem)
    · intro x hx
      have hxN : x ^ N = 1 := hx
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hxN
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i
    · intro x hx
      have hx' : x ^ orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out) = 1 :=
        hx
      exact mem_algebraicClosure_of_isIntegral_int
        ⟨Polynomial.X ^ orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out)
          - 1, Polynomial.monic_X_pow_sub_C 1 hord0, by simp [hx']⟩
    · intro s hs
      have hs' : (s : k) ^
          orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out) = 1 := hs
      obtain ⟨m, hm⟩ := hord
      have hsN : s ^ N = 1 := by
        apply Subtype.ext
        rw [hm, pow_mul]
        simp [hs']
      show φ s ^ N = 1
      rw [← map_pow, hsN, map_one]
  -- the statement over the complex numbers, and the descent
  suffices hC : ∃ e : ℕ, IsIntegral ℤ ((N : ℂ) ^ e / ∑ x, φ (d x) ^ 2) by
    obtain ⟨e, he⟩ := hC
    refine ⟨e, ?_⟩
    have h1 : (N : ℂ) ^ e / ∑ x, φ (d x) ^ 2 =
        φ ((N : algebraicClosure ℚ k) ^ e / ∑ x, d x ^ 2) := by
      simp [map_div₀, map_sum, map_pow]
    rw [h1, IntermediateField.isIntegral_int_algHom_iff] at he
    rw [← hDk]
    simpa using he
  refine ModularData.exists_isIntegral_natCast_pow_div
    (IsIntegral.sum _ fun a _ => (ModularData.isIntegral_dim hdataC.hS hdataC.hsymm hdataC.hone
      hdataC.hd1 a).pow 2)
    (ModularData.sum_dim_sq_ne_zero hdetC hdataC.hdual hdataC.hN1 hdataC.hfrob hdataC.hcomm
      hdataC.hS hdataC.hsymm hdataC.hone hdataC.hSdual hdataC.hd hdataC.hddual hdataC.hd1) ?_
  intro p hp hpN
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  -- a primitive root of unity of order `p`, in the field and in the complex numbers
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (q + 1)
  have hωK : ω ∈ algebraicClosure ℚ k :=
    mem_algebraicClosure_of_isIntegral_int (hω.isIntegral hp.pos)
  have hωK' : IsPrimitiveRoot (⟨ω, hωK⟩ : algebraicClosure ℚ k) (q + 1) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (algebraicClosure ℚ k) k) hω
      (FaithfulSMul.algebraMap_injective _ _)
  have hωC : IsPrimitiveRoot (φ ⟨ω, hωK⟩) (q + 1) := hωK'.map_of_injective φ.injective
  -- the indicators of index `p` are algebraic, by the formula of Bantay
  let ν : SimpleClass C → algebraicClosure ℚ k := fun a =>
    (∑ x, ∑ y, d x * ((fusionCoeff k x.out a.out y.out : algebraicClosure ℚ k) *
      ((t y / t x) ^ (q + 1) * d y))) / ∑ x, d x ^ 2
  have hνk : ∀ a : SimpleClass C, (ν a : k) =
      @FrobeniusSchur.indicator k _ C _ _ _ _ _ _ _ (twistPivotal θ h.1.2.1) (q + 1) a.out := by
    intro a
    have h1 := FrobeniusSchur.premodularDim_mul_indicator k h a.out q
    rw [eq_comm, ← mul_right_inj' (h.premodularDim_ne_zero k), h1]
    simp only [ν]
    rw [IntermediateField.coe_div, hDk, mul_div_cancel₀ _ (h.premodularDim_ne_zero k)]
    simp [hd, ht]
  refine ModularData.exists_isIntegral_sum_dim_sq_mul_sub_one_div_prime
    hdetC hdataC.hdual hdataC.hN1 hdataC.hfrob hdataC.hcomm hdataC.hS hdataC.hsymm hdataC.hone
    hdataC.hSdual hdataC.hd hdataC.hddual hdataC.hd1 hdataC.hθ hdataC.hθdual hdataC.hθ1
    hdataC.hθ0 hNpos hζ (fun x => ?_) hdK hp hpN hωC (ν := fun a => φ (ν a)) (fun a => ?_)
    fun a => ?_
  · have h1 : t x ^ N = 1 := Subtype.ext (by simpa [ht] using hN x)
    rw [← map_pow, h1, map_one]
  · have h1 : (∑ x, d x ^ 2) * ν a = ∑ x, ∑ y, d x *
        ((fusionCoeff k x.out a.out y.out : algebraicClosure ℚ k) *
          ((t y / t x) ^ (q + 1) * d y)) := mul_div_cancel₀ _ hD0
    simpa [map_sum, map_div₀] using congrArg φ h1
  · have h1 : (φ (ν a) - (ModularData.classPowLeft
        (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out) (SimpleClass.unit k C)
        (Pi.single a 1) (q + 1) (SimpleClass.unit k C) : ℂ)) / (1 - φ ⟨ω, hωK⟩) =
        φ ((ν a - (ModularData.classPowLeft
          (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out) (SimpleClass.unit k C)
          (Pi.single a 1) (q + 1) (SimpleClass.unit k C) : algebraicClosure ℚ k)) /
          (1 - ⟨ω, hωK⟩)) := by
      simp [map_div₀]
    rw [h1, IntermediateField.isIntegral_int_algHom_iff]
    have h2 := FrobeniusSchur.isIntegral_indicator_sub_classPowLeft_div h hp hω a
    rw [← hνk a] at h2
    simpa using h2

end TensorCat
