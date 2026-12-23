/-
The bar map of the tensor product of two integrable highest weight modules.
-/
import Canon.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.QuantumGroup.QuasiRIntertwineRaise
import Canon.Lemmas.QuantumGroup.CanonicalTorus
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.IntegrableProjector
import Canon.Lemmas.Crystal.Loop.TensorModule
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.Crystal.Global.Final

/-!
# The bar map of `V(λ) ⊗ V(μ)` for Kashiwara's coproduct

Let `V(λ) = IntegrableModule.RootForm C n` and `V(μ) = IntegrableModule.RootForm C m` be integrable
highest weight modules of the quantum group of a Cartan datum, and let the generators act on
`V(λ) ⊗ V(μ)` through Kashiwara's coproduct `Δ₋ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`,
`Δ₋ F_i = F_i ⊗ 1 + K_i ⊗ F_i` (`tensorE`, `tensorF`).  The bar maps `c` of the factors give the
semilinear map `c ⊗ c`, which carries `Δ₋` to the bar-conjugate coproduct
`E_i ⊗ K_i + 1 ⊗ E_i`, `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`.  The quasi-R-matrix of the two factors, written on
the binary tensor product with its two legs exchanged, conjugates the bar-conjugate coproduct
back into `Δ₋`; its first leg raises weights and its second leg lowers them.  So the map
`Ψ = Θ ∘ (c ⊗ c)` is semilinear, commutes with `E_i` and `F_i`, and is `c ⊗ c` up to terms whose
first factor has a higher weight.

## Main definitions

* `PiTensorProduct.finTwoRev R M`: the tensor product of a family of modules over `Fin 2` as the
  binary tensor product `M 1 ⊗ M 0`.
* `QuantumGroup.IntegrableModule.RootForm.quasiRRev C lam`: the quasi-R-matrix of two factors on
  the binary tensor product `V(λ₁) ⊗ V(λ₀)`.
* `QuantumGroup.IntegrableModule.RootForm.tensorBar C n m`: the bar map `Ψ = Θ ∘ (c ⊗ c)` of
  `V(λ) ⊗ V(μ)`.

## Main results

* `quasiRRev_mul_tensorEBar`, `quasiRRev_mul_tensorFBar`: `Θ` conjugates the bar-conjugate
  coproduct into Kashiwara's coproduct.
* `quasiRRev_tmul_sub_mem`: `Θ (x ⊗ y) - x ⊗ y` is a sum of tensors whose first factor has a higher
  weight than `x`.
* `tensorBar_tmul`, `tensorBar_tensorE`, `tensorBar_tensorF`,
  `tensorBar_vector_tmul`, `tensorBar_tmul_sub_mem`: the properties of the bar map.
-/

open scoped TensorProduct

namespace PiTensorProduct

section Pair

variable {M : Fin 2 → Type*}

/-- The family over `Fin 2` with the two given members. -/
def finTwoPair (a : M 0) (b : M 1) : ∀ j, M j
  | 0 => a
  | 1 => b

@[simp]
theorem finTwoPair_zero (a : M 0) (b : M 1) : finTwoPair a b 0 = a :=
  rfl

@[simp]
theorem finTwoPair_one (a : M 0) (b : M 1) : finTwoPair a b 1 = b :=
  rfl

@[simp]
theorem finTwoPair_eta (z : ∀ j, M j) : finTwoPair (z 0) (z 1) = z := by
  funext j
  fin_cases j <;> rfl

theorem update_finTwoPair_zero [DecidableEq (Fin 2)] (a a' : M 0) (b : M 1) :
    Function.update (finTwoPair a b) 0 a' = finTwoPair a' b := by
  funext j
  fin_cases j
  · exact Function.update_self ..
  · exact Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero) ..

theorem update_finTwoPair_one [DecidableEq (Fin 2)] (a : M 0) (b b' : M 1) :
    Function.update (finTwoPair a b) 1 b' = finTwoPair a b' := by
  funext j
  fin_cases j
  · exact Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one) ..
  · exact Function.update_self ..

end Pair

variable {R : Type*} [CommSemiring R] {M : Fin 2 → Type*} [∀ j, AddCommMonoid (M j)]
  [∀ j, Module R (M j)]

variable (R M) in
/-- The multilinear map `z ↦ z 1 ⊗ z 0` of a family of modules over `Fin 2`. -/
def finTwoRevMultilinear : MultilinearMap R M (M 1 ⊗[R] M 0) where
  toFun z := z 1 ⊗ₜ[R] z 0
  map_update_add' := by
    intro _ z j x y
    fin_cases j
    · simp [Function.update_of_ne, TensorProduct.tmul_add]
    · simp [Function.update_of_ne, TensorProduct.add_tmul]
  map_update_smul' := by
    intro _ z j c x
    fin_cases j
    · simp [Function.update_of_ne]
    · simp [Function.update_of_ne, TensorProduct.smul_tmul']

variable (R M) in
/-- The bilinear map `(b, a) ↦ a ⊗ b` into the tensor product of a family of modules over
`Fin 2`. -/
noncomputable def finTwoRevBilinear : M 1 →ₗ[R] M 0 →ₗ[R] ⨂[R] j, M j :=
  LinearMap.mk₂ R (fun b a => tprod R (finTwoPair a b))
    (fun b b' a => by
      classical
      rw [← update_finTwoPair_one a b (b + b'), MultilinearMap.map_update_add,
        update_finTwoPair_one, update_finTwoPair_one])
    (fun c b a => by
      classical
      rw [← update_finTwoPair_one a b (c • b), MultilinearMap.map_update_smul,
        update_finTwoPair_one])
    (fun b a a' => by
      classical
      rw [← update_finTwoPair_zero a (a + a') b, MultilinearMap.map_update_add,
        update_finTwoPair_zero, update_finTwoPair_zero])
    (fun c b a => by
      classical
      rw [← update_finTwoPair_zero a (c • a) b, MultilinearMap.map_update_smul,
        update_finTwoPair_zero])

variable (R M) in
/-- The tensor product of a family of modules over `Fin 2` is the tensor product of its two
members, taken in the reverse order: `z₀ ⊗ z₁ ↦ z₁ ⊗ z₀`. -/
noncomputable def finTwoRev : (⨂[R] j, M j) ≃ₗ[R] M 1 ⊗[R] M 0 :=
  LinearEquiv.ofLinearMap (lift (finTwoRevMultilinear R M))
    (TensorProduct.lift (finTwoRevBilinear R M))
    (TensorProduct.ext' fun b a => by
      simp [finTwoRevBilinear, finTwoRevMultilinear])
    (PiTensorProduct.ext <| MultilinearMap.ext fun z => by
      simp [finTwoRevBilinear, finTwoRevMultilinear])

@[simp]
theorem finTwoRev_tprod (z : ∀ j, M j) : finTwoRev R M (tprod R z) = z 1 ⊗ₜ[R] z 0 := by
  simp [finTwoRev, finTwoRevMultilinear]

@[simp]
theorem finTwoRev_symm_tmul (b : M 1) (a : M 0) :
    (finTwoRev R M).symm (b ⊗ₜ[R] a) = tprod R (finTwoPair a b) := by
  simp [finTwoRev, finTwoRevBilinear]

end PiTensorProduct

section Conj

variable {R : Type*} [CommRing R] {M : Fin 2 → Type*} [∀ j, AddCommGroup (M j)]
  [∀ j, Module R (M j)]

/-- Under `PiTensorProduct.finTwoRev`, the tensor product of a family of endomorphisms is the
tensor product of its two members. -/
theorem PiTensorProduct.finTwoRev_conj_map (f : ∀ j, Module.End R (M j)) :
    (PiTensorProduct.finTwoRev R M).conj (PiTensorProduct.map f) =
      TensorProduct.map (f 1) (f 0) := by
  refine TensorProduct.ext' fun b a => ?_
  rw [LinearEquiv.conj_apply_apply, finTwoRev_symm_tmul, PiTensorProduct.map_tprod,
    finTwoRev_tprod, TensorProduct.map_tmul, finTwoPair_one, finTwoPair_zero]

end Conj

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

/-! ### The bar-conjugate of Kashiwara's coproduct -/

section BarCoproduct

variable (n m : I → ℕ)

/-- The action of `E_i` on `V(λ) ⊗ V(μ)` through the bar-conjugate of Kashiwara's coproduct:
`E_i ⊗ K_i + 1 ⊗ E_i`. -/
noncomputable def tensorEBar (i : I) :
    Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.tensorRaise (opE C n i) (opK C m i) (opE C m i)

/-- The action of `F_i` on `V(λ) ⊗ V(μ)` through the bar-conjugate of Kashiwara's coproduct:
`F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
noncomputable def tensorFBar (i : I) :
    Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.tensorLower (opF C n i) (opKInv C n i) (opF C m i)

end BarCoproduct

/-! ### The quasi-R-matrix on the binary tensor product -/

section Rev

variable (lam : Fin 2 → I → ℕ)

/-- The quasi-R-matrix of two factors on the binary tensor product `V(λ₁) ⊗ V(λ₀)`, with its two
legs exchanged: the sum over the weights `ν` of `(-1)^(tr ν) q_ν⁻¹ ∑ (b*)⁺ ⊗ b⁻`, whose first leg
acts through the `E_i` and whose second leg acts through the `F_i`. -/
noncomputable def quasiRRev :
    Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C (lam 1) ⊗[RatFunc ℚ] IntegrableModule.RootForm C (lam 0)) :=
  (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj
    (Carrier.quasiRBar C lam)

/-- The value of `quasiRRev` on a pure tensor. -/
theorem quasiRRev_tmul (x : IntegrableModule.RootForm C (lam 1))
    (y : IntegrableModule.RootForm C (lam 0)) :
    quasiRRev C lam (x ⊗ₜ[RatFunc ℚ] y) =
      PiTensorProduct.finTwoRev (RatFunc ℚ) (fun j => IntegrableModule.RootForm C (lam j))
        (canonicalSum C lam 1 (Carrier.quasiRBarCoeff C)
          (PiTensorProduct.tprod (RatFunc ℚ) (PiTensorProduct.finTwoPair y x))) := by
  rw [quasiRRev, LinearEquiv.conj_apply_apply, PiTensorProduct.finTwoRev_symm_tmul,
    quasiRBar_two_apply]

/-- Conjugation by `PiTensorProduct.finTwoRev` is multiplicative. -/
theorem finTwoRev_conj_mul
    (f g : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] j, IntegrableModule.RootForm C (lam j))) :
    (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj
        (f * g) =
      (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj f *
        (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj
          g :=
  LinearEquiv.conj_comp _ g f

/-- `E_i` through the coproduct `E_i ⊗ 1 + K_i ⊗ E_i` of two factors is, on the binary tensor
product with the factors exchanged, `E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem finTwoRev_conj_piTensorE (i : I) :
    (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj
        (Carrier.piTensorE C lam i) = tensorEBar C (lam 1) (lam 0) i := by
  rw [piTensorE_eq_sum_ite, Fin.sum_univ_two, map_add, PiTensorProduct.finTwoRev_conj_map,
    PiTensorProduct.finTwoRev_conj_map, tensorEBar, Crystal.tensorRaise, add_comm]
  rfl

/-- `E_i` through the bar-conjugate coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` of two factors is, on the
binary tensor product with the factors exchanged, `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
theorem finTwoRev_conj_piTensorEBar (i : I) :
    (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj
        (piTensorEBar C lam i) = tensorE C (lam 1) (lam 0) i := by
  rw [piTensorEBar, Fin.sum_univ_two, map_add, PiTensorProduct.finTwoRev_conj_map,
    PiTensorProduct.finTwoRev_conj_map, tensorE, Crystal.tensorRaise, add_comm]
  rfl

/-- `F_i` through the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of two factors is, on the binary tensor
product with the factors exchanged, `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem finTwoRev_conj_piTensorF (i : I) :
    (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj
        (Carrier.piTensorF C lam i) = tensorFBar C (lam 1) (lam 0) i := by
  rw [piTensorF_eq_sum_ite, Fin.sum_univ_two, map_add, PiTensorProduct.finTwoRev_conj_map,
    PiTensorProduct.finTwoRev_conj_map, tensorFBar, Crystal.tensorLower, add_comm]
  rfl

/-- `F_i` through the bar-conjugate coproduct `F_i ⊗ K_i + 1 ⊗ F_i` of two factors is, on the
binary tensor product with the factors exchanged, `F_i ⊗ 1 + K_i ⊗ F_i`. -/
theorem finTwoRev_conj_piTensorFBar (i : I) :
    (PiTensorProduct.finTwoRev (RatFunc ℚ) fun j => IntegrableModule.RootForm C (lam j)).conj
        (piTensorFBar C lam i) = tensorF C (lam 1) (lam 0) i := by
  rw [piTensorFBar, Fin.sum_univ_two, map_add, PiTensorProduct.finTwoRev_conj_map,
    PiTensorProduct.finTwoRev_conj_map, tensorF, Crystal.tensorLower, add_comm]
  rfl

/-- The quasi-R-matrix conjugates `E_i` through the bar-conjugate of Kashiwara's coproduct into
`E_i` through Kashiwara's coproduct: `Θ (E_i ⊗ K_i + 1 ⊗ E_i) = (E_i ⊗ K_i⁻¹ + 1 ⊗ E_i) Θ`. -/
theorem quasiRRev_mul_tensorEBar (i : I) :
    quasiRRev C lam * tensorEBar C (lam 1) (lam 0) i =
      tensorE C (lam 1) (lam 0) i * quasiRRev C lam := by
  rw [quasiRRev, ← finTwoRev_conj_piTensorE, ← finTwoRev_conj_piTensorEBar, ← finTwoRev_conj_mul,
    ← finTwoRev_conj_mul, quasiRBar_mul_piTensorE]

/-- The quasi-R-matrix conjugates `F_i` through the bar-conjugate of Kashiwara's coproduct into
`F_i` through Kashiwara's coproduct: `Θ (F_i ⊗ 1 + K_i⁻¹ ⊗ F_i) = (F_i ⊗ 1 + K_i ⊗ F_i) Θ`. -/
theorem quasiRRev_mul_tensorFBar (i : I) :
    quasiRRev C lam * tensorFBar C (lam 1) (lam 0) i =
      tensorF C (lam 1) (lam 0) i * quasiRRev C lam := by
  rw [quasiRRev, ← finTwoRev_conj_piTensorF, ← finTwoRev_conj_piTensorFBar, ← finTwoRev_conj_mul,
    ← finTwoRev_conj_mul, quasiRBar_mul_piTensorF]

end Rev

/-! ### Weights -/

section Weight

/-- An element of `f` of weight `ν` maps, through the `F_i`, the vectors of `V(λ)` of weight
`λ - ξ` to vectors of weight `λ - ξ - ν`. -/
theorem smul_mem_weightSpace (n : I → ℕ) {ν ξ : I →₀ ℕ} {a : LusztigAlgebraB C}
    (ha : a ∈ LusztigAlgebraB.weightSpace C ν) {y : IntegrableModule.RootForm C n}
    (hy : y ∈ weightSpace C n ξ) : a • y ∈ weightSpace C n (ν + ξ) := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_weightSpace C n hy
  rw [← mul_smul]
  exact smul_vector_mem_weightSpace C n (LusztigAlgebraB.mul_mem_weightSpace C ha hP)

/-- An element of `f` of weight `ν` maps, through the `E_i`, the vectors of `V(λ)` of weight
`λ - ξ` to vectors of weight `λ - ξ + ν`. -/
theorem raiseHom_mem_weightSpace (n : I → ℕ) {ν ξ : I →₀ ℕ} {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.weightSpace C ν) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) : raiseHom C n b x ∈ weightSpace C n (ξ - ν) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨w, hw, rfl⟩ := hb
    exact hw ▸ (raiseHom_word C n w hx).1
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | add b b' _ _ hb hb' =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hb hb'
  | smul c b _ hb =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hb

variable (lam : Fin 2 → I → ℕ)

/-- On a pure tensor, an element of `f` acting on the first factor alone through the `F_i`
changes the first component. -/
theorem lowerUpTo_one_tprod (a : LusztigAlgebraB C)
    (z : ∀ j, IntegrableModule.RootForm C (lam j)) :
    lowerUpTo C lam 1 a (PiTensorProduct.tprod (RatFunc ℚ) z) =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update z 0 (a • z 0)) := by
  induction a using LusztigAlgebraB.induction_on with
  | h P =>
    induction P using LusztigFree.induction_word generalizing z with
    | hw w =>
      induction w generalizing z with
      | nil =>
        rw [LusztigFree.word_nil, map_one, map_one, Module.End.one_apply, one_smul,
          Function.update_eq_self]
      | cons i w ih =>
        rw [LusztigFree.word_cons, map_mul, map_mul, LusztigAlgebraB.mk_ι, lowerUpTo_theta,
          Module.End.mul_apply, ih, lowerGen_one_tprod C lam Nat.zero_lt_two]
        change PiTensorProduct.tprod (RatFunc ℚ) (Function.update (Function.update z 0 _) 0
          (opF C (lam 0) i (Function.update z 0 _ 0))) = _
        rw [Function.update_idem, Function.update_self, opF_apply, mul_smul]
    | hadd P Q hP hQ =>
      rw [map_add, map_add, LinearMap.add_apply, hP, hQ, add_smul,
        MultilinearMap.map_update_add]
    | hsmul c P hP =>
      rw [map_smul, map_smul, LinearMap.smul_apply, hP, smul_assoc,
        MultilinearMap.map_update_smul]

/-- The operator `∑ b⁻ (b*)⁺` of weight `ν` sends a tensor of weight vectors, read on the binary
tensor product, to a tensor whose first factor is raised by `ν` and whose second factor is
lowered by `ν`. -/
theorem finTwoRev_canonicalAction_tprod_mem {ν ξ' ξ'' : I →₀ ℕ}
    (z : ∀ j, IntegrableModule.RootForm C (lam j)) (h0 : z 0 ∈ weightSpace C (lam 0) ξ'')
    (h1 : z 1 ∈ weightSpace C (lam 1) ξ') :
    PiTensorProduct.finTwoRev (RatFunc ℚ) (fun j => IntegrableModule.RootForm C (lam j))
        (canonicalAction C lam 1 ν (PiTensorProduct.tprod (RatFunc ℚ) z)) ∈
      tensorWeightSpace C (lam 1) (lam 0) (ξ' - ν) (ν + ξ'') := by
  classical
  obtain ⟨s, hs⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  have key : ∀ s : LusztigAlgebraB.weightSpace C ν ⊗[RatFunc ℚ] LusztigAlgebraB.weightSpace C ν,
      PiTensorProduct.finTwoRev (RatFunc ℚ) (fun j => IntegrableModule.RootForm C (lam j))
        (TensorProduct.lift
          ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ)
              (⨂[RatFunc ℚ] m : Fin 2, IntegrableModule.RootForm C (lam m)))).compl₁₂
            (lowerUpTo C lam 1).toLinearMap (raiseAt C lam 1))
          (TensorProduct.map (LusztigAlgebraB.weightSpace C ν).subtype
            (LusztigAlgebraB.weightSpace C ν).subtype s)
          (PiTensorProduct.tprod (RatFunc ℚ) z)) ∈
        tensorWeightSpace C (lam 1) (lam 0) (ξ' - ν) (ν + ξ'') := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
      exact zero_mem _
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', Module.End.mul_apply,
        AlgHom.toLinearMap_apply, Submodule.subtype_apply]
      rw [raiseAt_tprod, lowerUpTo_one_tprod, PiTensorProduct.finTwoRev_tprod,
        Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero), Function.update_self,
        Function.update_self, Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one)]
      exact tmul_mem_tensorWeightSpace (raiseHom_mem_weightSpace C (lam 1) b.2 h1)
        (smul_mem_weightSpace C (lam 0) a.2 h0)
    | add s t hs ht =>
      rw [map_add, map_add, LinearMap.add_apply, map_add]
      exact add_mem hs ht
  rw [canonicalAction, ← hs]
  exact key s

/-- The quasi-R-matrix fixes the tensors `x ⊗ y` with `x` of the highest weight. -/
theorem quasiRRev_tmul_of_mem_zero {x : IntegrableModule.RootForm C (lam 1)}
    (hx : x ∈ weightSpace C (lam 1) 0) (y : IntegrableModule.RootForm C (lam 0)) :
    quasiRRev C lam (x ⊗ₜ[RatFunc ℚ] y) = x ⊗ₜ[RatFunc ℚ] y := by
  rw [quasiRRev_tmul, canonicalSum_tprod_of_mem_zero C lam 1 _ _ hx, quasiRBarCoeff_zero, one_smul,
    PiTensorProduct.finTwoRev_tprod, PiTensorProduct.finTwoPair_one,
    PiTensorProduct.finTwoPair_zero]

/-- The quasi-R-matrix is unitriangular for the weight of the first factor: for `x` of weight
`λ₁ - ξ'` and `y` of weight `λ₀ - ξ''`, `Θ (x ⊗ y) - x ⊗ y` is a sum of tensors whose first factor
has weight `λ₁ - ξ' + ν` and whose second factor has weight `λ₀ - ξ'' - ν`, with `ν ≠ 0`. -/
theorem quasiRRev_tmul_sub_mem {ξ' ξ'' : I →₀ ℕ} {x : IntegrableModule.RootForm C (lam 1)}
    {y : IntegrableModule.RootForm C (lam 0)} (hx : x ∈ weightSpace C (lam 1) ξ')
    (hy : y ∈ weightSpace C (lam 0) ξ'') :
    quasiRRev C lam (x ⊗ₜ[RatFunc ℚ] y) - x ⊗ₜ[RatFunc ℚ] y ∈
      ⨆ ν : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ ξ'},
        tensorWeightSpace C (lam 1) (lam 0) (ξ' - ν.1) (ξ'' + ν.1) := by
  classical
  have h0 : (0 : I →₀ ℕ) ∈ Finset.Icc 0 ξ' := Finset.mem_Icc.2 ⟨le_rfl, zero_le⟩
  rw [quasiRRev_tmul, canonicalSum_apply_eq_sum C lam 1 _ _ (Finset.Icc 0 ξ') fun ν hν =>
      canonicalAction_tprod_eq_zero_of_not_le C lam 1
        (fun hle => hν (Finset.mem_Icc.2 ⟨zero_le, hle⟩)) _ hx,
    ← Finset.add_sum_erase _ _ h0, canonicalAction_zero, quasiRBarCoeff_zero, one_smul,
    Module.End.one_apply, map_add, PiTensorProduct.finTwoRev_tprod,
    PiTensorProduct.finTwoPair_one, PiTensorProduct.finTwoPair_zero, add_sub_cancel_left,
    map_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have hν' := Finset.mem_erase.1 hν
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem
    (⟨ν, hν'.1, (Finset.mem_Icc.1 hν'.2).2⟩ : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ ξ'}) ?_)
  rw [add_comm ξ'' ν]
  exact finTwoRev_canonicalAction_tprod_mem C lam _ hy hx

end Weight

/-! ### The bar map -/

section Bar

variable (n m : I → ℕ)

/-- The quasi-R-matrix `Θ` of `V(λ) ⊗ V(μ)` for Kashiwara's coproduct: the sum over the weights
`ν` of `(-1)^(tr ν) q_ν⁻¹ ∑ (b*)⁺ ⊗ b⁻`, whose first leg acts on `V(λ)` through the `E_i` and
whose second leg acts on `V(μ)` through the `F_i`. -/
noncomputable def tensorQuasiR :
    Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  quasiRRev C ![m, n]

/-- `Θ (E_i ⊗ K_i + 1 ⊗ E_i) = (E_i ⊗ K_i⁻¹ + 1 ⊗ E_i) Θ`. -/
theorem tensorQuasiR_mul_tensorEBar (i : I) :
    tensorQuasiR C n m * tensorEBar C n m i = tensorE C n m i * tensorQuasiR C n m :=
  quasiRRev_mul_tensorEBar C ![m, n] i

/-- `Θ (F_i ⊗ 1 + K_i⁻¹ ⊗ F_i) = (F_i ⊗ 1 + K_i ⊗ F_i) Θ`. -/
theorem tensorQuasiR_mul_tensorFBar (i : I) :
    tensorQuasiR C n m * tensorFBar C n m i = tensorF C n m i * tensorQuasiR C n m :=
  quasiRRev_mul_tensorFBar C ![m, n] i

/-- `Θ` fixes the tensors `x ⊗ y` with `x` of the highest weight. -/
theorem tensorQuasiR_tmul_of_mem_zero {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n 0) (y : IntegrableModule.RootForm C m) :
    tensorQuasiR C n m (x ⊗ₜ[RatFunc ℚ] y) = x ⊗ₜ[RatFunc ℚ] y :=
  quasiRRev_tmul_of_mem_zero C ![m, n] hx y

/-- `Θ` is unitriangular for the weight of the first factor: for `x` of weight `λ - ξ'` and `y`
of weight `μ - ξ''`, `Θ (x ⊗ y) - x ⊗ y` is a sum of tensors whose first factor has weight
`λ - ξ' + ν` and whose second factor has weight `μ - ξ'' - ν`, with `ν ≠ 0`. -/
theorem tensorQuasiR_tmul_sub_mem {ξ' ξ'' : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m} (hx : x ∈ weightSpace C n ξ')
    (hy : y ∈ weightSpace C m ξ'') :
    tensorQuasiR C n m (x ⊗ₜ[RatFunc ℚ] y) - x ⊗ₜ[RatFunc ℚ] y ∈
      ⨆ ν : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ ξ'}, tensorWeightSpace C n m (ξ' - ν.1) (ξ'' + ν.1) :=
  quasiRRev_tmul_sub_mem C ![m, n] hx hy

/-- The bar map `Ψ = Θ ∘ (c ⊗ c)` of `V(λ) ⊗ V(μ)`: the tensor product of the bar involutions of
the two factors, followed by the quasi-R-matrix whose first leg raises.  It is semilinear for
the involution `q ↦ q⁻¹` of `ℚ(q)`. -/
noncomputable def tensorBar :
    IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m →ₛₗ[ratFuncBar]
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m :=
  (tensorQuasiR C n m).comp (TensorProduct.map (barSemilinear C n) (barSemilinear C m))

/-- The bar map is the quasi-R-matrix after the tensor product of the bar involutions. -/
theorem tensorBar_apply
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorBar C n m t =
      tensorQuasiR C n m (TensorProduct.map (barSemilinear C n) (barSemilinear C m) t) :=
  rfl

/-- The bar map on a pure tensor. -/
theorem tensorBar_tmul (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorBar C n m (x ⊗ₜ[RatFunc ℚ] y) =
      tensorQuasiR C n m (bar C n x ⊗ₜ[RatFunc ℚ] bar C m y) :=
  rfl

/-- The tensor product of the bar involutions carries `E_i` through Kashiwara's coproduct to
`E_i` through the bar-conjugate coproduct. -/
theorem map_barSemilinear_tensorE (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    TensorProduct.map (barSemilinear C n) (barSemilinear C m) (tensorE C n m i t) =
      tensorEBar C n m i (TensorProduct.map (barSemilinear C n) (barSemilinear C m) t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y =>
    rw [tensorE_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, tensorEBar, Crystal.tensorRaise_tmul]
    simp only [barSemilinear_apply]
    rw [bar_opE, bar_opE, bar_opKInv]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- The tensor product of the bar involutions carries `F_i` through Kashiwara's coproduct to
`F_i` through the bar-conjugate coproduct. -/
theorem map_barSemilinear_tensorF (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    TensorProduct.map (barSemilinear C n) (barSemilinear C m) (tensorF C n m i t) =
      tensorFBar C n m i (TensorProduct.map (barSemilinear C n) (barSemilinear C m) t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y =>
    rw [tensorF_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, tensorFBar, Crystal.tensorLower_tmul]
    simp only [barSemilinear_apply]
    rw [bar_opF, bar_opF, bar_opK]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- The bar map commutes with `E_i`, acting through Kashiwara's coproduct. -/
theorem tensorBar_tensorE (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorBar C n m (tensorE C n m i t) = tensorE C n m i (tensorBar C n m t) := by
  rw [tensorBar_apply, tensorBar_apply, map_barSemilinear_tensorE]
  exact LinearMap.congr_fun (tensorQuasiR_mul_tensorEBar C n m i) _

/-- The bar map commutes with `F_i`, acting through Kashiwara's coproduct. -/
theorem tensorBar_tensorF (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorBar C n m (tensorF C n m i t) = tensorF C n m i (tensorBar C n m t) := by
  rw [tensorBar_apply, tensorBar_apply, map_barSemilinear_tensorF]
  exact LinearMap.congr_fun (tensorQuasiR_mul_tensorFBar C n m i) _

/-- The bar map sends `v_λ ⊗ y` to `v_λ ⊗ c y`. -/
theorem tensorBar_vector_tmul (y : IntegrableModule.RootForm C m) :
    tensorBar C n m (vector C n ⊗ₜ[RatFunc ℚ] y) = vector C n ⊗ₜ[RatFunc ℚ] bar C m y := by
  rw [tensorBar_tmul, bar_vector]
  exact tensorQuasiR_tmul_of_mem_zero C n m (vector_mem_weightSpace C n) _

/-- The bar map is `c ⊗ c` up to tensors whose first factor has a higher weight: for `x` of
weight `λ - ξ'` and `y` of weight `μ - ξ''`, `Ψ (x ⊗ y) - c x ⊗ c y` is a sum of tensors whose
first factor has weight `λ - ξ' + ν` and whose second factor has weight `μ - ξ'' - ν`, with
`ν ≠ 0`. -/
theorem tensorBar_tmul_sub_mem {ξ' ξ'' : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m} (hx : x ∈ weightSpace C n ξ')
    (hy : y ∈ weightSpace C m ξ'') :
    tensorBar C n m (x ⊗ₜ[RatFunc ℚ] y) - bar C n x ⊗ₜ[RatFunc ℚ] bar C m y ∈
      ⨆ ν : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ ξ'}, tensorWeightSpace C n m (ξ' - ν.1) (ξ'' + ν.1) :=
  tensorQuasiR_tmul_sub_mem C n m (bar_mem_weightSpace C n hx) (bar_mem_weightSpace C m hy)

/-- The bar map preserves the total weight. -/
theorem tensorBar_mem_tensorTotalWeightSpace {ξ : I →₀ ℕ}
    {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (ht : t ∈ tensorTotalWeightSpace C n m ξ) :
    tensorBar C n m t ∈ tensorTotalWeightSpace C n m ξ := by
  have hle : tensorTotalWeightSpace C n m ξ ≤
      (tensorTotalWeightSpace C n m ξ).comap (tensorBar C n m) := by
    refine tensorTotalWeightSpace_le fun ξ' ξ'' hξ x hx y hy => ?_
    rw [Submodule.mem_comap]
    have h1 := tensorBar_tmul_sub_mem C n m hx hy
    have h2 : bar C n x ⊗ₜ[RatFunc ℚ] bar C m y ∈ tensorTotalWeightSpace C n m ξ :=
      tensorWeightSpace_le_tensorTotalWeightSpace hξ
        (tmul_mem_tensorWeightSpace (bar_mem_weightSpace C n hx) (bar_mem_weightSpace C m hy))
    have h3 : (⨆ ν : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ ξ'},
        tensorWeightSpace C n m (ξ' - ν.1) (ξ'' + ν.1)) ≤ tensorTotalWeightSpace C n m ξ :=
      iSup_le fun ν => tensorWeightSpace_le_tensorTotalWeightSpace (by
        rw [← hξ, add_left_comm, tsub_add_cancel_of_le ν.2.2, add_comm])
    have h4 := add_mem (h3 h1) h2
    rwa [sub_add_cancel] at h4
  exact hle ht

end Bar

/-! ### The torus -/

section Torus

variable (n m : I → ℕ)

/-- The action of `K_μ` on `V(λ) ⊗ V(μ)`: `K_μ ⊗ K_μ`. -/
noncomputable def tensorTorusGen (μ : I →₀ ℤ) :
    Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  TensorProduct.map
    (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n)
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) μ))
    (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C m)
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) μ))

/-- `K_μ` on a pure tensor. -/
theorem tensorTorusGen_tmul (μ : I →₀ ℤ) (x : IntegrableModule.RootForm C n)
    (y : IntegrableModule.RootForm C m) :
    tensorTorusGen C n m μ (x ⊗ₜ[RatFunc ℚ] y) =
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) μ • x) ⊗ₜ[RatFunc ℚ]
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) μ • y) :=
  rfl

/-- The exponents of `K_μ` on the two factors of a tensor add up to the exponent for the sum of
the highest weights and the sum of the degrees. -/
theorem torusExp_add_torusExp {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (wt wt' : Λ →+ ℤ) (μ : Λ) (ξ' ξ'' : I →₀ ℕ) :
    torusExp C R wt μ ξ' + torusExp C R wt' μ ξ'' = torusExp C R (wt + wt') μ (ξ' + ξ'') := by
  unfold torusExp
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), AddMonoidHom.add_apply]
  ring

/-- The exponent of `K_{-μ}` is the opposite of the exponent of `K_μ`. -/
theorem torusExp_neg {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (wt : Λ →+ ℤ) (μ : Λ)
    (ξ : I →₀ ℕ) : torusExp C R wt (-μ) ξ = -torusExp C R wt μ ξ := by
  have h := torusExp_add C R wt μ (-μ) ξ
  rw [add_neg_cancel, torusExp_zero] at h
  omega

/-- `K_μ ⊗ K_μ` multiplies the vectors of weight `λ + μ - ξ` by a power of `q`. -/
theorem tensorTorusGen_of_mem_tensorTotalWeightSpace (μ : I →₀ ℤ) {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m ξ) :
    tensorTorusGen C n m μ z =
      ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C)
        (rootWeight C n + rootWeight C m) μ ξ) • z := by
  have hle : tensorTotalWeightSpace C n m ξ ≤ LinearMap.eqLocus (tensorTorusGen C n m μ)
      (((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C)
        (rootWeight C n + rootWeight C m) μ ξ) • LinearMap.id) := by
    refine tensorTotalWeightSpace_le fun ξ' ξ'' hξ x hx y hy => ?_
    rw [LinearMap.mem_eqLocus, tensorTorusGen_tmul, K_smul_of_mem_weightSpace C n μ hx,
      K_smul_of_mem_weightSpace C m μ hy, TensorProduct.smul_tmul_smul,
      ← zpow_add₀ RatFunc.X_ne_zero, torusExp_add_torusExp, hξ, LinearMap.smul_apply,
      LinearMap.id_apply]
  exact hle hz

/-- The bar map exchanges `K_μ` and `K_{-μ}`. -/
theorem tensorBar_tensorTorusGen (μ : I →₀ ℤ)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorBar C n m (tensorTorusGen C n m μ t) =
      tensorTorusGen C n m (-μ) (tensorBar C n m t) := by
  have hle : ∀ ξ' ξ'' : I →₀ ℕ, tensorWeightSpace C n m ξ' ξ'' ≤
      LinearMap.eqLocus ((tensorBar C n m).comp (tensorTorusGen C n m μ))
        ((tensorTorusGen C n m (-μ)).comp (tensorBar C n m)) := by
    intro ξ' ξ'' z hz
    have hz' : z ∈ tensorTotalWeightSpace C n m (ξ' + ξ'') :=
      tensorWeightSpace_le_tensorTotalWeightSpace rfl hz
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply,
      tensorTorusGen_of_mem_tensorTotalWeightSpace C n m μ hz', map_smulₛₗ, ratFuncBar_X_zpow,
      tensorTorusGen_of_mem_tensorTotalWeightSpace C n m (-μ)
        (tensorBar_mem_tensorTotalWeightSpace C n m hz'), torusExp_neg]
  have htop : t ∈ ⨆ ξ', ⨆ ξ'', tensorWeightSpace C n m ξ' ξ'' := by
    rw [iSup_tensorWeightSpace]
    trivial
  exact (iSup_le fun ξ' => iSup_le fun ξ'' => hle ξ' ξ'') htop

end Torus

end IntegrableModule.RootForm

end QuantumGroup
