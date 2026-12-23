import Canon.Models.QuantumSl2.QBinomial
import Canon.Models.QuantumSl2.SmallDefs
import Mathlib.RingTheory.HopfAlgebra.Quotient

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- `Δ` of `U q` is `comulAlgHom`. -/
theorem comul_apply (x : U q) : Coalgebra.comul (R := k) x = comulAlgHom q x := rfl

/-- `ε` of `U q` is `counitAlgHom`. -/
theorem counit_apply (x : U q) : Coalgebra.counit (R := k) x = counitAlgHom x := rfl

/-- `comulAlgHom` on a generator is the table `comulGen`. -/
theorem comulAlgHom_gen (g : Gen) : comulAlgHom q (gen g) = comulGen q g := comul_gen g

/-- The value of the unit `q²` is `(q : k)²`. -/
theorem q_sq_val : ((q ^ 2 : kˣ) : k) = (q : k) ^ 2 := by simp

/-- `Δ(E^ℓ) = E^ℓ ⊗ K^ℓ + 1 ⊗ E^ℓ` when `q²` is a primitive `ℓ`-th root of unity. -/
theorem comul_E_pow (hp : IsPrimitiveRoot ((q : k) ^ 2) ℓ) (hℓ : 0 < ℓ) :
    Coalgebra.comul (R := k) (gen .E ^ ℓ : U q) =
      (gen .E ^ ℓ : U q) ⊗ₜ (gen .K ^ ℓ : U q) + (1 : U q) ⊗ₜ (gen .E ^ ℓ : U q) := by
  have h : ((gen .E : U q) ⊗ₜ[k] (gen .K : U q)) * ((1 : U q) ⊗ₜ[k] (gen .E : U q)) =
      (q : k) ^ 2 • (((1 : U q) ⊗ₜ[k] (gen .E : U q)) * (gen .E ⊗ₜ[k] gen .K)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_E, tmul_smul,
      q_sq_val]
  rw [comul_apply, map_pow, comulAlgHom_gen, comulGen, add_comm]
  refine (Gaussian.add_pow_of_isPrimitiveRoot (A := U q ⊗[k] U q) h hp hℓ).trans ?_
  rw [Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, add_comm]

/-- `Δ(F^ℓ) = F^ℓ ⊗ 1 + K^{-ℓ} ⊗ F^ℓ` when `q²` is a primitive `ℓ`-th root of unity. -/
theorem comul_F_pow (hp : IsPrimitiveRoot ((q : k) ^ 2) ℓ) (hℓ : 0 < ℓ) :
    Coalgebra.comul (R := k) (gen .F ^ ℓ : U q) =
      (gen .F ^ ℓ : U q) ⊗ₜ (1 : U q) + (gen .Kinv ^ ℓ : U q) ⊗ₜ (gen .F ^ ℓ : U q) := by
  have h : ((gen .Kinv : U q) ⊗ₜ[k] (gen .F : U q)) * ((gen .F : U q) ⊗ₜ[k] (1 : U q)) =
      (q : k) ^ 2 • (((gen .F : U q) ⊗ₜ[k] (1 : U q)) * (gen .Kinv ⊗ₜ[k] gen .F)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Kinv_mul_F, smul_tmul',
      q_sq_val]
  rw [comul_apply, map_pow, comulAlgHom_gen, comulGen]
  refine (Gaussian.add_pow_of_isPrimitiveRoot (A := U q ⊗[k] U q) h hp hℓ).trans ?_
  rw [Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow]

/-- `Δ(K^n) = K^n ⊗ K^n`. -/
theorem comul_K_pow (n : ℕ) :
    Coalgebra.comul (R := k) (gen .K ^ n : U q) = (gen .K ^ n : U q) ⊗ₜ (gen .K ^ n : U q) := by
  rw [comul_apply, map_pow, comulAlgHom_gen, comulGen, Algebra.TensorProduct.tmul_pow]

namespace Small

/-- `Δ` of `U q`, followed by `toSmall ⊗ toSmall`, respects the relations of `u_q(sl₂)`. -/
theorem rel_comul [IsSmallRoot q ℓ] ⦃x y : U q⦄ (h : SmallRel q ℓ x y) :
    ((Algebra.TensorProduct.map (toSmall q ℓ) (toSmall q ℓ)).comp (comulAlgHom q)) x =
      ((Algebra.TensorProduct.map (toSmall q ℓ) (toSmall q ℓ)).comp (comulAlgHom q)) y := by
  have hp : IsPrimitiveRoot ((q : k) ^ 2) ℓ := IsSmallRoot.isPrimitiveRoot
  have hℓ : 0 < ℓ := IsSmallRoot.pos q
  cases h
  · rw [AlgHom.comp_apply, ← comul_apply, comul_E_pow hp hℓ]
    simp [toSmall_E_pow]
  · rw [AlgHom.comp_apply, ← comul_apply, comul_F_pow hp hℓ]
    simp [toSmall_F_pow]
  · rw [AlgHom.comp_apply, ← comul_apply, comul_K_pow]
    simp [toSmall_K_pow, Algebra.TensorProduct.one_def]

/-- `ε` of `U q` respects the relations of `u_q(sl₂)`. -/
theorem rel_counit [IsSmallRoot q ℓ] ⦃x y : U q⦄ (h : SmallRel q ℓ x y) :
    (counitAlgHom : U q →ₐ[k] k) x = counitAlgHom y := by
  cases h <;> simp [← counit_apply, counit_gen, counitGen, (IsSmallRoot.pos q).ne']

end Small

variable (q ℓ) in
/-- The coproduct of `u_q(sl₂)`, induced by `Δ` of `U_q(sl₂)`. -/
def smallComul [IsSmallRoot q ℓ] :
    SmallU q ℓ →ₐ[k] SmallU q ℓ ⊗[k] SmallU q ℓ :=
  RingQuot.liftAlgHom k
    ⟨(Algebra.TensorProduct.map (toSmall q ℓ) (toSmall q ℓ)).comp (comulAlgHom q), Small.rel_comul⟩

variable (q ℓ) in
/-- The counit of `u_q(sl₂)`, induced by `ε` of `U_q(sl₂)`. -/
def smallCounit [IsSmallRoot q ℓ] : SmallU q ℓ →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨counitAlgHom, Small.rel_counit⟩

namespace Small

/-- `smallComul` on the class of `x` is the image of `Δ x`. -/
@[simp] theorem smallComul_toSmall [IsSmallRoot q ℓ] (x : U q) :
    smallComul q ℓ (toSmall q ℓ x) =
      Algebra.TensorProduct.map (toSmall q ℓ) (toSmall q ℓ) (comulAlgHom q x) := by
  unfold smallComul; simp

/-- `smallCounit` on the class of `x` is `ε x`. -/
@[simp] theorem smallCounit_toSmall [IsSmallRoot q ℓ] (x : U q) :
    smallCounit q ℓ (toSmall q ℓ x) = counitAlgHom x := by
  unfold smallCounit; simp

end Small

open UqSl2.Small in
/-- `u_q(sl₂)` is a bialgebra under `IsSmallRoot q ℓ`. -/
instance SmallU.bialgebra [IsSmallRoot q ℓ] : Bialgebra k (SmallU q ℓ) :=
  Bialgebra.ofAlgHom (smallComul q ℓ) (smallCounit q ℓ)
    (smallAlgHom_ext fun g => by
      cases g <;> simp [comulAlgHom_gen, comulGen, Algebra.TensorProduct.one_def, tmul_add,
        add_tmul, add_assoc])
    (smallAlgHom_ext fun g => by
      cases g <;> simp [comulAlgHom_gen, comulGen, ← counit_apply, counit_gen, counitGen])
    (smallAlgHom_ext fun g => by
      cases g <;> simp [comulAlgHom_gen, comulGen, ← counit_apply, counit_gen, counitGen])

namespace Small

/-- `S(x^n) = S(x)^n` in `U q`. -/
theorem antipodeLin_pow (x : U q) (n : ℕ) : antipodeLin q (x ^ n) = antipodeLin q x ^ n := by
  induction n with
  | zero => simp [antipodeLin_one]
  | succ n ih => rw [pow_succ, antipodeLin_mul, ih, pow_succ']

/-- If `y x = p x y`, then `(x y)^n` is a scalar multiple of `x^n y^n`. -/
theorem exists_mul_pow {A : Type*} [Ring A] [Algebra k A] {x y : A} {p : k}
    (h : y * x = p • (x * y)) (n : ℕ) : ∃ c : k, (x * y) ^ n = c • (x ^ n * y ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * p ^ n, ?_⟩
    rw [pow_succ', hc, mul_smul_comm, mul_assoc, ← mul_assoc y, Gaussian.mul_pow_comm h,
      smul_mul_assoc,
      mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc, ← pow_succ', mul_assoc, ← pow_succ']

/-- `S(E^ℓ)` maps to `0` in `u_q(sl₂)`. -/
theorem toSmall_antipode_E_pow :
    toSmall q ℓ (antipodeLin q (gen .E ^ ℓ)) = 0 := by
  have h : (gen .Kinv * gen .E : U q) = ((q ^ (-2 : ℤ) : kˣ) : k) • (gen .E * gen .Kinv) := by
    rw [E_mul_Kinv, smul_smul, qm2_mul_q2, one_smul]
  obtain ⟨c, hc⟩ := exists_mul_pow h ℓ
  rw [antipodeLin_pow, antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op]
  have e : ((-(gen .E * gen .Kinv)) ^ ℓ : U q) = (-1) ^ ℓ * (gen .E * gen .Kinv) ^ ℓ :=
    neg_pow (R := U q) _ _
  rw [e, hc, map_mul, map_smul, map_mul, toSmall_E_pow, zero_mul, smul_zero, mul_zero]

/-- `S(F^ℓ)` maps to `0` in `u_q(sl₂)`. -/
theorem toSmall_antipode_F_pow :
    toSmall q ℓ (antipodeLin q (gen .F ^ ℓ)) = 0 := by
  have h : (gen .F * gen .K : U q) = ((q ^ 2 : kˣ) : k) • (gen .K * gen .F) := by
    rw [K_mul_F, smul_smul, q2_mul_qm2, one_smul]
  obtain ⟨c, hc⟩ := exists_mul_pow h ℓ
  rw [antipodeLin_pow, antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op]
  have e : ((-(gen .K * gen .F)) ^ ℓ : U q) = (-1) ^ ℓ * (gen .K * gen .F) ^ ℓ :=
    neg_pow (R := U q) _ _
  rw [e, hc, map_mul, map_smul, map_mul, toSmall_F_pow, mul_zero, smul_zero, mul_zero]

/-- `S(K^ℓ)` maps to `1` in `u_q(sl₂)`. -/
theorem toSmall_antipode_K_pow :
    toSmall q ℓ (antipodeLin q (gen .K ^ ℓ)) = 1 := by
  rw [antipodeLin_pow, antipodeLin_gen]
  simpa [antipodeGen] using toSmall_Kinv_pow

/-- The antipode of `U q`, into the opposite of `u_q(sl₂)`, respects the relations. -/
theorem rel_antipode ⦃x y : U q⦄ (h : SmallRel q ℓ x y) :
    ((AlgHom.op (toSmall q ℓ)).comp (antipodeAlgHom q)) x =
      ((AlgHom.op (toSmall q ℓ)).comp (antipodeAlgHom q)) y := by
  change MulOpposite.op (toSmall q ℓ (antipodeLin q x)) =
    MulOpposite.op (toSmall q ℓ (antipodeLin q y))
  congr 1
  cases h
  · rw [toSmall_antipode_E_pow, map_zero, map_zero]
  · rw [toSmall_antipode_F_pow, map_zero, map_zero]
  · rw [toSmall_antipode_K_pow, antipodeLin_one, map_one]

end Small

variable (q ℓ) in
/-- The antipode of `u_q(sl₂)` into the opposite algebra, induced by `S` of `U_q(sl₂)`. -/
def smallAntipodeAlgHom : SmallU q ℓ →ₐ[k] (SmallU q ℓ)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨(AlgHom.op (toSmall q ℓ)).comp (antipodeAlgHom q), Small.rel_antipode⟩

variable (q ℓ) in
/-- The antipode of `u_q(sl₂)` as a linear endomorphism. -/
def smallAntipode : SmallU q ℓ →ₗ[k] SmallU q ℓ :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (smallAntipodeAlgHom q ℓ).toLinearMap

/-- `smallAntipode` on the class of `x` is the class of `S x`. -/
theorem Small.smallAntipode_toSmall (x : U q) :
    smallAntipode q ℓ (toSmall q ℓ x) = toSmall q ℓ (antipodeLin q x) := by
  simp [smallAntipode, smallAntipodeAlgHom]
  rfl

section Hopf

variable [IsSmallRoot q ℓ]

variable (q ℓ) in
/-- The quotient map `U_q(sl₂) → u_q(sl₂)` as a bialgebra map. -/
def toSmallBialgHom : U q →ₐc[k] SmallU q ℓ :=
  BialgHom.ofAlgHom (toSmall q ℓ) (AlgHom.ext fun x => Small.smallCounit_toSmall x)
    (AlgHom.ext fun x => (Small.smallComul_toSmall x).symm)

/-- The antipode structure on `u_q(sl₂)`. -/
instance SmallU.hopfAlgebraStruct : HopfAlgebraStruct k (SmallU q ℓ) where
  antipode := smallAntipode q ℓ

/-- `u_q(sl₂)` is a Hopf algebra under `IsSmallRoot q ℓ`. -/
instance SmallU.hopfAlgebra : HopfAlgebra k (SmallU q ℓ) :=
  HopfAlgebra.ofSurjective (toSmallBialgHom q ℓ) Small.toSmall_surjective
    (LinearMap.ext fun x => Small.smallAntipode_toSmall x)

namespace Small

/-- `Δ` of `u_q(sl₂)` on the class of `x` is the image of `Δ x`. -/
theorem comul_toSmall (x : U q) :
    Coalgebra.comul (R := k) (toSmall q ℓ x) =
      TensorProduct.map (toSmall q ℓ).toLinearMap (toSmall q ℓ).toLinearMap
        (Coalgebra.comul (R := k) x) :=
  smallComul_toSmall x

/-- `ε` of `u_q(sl₂)` on the class of `x` is `ε x`. -/
theorem counit_toSmall (x : U q) :
    Coalgebra.counit (R := k) (toSmall q ℓ x) = Coalgebra.counit (R := k) x :=
  smallCounit_toSmall x

/-- `S` of `u_q(sl₂)` on the class of `x` is the class of `S x`. -/
theorem antipode_toSmall (x : U q) :
    HopfAlgebra.antipode k (toSmall q ℓ x) = toSmall q ℓ (HopfAlgebra.antipode k x) :=
  smallAntipode_toSmall x

/-- `toSmallBialgHom` is `toSmall` as a function. -/
theorem toSmallBialgHom_apply (x : U q) : toSmallBialgHom q ℓ x = toSmall q ℓ x := rfl

/-- The coproduct of `u_q(sl₂)` on generators, image of `comulGen`. -/
theorem comul_toSmall_gen (g : Gen) :
    Coalgebra.comul (R := k) (toSmall q ℓ (gen g)) =
      TensorProduct.map (toSmall q ℓ).toLinearMap (toSmall q ℓ).toLinearMap (comulGen q g) := by
  rw [comul_toSmall, comul_gen]

/-- `ε` of `u_q(sl₂)` on a generator, from the table `counitGen`. -/
theorem counit_toSmall_gen (g : Gen) :
    Coalgebra.counit (R := k) (toSmall q ℓ (gen g)) = counitGen g := by
  rw [counit_toSmall, counit_gen]

/-- `S` of `u_q(sl₂)` on a generator, from the table `antipodeGen`. -/
theorem antipode_toSmall_gen (g : Gen) :
    HopfAlgebra.antipode k (toSmall q ℓ (gen g)) = toSmall q ℓ (antipodeGen q g).unop := by
  rw [antipode_toSmall, antipode_gen]

end Small

end Hopf

variable (q ℓ) in
/-- The kernel of `U_q(sl₂) → u_q(sl₂)`: the two-sided ideal generated by `E^ℓ`, `F^ℓ`,
`K^ℓ - 1`. -/
abbrev smallIdeal : Ideal (U q) := RingHom.ker (toSmall q ℓ)

namespace Small

/-- `E^ℓ` lies in the kernel of `toSmall`. -/
theorem E_pow_mem_smallIdeal : (gen .E ^ ℓ : U q) ∈ smallIdeal q ℓ :=
  RingHom.mem_ker.mpr toSmall_E_pow

/-- `F^ℓ` lies in the kernel of `toSmall`. -/
theorem F_pow_mem_smallIdeal : (gen .F ^ ℓ : U q) ∈ smallIdeal q ℓ :=
  RingHom.mem_ker.mpr toSmall_F_pow

/-- `K^ℓ - 1` lies in the kernel of `toSmall`. -/
theorem K_pow_sub_one_mem_smallIdeal : (gen .K ^ ℓ - 1 : U q) ∈ smallIdeal q ℓ :=
  RingHom.mem_ker.mpr (by rw [map_sub, toSmall_K_pow, map_one, sub_self])

end Small

open UqSl2.Small in
/-- The kernel of `U_q(sl₂) → u_q(sl₂)` is a Hopf ideal. -/
theorem smallIdeal_isHopfIdeal [IsSmallRoot q ℓ] : (smallIdeal q ℓ).IsHopfIdeal k := by
  let I := smallIdeal q ℓ
  let B : SmallU q ℓ →ₐ[k] U q ⧸ I := RingQuot.liftAlgHom k ⟨Ideal.Quotient.mkₐ k I,
    fun x y h => Ideal.Quotient.eq.mpr (RingHom.mem_ker.mpr (by
      rw [map_sub, sub_eq_zero]; exact RingQuot.mkAlgHom_rel k h))⟩
  have hB (x : U q) : B (toSmall q ℓ x) = Ideal.Quotient.mk I x :=
    RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x
  rw [Ideal.isHopfIdeal_iff]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [← counit_toSmall (ℓ := ℓ), (RingHom.mem_ker).mp hx, map_zero]
  · have key : TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ =
        TensorProduct.map B.toLinearMap B.toLinearMap ∘ₗ
          TensorProduct.map (toSmall q ℓ).toLinearMap (toSmall q ℓ).toLinearMap := by
      rw [← TensorProduct.map_comp]
      congr 1 <;> exact LinearMap.ext fun x => (hB x).symm
    have h0 : TensorProduct.map (toSmall q ℓ).toLinearMap (toSmall q ℓ).toLinearMap
        (Coalgebra.comul (R := k) x) = 0 := by
      rw [← comul_toSmall, (RingHom.mem_ker).mp hx, map_zero]
    rw [key]
    exact (congrArg (TensorProduct.map B.toLinearMap B.toLinearMap) h0).trans (map_zero _)
  · change toSmall q ℓ _ = 0
    rw [← antipode_toSmall, (RingHom.mem_ker).mp hx, map_zero]

end UqSl2
