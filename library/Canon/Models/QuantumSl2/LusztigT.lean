import Canon.Models.QuantumSl2.Basis

noncomputable section

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace LusztigSymmetry

/-- `K` commutes with `E F`. -/
theorem K_mul_E_mul_F : (gen .K * (gen .E * gen .F) : U q) = gen .E * gen .F * gen .K := by
  rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm, smul_smul,
    q2_mul_qm2, one_smul, mul_assoc]

/-- `K` commutes with `F E`. -/
theorem K_mul_F_mul_E : (gen .K * (gen .F * gen .E) : U q) = gen .F * gen .E * gen .K := by
  rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_E, mul_smul_comm, smul_smul,
    qm2_mul_q2, one_smul, mul_assoc]

theorem F_K_Kinv_E : (gen .F * gen .K * (gen .Kinv * gen .E) : U q) = gen .F * gen .E := by
  rw [mul_assoc, ← mul_assoc (gen .K), K_mul_Kinv, one_mul]

theorem Kinv_E_F_K : (gen .Kinv * gen .E * (gen .F * gen .K) : U q) = gen .E * gen .F := by
  rw [mul_assoc, ← mul_assoc (gen .E), ← K_mul_E_mul_F, Kinv_mul_K_assoc]

theorem Kinv_F_E_K : (gen .Kinv * gen .F * (gen .E * gen .K) : U q) = gen .F * gen .E := by
  rw [mul_assoc, ← mul_assoc (gen .F), ← K_mul_F_mul_E, Kinv_mul_K_assoc]

theorem E_K_Kinv_F : (gen .E * gen .K * (gen .Kinv * gen .F) : U q) = gen .E * gen .F := by
  rw [mul_assoc, ← mul_assoc (gen .K), K_mul_Kinv, one_mul]

theorem neg_neg_U (x : U q) : -(-x) = x := neg_neg x

theorem neg_sub_U (x y : U q) : -(x - y) = y - x := neg_sub x y

theorem q_sub_smul_neg (x y : U q) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (-(x - y)) = -(((q : k) - ((q⁻¹ : kˣ) : k)) • (x - y)) :=
  smul_neg _ _

theorem neg_smul_U (r : k) (x : U q) : -r • x = -(r • x) := neg_smul r x

/-- `(-x)^n = (-1)^n x^n`. -/
theorem neg_pow_U (x : U q) (n : ℕ) : (-x) ^ n = (-1 : k) ^ n • x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_neg_U, smul_mul_assoc, pow_succ, pow_succ, mul_neg_one, neg_smul_U]

/-- `K^n F = q^{-2n} F K^n`. -/
theorem K_pow_mul_F (n : ℕ) :
    (gen .K ^ n * gen .F : U q) = ((q ^ (-2 * (n : ℤ)) : kˣ) : k) • (gen .F * gen .K ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, K_mul_F, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      ← Units.val_mul, ← zpow_add, mul_assoc]
    congr 3
    push_cast
    ring

/-- `E K^{-n} = q^{2n} K^{-n} E`. -/
theorem E_mul_Kinv_pow (n : ℕ) :
    (gen .E * gen .Kinv ^ n : U q) = ((q ^ (2 * n) : kˣ) : k) • (gen .Kinv ^ n * gen .E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, E_mul_Kinv, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
      smul_smul, ← Units.val_mul, ← pow_add, mul_assoc]
    congr 3
    ring

/-- `(F K)^n = q^{-n(n-1)} F^n K^n`. -/
theorem F_mul_K_pow (n : ℕ) :
    (gen .F * gen .K) ^ n =
      ((q ^ (-((n : ℤ) * (n - 1))) : kˣ) : k) • (gen .F ^ n * gen .K ^ n : U q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc (gen .F ^ n), ← mul_assoc (gen .K ^ n),
      K_pow_mul_F, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add,
      pow_succ, pow_succ]
    simp only [mul_assoc]
    congr 3
    push_cast
    ring

/-- `(K⁻¹ E)^n = q^{n(n-1)} K^{-n} E^n`. -/
theorem Kinv_mul_E_pow (n : ℕ) :
    (gen .Kinv * gen .E) ^ n =
      ((q ^ (n * (n - 1)) : kˣ) : k) • (gen .Kinv ^ n * gen .E ^ n : U q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, mul_assoc (gen .Kinv), ← mul_assoc (gen .E),
      E_mul_Kinv_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← pow_add,
      pow_succ', pow_succ']
    simp only [mul_assoc]
    congr 3
    cases n <;> simp; ring

end LusztigSymmetry

open LusztigSymmetry

variable (q) in
/-- The generator table of Lusztig's `T`: `E ↦ -F K`, `F ↦ -K⁻¹ E`, `K ↦ K⁻¹`, `K⁻¹ ↦ K`. -/
def lusztigTGen : Gen → U q
  | .E => -(gen .F * gen .K)
  | .F => -(gen .Kinv * gen .E)
  | .K => gen .Kinv
  | .Kinv => gen .K

variable (q) in
/-- The generator table of `T⁻¹`: `E ↦ -K⁻¹ F`, `F ↦ -E K`, `K ↦ K⁻¹`, `K⁻¹ ↦ K`. -/
def lusztigTInvGen : Gen → U q
  | .E => -(gen .Kinv * gen .F)
  | .F => -(gen .E * gen .K)
  | .K => gen .Kinv
  | .Kinv => gen .K

variable (q) in
/-- Lusztig's `T` as an algebra endomorphism of `U q`. -/
def lusztigTHom : U q →ₐ[k] U q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (lusztigTGen q), by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_sub, map_one, FreeAlgebra.lift_ι_apply, lusztigTGen]
    · exact Kinv_mul_K
    · exact K_mul_Kinv
    · rw [mul_neg_U, neg_mul_U, smul_neg_U, ← mul_assoc, Kinv_mul_F, smul_mul_assoc, mul_assoc,
        Kinv_mul_K, mul_one, mul_assoc, K_mul_Kinv, mul_one]
    · rw [mul_neg_U, neg_mul_U, smul_neg_U, mul_assoc, E_mul_Kinv, mul_smul_comm, smul_smul,
        qm2_mul_q2, one_smul]
    · rw [neg_mul_neg_U, neg_mul_neg_U, F_K_Kinv_E, Kinv_E_F_K, ← neg_sub_U, q_sub_smul_neg,
        E_F_comm, neg_sub_U]⟩

variable (q) in
/-- Lusztig's `T⁻¹` as an algebra endomorphism of `U q`. -/
def lusztigTInvHom : U q →ₐ[k] U q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (lusztigTInvGen q), by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_sub, map_one, FreeAlgebra.lift_ι_apply, lusztigTInvGen]
    · exact Kinv_mul_K
    · exact K_mul_Kinv
    · rw [mul_neg_U, neg_mul_U, smul_neg_U, mul_assoc (gen .Kinv) (gen .F),
        Kinv_mul_F, mul_smul_comm]
    · rw [mul_neg_U, neg_mul_U, smul_neg_U, mul_assoc, K_mul_Kinv, mul_one, E_mul_K,
        mul_smul_comm, Kinv_mul_K_assoc]
    · rw [neg_mul_neg_U, neg_mul_neg_U, Kinv_F_E_K, E_K_Kinv_F, ← neg_sub_U, q_sub_smul_neg,
        E_F_comm, neg_sub_U]⟩

theorem lusztigTHom_gen (g : Gen) : lusztigTHom q (gen g) = lusztigTGen q g := by
  simp [lusztigTHom]

theorem lusztigTInvHom_gen (g : Gen) : lusztigTInvHom q (gen g) = lusztigTInvGen q g := by
  simp [lusztigTInvHom]

theorem lusztigTInvHom_comp_lusztigTHom :
    (lusztigTInvHom q).comp (lusztigTHom q) = AlgHom.id k (U q) :=
  algHom_ext fun g => by
    cases g <;> simp only [AlgHom.comp_apply, AlgHom.id_apply, lusztigTHom_gen, map_neg,
      map_mul, lusztigTGen, lusztigTInvHom_gen, lusztigTInvGen]
    · rw [neg_mul_U, neg_neg_U, mul_assoc, K_mul_Kinv, mul_one]
    · rw [mul_neg_U, neg_neg_U, ← mul_assoc, K_mul_Kinv, one_mul]

theorem lusztigTHom_comp_lusztigTInvHom :
    (lusztigTHom q).comp (lusztigTInvHom q) = AlgHom.id k (U q) :=
  algHom_ext fun g => by
    cases g <;> simp only [AlgHom.comp_apply, AlgHom.id_apply, lusztigTHom_gen, map_neg,
      map_mul, lusztigTGen, lusztigTInvHom_gen, lusztigTInvGen]
    · rw [mul_neg_U, neg_neg_U, ← mul_assoc, K_mul_Kinv, one_mul]
    · rw [neg_mul_U, neg_neg_U, mul_assoc, K_mul_Kinv, mul_one]

variable (q) in
/-- Lusztig's symmetry `T_α` of `U_q(sl₂)`: `T E = -F K`, `T F = -K⁻¹ E`, `T K = K⁻¹`. -/
def lusztigT : U q ≃ₐ[k] U q :=
  AlgEquiv.ofAlgHom (lusztigTHom q) (lusztigTInvHom q) lusztigTHom_comp_lusztigTInvHom
    lusztigTInvHom_comp_lusztigTHom

@[simp] theorem lusztigT_E : lusztigT q (gen .E) = -(gen .F * gen .K) := lusztigTHom_gen .E

@[simp] theorem lusztigT_F : lusztigT q (gen .F) = -(gen .Kinv * gen .E) := lusztigTHom_gen .F

@[simp] theorem lusztigT_K : lusztigT q (gen .K) = gen .Kinv := lusztigTHom_gen .K

@[simp] theorem lusztigT_Kinv : lusztigT q (gen .Kinv) = gen .K := lusztigTHom_gen .Kinv

@[simp] theorem lusztigT_symm_E : (lusztigT q).symm (gen .E) = -(gen .Kinv * gen .F) :=
  lusztigTInvHom_gen .E

@[simp] theorem lusztigT_symm_F : (lusztigT q).symm (gen .F) = -(gen .E * gen .K) :=
  lusztigTInvHom_gen .F

@[simp] theorem lusztigT_symm_K : (lusztigT q).symm (gen .K) = gen .Kinv :=
  lusztigTInvHom_gen .K

@[simp] theorem lusztigT_symm_Kinv : (lusztigT q).symm (gen .Kinv) = gen .K :=
  lusztigTInvHom_gen .Kinv

/-- `T` inverts the unit `K`: `T K^n = K^{-n}`. -/
theorem lusztigT_Kunit_zpow (n : ℤ) :
    lusztigT q ((Kunit ^ n : (U q)ˣ) : U q) = ((Kunit ^ (-n) : (U q)ˣ) : U q) := by
  have h : Units.map (lusztigT q : U q →* U q) Kunit = Kunit⁻¹ :=
    Units.ext (by simp [Kunit])
  have := congrArg Units.val (map_zpow (Units.map (lusztigT q : U q →* U q)) Kunit n)
  rwa [h, inv_zpow', Units.coe_map, MonoidHom.coe_coe] at this

/-- `T` preserves the counit. -/
theorem counit_lusztigT (x : U q) :
    Coalgebra.counit (R := k) (lusztigT q x) = Coalgebra.counit (R := k) x := by
  have : counitAlgHom.comp (lusztigT q : U q →ₐ[k] U q) = counitAlgHom :=
    algHom_ext fun g => by cases g <;> simp [counitAlgHom, counitGen]
  exact DFunLike.congr_fun this x

/-- `T² E = q² K⁻² E`. -/
theorem lusztigT_lusztigT_E :
    lusztigT q (lusztigT q (gen .E)) = ((q ^ 2 : kˣ) : k) • (gen .Kinv * gen .Kinv * gen .E) := by
  rw [lusztigT_E, map_neg, map_mul, lusztigT_F, lusztigT_K, neg_mul_U, neg_neg_U, mul_assoc,
    E_mul_Kinv, mul_smul_comm, mul_assoc]

/-- `T² F = q⁻² F K²`. -/
theorem lusztigT_lusztigT_F :
    lusztigT q (lusztigT q (gen .F)) =
      ((q ^ (-2 : ℤ) : kˣ) : k) • (gen .F * gen .K * gen .K) := by
  rw [lusztigT_F, map_neg, map_mul, lusztigT_E, lusztigT_Kinv, mul_neg_U, neg_neg_U, ← mul_assoc,
    K_mul_F, smul_mul_assoc]

/-- `T² K = K`. -/
theorem lusztigT_lusztigT_K : lusztigT q (lusztigT q (gen .K)) = gen .K := by
  rw [lusztigT_K, lusztigT_Kinv]

/-- `T E^n = (-1)^n q^{-n(n-1)} F^n K^n`. -/
theorem lusztigT_E_pow (n : ℕ) :
    lusztigT q (gen .E ^ n) =
      (-1 : k) ^ n • ((q ^ (-((n : ℤ) * (n - 1))) : kˣ) : k) • (gen .F ^ n * gen .K ^ n) := by
  rw [map_pow, lusztigT_E, neg_pow_U, F_mul_K_pow]

/-- `T F^n = (-1)^n q^{n(n-1)} K^{-n} E^n`. -/
theorem lusztigT_F_pow (n : ℕ) :
    lusztigT q (gen .F ^ n) =
      (-1 : k) ^ n • ((q ^ (n * (n - 1)) : kˣ) : k) • (gen .Kinv ^ n * gen .E ^ n) := by
  rw [map_pow, lusztigT_F, neg_pow_U, Kinv_mul_E_pow]

end UqSl2
