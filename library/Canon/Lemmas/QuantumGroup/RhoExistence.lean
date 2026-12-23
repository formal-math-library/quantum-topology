/-
Existence of the linear antiautomorphism `ρ` of the quantum group of `sl₂` over `ℚ(q)`.
-/
import Canon.Lemmas.QuantumGroup.TauExistence

/-!
# Existence of the antiautomorphism `ρ` of `U_q(sl₂)`

Let `U` be the quantum group of `sl₂` over `ℚ(q)`, presented by `E`, `F`, `K`, `K⁻¹`. The
assignment `E ↦ q K F`, `F ↦ q K⁻¹ E`, `K ↦ K`, `K⁻¹ ↦ K⁻¹` respects the defining relations when
it is read in the opposite algebra, so it extends to a product-reversing linear map of `U`. On
the generators this map is its own inverse, hence it is an involution of `U`.

## Main results

* `QuantumGroup.Uqsl2.Rho.exists_lift`: the extension, an algebra map from `U` to its opposite.
* `QuantumGroup.Uqsl2.Rho.algHom_ext`: algebra maps out of `U` are determined by their values on
  the four generators.
* `QuantumGroup.Uqsl2.Rho.exists_bijective_linear_antihom`: a bijective, additive, linear,
  product-reversing map with the values `q K F`, `q K⁻¹ E`, `K` on `E`, `F`, `K` exists, and it
  is an involution.
* `QuantumGroup.Uqsl2.Rho.eq_of_eq_on_generators`: maps of `U` of the same kind that agree on
  the four generators are equal.
* `QuantumGroup.Uqsl2.Rho.existsUnique_bijective_linear_antihom`: there is exactly one such map.
-/

noncomputable section

namespace QuantumGroup.Uqsl2.Rho

open QuantumGroup MulOpposite Tau

/-- `E K = q⁻² K E`. -/
theorem E_mul_K : E * K = (qq ^ 2)⁻¹ • (K * E) := by
  rw [K_mul_E, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 qq_ne), one_smul]

/-- `F K = q² K F`. -/
theorem F_mul_K : F * K = qq ^ 2 • (K * F) := by
  rw [K_mul_F, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 qq_ne), one_smul]

/-- `F K⁻¹ = q⁻² K⁻¹ F`. -/
theorem F_mul_Kinv : F * Kinv = (qq ^ 2)⁻¹ • (Kinv * F) := by
  rw [Kinv_mul_F, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 qq_ne), one_smul]

/-- `K⁻¹ E K = q⁻² E`. -/
theorem Kinv_mul_E_mul_K : Kinv * E * K = (qq ^ 2)⁻¹ • E := by
  rw [mul_assoc, E_mul_K, mul_smul_comm, ← mul_assoc, Kinv_mul_K, one_mul]

/-- `K F K⁻¹ = q⁻² F`. -/
theorem K_mul_F_mul_Kinv : K * F * Kinv = (qq ^ 2)⁻¹ • F := by
  rw [mul_assoc, F_mul_Kinv, mul_smul_comm, ← mul_assoc, K_mul_Kinv, one_mul]

/-- `q q q⁻² = 1`. -/
theorem qq_mul_qq_mul_inv : qq * qq * (qq ^ 2)⁻¹ = 1 := by
  rw [← sq, mul_inv_cancel₀ (pow_ne_zero 2 qq_ne)]

/-- `(q K⁻¹ E) (q K F) = E F`. -/
theorem smul_Kinv_E_mul_smul_K_F : qq • (Kinv * E) * qq • (K * F) = E * F := by
  rw [smul_mul_smul_comm, ← mul_assoc, Kinv_mul_E_mul_K, smul_mul_assoc, smul_smul,
    qq_mul_qq_mul_inv, one_smul]

/-- `(q K F) (q K⁻¹ E) = F E`. -/
theorem smul_K_F_mul_smul_Kinv_E : qq • (K * F) * qq • (Kinv * E) = F * E := by
  rw [smul_mul_smul_comm, ← mul_assoc, K_mul_F_mul_Kinv, smul_mul_assoc, smul_smul,
    qq_mul_qq_mul_inv, one_smul]

/-- The construction: the assignment `E ↦ q K F`, `F ↦ q K⁻¹ E`, `K ↦ K`, `K⁻¹ ↦ K⁻¹` extends
to an algebra map from `U` to its opposite algebra. -/
theorem exists_lift :
    ∃ T : U →ₐ[RatFunc ℚ] Uᵐᵒᵖ, T E = op (qq • (K * F)) ∧ T F = op (qq • (Kinv * E)) ∧
      T K = op K ∧ T Kinv = op Kinv := by
  let g : Gen Unit → Uᵐᵒᵖ := fun x => match x with
    | .E _ => op (qq • (K * F))
    | .F _ => op (qq • (Kinv * E))
    | .K _ => op K
    | .Kinv _ => op Kinv
  let L : FreeAlgebra (RatFunc ℚ) (Gen Unit) →ₐ[RatFunc ℚ] Uᵐᵒᵖ := FreeAlgebra.lift (RatFunc ℚ) g
  have hL : ∀ x, L (FreeAlgebra.ι (RatFunc ℚ) x) = g x := fun x => FreeAlgebra.lift_ι_apply _ _
  have hu : ((qUnit ^ (1 : Unit → ℕ) () : (RatFunc ℚ)ˣ) : RatFunc ℚ) = qq := by
    simp
  have hu' : (((qUnit ^ (1 : Unit → ℕ) ())⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = qq⁻¹ := by
    simp
  have hu2 : (((qUnit ^ (1 : Unit → ℕ) ()) ^
      (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) () () : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        qq ^ 2 := by
    simp
  have hu2' : (((qUnit ^ (1 : Unit → ℕ) ()) ^
      (-(Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) () ()) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        (qq ^ 2)⁻¹ := by
    simp
  have hrel : ∀ ⦃x y : FreeAlgebra (RatFunc ℚ) (Gen Unit)⦄,
      UqAt.Rel (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qUnit x y → L x = L y := by
    intro x y h
    cases h with
    | K_Kinv i =>
      rw [map_mul, map_one, hL, hL]
      change op K * op Kinv = 1
      rw [← op_mul, Kinv_mul_K, op_one]
    | Kinv_K i =>
      rw [map_mul, map_one, hL, hL]
      change op Kinv * op K = 1
      rw [← op_mul, K_mul_Kinv, op_one]
    | K_K i j => rfl
    | K_E i j =>
      rw [map_mul, map_smul, map_mul]
      simp only [hL]
      change op K * op (qq • (K * F)) = _ • (op (qq • (K * F)) * op K)
      rw [hu2, ← op_mul, ← op_mul, ← op_smul]
      congr 1
      rw [smul_mul_assoc, mul_assoc, F_mul_K, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
        mul_comm]
    | K_F i j =>
      rw [map_mul, map_smul, map_mul]
      simp only [hL]
      change op K * op (qq • (Kinv * E)) = _ • (op (qq • (Kinv * E)) * op K)
      rw [hu2', ← op_mul, ← op_mul, ← op_smul]
      congr 1
      rw [smul_mul_assoc, Kinv_mul_E_mul_K, mul_smul_comm, ← mul_assoc, K_mul_Kinv, one_mul,
        smul_smul, smul_smul, mul_comm]
    | E_F i =>
      rw [map_smul]
      simp only [map_sub, map_mul, hL]
      change _ • (op (qq • (K * F)) * op (qq • (Kinv * E)) -
        op (qq • (Kinv * E)) * op (qq • (K * F))) = op K - op Kinv
      rw [hu, hu', ← op_mul, ← op_mul, ← op_sub, ← op_smul, ← op_sub,
        smul_Kinv_E_mul_smul_K_F, smul_K_F_mul_smul_Kinv_E, E_F_rel]
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h
  refine ⟨RingQuot.liftAlgHom (RatFunc ℚ) ⟨L, hrel⟩, ?_, ?_, ?_, ?_⟩ <;>
    exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hL _)

/-- Two algebra maps out of `U` that agree on `E`, `F`, `K` and `K⁻¹` are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra (RatFunc ℚ) B] {S T : U →ₐ[RatFunc ℚ] B}
    (hE : S E = T E) (hF : S F = T F) (hK : S K = T K) (hKinv : S Kinv = T Kinv) : S = T := by
  refine RingQuot.ringQuot_ext' _ S T (FreeAlgebra.hom_ext (funext fun x => ?_))
  cases x with
  | E i => exact hE
  | F i => exact hF
  | K i => exact hK
  | Kinv i => exact hKinv

/-- An algebra map from `U` to its opposite with the values `q K F`, `q K⁻¹ E`, `K`, `K⁻¹` on
the generators is an involution of `U`. -/
theorem unop_unop_eq_self (T : U →ₐ[RatFunc ℚ] Uᵐᵒᵖ) (hE : T E = op (qq • (K * F)))
    (hF : T F = op (qq • (Kinv * E))) (hK : T K = op K) (hKinv : T Kinv = op Kinv) (x : U) :
    (T (T x).unop).unop = x := by
  have h : ((AlgEquiv.opOp (RatFunc ℚ) U).symm.toAlgHom.comp (AlgHom.op T)).comp T =
      AlgHom.id (RatFunc ℚ) U := by
    apply algHom_ext
    · change (T (T E).unop).unop = E
      rw [hE, unop_op, map_smul, map_mul, hK, hF, unop_smul, unop_mul, unop_op, unop_op,
        smul_mul_assoc, smul_smul, Kinv_mul_E_mul_K, smul_smul, qq_mul_qq_mul_inv, one_smul]
    · change (T (T F).unop).unop = F
      rw [hF, unop_op, map_smul, map_mul, hKinv, hE, unop_smul, unop_mul, unop_op, unop_op,
        smul_mul_assoc, smul_smul, K_mul_F_mul_Kinv, smul_smul, qq_mul_qq_mul_inv, one_smul]
    · change (T (T K).unop).unop = K
      rw [hK, unop_op, hK, unop_op]
    · change (T (T Kinv).unop).unop = Kinv
      rw [hKinv, unop_op, hKinv, unop_op]
  exact DFunLike.congr_fun h x

/-- There is a bijective additive map `ρ` of `U` to itself that is linear over `ℚ(q)`, reverses
products and takes the values `q K F`, `q K⁻¹ E` and `K` on `E`, `F` and `K`; it is its own
inverse. -/
theorem exists_bijective_linear_antihom :
    ∃ ρ : U → U, Function.Bijective ρ ∧ (∀ x y, ρ (x + y) = ρ x + ρ y) ∧
      (∀ (f : RatFunc ℚ) (x : U), ρ (f • x) = f • ρ x) ∧ (∀ x y, ρ (x * y) = ρ y * ρ x) ∧
      ρ E = qq • (K * F) ∧ ρ F = qq • (Kinv * E) ∧ ρ K = K := by
  obtain ⟨T, hTE, hTF, hTK, hTKinv⟩ := exists_lift
  have hinv : ∀ x, (T (T x).unop).unop = x := unop_unop_eq_self T hTE hTF hTK hTKinv
  refine ⟨fun x => (T x).unop, ⟨Function.LeftInverse.injective (g := fun y => (T y).unop) hinv,
    fun y => ⟨(T y).unop, hinv y⟩⟩, fun x y => ?_, fun f x => ?_, fun x y => ?_, ?_, ?_, ?_⟩
  · change (T (x + y)).unop = (T x).unop + (T y).unop
    rw [map_add, unop_add]
  · change (T (f • x)).unop = f • (T x).unop
    rw [map_smul, unop_smul]
  · change (T (x * y)).unop = (T y).unop * (T x).unop
    rw [map_mul, unop_mul]
  · exact congrArg unop hTE
  · exact congrArg unop hTF
  · exact congrArg unop hTK

/-- Two maps of `U` that are additive, semilinear for the same ring map of `ℚ(q)`, send `1` to
`1`, treat products in the same way, both reversing or both keeping the order, and agree on
`E`, `F`, `K`, `K⁻¹` are equal. -/
theorem eq_of_eq_on_generators {f g : U → U} (σ : RatFunc ℚ →+* RatFunc ℚ) (anti : Bool)
    (hf : (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : RatFunc ℚ) (x : U), f (c • x) = σ c • f x) ∧
      f 1 = 1 ∧ ∀ x y, f (x * y) = if anti then f y * f x else f x * f y)
    (hg : (∀ x y, g (x + y) = g x + g y) ∧ (∀ (c : RatFunc ℚ) (x : U), g (c • x) = σ c • g x) ∧
      g 1 = 1 ∧ ∀ x y, g (x * y) = if anti then g y * g x else g x * g y)
    (hE : f E = g E) (hF : f F = g F) (hK : f K = g K) (hKinv : f Kinv = g Kinv) : f = g := by
  funext x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc ℚ) _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hf.2.1, hg.2.1, hf.2.2.1, hg.2.2.1]
  | grade1 x =>
    cases x with
    | E i => exact hE
    | F i => exact hF
    | K i => exact hK
    | Kinv i => exact hKinv
  | mul a b ha hb => rw [map_mul, hf.2.2.2, hg.2.2.2, ha, hb]
  | add a b ha hb => rw [map_add, hf.1, hg.1, ha, hb]

/-- A surjective product-reversing map of `U` sends `1` to `1`. -/
theorem map_one_of_surjective {ρ : U → U} (hs : Function.Surjective ρ)
    (hmul : ∀ x y, ρ (x * y) = ρ y * ρ x) : ρ 1 = 1 := by
  obtain ⟨y, hy⟩ := hs 1
  have h1 := hmul 1 y
  rw [one_mul, hy, one_mul] at h1
  exact h1.symm

/-- A product-reversing map of `U` that sends `1` to `1` and fixes `K` fixes `K⁻¹`. -/
theorem map_Kinv_of_map_K {ρ : U → U} (hone : ρ 1 = 1) (hmul : ∀ x y, ρ (x * y) = ρ y * ρ x)
    (hK : ρ K = K) : ρ Kinv = Kinv := by
  have h1 : ρ Kinv * K = 1 :=
    calc ρ Kinv * K = ρ Kinv * ρ K := by rw [hK]
      _ = ρ (K * Kinv) := (hmul K Kinv).symm
      _ = 1 := by rw [K_mul_Kinv, hone]
  calc ρ Kinv = ρ Kinv * (K * Kinv) := by rw [K_mul_Kinv, mul_one]
    _ = Kinv := by rw [← mul_assoc, h1, one_mul]

/-- There is exactly one bijective additive map `ρ` of `U` to itself that is linear over
`ℚ(q)`, reverses products and takes the values `q K F`, `q K⁻¹ E` and `K` on `E`, `F` and
`K`. -/
theorem existsUnique_bijective_linear_antihom :
    ∃! ρ : U → U, Function.Bijective ρ ∧ (∀ x y, ρ (x + y) = ρ x + ρ y) ∧
      (∀ (f : RatFunc ℚ) (x : U), ρ (f • x) = f • ρ x) ∧ (∀ x y, ρ (x * y) = ρ y * ρ x) ∧
      ρ E = qq • (K * F) ∧ ρ F = qq • (Kinv * E) ∧ ρ K = K := by
  obtain ⟨ρ, h⟩ := exists_bijective_linear_antihom
  have data : ∀ {φ : U → U}, (Function.Bijective φ ∧ (∀ x y, φ (x + y) = φ x + φ y) ∧
      (∀ (f : RatFunc ℚ) (x : U), φ (f • x) = f • φ x) ∧ (∀ x y, φ (x * y) = φ y * φ x) ∧
      φ E = qq • (K * F) ∧ φ F = qq • (Kinv * E) ∧ φ K = K) →
      (∀ x y, φ (x + y) = φ x + φ y) ∧
        (∀ (c : RatFunc ℚ) (x : U), φ (c • x) = (RingHom.id (RatFunc ℚ)) c • φ x) ∧ φ 1 = 1 ∧
        ∀ x y, φ (x * y) = if true then φ y * φ x else φ x * φ y :=
    fun hφ => ⟨hφ.2.1, hφ.2.2.1, map_one_of_surjective hφ.1.2 hφ.2.2.2.1,
      fun x y => (hφ.2.2.2.1 x y).trans (if_pos rfl).symm⟩
  refine ⟨ρ, h, fun ρ' h' => ?_⟩
  exact eq_of_eq_on_generators (RingHom.id (RatFunc ℚ)) true (data h') (data h)
    (h'.2.2.2.2.1.trans h.2.2.2.2.1.symm) (h'.2.2.2.2.2.1.trans h.2.2.2.2.2.1.symm)
    (h'.2.2.2.2.2.2.trans h.2.2.2.2.2.2.symm)
    ((map_Kinv_of_map_K (map_one_of_surjective h'.1.2 h'.2.2.2.1) h'.2.2.2.1 h'.2.2.2.2.2.2).trans
      (map_Kinv_of_map_K (map_one_of_surjective h.1.2 h.2.2.2.1) h.2.2.2.1 h.2.2.2.2.2.2).symm)

end QuantumGroup.Uqsl2.Rho
