/-
Existence and uniqueness of the antilinear antiautomorphism `τ` of the quantum group of `sl₂`
over `ℚ(q)`.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Canon.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.Uqsl2Relations

/-!
# Existence and uniqueness of the antiautomorphism `τ` of `U_q(sl₂)`

Let `U` be the quantum group of `sl₂` over `ℚ(q)`, presented by `E`, `F`, `K`, `K⁻¹`. The
assignment `E ↦ q F K⁻¹`, `F ↦ q E K`, `K ↦ K⁻¹`, `K⁻¹ ↦ K` respects the defining relations when
it is read in the opposite algebra with the scalars twisted by the bar conjugation `q ↦ q⁻¹`, so
it extends to a product-reversing antilinear map of `U`. The assignment `E ↦ q⁻¹ F K`,
`F ↦ q⁻¹ E K⁻¹`, `K ↦ K⁻¹` extends in the same way, and the two maps are inverse to each other.
A map of this kind is determined by its values on the generators.

## Main results

* `QuantumGroup.Uqsl2.Tau.exists_lift`: the extension, for a scalar `t` and a pair of inverse
  elements `κ`, `κ'` with the commutation rules of `K`.
* `QuantumGroup.Uqsl2.Tau.unop_unop_eq_self`: two such maps compose to the identity as soon as
  they do so on the generators.
* `QuantumGroup.Uqsl2.Tau.exists_bijective_antilinear_antihom`: a bijective, additive,
  antilinear, product-reversing map with the values `q F K⁻¹`, `q E K`, `K⁻¹` on `E`, `F`, `K`
  exists.
* `QuantumGroup.Uqsl2.Tau.existsUnique_bijective_antilinear_antihom`: there is exactly one such
  map.
-/

noncomputable section

namespace QuantumGroup.Uqsl2.Tau

open QuantumGroup MulOpposite

/-- The indeterminate `q` of the field `ℚ(q)` of rational functions, as a unit. -/
abbrev qUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The algebra `U`, the quantum group of `sl₂` over `ℚ(q)`. -/
abbrev U : Type := Uqsl2 qUnit

/-- The indeterminate `q` of `ℚ(q)`. -/
abbrev qq : RatFunc ℚ := RatFunc.X

/-- The generator `E` of `U`. -/
abbrev E : U := UqAt.gen _ 1 qUnit (.E ())

/-- The generator `F` of `U`. -/
abbrev F : U := UqAt.gen _ 1 qUnit (.F ())

/-- The generator `K` of `U`. -/
abbrev K : U := UqAt.gen _ 1 qUnit (.K ())

/-- The generator `K⁻¹` of `U`. -/
abbrev Kinv : U := UqAt.gen _ 1 qUnit (.Kinv ())

/-- The unit `q²` of `ℚ(q)`, and its inverse. -/
theorem val_sq :
    ((qUnit ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = qq ^ 2 ∧
      (((qUnit ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (qq ^ 2)⁻¹ := by
  simp

/-- `q` is not zero. -/
theorem qq_ne : qq ≠ 0 := RatFunc.X_ne_zero

/-- `K K⁻¹ = 1`. -/
theorem K_mul_Kinv : K * Kinv = 1 := gen_K_mul_gen_Kinv qUnit

/-- `K⁻¹ K = 1`. -/
theorem Kinv_mul_K : Kinv * K = 1 := gen_Kinv_mul_gen_K qUnit

/-- `K E = q² E K`. -/
theorem K_mul_E : K * E = qq ^ 2 • (E * K) := by
  have h := gen_K_mul_gen_E qUnit
  rwa [val_sq.1] at h

/-- `K F = q⁻² F K`. -/
theorem K_mul_F : K * F = (qq ^ 2)⁻¹ • (F * K) := by
  have h := gen_K_mul_gen_F qUnit
  rwa [val_sq.2] at h

/-- `K⁻¹ E = q⁻² E K⁻¹`. -/
theorem Kinv_mul_E : Kinv * E = (qq ^ 2)⁻¹ • (E * Kinv) := by
  have h := gen_Kinv_mul_gen_E qUnit
  rwa [val_sq.2] at h

/-- `K⁻¹ F = q² F K⁻¹`. -/
theorem Kinv_mul_F : Kinv * F = qq ^ 2 • (F * Kinv) := by
  have h := gen_Kinv_mul_gen_F qUnit
  rwa [val_sq.1] at h

/-- `(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem E_F_rel : (qq - qq⁻¹) • (E * F - F * E) = K - Kinv :=
  sub_smul_gen_E_mul_gen_F_sub qUnit

/-- `(a - b) y = -((b - a) y)` in `U`. -/
theorem neg_sub_smul (a b : RatFunc ℚ) (y : U) : (a - b) • y = -((b - a) • y) :=
  (congrArg (· • y) (neg_sub b a).symm).trans (neg_smul (b - a) y)

/-- The construction. Let `κ`, `κ'` be inverse to each other and commute with `K⁻¹`, with
`κ E = t² E κ` and `κ F = t⁻² F κ` for a scalar `t ≠ 0`. Then the assignment `E ↦ t F κ'`,
`F ↦ t E κ`, `K ↦ K⁻¹`, `K⁻¹ ↦ K` extends to a ring map from `U` to its opposite that is
semilinear for the bar conjugation. Used with `(t, κ) = (q, K)` for `τ` and `(q⁻¹, K⁻¹)` for
its inverse. -/
theorem exists_lift (t : RatFunc ℚ) (ht : t ≠ 0) (κ κ' : U) (h1 : κ * κ' = 1) (h2 : κ' * κ = 1)
    (hc : Kinv * κ = κ * Kinv) (hc' : Kinv * κ' = κ' * Kinv)
    (hE : κ * E = t ^ 2 • (E * κ)) (hF : κ * F = (t ^ 2)⁻¹ • (F * κ)) :
    ∃ T : U →+* Uᵐᵒᵖ, (∀ (f : RatFunc ℚ) (x : U), T (f • x) = ratFuncBar f • T x) ∧
      T E = op (t • (F * κ')) ∧ T F = op (t • (E * κ)) ∧ T K = op Kinv ∧ T Kinv = op K := by
  let inst : Algebra (RatFunc ℚ) Uᵐᵒᵖ := Algebra.compHom Uᵐᵒᵖ ratFuncBar
  have hsm : ∀ (c : RatFunc ℚ) (y : Uᵐᵒᵖ),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ inst.toSMul) c y = ratFuncBar c • y := fun c y => rfl
  let g : Gen Unit → Uᵐᵒᵖ := fun x => match x with
    | .E _ => op (t • (F * κ'))
    | .F _ => op (t • (E * κ))
    | .K _ => op Kinv
    | .Kinv _ => op K
  let L := @FreeAlgebra.lift (RatFunc ℚ) (Gen Unit) _ Uᵐᵒᵖ _ inst g
  have hL : ∀ x, L (FreeAlgebra.ι (RatFunc ℚ) x) = g x := fun x => FreeAlgebra.lift_ι_apply _ _
  have hLs : ∀ (c : RatFunc ℚ) x, L (c • x) = ratFuncBar c • L x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    exact (@Algebra.smul_def _ _ _ _ inst c (L x)).symm.trans (hsm _ _)
  have hκF : κ * F * κ' = (t ^ 2)⁻¹ • F := by
    rw [hF, smul_mul_assoc, mul_assoc, h1, mul_one]
  have hκE : κ' * E * κ = (t ^ 2)⁻¹ • E := by
    have h3 : E * κ = (t ^ 2)⁻¹ • (κ * E) := by
      rw [hE, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ht), one_smul]
    rw [mul_assoc, h3, mul_smul_comm, ← mul_assoc, h2, one_mul]
  have hb2 : ratFuncBar (qq ^ 2) = (qq ^ 2)⁻¹ := by rw [map_pow, ratFuncBar_X, inv_pow]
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
      change op Kinv * op K = 1
      rw [← op_mul, K_mul_Kinv, op_one]
    | Kinv_K i =>
      rw [map_mul, map_one, hL, hL]
      change op K * op Kinv = 1
      rw [← op_mul, Kinv_mul_K, op_one]
    | K_K i j => rfl
    | K_E i j =>
      rw [map_mul, hLs, map_mul]
      simp only [hL]
      change op Kinv * op (t • (F * κ')) = ratFuncBar _ • (op (t • (F * κ')) * op Kinv)
      rw [hu2, hb2, ← op_mul, ← op_mul, ← op_smul]
      congr 1
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc Kinv, Kinv_mul_F, smul_mul_assoc, smul_smul,
        smul_smul, mul_assoc F Kinv κ', hc', mul_assoc F κ' Kinv, mul_comm _ t, mul_assoc t,
        inv_mul_cancel₀ (pow_ne_zero 2 qq_ne), mul_one]
    | K_F i j =>
      rw [map_mul, hLs, map_mul]
      simp only [hL]
      change op Kinv * op (t • (E * κ)) = ratFuncBar _ • (op (t • (E * κ)) * op Kinv)
      rw [hu2', map_inv₀, hb2, inv_inv, ← op_mul, ← op_mul, ← op_smul]
      congr 1
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc Kinv, Kinv_mul_E, smul_mul_assoc, smul_smul,
        smul_smul, mul_assoc E Kinv κ, hc, mul_assoc E κ Kinv, mul_comm _ t, mul_assoc t,
        mul_inv_cancel₀ (pow_ne_zero 2 qq_ne), mul_one]
    | E_F i =>
      rw [hLs]
      simp only [map_sub, map_mul, hL]
      change (ratFuncBar _ - ratFuncBar _) • (op (t • (F * κ')) * op (t • (E * κ)) -
        op (t • (E * κ)) * op (t • (F * κ'))) = op Kinv - op K
      rw [hu, hu', map_inv₀, ratFuncBar_X, inv_inv, ← op_mul, ← op_mul, ← op_sub, ← op_smul,
        ← op_sub]
      congr 1
      have e1 : t • (E * κ) * t • (F * κ') = E * F := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc E, ← mul_assoc κ, hκF,
          mul_smul_comm, smul_smul]
        rw [show t * t * (t ^ 2)⁻¹ = 1 by field_simp, one_smul]
      have e2 : t • (F * κ') * t • (E * κ) = F * E := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc F, ← mul_assoc κ', hκE,
          mul_smul_comm, smul_smul]
        rw [show t * t * (t ^ 2)⁻¹ = 1 by field_simp, one_smul]
      rw [e1, e2]
      have h3 := E_F_rel
      rw [← neg_sub K Kinv, ← h3]
      exact neg_sub_smul _ _ _
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h
  let S := @RingQuot.liftAlgHom (RatFunc ℚ) _ _ _ _ _ _ inst _ ⟨L, hrel⟩
  refine ⟨(S : U →+* Uᵐᵒᵖ), fun f x => ?_, ?_, ?_, ?_, ?_⟩
  · change S (f • x) = ratFuncBar f • S x
    rw [Algebra.smul_def, map_mul]
    have h3 : S (algebraMap (RatFunc ℚ) U f) = @algebraMap (RatFunc ℚ) Uᵐᵒᵖ _ _ inst f :=
      @AlgHom.commutes (RatFunc ℚ) U Uᵐᵒᵖ _ _ _ _ inst S f
    rw [h3]
    exact (@Algebra.smul_def _ _ _ _ inst f (S x)).symm.trans (hsm _ _)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hL _)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hL _)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hL _)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hL _)


/-- Two ring maps from `U` to its opposite that are semilinear for the bar conjugation compose
to the identity when they do so on the generators. -/
theorem unop_unop_eq_self (S T : U →+* Uᵐᵒᵖ)
    (hS : ∀ (f : RatFunc ℚ) (x : U), S (f • x) = ratFuncBar f • S x)
    (hT : ∀ (f : RatFunc ℚ) (x : U), T (f • x) = ratFuncBar f • T x)
    (h : ∀ g : Gen Unit, (S (T (UqAt.gen _ 1 qUnit g)).unop).unop =
      UqAt.gen _ 1 qUnit g) (x : U) : (S (T x).unop).unop = x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc ℚ) _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hT, map_one, unop_smul, unop_one, hS,
      map_one, unop_smul, unop_one, ratFuncBar_ratFuncBar]
  | grade1 g => exact h g
  | mul a b ha hb => rw [map_mul, map_mul, unop_mul, map_mul, unop_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, unop_add, map_add, unop_add, ha, hb]

/-- There is a bijective additive map `τ` of `U` to itself that is antilinear for the bar
conjugation, reverses products and takes the values `q F K⁻¹`, `q E K` and `K⁻¹` on `E`, `F` and
`K`. Its inverse comes from the same construction with `(q⁻¹, K⁻¹)` in place of `(q, K)`. -/
theorem exists_bijective_antilinear_antihom :
    ∃ τ : U → U, Function.Bijective τ ∧ (∀ x y, τ (x + y) = τ x + τ y) ∧
      (∀ (f : RatFunc ℚ) (x : U), τ (f • x) = ratFuncBar f • τ x) ∧
      (∀ x y, τ (x * y) = τ y * τ x) ∧
      τ E = qq • (F * Kinv) ∧ τ F = qq • (E * K) ∧ τ K = Kinv := by
  obtain ⟨T, hT, hTE, hTF, hTK, hTKinv⟩ := exists_lift qq qq_ne K Kinv K_mul_Kinv Kinv_mul_K
    (Kinv_mul_K.trans K_mul_Kinv.symm) rfl K_mul_E K_mul_F
  obtain ⟨S, hS, hSE, hSF, hSK, hSKinv⟩ := exists_lift qq⁻¹ (inv_ne_zero qq_ne) Kinv K
    Kinv_mul_K K_mul_Kinv rfl (Kinv_mul_K.trans K_mul_Kinv.symm)
    (by rw [inv_pow]; exact Kinv_mul_E) (by rw [inv_pow, inv_inv]; exact Kinv_mul_F)
  have hq : qq⁻¹ * qq⁻¹ * qq ^ 2 = 1 := by
    rw [← mul_inv, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 qq_ne)]
  have hq' : qq * qq * (qq ^ 2)⁻¹ = 1 := by
    rw [← sq, mul_inv_cancel₀ (pow_ne_zero 2 qq_ne)]
  have hST : ∀ x, (S (T x).unop).unop = x := unop_unop_eq_self S T hS hT (by
    intro g
    cases g with
    | E i =>
      change (S (T E).unop).unop = E
      rw [hTE, unop_op, hS, ratFuncBar_X, map_mul, hSF, hSKinv, ← op_mul, unop_smul, unop_op,
        mul_smul_comm, smul_smul, ← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, K_mul_Kinv,
        mul_one, smul_smul, hq, one_smul]
    | F i =>
      change (S (T F).unop).unop = F
      rw [hTF, unop_op, hS, ratFuncBar_X, map_mul, hSE, hSK, ← op_mul, unop_smul, unop_op,
        mul_smul_comm, smul_smul, ← mul_assoc, Kinv_mul_F, smul_mul_assoc, mul_assoc, Kinv_mul_K,
        mul_one, smul_smul, hq, one_smul]
    | K i =>
      change (S (T K).unop).unop = K
      rw [hTK, unop_op, hSKinv, unop_op]
    | Kinv i =>
      change (S (T Kinv).unop).unop = Kinv
      rw [hTKinv, unop_op, hSK, unop_op])
  have hTS : ∀ x, (T (S x).unop).unop = x := unop_unop_eq_self T S hT hS (by
    intro g
    cases g with
    | E i =>
      change (T (S E).unop).unop = E
      rw [hSE, unop_op, hT, map_inv₀, ratFuncBar_X, inv_inv, map_mul, hTF, hTK, ← op_mul,
        unop_smul, unop_op, mul_smul_comm, smul_smul, ← mul_assoc, Kinv_mul_E, smul_mul_assoc,
        mul_assoc, Kinv_mul_K, mul_one, smul_smul, hq', one_smul]
    | F i =>
      change (T (S F).unop).unop = F
      rw [hSF, unop_op, hT, map_inv₀, ratFuncBar_X, inv_inv, map_mul, hTE, hTKinv, ← op_mul,
        unop_smul, unop_op, mul_smul_comm, smul_smul, ← mul_assoc, K_mul_F, smul_mul_assoc,
        mul_assoc, K_mul_Kinv, mul_one, smul_smul, hq', one_smul]
    | K i =>
      change (T (S K).unop).unop = K
      rw [hSK, unop_op, hTKinv, unop_op]
    | Kinv i =>
      change (T (S Kinv).unop).unop = Kinv
      rw [hSKinv, unop_op, hTK, unop_op])
  refine ⟨fun x => (T x).unop, ⟨Function.LeftInverse.injective (g := fun y => (S y).unop) hST,
    fun y => ⟨(S y).unop, hTS y⟩⟩, fun x y => ?_, fun f x => ?_, fun x y => ?_, ?_, ?_, ?_⟩
  · change (T (x + y)).unop = (T x).unop + (T y).unop
    rw [map_add, unop_add]
  · change (T (f • x)).unop = ratFuncBar f • (T x).unop
    rw [hT, unop_smul]
  · change (T (x * y)).unop = (T y).unop * (T x).unop
    rw [map_mul, unop_mul]
  · exact congrArg unop hTE
  · exact congrArg unop hTF
  · exact congrArg unop hTK

/-- Two bijective, additive, antilinear, product-reversing maps of `U` with the values
`q F K⁻¹`, `q E K` and `K⁻¹` on `E`, `F` and `K` are equal: both send `1` to `1` and `K⁻¹` to
`K`, so they agree on the generators. -/
theorem eq_of_bijective_antilinear_antihom {τ τ' : U → U}
    (h : Function.Bijective τ ∧ (∀ x y, τ (x + y) = τ x + τ y) ∧
      (∀ (f : RatFunc ℚ) (x : U), τ (f • x) = ratFuncBar f • τ x) ∧
      (∀ x y, τ (x * y) = τ y * τ x) ∧
      τ E = qq • (F * Kinv) ∧ τ F = qq • (E * K) ∧ τ K = Kinv)
    (h' : Function.Bijective τ' ∧ (∀ x y, τ' (x + y) = τ' x + τ' y) ∧
      (∀ (f : RatFunc ℚ) (x : U), τ' (f • x) = ratFuncBar f • τ' x) ∧
      (∀ x y, τ' (x * y) = τ' y * τ' x) ∧
      τ' E = qq • (F * Kinv) ∧ τ' F = qq • (E * K) ∧ τ' K = Kinv) : τ = τ' := by
  obtain ⟨hb, hadd, hsmul, hmul, hE, hF, hK⟩ := h
  obtain ⟨hb', hadd', hsmul', hmul', hE', hF', hK'⟩ := h'
  have one : ∀ {σ : U → U}, Function.Bijective σ → (∀ x y, σ (x * y) = σ y * σ x) →
      σ 1 = 1 := by
    intro σ hσ hm
    obtain ⟨y, hy⟩ := hσ.2 1
    have h1 := hm 1 y
    rw [one_mul, hy, one_mul] at h1
    exact h1.symm
  have kinv : ∀ {σ : U → U}, σ 1 = 1 → (∀ x y, σ (x * y) = σ y * σ x) → σ K = Kinv →
      σ Kinv = K := by
    intro σ h1 hm hσK
    have h2 : σ Kinv * Kinv = 1 :=
      calc σ Kinv * Kinv = σ Kinv * σ K := by rw [hσK]
        _ = σ (K * Kinv) := (hm K Kinv).symm
        _ = 1 := by rw [K_mul_Kinv, h1]
    calc σ Kinv = σ Kinv * (Kinv * K) := by rw [Kinv_mul_K, mul_one]
      _ = K := by rw [← mul_assoc, h2, one_mul]
  funext x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc ℚ) _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hsmul, hsmul', one hb hmul,
      one hb' hmul']
  | grade1 g =>
    cases g with
    | E i => exact hE.trans hE'.symm
    | F i => exact hF.trans hF'.symm
    | K i => exact hK.trans hK'.symm
    | Kinv i => exact (kinv (one hb hmul) hmul hK).trans (kinv (one hb' hmul') hmul' hK').symm
  | mul a b ha hb => rw [map_mul, hmul, hmul', ha, hb]
  | add a b ha hb => rw [map_add, hadd, hadd', ha, hb]

/-- There is exactly one bijective additive map `τ` of `U` to itself that is antilinear for the
bar conjugation, reverses products and takes the values `q F K⁻¹`, `q E K` and `K⁻¹` on `E`, `F`
and `K`. -/
theorem existsUnique_bijective_antilinear_antihom :
    ∃! τ : U → U, Function.Bijective τ ∧ (∀ x y, τ (x + y) = τ x + τ y) ∧
      (∀ (f : RatFunc ℚ) (x : U), τ (f • x) = ratFuncBar f • τ x) ∧
      (∀ x y, τ (x * y) = τ y * τ x) ∧
      τ E = qq • (F * Kinv) ∧ τ F = qq • (E * K) ∧ τ K = Kinv := by
  obtain ⟨τ, h⟩ := exists_bijective_antilinear_antihom
  exact ⟨τ, h, fun τ' h' => eq_of_bijective_antilinear_antihom h' h⟩

end QuantumGroup.Uqsl2.Tau
