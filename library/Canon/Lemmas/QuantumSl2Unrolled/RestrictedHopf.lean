/-
Relations, the universal property and the Hopf laws of the restricted unrolled quantum group of
`sl(2)` given by generators and relations.
-/
import Canon.RingTheory.HopfAlgebra.Spherical
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Module

/-!
# The restricted unrolled quantum group of `sl(2)`: relations and Hopf laws

For the algebra `QuantumSl2.Restricted k q r` this file proves

* the defining relations between the generators `QuantumSl2.Restricted.gen`, in the forms used to
  move `H`, `K` and `K⁻¹` past `E` and `F`;
* the universal property: `QuantumSl2.Restricted.lift` is the algebra map with prescribed values
  on the generators, and two algebra maps that agree on the generators are equal
  (`QuantumSl2.Restricted.algHom_ext_gen`);
* that three algebra maps `Δ`, `ε`, `S` with the values of Costantino, Geer and Patureau-Mirand on
  the generators satisfy the laws of a Hopf algebra, so that they form a
  `QuantumSl2.Restricted.HopfStructure` (`QuantumSl2.Restricted.HopfStructure.ofGenerators`).
-/

universe u

open scoped TensorProduct

namespace QuantumSl2

namespace Restricted

section Relations

variable {k : Type u} [Field k] {q : kˣ} {r : ℕ}

/-- Related elements of the free algebra have the same image in the restricted quantum group. -/
theorem mk_rel {a b} (h : RestrictedRel k q r a b) :
    RingQuot.mkAlgHom k (RestrictedRel k q r) a = RingQuot.mkAlgHom k (RestrictedRel k q r) b :=
  RingQuot.mkAlgHom_rel k h

/-- The relation `H K = K H`. -/
theorem HK : (gen .H * gen .K : Restricted k q r) = gen .K * gen .H := by
  simpa only [gen, map_mul] using mk_rel (q := q) (r := r) RestrictedRel.hK

/-- The relation `H K⁻¹ = K⁻¹ H`. -/
theorem HKinv : (gen .H * gen .Kinv : Restricted k q r) = gen .Kinv * gen .H := by
  simpa only [gen, map_mul] using mk_rel (q := q) (r := r) RestrictedRel.hKinv

/-- The relation `H E - E H = 2 E`. -/
theorem HE_sub :
    (gen .H * gen .E - gen .E * gen .H : Restricted k q r) = (2 : k) • gen .E := by
  simpa only [gen, map_mul, map_sub, map_smul] using mk_rel (q := q) (r := r) RestrictedRel.hE

/-- The relation `H F - F H = -2 F`. -/
theorem HF_sub :
    (gen .H * gen .F - gen .F * gen .H : Restricted k q r) = -((2 : k) • gen .F) := by
  simpa only [gen, map_mul, map_sub, map_smul, map_neg] using
    mk_rel (q := q) (r := r) RestrictedRel.hF

/-- The relation `K K⁻¹ = 1`. -/
theorem KKinv : (gen .K * gen .Kinv : Restricted k q r) = 1 := by
  simpa only [gen, map_mul, map_one] using mk_rel (q := q) (r := r) RestrictedRel.kKinv

/-- The relation `K⁻¹ K = 1`. -/
theorem KinvK : (gen .Kinv * gen .K : Restricted k q r) = 1 := by
  simpa only [gen, map_mul, map_one] using mk_rel (q := q) (r := r) RestrictedRel.kinvK

/-- The relation `K E K⁻¹ = q² E`. -/
theorem KEKinv :
    (gen .K * gen .E * gen .Kinv : Restricted k q r) = ((q : k) ^ 2) • gen .E := by
  simpa only [gen, map_mul, map_smul] using mk_rel (q := q) (r := r) RestrictedRel.kE

/-- The relation `K F K⁻¹ = q⁻² F`. -/
theorem KFKinv :
    (gen .K * gen .F * gen .Kinv : Restricted k q r) = (((q⁻¹ : kˣ) : k) ^ 2) • gen .F := by
  simpa only [gen, map_mul, map_smul] using mk_rel (q := q) (r := r) RestrictedRel.kF

/-- The relation `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)`. -/
theorem EF_sub : (gen .E * gen .F - gen .F * gen .E : Restricted k q r) =
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .K - gen .Kinv) := by
  simpa only [gen, map_mul, map_sub, map_smul] using mk_rel (q := q) (r := r) RestrictedRel.eF

/-- The relation `E ^ r = 0`. -/
theorem E_pow : (gen .E : Restricted k q r) ^ r = 0 := by
  simpa only [gen, map_pow, map_zero] using mk_rel (q := q) (r := r) RestrictedRel.ePow

/-- The relation `F ^ r = 0`. -/
theorem F_pow : (gen .F : Restricted k q r) ^ r = 0 := by
  simpa only [gen, map_pow, map_zero] using mk_rel (q := q) (r := r) RestrictedRel.fPow

/-- `H` moves past `E`: `H E = 2 E + E H`. -/
theorem HE : (gen .H * gen .E : Restricted k q r) = (2 : k) • gen .E + gen .E * gen .H :=
  sub_eq_iff_eq_add.mp HE_sub

/-- `H` moves past `F`: `H F = -2 F + F H`. -/
theorem HF : (gen .H * gen .F : Restricted k q r) = (-(2 : k)) • gen .F + gen .F * gen .H :=
  (sub_eq_iff_eq_add.mp HF_sub).trans
    (congrArg (fun y : Restricted k q r => y + gen .F * gen .H)
      (neg_smul (2 : k) (gen .F : Restricted k q r)).symm)

/-- A multiple of `K - K⁻¹` as a sum of multiples of `K` and of `K⁻¹`. -/
theorem smul_K_sub_Kinv (c : k) :
    c • (gen .K - gen .Kinv : Restricted k q r) = c • gen .K + (-c) • gen .Kinv :=
  (smul_sub c (gen .K : Restricted k q r) (gen .Kinv)).trans
    ((sub_eq_add_neg _ _).trans
      (congrArg (fun y : Restricted k q r => c • gen .K + y)
        (neg_smul c (gen .Kinv : Restricted k q r)).symm))

/-- `E` moves past `F`: `E F = (q - q⁻¹)⁻¹ K - (q - q⁻¹)⁻¹ K⁻¹ + F E`. -/
theorem EF : (gen .E * gen .F : Restricted k q r) =
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • gen .K + (-((q : k) - ((q⁻¹ : kˣ) : k))⁻¹) • gen .Kinv +
      gen .F * gen .E :=
  (sub_eq_iff_eq_add.mp EF_sub).trans
    (congrArg (fun y : Restricted k q r => y + gen .F * gen .E) (smul_K_sub_Kinv _))

/-- The negative of an element is its multiple by the scalar `-1`. -/
theorem neg_eq_smul (x : Restricted k q r) : -x = (-1 : k) • x := (neg_one_smul k x).symm

/-- A difference is the sum with the multiple by the scalar `-1`. -/
theorem sub_eq_add_smul (a b : Restricted k q r) : a - b = a + (-1 : k) • b :=
  (sub_eq_add_neg a b).trans (congrArg (fun y : Restricted k q r => a + y) (neg_eq_smul b))

/-- `K` moves past `E`: `K E = q² E K`. -/
theorem KE : (gen .K * gen .E : Restricted k q r) = ((q : k) ^ 2) • (gen .E * gen .K) := by
  calc (gen .K * gen .E : Restricted k q r) = gen .K * gen .E * gen .Kinv * gen .K := by
        rw [mul_assoc (gen .K * gen .E), KinvK, mul_one]
    _ = ((q : k) ^ 2) • (gen .E * gen .K) := by rw [KEKinv, smul_mul_assoc]

/-- `K` moves past `F`: `K F = q⁻² F K`. -/
theorem KF :
    (gen .K * gen .F : Restricted k q r) = (((q⁻¹ : kˣ) : k) ^ 2) • (gen .F * gen .K) := by
  calc (gen .K * gen .F : Restricted k q r) = gen .K * gen .F * gen .Kinv * gen .K := by
        rw [mul_assoc (gen .K * gen .F), KinvK, mul_one]
    _ = (((q⁻¹ : kˣ) : k) ^ 2) • (gen .F * gen .K) := by rw [KFKinv, smul_mul_assoc]

/-- `E` moves past `K⁻¹`: `E K⁻¹ = q² K⁻¹ E`. -/
theorem EKinv :
    (gen .E * gen .Kinv : Restricted k q r) = ((q : k) ^ 2) • (gen .Kinv * gen .E) := by
  calc (gen .E * gen .Kinv : Restricted k q r) = gen .Kinv * gen .K * gen .E * gen .Kinv := by
        rw [KinvK, one_mul]
    _ = gen .Kinv * (gen .K * gen .E) * gen .Kinv := by rw [mul_assoc (gen .Kinv) (gen .K)]
    _ = ((q : k) ^ 2) • (gen .Kinv * gen .E) := by
        rw [KE, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, KKinv, mul_one]

/-- `F` moves past `K⁻¹`: `F K⁻¹ = q⁻² K⁻¹ F`. -/
theorem FKinv :
    (gen .F * gen .Kinv : Restricted k q r) = (((q⁻¹ : kˣ) : k) ^ 2) • (gen .Kinv * gen .F) := by
  calc (gen .F * gen .Kinv : Restricted k q r) = gen .Kinv * gen .K * gen .F * gen .Kinv := by
        rw [KinvK, one_mul]
    _ = gen .Kinv * (gen .K * gen .F) * gen .Kinv := by rw [mul_assoc (gen .Kinv) (gen .K)]
    _ = (((q⁻¹ : kˣ) : k) ^ 2) • (gen .Kinv * gen .F) := by
        rw [KF, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, KKinv, mul_one]

/-- The scalars `q⁻²` and `q²` cancel. -/
theorem inv_sq_smul_sq_smul (x : Restricted k q r) :
    (((q⁻¹ : kˣ) : k) ^ 2) • (((q : k) ^ 2) • x) = x :=
  (smul_smul _ _ x).trans <| by
    rw [← mul_pow, Units.inv_mul, one_pow]
    exact one_smul k x

/-- The scalars `q²` and `q⁻²` cancel. -/
theorem sq_smul_inv_sq_smul (x : Restricted k q r) :
    ((q : k) ^ 2) • ((((q⁻¹ : kˣ) : k) ^ 2) • x) = x :=
  (smul_smul _ _ x).trans <| by
    rw [← mul_pow, Units.mul_inv, one_pow]
    exact one_smul k x

/-- `K⁻¹` moves past `E`: `K⁻¹ E = q⁻² E K⁻¹`. -/
theorem KinvE :
    (gen .Kinv * gen .E : Restricted k q r) = (((q⁻¹ : kˣ) : k) ^ 2) • (gen .E * gen .Kinv) := by
  rw [EKinv, inv_sq_smul_sq_smul]

/-- `K⁻¹` moves past `F`: `K⁻¹ F = q² F K⁻¹`. -/
theorem KinvF :
    (gen .Kinv * gen .F : Restricted k q r) = ((q : k) ^ 2) • (gen .F * gen .Kinv) := by
  rw [FKinv, sq_smul_inv_sq_smul]

/-- `F` moves past `K`: `F K = q² K F`. -/
theorem FK : (gen .F * gen .K : Restricted k q r) = ((q : k) ^ 2) • (gen .K * gen .F) := by
  rw [KF, sq_smul_inv_sq_smul]

variable (x : Restricted k q r)

/-- `H K x = K H x`. -/
theorem HK_mul : gen .H * (gen .K * x) = gen .K * (gen .H * x) := by
  rw [← mul_assoc (gen .H) (gen .K) x, HK, mul_assoc]

/-- `H K⁻¹ x = K⁻¹ H x`. -/
theorem HKinv_mul : gen .H * (gen .Kinv * x) = gen .Kinv * (gen .H * x) := by
  rw [← mul_assoc (gen .H) (gen .Kinv) x, HKinv, mul_assoc]

/-- `H E x = 2 E x + E H x`. -/
theorem HE_mul : gen .H * (gen .E * x) = (2 : k) • (gen .E * x) + gen .E * (gen .H * x) := by
  rw [← mul_assoc (gen .H) (gen .E) x, HE, add_mul, smul_mul_assoc, mul_assoc]

/-- `H F x = -2 F x + F H x`. -/
theorem HF_mul : gen .H * (gen .F * x) = (-(2 : k)) • (gen .F * x) + gen .F * (gen .H * x) := by
  rw [← mul_assoc (gen .H) (gen .F) x, HF, add_mul, smul_mul_assoc, mul_assoc]

/-- `K K⁻¹ x = x`. -/
theorem KKinv_mul : gen .K * (gen .Kinv * x) = x := by rw [← mul_assoc, KKinv, one_mul]

/-- `K⁻¹ K x = x`. -/
theorem KinvK_mul : gen .Kinv * (gen .K * x) = x := by rw [← mul_assoc, KinvK, one_mul]

/-- `K E x = q² E K x`. -/
theorem KE_mul : gen .K * (gen .E * x) = ((q : k) ^ 2) • (gen .E * (gen .K * x)) := by
  rw [← mul_assoc (gen .K) (gen .E) x, KE, smul_mul_assoc, mul_assoc]

/-- `K F x = q⁻² F K x`. -/
theorem KF_mul : gen .K * (gen .F * x) = (((q⁻¹ : kˣ) : k) ^ 2) • (gen .F * (gen .K * x)) := by
  rw [← mul_assoc (gen .K) (gen .F) x, KF, smul_mul_assoc, mul_assoc]

/-- `K⁻¹ E x = q⁻² E K⁻¹ x`. -/
theorem KinvE_mul :
    gen .Kinv * (gen .E * x) = (((q⁻¹ : kˣ) : k) ^ 2) • (gen .E * (gen .Kinv * x)) := by
  rw [← mul_assoc (gen .Kinv) (gen .E) x, KinvE, smul_mul_assoc, mul_assoc]

/-- `K⁻¹ F x = q² F K⁻¹ x`. -/
theorem KinvF_mul : gen .Kinv * (gen .F * x) = ((q : k) ^ 2) • (gen .F * (gen .Kinv * x)) := by
  rw [← mul_assoc (gen .Kinv) (gen .F) x, KinvF, smul_mul_assoc, mul_assoc]

/-- `E F x = (q - q⁻¹)⁻¹ K x - (q - q⁻¹)⁻¹ K⁻¹ x + F E x`. -/
theorem EF_mul : gen .E * (gen .F * x) =
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .K * x) +
      (-((q : k) - ((q⁻¹ : kˣ) : k))⁻¹) • (gen .Kinv * x) + gen .F * (gen .E * x) := by
  rw [← mul_assoc (gen .E) (gen .F) x, EF, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    mul_assoc]

end Relations

section Lift

variable {k : Type u} [Field k] {q : kˣ} {r : ℕ} {B : Type*} [Semiring B] [Algebra k B]

/-- Two algebra maps out of the restricted quantum group that agree on the five generators are
equal. -/
theorem algHom_ext_gen {f g : Restricted k q r →ₐ[k] B}
    (h : ∀ x : GeneratorH, f (gen x) = g (gen x)) : f = g :=
  RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext fun x => h x))

/-- The algebra map out of the restricted quantum group that sends the generators to the values
of `f`, when these satisfy the defining relations. -/
noncomputable def lift (f : GeneratorH → B)
    (hf : ∀ ⦃a b⦄, RestrictedRel k q r a b → FreeAlgebra.lift k f a = FreeAlgebra.lift k f b) :
    Restricted k q r →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, hf⟩

/-- The map `lift f hf` takes the generator `g` to `f g`. -/
@[simp]
theorem lift_gen (f : GeneratorH → B)
    (hf : ∀ ⦃a b⦄, RestrictedRel k q r a b → FreeAlgebra.lift k f a = FreeAlgebra.lift k f b)
    (g : GeneratorH) : lift f hf (gen g) = f g := by
  rw [lift, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

end Lift


section Laws

variable {k : Type u} [Field k] {q : kˣ} {r : ℕ}
  {Δ : Restricted k q r →ₐ[k] Restricted k q r ⊗[k] Restricted k q r}
  {ε : Restricted k q r →ₐ[k] k} {S : Restricted k q r →ₐ[k] (Restricted k q r)ᵐᵒᵖ}

/-- An algebra map `Δ` with the values `Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`,
`Δ K = K ⊗ K`, `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`, `Δ H = H ⊗ 1 + 1 ⊗ H` is coassociative. -/
theorem comul_coassoc_of_gen (hE : Δ (gen .E) = 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K)
    (hF : Δ (gen .F) = gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1) (hK : Δ (gen .K) = gen .K ⊗ₜ gen .K)
    (hKinv : Δ (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv)
    (hH : Δ (gen .H) = gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H) :
    (Algebra.TensorProduct.assoc k k k (Restricted k q r) (Restricted k q r)
        (Restricted k q r)).toAlgHom.comp
      ((Algebra.TensorProduct.map Δ (AlgHom.id k _)).comp Δ) =
    (Algebra.TensorProduct.map (AlgHom.id k _) Δ).comp Δ := by
  refine algHom_ext_gen fun x => ?_
  cases x <;> simp [hE, hF, hK, hKinv, hH, TensorProduct.tmul_add, TensorProduct.add_tmul,
    Algebra.TensorProduct.one_def, add_assoc]

/-- With the values of the coproduct and `ε E = ε F = ε H = 0`, `ε K = ε K⁻¹ = 1`, the map `ε` is
a left counit: `(ε ⊗ id) Δ x = 1 ⊗ x`. -/
theorem counit_comul_left_of_gen (hE : Δ (gen .E) = 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K)
    (hF : Δ (gen .F) = gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1) (hK : Δ (gen .K) = gen .K ⊗ₜ gen .K)
    (hKinv : Δ (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv)
    (hH : Δ (gen .H) = gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H) (eE : ε (gen .E) = 0) (eF : ε (gen .F) = 0)
    (eK : ε (gen .K) = 1) (eKinv : ε (gen .Kinv) = 1) (eH : ε (gen .H) = 0) :
    (Algebra.TensorProduct.map ε (AlgHom.id k _)).comp Δ =
      Algebra.TensorProduct.includeRight := by
  refine algHom_ext_gen fun x => ?_
  cases x <;> simp [hE, hF, hK, hKinv, hH, eE, eF, eK, eKinv, eH]

/-- With the values of the coproduct and `ε E = ε F = ε H = 0`, `ε K = ε K⁻¹ = 1`, the map `ε` is
a right counit: `(id ⊗ ε) Δ x = x ⊗ 1`. -/
theorem counit_comul_right_of_gen (hE : Δ (gen .E) = 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K)
    (hF : Δ (gen .F) = gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1) (hK : Δ (gen .K) = gen .K ⊗ₜ gen .K)
    (hKinv : Δ (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv)
    (hH : Δ (gen .H) = gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H) (eE : ε (gen .E) = 0) (eF : ε (gen .F) = 0)
    (eK : ε (gen .K) = 1) (eKinv : ε (gen .Kinv) = 1) (eH : ε (gen .H) = 0) :
    (Algebra.TensorProduct.map (AlgHom.id k _) ε).comp Δ =
      Algebra.TensorProduct.includeLeft := by
  refine algHom_ext_gen fun x => ?_
  cases x <;> simp [hE, hF, hK, hKinv, hH, eE, eF, eK, eKinv, eH]

/-- For an algebra map `S` to the opposite algebra, the map `μ (S ⊗ id)` sends a product `a b` to
its value on `(1 ⊗ μ (S ⊗ id) a) b`. -/
theorem antipode_left_mul (S : Restricted k q r →ₐ[k] (Restricted k q r)ᵐᵒᵖ)
    (a b : Restricted k q r ⊗[k] Restricted k q r) :
    (LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)
        LinearMap.id) (a * b) =
      (LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)
        LinearMap.id) ((1 ⊗ₜ (LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)
        LinearMap.id) a) * b) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul y₁ y₂ => simp [mul_assoc]
    | add b c hb hc => simp only [mul_add, map_add, hb, hc]
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', TensorProduct.tmul_add]

/-- For an algebra map `S` to the opposite algebra, the map `μ (id ⊗ S)` sends a product `a b` to
its value on `a (μ (id ⊗ S) b ⊗ 1)`. -/
theorem antipode_right_mul (S : Restricted k q r →ₐ[k] (Restricted k q r)ᵐᵒᵖ)
    (a b : Restricted k q r ⊗[k] Restricted k q r) :
    (LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map LinearMap.id
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)) (a * b) =
      (LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map LinearMap.id
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap))
        (a * ((LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map LinearMap.id
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)) b ⊗ₜ 1)) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul y₁ y₂ =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [mul_assoc]
    | add a c ha hc => simp only [add_mul, map_add, ha, hc]
  | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', TensorProduct.add_tmul]

/-- With the values of Costantino, Geer and Patureau-Mirand on the generators, `S` is a left
antipode: `μ (S ⊗ id) Δ = η ε`. -/
theorem antipode_left_of_gen (hE : Δ (gen .E) = 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K)
    (hF : Δ (gen .F) = gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1) (hK : Δ (gen .K) = gen .K ⊗ₜ gen .K)
    (hKinv : Δ (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv)
    (hH : Δ (gen .H) = gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H) (eE : ε (gen .E) = 0) (eF : ε (gen .F) = 0)
    (eK : ε (gen .K) = 1) (eKinv : ε (gen .Kinv) = 1) (eH : ε (gen .H) = 0)
    (sE : S (gen .E) = .op (-(gen .E * gen .Kinv))) (sF : S (gen .F) = .op (-(gen .K * gen .F)))
    (sK : S (gen .K) = .op (gen .Kinv)) (sKinv : S (gen .Kinv) = .op (gen .K))
    (sH : S (gen .H) = .op (-gen .H)) :
    LinearMap.mul' k (Restricted k q r) ∘ₗ
        TensorProduct.map
          ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)
          LinearMap.id ∘ₗ Δ.toLinearMap =
      Algebra.linearMap k (Restricted k q r) ∘ₗ ε.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k (RestrictedRel k q r) x
  induction f using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.TensorProduct.algebraMap_apply]
  | grade1 g =>
    change (LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)
        LinearMap.id) (Δ (gen g)) = algebraMap k (Restricted k q r) (ε (gen g))
    cases g <;> simp [hE, hF, hK, hKinv, hH, eE, eF, eK, eKinv, eH, sE, sF, sK, sKinv, sH,
      KinvK, KKinv]
    simp only [neg_eq_smul, smul_mul_assoc, mul_assoc, KinvK, mul_one]
    module
  | mul a b ha hb =>
    have h := antipode_left_mul S (Δ (RingQuot.mkAlgHom k (RestrictedRel k q r) a))
      (Δ (RingQuot.mkAlgHom k (RestrictedRel k q r) b))
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      map_mul] at ha hb h ⊢
    rw [h, ha, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      ← Algebra.TensorProduct.one_def, smul_mul_assoc, one_mul, map_smul, map_smul, hb,
      ← map_smul, smul_eq_mul]
  | add a b ha hb =>
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      map_add] at ha hb ⊢
    rw [ha, hb]

/-- With the values of Costantino, Geer and Patureau-Mirand on the generators, `S` is a right
antipode: `μ (id ⊗ S) Δ = η ε`. -/
theorem antipode_right_of_gen (hE : Δ (gen .E) = 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K)
    (hF : Δ (gen .F) = gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1) (hK : Δ (gen .K) = gen .K ⊗ₜ gen .K)
    (hKinv : Δ (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv)
    (hH : Δ (gen .H) = gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H) (eE : ε (gen .E) = 0) (eF : ε (gen .F) = 0)
    (eK : ε (gen .K) = 1) (eKinv : ε (gen .Kinv) = 1) (eH : ε (gen .H) = 0)
    (sE : S (gen .E) = .op (-(gen .E * gen .Kinv))) (sF : S (gen .F) = .op (-(gen .K * gen .F)))
    (sK : S (gen .K) = .op (gen .Kinv)) (sKinv : S (gen .Kinv) = .op (gen .K))
    (sH : S (gen .H) = .op (-gen .H)) :
    LinearMap.mul' k (Restricted k q r) ∘ₗ
        TensorProduct.map LinearMap.id
          ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) ∘ₗ
          Δ.toLinearMap =
      Algebra.linearMap k (Restricted k q r) ∘ₗ ε.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k (RestrictedRel k q r) x
  induction f using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.TensorProduct.algebraMap_apply]
  | grade1 g =>
    change (LinearMap.mul' k (Restricted k q r) ∘ₗ TensorProduct.map LinearMap.id
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap))
        (Δ (gen g)) = algebraMap k (Restricted k q r) (ε (gen g))
    cases g <;> simp [hE, hF, hK, hKinv, hH, eE, eF, eK, eKinv, eH, sE, sF, sK, sKinv, sH,
      KinvK, KKinv]
    simp only [neg_eq_smul, mul_smul_comm, KinvK_mul]
    module
  | mul a b ha hb =>
    have h := antipode_right_mul S (Δ (RingQuot.mkAlgHom k (RestrictedRel k q r) a))
      (Δ (RingQuot.mkAlgHom k (RestrictedRel k q r) b))
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      map_mul] at ha hb h ⊢
    rw [h, hb, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def, mul_smul_comm, mul_one,
      map_smul, map_smul, ha, ← map_smul, smul_eq_mul, mul_comm]
  | add a b ha hb =>
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      map_add] at ha hb ⊢
    rw [ha, hb]

/-- Three algebra maps `Δ`, `ε`, `S` out of the restricted quantum group with the values of
Costantino, Geer and Patureau-Mirand on the generators form a Hopf structure: the Hopf laws
follow from these values. -/
noncomputable def HopfStructure.ofGenerators
    (Δ : Restricted k q r →ₐ[k] Restricted k q r ⊗[k] Restricted k q r)
    (ε : Restricted k q r →ₐ[k] k) (S : Restricted k q r →ₐ[k] (Restricted k q r)ᵐᵒᵖ)
    (hE : Δ (gen .E) = 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K)
    (hF : Δ (gen .F) = gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1) (hK : Δ (gen .K) = gen .K ⊗ₜ gen .K)
    (hKinv : Δ (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv)
    (hH : Δ (gen .H) = gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H) (eE : ε (gen .E) = 0) (eF : ε (gen .F) = 0)
    (eK : ε (gen .K) = 1) (eKinv : ε (gen .Kinv) = 1) (eH : ε (gen .H) = 0)
    (sE : S (gen .E) = .op (-(gen .E * gen .Kinv))) (sF : S (gen .F) = .op (-(gen .K * gen .F)))
    (sK : S (gen .K) = .op (gen .Kinv)) (sKinv : S (gen .Kinv) = .op (gen .K))
    (sH : S (gen .H) = .op (-gen .H)) : HopfStructure k q r where
  comul := Δ
  counit := ε
  antipode := S
  comul_E := hE
  comul_F := hF
  comul_K := hK
  comul_Kinv := hKinv
  comul_H := hH
  counit_E := eE
  counit_F := eF
  counit_K := eK
  counit_Kinv := eKinv
  counit_H := eH
  antipode_E := sE
  antipode_F := sF
  antipode_K := sK
  antipode_Kinv := sKinv
  antipode_H := sH
  comul_coassoc := comul_coassoc_of_gen hE hF hK hKinv hH
  counit_comul_left := counit_comul_left_of_gen hE hF hK hKinv hH eE eF eK eKinv eH
  counit_comul_right := counit_comul_right_of_gen hE hF hK hKinv hH eE eF eK eKinv eH
  antipode_left := antipode_left_of_gen hE hF hK hKinv hH eE eF eK eKinv eH sE sF sK sKinv sH
  antipode_right := antipode_right_of_gen hE hF hK hKinv hH eE eF eK eKinv eH sE sF sK sKinv sH

/-- A Hopf structure is determined by its three maps. -/
theorem HopfStructure.ext' {S T : HopfStructure k q r} (hc : S.comul = T.comul)
    (he : S.counit = T.counit) (hs : S.antipode = T.antipode) : S = T := by
  cases S
  cases T
  simp only [HopfStructure.mk.injEq]
  exact ⟨hc, he, hs⟩

/-- There is at most one Hopf structure on the restricted quantum group: its maps are fixed by
their values on the generators. -/
instance HopfStructure.instSubsingleton : Subsingleton (HopfStructure k q r) :=
  ⟨fun S T => HopfStructure.ext'
    (algHom_ext_gen fun x => by
      cases x <;> simp only [S.comul_E, T.comul_E, S.comul_F, T.comul_F, S.comul_K, T.comul_K,
        S.comul_Kinv, T.comul_Kinv, S.comul_H, T.comul_H])
    (algHom_ext_gen fun x => by
      cases x <;> simp only [S.counit_E, T.counit_E, S.counit_F, T.counit_F, S.counit_K,
        T.counit_K, S.counit_Kinv, T.counit_Kinv, S.counit_H, T.counit_H])
    (algHom_ext_gen fun x => by
      cases x <;> simp only [S.antipode_E, T.antipode_E, S.antipode_F, T.antipode_F,
        S.antipode_K, T.antipode_K, S.antipode_Kinv, T.antipode_Kinv, S.antipode_H,
        T.antipode_H])⟩

end Laws

end Restricted

end QuantumSl2
