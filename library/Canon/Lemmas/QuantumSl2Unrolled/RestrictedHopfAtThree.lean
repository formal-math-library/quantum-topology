import Canon.Lemmas.QuantumSl2Unrolled.RestrictedHopf

/-!
# A Hopf structure on the restricted quantum `sl₂` at `r = 3`

Over any field `k` and for any unit `q` such that `q²` is a root of `1 + s + s²`, the restricted
algebra `QuantumSl2.Restricted k q 3` carries a Hopf structure in the sense of
`QuantumSl2.Restricted.HopfStructure`: the comultiplication, the counit and the antipode are lifted
from their values on the five generators (`QuantumSl2.RestrictedHopfAtThree.hopfStructure`). The
relations are checked directly; the cubes of `Δ(E)` and `Δ(F)` vanish by the `q`-binomial formula
at a primitive cube root of unity.
-/

open TensorProduct

namespace QuantumSl2

namespace RestrictedHopfAtThree

section Abstract

variable {k : Type*} [Field k]

/-- The relations of the restricted quantum `sl2` at `r = 3`, for five elements of any algebra:
the same eleven relations as `QuantumSl2.RestrictedRel`, with `qi` in place of `q⁻¹` and `c` in
place of `(q - q⁻¹)⁻¹`. Data of this one example; no notion of the library. -/
structure Rels {A : Type*} [Ring A] [Algebra k A] (q qi c : k) (E F K Ki H : A) : Prop where
  hK : H * K = K * H
  hKi : H * Ki = Ki * H
  hE : H * E - E * H = (2 : k) • E
  hF : H * F - F * H = -((2 : k) • F)
  kKi : K * Ki = 1
  kiK : Ki * K = 1
  kE : K * E * Ki = (q ^ 2) • E
  kF : K * F * Ki = (qi ^ 2) • F
  eF : E * F - F * E = c • (K - Ki)
  ePow : E ^ 3 = 0
  fPow : F ^ 3 = 0

/-- The `q`-binomial formula in degree `3` at a primitive cube root of unity `s`:
if `b * a = s • (a * b)` and `1 + s + s ^ 2 = 0` then `(a + b) ^ 3 = a ^ 3 + b ^ 3`. -/
theorem cube_add_of_skew {R : Type*} [Ring R] [Algebra k R] (a b : R) (s : k)
    (h : b * a = s • (a * b)) (hs : 1 + s + s ^ 2 = 0) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h1 : a * b * a = s • (a * a * b) := by
    rw [mul_assoc, h, mul_smul_comm, mul_assoc]
  have h2 : b * a * a = (s ^ 2) • (a * a * b) := by
    rw [h, smul_mul_assoc, h1, smul_smul, sq]
  have h3 : b * a * b = s • (a * b * b) := by
    rw [h, smul_mul_assoc]
  have h4 : b * b * a = (s ^ 2) • (a * b * b) := by
    rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, h3, smul_smul, sq]
  have key : (a + b) ^ 3 = a ^ 3 + b ^ 3 + (a * a * b + a * b * a + b * a * a)
      + (a * b * b + b * a * b + b * b * a) := by
    simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul]
    abel
  have e1 : a * a * b + s • (a * a * b) + s ^ 2 • (a * a * b)
      = (1 + s + s ^ 2) • (a * a * b) := by
    simp only [add_smul, one_smul]
  have e2 : a * b * b + s • (a * b * b) + s ^ 2 • (a * b * b)
      = (1 + s + s ^ 2) • (a * b * b) := by
    simp only [add_smul, one_smul]
  rw [key, h1, h2, h3, h4, e1, e2, hs, zero_smul, zero_smul, add_zero, add_zero]

/-- The cube of a product of two skew-commuting elements, the first nilpotent of order `3`:
if `b * a = s • (a * b)` then `(a * b) ^ 3 = s ^ 3 • (a ^ 3 * b ^ 3)`, which is `0`. -/
theorem cube_mul_of_skew {R : Type*} [Ring R] [Algebra k R] (a b : R) (s : k)
    (h : b * a = s • (a * b)) (ha : a ^ 3 = 0) : (a * b) ^ 3 = 0 := by
  have h1 : a * b * (a * b) = s • (a * a * (b * b)) := by
    rw [mul_assoc a b (a * b), ← mul_assoc b a b, h, smul_mul_assoc, mul_smul_comm,
      mul_assoc a b b, mul_assoc a a (b * b)]
  have h2 : b * b * a = (s ^ 2) • (a * (b * b)) := by
    rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, sq, mul_assoc]
  have h3 : (a * b) ^ 3 = (s * s ^ 2) • (a ^ 3 * (b * b * b)) := by
    rw [pow_succ, pow_two, h1, smul_mul_assoc, mul_assoc (a * a) (b * b) (a * b),
      ← mul_assoc (b * b) a b, h2, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc a (b * b) b, ← mul_assoc (a * a) a (b * b * b), pow_succ a 2, pow_two a]
  rw [h3, ha, zero_mul, smul_zero]

/-- If `s = q ^ 2` is a root of `1 + s + s ^ 2` and `q * qi = 1`, then so is `qi ^ 2`. -/
theorem inv_cube_rel {q qi : k} (hq : q * qi = 1)
    (hq3 : 1 + q ^ 2 + (q ^ 2) ^ 2 = 0) : 1 + qi ^ 2 + (qi ^ 2) ^ 2 = 0 := by
  linear_combination (qi ^ 2) ^ 2 * hq3 +
    (-((q * qi) ^ 3 + (q * qi) ^ 2 + q * qi + 1) - qi ^ 2 * (q * qi + 1)) * hq

section Derived

variable {A : Type*} [Ring A] [Algebra k A] {q qi c : k} {E F K Ki H : A}

/-- `K E = q² E K`. -/
theorem Rels.KE (h : Rels q qi c E F K Ki H) : K * E = (q ^ 2) • (E * K) := by
  have e := congrArg (fun x => x * K) h.kE
  simp only [mul_assoc, h.kiK, mul_one, smul_mul_assoc] at e
  exact e

/-- `E K⁻¹ = q² K⁻¹ E`. -/
theorem Rels.EKi (h : Rels q qi c E F K Ki H) : E * Ki = (q ^ 2) • (Ki * E) := by
  have e := congrArg (fun x => Ki * x) h.kE
  simp only [← mul_assoc, h.kiK, one_mul, mul_smul_comm] at e
  exact e

/-- `K F = q⁻² F K`. -/
theorem Rels.KF (h : Rels q qi c E F K Ki H) : K * F = (qi ^ 2) • (F * K) := by
  have e := congrArg (fun x => x * K) h.kF
  simp only [mul_assoc, h.kiK, mul_one, smul_mul_assoc] at e
  exact e

/-- `F K⁻¹ = q⁻² K⁻¹ F`. -/
theorem Rels.FKi (h : Rels q qi c E F K Ki H) : F * Ki = (qi ^ 2) • (Ki * F) := by
  have e := congrArg (fun x => Ki * x) h.kF
  simp only [← mul_assoc, h.kiK, one_mul, mul_smul_comm] at e
  exact e

/-- The relation `[H, E] = 2E` in the form `H E = E H + 2E`. -/
theorem Rels.HE (h : Rels q qi c E F K Ki H) : H * E = E * H + (2 : k) • E :=
  sub_eq_iff_eq_add'.mp h.hE

/-- The relation `[H, F] = −2F` in the form `H F = F H − 2F`. -/
theorem Rels.HF (h : Rels q qi c E F K Ki H) : H * F = F * H + -((2 : k) • F) :=
  sub_eq_iff_eq_add'.mp h.hF

/-- The relation `[E, F] = c (K − K⁻¹)` in the form `E F = F E + c (K − K⁻¹)`. -/
theorem Rels.EF (h : Rels q qi c E F K Ki H) : E * F = F * E + c • (K - Ki) :=
  sub_eq_iff_eq_add'.mp h.eF

/-- The values of the comultiplication on the generators satisfy the relations in `A ⊗ A`:
`Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K = K ⊗ K`, `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`,
`Δ H = H ⊗ 1 + 1 ⊗ H`. -/
theorem Rels.comul (h : Rels q qi c E F K Ki H) (hq : q * qi = 1)
    (hq3 : 1 + q ^ 2 + (q ^ 2) ^ 2 = 0) :
    Rels q qi c ((1 : A) ⊗ₜ[k] E + E ⊗ₜ[k] K) (Ki ⊗ₜ[k] F + F ⊗ₜ[k] (1 : A)) (K ⊗ₜ[k] K)
      (Ki ⊗ₜ[k] Ki) (H ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] H) := by
  have hqi3 : 1 + qi ^ 2 + (qi ^ 2) ^ 2 = 0 := inv_cube_rel hq hq3
  have hKKKi : K * K * Ki = K := by rw [mul_assoc, h.kKi, mul_one]
  have hqq : qi ^ 2 * q ^ 2 = 1 := by rw [← mul_pow, mul_comm, hq, one_pow]
  constructor
  ·
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h.hK]
  ·
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h.hKi]
  ·
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h.hK,
      h.HE, add_tmul, tmul_add, smul_tmul', tmul_smul, smul_add]
    abel
  ·
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h.hKi,
      h.HF, add_tmul, tmul_add, neg_tmul, tmul_neg, smul_tmul', tmul_smul, smul_add]
    abel
  ·
    rw [Algebra.TensorProduct.tmul_mul_tmul, h.kKi, Algebra.TensorProduct.one_def]
  ·
    rw [Algebra.TensorProduct.tmul_mul_tmul, h.kiK, Algebra.TensorProduct.one_def]
  ·
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, h.kKi,
      h.kE, hKKKi, smul_tmul', tmul_smul, smul_add]
  ·
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h.kKi,
      h.kF, smul_tmul', tmul_smul, smul_add]
  ·
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      h.EF, h.EKi, h.KF, add_tmul, tmul_add, sub_tmul, tmul_sub, smul_tmul', tmul_smul,
      smul_sub, smul_smul, hqq, one_smul]
    abel
  ·
    have hs : (E ⊗ₜ[k] K) * ((1 : A) ⊗ₜ[k] E)
        = (q ^ 2) • (((1 : A) ⊗ₜ[k] E) * (E ⊗ₜ[k] K)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h.KE,
        tmul_smul, mul_one, one_mul]
    rw [cube_add_of_skew _ _ _ hs hq3, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, h.ePow, tmul_zero, zero_tmul, add_zero]
  ·
    have hs : (F ⊗ₜ[k] (1 : A)) * (Ki ⊗ₜ[k] F)
        = (qi ^ 2) • ((Ki ⊗ₜ[k] F) * (F ⊗ₜ[k] (1 : A))) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h.FKi,
        smul_tmul', mul_one, one_mul]
    rw [cube_add_of_skew _ _ _ hs hqi3, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, h.fPow, tmul_zero, zero_tmul, add_zero]

open MulOpposite in
/-- The values of the antipode on the generators satisfy the relations in `Aᵐᵒᵖ`:
`S E = -E K⁻¹`, `S F = -K F`, `S K = K⁻¹`, `S K⁻¹ = K`, `S H = -H`. -/
theorem Rels.antipode (h : Rels q qi c E F K Ki H) (hq : q * qi = 1) :
    Rels q qi c (op (-(E * Ki))) (op (-(K * F))) (op Ki) (op K) (op (-H)) := by
  have hqq : qi ^ 2 * q ^ 2 = 1 := by rw [← mul_pow, mul_comm, hq, one_pow]
  have hqq' : q ^ 2 * qi ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  have hKiE : Ki * E = (qi ^ 2) • (E * Ki) := by
    rw [h.EKi, smul_smul, hqq, one_smul]
  constructor
  ·
    rw [← op_mul, ← op_mul, mul_neg, neg_mul, h.hKi]
  ·
    rw [← op_mul, ← op_mul, mul_neg, neg_mul, h.hK]
  ·
    rw [← op_mul, ← op_mul, ← op_sub, ← op_smul]
    congr 1
    rw [neg_mul_neg, neg_mul_neg, mul_assoc, ← h.hKi, ← mul_assoc, ← mul_assoc, h.HE, add_mul,
      sub_add_cancel_left, smul_mul_assoc, smul_neg]
  ·
    rw [← op_mul, ← op_mul, ← op_sub, ← op_smul, ← op_neg]
    congr 1
    rw [neg_mul_neg, neg_mul_neg, ← mul_assoc H K F, h.hK, mul_assoc K H F, h.HF, mul_add,
      mul_assoc, sub_add_cancel_left, mul_neg, neg_neg, mul_smul_comm, smul_neg, neg_neg]
  ·
    rw [← op_mul, h.kKi, op_one]
  ·
    rw [← op_mul, h.kiK, op_one]
  ·
    rw [← op_mul, ← op_mul, ← op_smul]
    congr 1
    rw [neg_mul, mul_neg, mul_assoc E Ki Ki, ← mul_assoc K E (Ki * Ki),
      ← mul_assoc (K * E) Ki Ki, h.kE, smul_mul_assoc, smul_neg]
  ·
    rw [← op_mul, ← op_mul, ← op_smul]
    congr 1
    rw [neg_mul, mul_neg, mul_assoc K F Ki, ← mul_assoc K K (F * Ki), mul_assoc K K (F * Ki),
      ← mul_assoc K F Ki, h.kF, mul_smul_comm, smul_neg]
  ·
    rw [← op_mul, ← op_mul, ← op_sub, ← op_sub, ← op_smul]
    congr 1
    rw [neg_mul_neg, neg_mul_neg, mul_assoc E Ki (K * F), ← mul_assoc Ki K F, h.kiK, one_mul,
      ← mul_assoc (K * F) E Ki, mul_assoc K F E, mul_assoc K (F * E) Ki, mul_assoc F E Ki,
      h.EKi, mul_smul_comm, ← mul_assoc F Ki E, h.FKi, smul_mul_assoc, smul_smul, mul_smul_comm,
      ← mul_assoc K (Ki * F) E, ← mul_assoc K Ki F, h.kKi, one_mul, hqq', one_smul, h.EF,
      sub_add_cancel_left, ← smul_neg, neg_sub]
  ·
    rw [← op_pow, ← op_zero]
    congr 1
    rw [neg_pow, cube_mul_of_skew E Ki (qi ^ 2) hKiE h.ePow, mul_zero]
  ·
    rw [← op_pow, ← op_zero]
    congr 1
    rw [h.KF, neg_pow, smul_pow, cube_mul_of_skew F K (qi ^ 2) h.KF h.fPow, smul_zero, mul_zero]

end Derived

/-- The values of the counit on the generators satisfy the relations in `k`:
`ε E = ε F = ε H = 0`, `ε K = ε K⁻¹ = 1`. -/
theorem Rels.counit (q qi c : k) : Rels q qi c (0 : k) 0 1 1 0 := by
  constructor <;> simp

/-- The generators of the restricted algebra at `r = 3` satisfy the relations. -/
theorem gen_rels (q : kˣ) :
    Rels (q : k) ((q⁻¹ : kˣ) : k) ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
      (Restricted.gen .E : Restricted k q 3) (Restricted.gen .F) (Restricted.gen .K)
      (Restricted.gen .Kinv) (Restricted.gen .H) := by
  constructor
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.hK (k := k) (q := q) (r := 3))
    simp only [map_mul] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.hKinv (k := k) (q := q) (r := 3))
    simp only [map_mul] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.hE (k := k) (q := q) (r := 3))
    simp only [map_mul, map_sub, map_smul] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.hF (k := k) (q := q) (r := 3))
    simp only [map_mul, map_sub, map_smul, map_neg] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.kKinv (k := k) (q := q) (r := 3))
    simp only [map_mul, map_one] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.kinvK (k := k) (q := q) (r := 3))
    simp only [map_mul, map_one] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.kE (k := k) (q := q) (r := 3))
    simp only [map_mul, map_smul] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.kF (k := k) (q := q) (r := 3))
    simp only [map_mul, map_smul] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.eF (k := k) (q := q) (r := 3))
    simp only [map_mul, map_sub, map_smul] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.ePow (k := k) (q := q) (r := 3))
    simp only [map_pow, map_zero] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel k (RestrictedRel.fPow (k := k) (q := q) (r := 3))
    simp only [map_pow, map_zero] at e
    exact e

/-- Five elements of an algebra satisfying the relations give an algebra map out of the
restricted algebra at `r = 3`. Data of this one example; no notion of the library. -/
noncomputable def liftR {B : Type*} [Ring B] [Algebra k B] (q : kˣ) (f : GeneratorH → B)
    (h : Rels (q : k) ((q⁻¹ : kˣ) : k) ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
      (f .E) (f .F) (f .K) (f .Kinv) (f .H)) :
    Restricted k q 3 →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, fun x y hxy => by
    cases hxy <;> simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply]
    · exact h.hK
    · exact h.hKi
    · exact h.hE
    · exact h.hF
    · exact h.kKi
    · exact h.kiK
    · exact h.kE
    · exact h.kF
    · exact h.eF
    · exact h.ePow
    · exact h.fPow⟩

/-- The map `liftR q f h` sends the generator `g` to `f g`. -/
theorem liftR_gen {B : Type*} [Ring B] [Algebra k B] (q : kˣ) (f : GeneratorH → B)
    (h : Rels (q : k) ((q⁻¹ : kˣ) : k) ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
      (f .E) (f .F) (f .K) (f .Kinv) (f .H)) (g : GeneratorH) :
    liftR q f h (Restricted.gen g) = f g := by
  rw [liftR, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The values of the comultiplication on the generators. Data of this one example; no notion
of the library. -/
noncomputable def comulFun (q : kˣ) : GeneratorH → Restricted k q 3 ⊗[k] Restricted k q 3
  | .E => 1 ⊗ₜ Restricted.gen .E + Restricted.gen .E ⊗ₜ Restricted.gen .K
  | .F => Restricted.gen .Kinv ⊗ₜ Restricted.gen .F + Restricted.gen .F ⊗ₜ 1
  | .K => Restricted.gen .K ⊗ₜ Restricted.gen .K
  | .Kinv => Restricted.gen .Kinv ⊗ₜ Restricted.gen .Kinv
  | .H => Restricted.gen .H ⊗ₜ 1 + 1 ⊗ₜ Restricted.gen .H

/-- The values of the counit on the generators. Data of this one example; no notion of the
library. -/
def counitFun : GeneratorH → k
  | .E => 0
  | .F => 0
  | .K => 1
  | .Kinv => 1
  | .H => 0

/-- The values of the antipode on the generators. Data of this one example; no notion of the
library. -/
noncomputable def antipodeFun (q : kˣ) : GeneratorH → (Restricted k q 3)ᵐᵒᵖ
  | .E => .op (-(Restricted.gen .E * Restricted.gen .Kinv))
  | .F => .op (-(Restricted.gen .K * Restricted.gen .F))
  | .K => .op (Restricted.gen .Kinv)
  | .Kinv => .op (Restricted.gen .K)
  | .H => .op (-Restricted.gen .H)

/-- The values `comulFun` of the comultiplication on the generators satisfy the relations. -/
theorem comulFun_rels (q : kˣ) (hq3 : 1 + (q : k) ^ 2 + ((q : k) ^ 2) ^ 2 = 0) :
    Rels (q : k) ((q⁻¹ : kˣ) : k) ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
      (comulFun q .E) (comulFun q .F) (comulFun q .K) (comulFun q .Kinv) (comulFun q .H) :=
  (gen_rels q).comul (Units.mul_inv q) hq3

/-- The values `counitFun` of the counit on the generators satisfy the relations. -/
theorem counitFun_rels (q : kˣ) :
    Rels (q : k) ((q⁻¹ : kˣ) : k) ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
      (counitFun (k := k) .E) (counitFun .F) (counitFun .K) (counitFun .Kinv) (counitFun .H) :=
  Rels.counit _ _ _

/-- The values `antipodeFun` of the antipode on the generators satisfy the relations in the
opposite algebra. -/
theorem antipodeFun_rels (q : kˣ) :
    Rels (q : k) ((q⁻¹ : kˣ) : k) ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
      (antipodeFun q .E) (antipodeFun q .F) (antipodeFun q .K) (antipodeFun q .Kinv)
      (antipodeFun q .H) :=
  (gen_rels q).antipode (Units.mul_inv q)

/-- The Hopf structure of the restricted quantum `sl2` at `r = 3`, over any field `k` and for
any unit `q` such that `q ^ 2` is a root of `1 + s + s ^ 2`: the three maps are lifted, and the Hopf laws follow from their values on the generators. Data of this one example; no
notion of the library. -/
noncomputable def hopfStructure (q : kˣ) (hq3 : 1 + (q : k) ^ 2 + ((q : k) ^ 2) ^ 2 = 0) :
    Restricted.HopfStructure k q 3 :=
  Restricted.HopfStructure.ofGenerators (liftR q (comulFun q) (comulFun_rels q hq3))
    (liftR q counitFun (counitFun_rels q)) (liftR q (antipodeFun q) (antipodeFun_rels q))
    (liftR_gen q (comulFun q) (comulFun_rels q hq3) .E)
    (liftR_gen q (comulFun q) (comulFun_rels q hq3) .F)
    (liftR_gen q (comulFun q) (comulFun_rels q hq3) .K)
    (liftR_gen q (comulFun q) (comulFun_rels q hq3) .Kinv)
    (liftR_gen q (comulFun q) (comulFun_rels q hq3) .H)
    (liftR_gen q counitFun (counitFun_rels q) .E) (liftR_gen q counitFun (counitFun_rels q) .F)
    (liftR_gen q counitFun (counitFun_rels q) .K) (liftR_gen q counitFun (counitFun_rels q) .Kinv)
    (liftR_gen q counitFun (counitFun_rels q) .H)
    (liftR_gen q (antipodeFun q) (antipodeFun_rels q) .E)
    (liftR_gen q (antipodeFun q) (antipodeFun_rels q) .F)
    (liftR_gen q (antipodeFun q) (antipodeFun_rels q) .K)
    (liftR_gen q (antipodeFun q) (antipodeFun_rels q) .Kinv)
    (liftR_gen q (antipodeFun q) (antipodeFun_rels q) .H)

end Abstract

end RestrictedHopfAtThree

end QuantumSl2
