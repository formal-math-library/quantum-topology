/-
The classical moment map factor of an edge is invertible.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeReflection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeValue
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# `1 + c ^ ℓ X ^ (ℓ) D ^ (ℓ)` is invertible when `1 + c X D` is

Let `(X, D)` be an edge pair and `A` an inverse of `1 + c X D`.  Then the central matrix `C (A)` of
`ℓ`-th powers is inverse to `1 + c ^ ℓ X ^ (ℓ) D ^ (ℓ)`, the powers taken entry by entry.

Route: the source relates the central subalgebra to the framed moment map through its Poisson
orders; here the gauged edge pair acts on `plane ⊗ B` and the identity is read off at `1 ⊗ b`.

* `QuantumGroup.QuiverFrobenius.momentPowers_mul_coeff`, `coeff_mul_momentPowers`: the inverse.
* `QuantumGroup.QuiverFrobenius.isUnit_momentPowers`, `isUnit_comomentPowers`: invertibility.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker IsMulCommutative

namespace QuantumGroup.QuiverFrobenius

section Cross

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

variable {z : Matrix (Fin 1) (Fin N) B} {Y A : Matrix (Fin N) (Fin N) B}
  (hr : (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y =
    legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B))
  (hc : legOne Y 1 * legTwo N z =
    legTwo N z * (rMat21 q N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B))
include hr hc

/-- A plane times a matrix crossing it is a plane. -/
theorem isPlane_mul_of_cross (hz : IsPlane q z) : IsPlane q (z * Y) := by
  rw [isPlane_iff_exchange] at hz ⊢
  have hc' : legTwo 1 Y * legOne z N = legOne z N * (rMat q N : Matrix _ _ B) * legTwo N Y *
      (rMat q⁻¹ N : Matrix _ _ B) := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hc
    simp only [← Equiv.coe_prodComm, ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin 1) (Fin N)) _,
      ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin N) (Fin N)) _] at e
    simp only [Equiv.coe_prodComm, kronecker_one_submatrix_swap,
      one_kronecker_submatrix_swap, submatrix_submatrix, Prod.swap_swap_eq, submatrix_id_id] at e
    exact e
  have hR : legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y *
      (rMat21 q N : Matrix _ _ B) =
      (rMat q N : Matrix _ _ B) * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N := by
    calc legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y * (rMat21 q N : Matrix _ _ B)
        = (rMat q N : Matrix _ _ B) * ((rMat q⁻¹ N : Matrix _ _ B) * legOne Y N *
            (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y) * (rMat21 q N : Matrix _ _ B) := by
          simp only [← Matrix.mul_assoc, rMat_mul_inv, Matrix.one_mul]
      _ = _ := by
          rw [hr]
          simp only [Matrix.mul_assoc, rMat21_inv_mul, Matrix.mul_one]
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [reassoc hc', reassoc hc]
  simp only [Matrix.mul_assoc] at hR hz ⊢
  rw [hR]
  simpa only [Matrix.mul_assoc] using congrArg (fun Z => Z * ((rMat q N : Matrix _ _ B) *
    (legTwo N Y * ((rMat q⁻¹ N : Matrix _ _ B) * legOne Y N)))) hz

/-- The inverse of such a matrix is braided with the new plane. -/
theorem cross_inverse (hA : A * Y = 1) (hA' : Y * A = 1) :
    legOne A 1 * legTwo N (z * Y) =
      legTwo N (z * Y) * (rMat q⁻¹ N : Matrix _ _ B) * legOne A N * (rMat q N : Matrix _ _ B) := by
  have h1 : ∀ n, legOne A n * legOne Y n = 1 ∧ legOne Y n * legOne A n = 1 := fun n =>
    ⟨by rw [kronecker_one_mul, hA, one_kronecker_one],
      by rw [kronecker_one_mul, hA', one_kronecker_one]⟩
  have hAz : legOne A 1 * legTwo N z = legTwo N z * (rMat21 q N : Matrix _ _ B) * legOne A N *
      (rMat21 q⁻¹ N : Matrix _ _ B) := by
    have e := congrArg (fun Z => legOne A 1 * (Z * ((rMat21 q N : Matrix _ _ B) * legOne A N *
      (rMat21 q⁻¹ N : Matrix _ _ B)))) hc
    simp only [← Matrix.mul_assoc, (h1 1).1, Matrix.one_mul] at e
    rw [e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rMat21 q⁻¹ N : Matrix _ _ B) (rMat21 q N), rMat21_inv_mul,
      Matrix.one_mul, ← Matrix.mul_assoc (legOne Y N), (h1 N).2, Matrix.one_mul, rMat21_mul_inv,
      Matrix.mul_one]
  have hswap : (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) *
      legOne Y N = legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y *
        (rMat q⁻¹ N : Matrix _ _ B) := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hr
    simp only [← Equiv.coe_prodComm,
      ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin N) (Fin N)) _] at e
    simp only [Equiv.coe_prodComm, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      submatrix_submatrix, Prod.swap_swap_eq, submatrix_id_id] at e
    exact e
  have hA2 : (rMat21 q N : Matrix _ _ B) * legOne A N * (rMat21 q⁻¹ N : Matrix _ _ B) *
      legTwo N Y = legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne A N *
        (rMat q N : Matrix _ _ B) := by
    have e := congrArg (fun Z => (rMat21 q N : Matrix _ _ B) * (legOne A N * Z * legOne A N) *
      (rMat q N : Matrix _ _ B)) hswap
    simp only [Matrix.mul_assoc] at e
    rw [← Matrix.mul_assoc (legOne Y N) (legOne A N), (h1 N).2, Matrix.one_mul, rMat_inv_mul,
      Matrix.mul_one, ← Matrix.mul_assoc (legOne A N) (legOne Y N), (h1 N).1, Matrix.one_mul,
      ← Matrix.mul_assoc (rMat21 q N : Matrix _ _ B) (rMat21 q⁻¹ N), rMat21_mul_inv,
      Matrix.one_mul] at e
    simpa only [Matrix.mul_assoc] using e
  simp only [← one_kronecker_mul, Matrix.mul_assoc] at hA2 ⊢
  rw [reassoc hAz]
  simp only [Matrix.mul_assoc]
  rw [hA2]

end Cross

section Field

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

/-- The moment factor crosses the row of an edge row. -/
theorem IsEdgeRow.momentFactor_cross {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
    {z : Matrix (Fin 1) (Fin N) B} (hz : IsEdgeRow q X D z) :
    legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) 1 * legTwo N z =
      legTwo N z * (rMat21 q N : Matrix _ _ B) * legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) N *
        (rMat21 q⁻¹ N : Matrix _ _ B) := by
  simp only [legOne_one_add_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  · rw [Matrix.mul_assoc, rMat21_mul_inv, Matrix.mul_one]
  congr 1
  simp only [legOne, ← kronecker_one_mul, Matrix.mul_assoc]
  rw [hz.cross_d]
  simp only [Matrix.mul_assoc]
  rw [reassoc hz.cross_x]
  simp only [Matrix.mul_assoc]

/-- Operators acting on `1 ⊗ b` by left multiplication iterate. -/
theorem pow_apply_one_tmul {f : Module.End k (PlaneAlgebra q N ⊗[k] B)} {x : B}
    (h : ∀ b, f (1 ⊗ₜ b) = 1 ⊗ₜ (x * b)) (n : ℕ) (b : B) :
    (f ^ n) (1 ⊗ₜ b) = 1 ⊗ₜ (x ^ n * b) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih, pow_succ, mul_assoc]

/-- Gauged left multiplications act on `1 ⊗ b` by left multiplication. -/
theorem gauge_apply_one_tmul {l m n o : ℕ}
    {S : Matrix (Fin l) (Fin m) (Module.End k (PlaneAlgebra q N))} {W : Matrix (Fin m) (Fin n) B}
    {S' : Matrix (Fin n) (Fin o) (Module.End k (PlaneAlgebra q N))}
    (δ : Fin l → Fin m) (δ' : Fin o → Fin n)
    (hS : ∀ a c, S a c 1 = if δ a = c then 1 else 0)
    (hS' : ∀ c e, S' c e 1 = if c = δ' e then 1 else 0) (a : Fin l) (e : Fin o) (b : B) :
    (S.map (opPlane q N B) * W.map (opBase q N B) * S'.map (opPlane q N B)) a e (1 ⊗ₜ b) =
      1 ⊗ₜ (W (δ a) (δ' e) * b) := by
  have h₁ : ∀ f : Module.End k (PlaneAlgebra q N), f 1 = 0 → opPlane q N B f (1 ⊗ₜ b) = 0 :=
    fun f hf => by
      show f 1 ⊗ₜ b = 0
      rw [hf, zero_tmul]
  rw [Matrix.mul_apply, LinearMap.sum_apply, Finset.sum_eq_single (δ' e)]
  · rw [Module.End.mul_apply, Matrix.map_apply]
    show ((S.map (opPlane q N B) * W.map (opBase q N B)) a (δ' e))
      (S' (δ' e) e 1 ⊗ₜ b) = _
    rw [hS', if_pos rfl, Matrix.mul_apply, LinearMap.sum_apply, Finset.sum_eq_single (δ a)]
    · rw [Module.End.mul_apply]
      show S a (δ a) 1 ⊗ₜ (W (δ a) (δ' e) * b) = _
      rw [hS, if_pos rfl]
    · intro c _ hc
      rw [Module.End.mul_apply]
      show S a c 1 ⊗ₜ (W c (δ' e) * b) = 0
      rw [hS, if_neg (Ne.symm hc), zero_tmul]
    · simp
  · intro c _ hc
    rw [Module.End.mul_apply, Matrix.map_apply, h₁ _ (by rw [hS', if_neg hc]), map_zero]
  · simp

end Field

section Unit

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M ℓ : ℕ}
  (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
  {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
  {F : Matrix (Fin N) (Fin N) B} (hF : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * F = 1)
  (hF' : F * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1)

include hℓ h1 hq in
/-- `(1 + c ^ ℓ X ^ (ℓ) D ^ (ℓ)) C (A) = 1` for the inverse `A` of `1 + c X D`. -/
theorem momentPowers_mul_coeff :
    (1 + ((q : k) - ↑q⁻¹) ^ ℓ • (X.map (· ^ ℓ) * D.map (· ^ ℓ))) *
      (reflectionCoeff q N ℓ).map
        (reflectionLift F _ (h.momentFactor_inv_reflection hF hF') hF' hF) = 1 := by
  let op := opPlane q N B
  let mu := opBase q N B
  have comm : ∀ f x, Commute (mu x) (op f) := fun f x => (commute_opPlane_opBase f x).symm
  let z := modelGen q N B
  let S := (planePsi q N false).map op
  let S' := (planePsiInv q N false).map op
  have hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S' :=
    (exch_planePsi (q := q) (N := N) false false (Or.inl rfl)).map op
  have hOne : Exch (rMat q M) (rMat q⁻¹ M)
      (1 : Matrix (Fin M) (Fin M) (Module.End k (PlaneAlgebra q N ⊗[k] B))) 1 1 1 :=
    ⟨by simp, rMat_mul_inv q M, rMat_inv_mul q M, one_mul 1, one_mul 1, one_mul 1, one_mul 1⟩
  have hone : ∀ {y : Module.End k (PlaneAlgebra q N ⊗[k] B)} (a c : Fin M),
      Commute y ((1 : Matrix (Fin M) (Fin M) (Module.End k (PlaneAlgebra q N ⊗[k] B))) a c) :=
    fun {y} a c => by
    rcases eq_or_ne a c with rfl | hac
    · simp
    · simp [Matrix.one_apply_ne hac]
  let oneM : Matrix (Fin M) (Fin M) (Module.End k (PlaneAlgebra q N ⊗[k] B)) := 1
  let X₁ := S * X.map mu * oneM
  let D₁ := oneM * D.map mu * S'
  have hm : IsEdgePair q (X.map mu) (D.map mu) :=
    (edgeRelation_map_iff mu).1 fun a b r => congrArg mu ((edgeRelation_forall q X D).2 h a b r)
  have hpair : IsEdgePair q X₁ D₁ := hm.gauge hS hOne (fun i j a c => hone a c)
    (fun i j a c => comm _ _) (fun i j a c => hone a c) (fun i j a c => comm _ _)
    (fun i j a c => hone a c)
  have hplane : IsPlane q z := isPlane_modelGen
  have hcS : legOne S 1 * legTwo N z = legTwo N z * rMat21 q N * legOne S N := by
    have e := congrArg (fun Z => Z.map op) (planePsi_cross (q := q) (N := N) false)
    simp only [Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar] at e
    exact e
  have hz : IsEdgeRow q X₁ D₁ z := by
    refine ⟨hplane, ?_, ?_⟩
    · simp only [X₁, oneM, Matrix.mul_one, legOne, ← kronecker_one_mul, Matrix.mul_assoc]
      rw [← leg_comm (X.map mu) z fun i j a c => comm _ _, ← Matrix.mul_assoc (legOne S 1), hcS]
      simp only [Matrix.mul_assoc]
    · have hcS' : legOne S' 1 * legTwo N z = legTwo N z * legOne S' N * rMat21 q⁻¹ N := by
        have e := congrArg
          (fun Z => legOne S' 1 * (Z * (legOne S' N * rMat21 q⁻¹ N))) hcS.symm
        simp only [Matrix.mul_assoc] at e
        rw [← Matrix.mul_assoc (legOne S N) (legOne S' N), hS.legOne_mul_inv, Matrix.one_mul,
          rMat21_mul_inv, Matrix.mul_one, ← Matrix.mul_assoc (legOne S' 1) (legOne S 1),
          kronecker_one_mul, hS.t'_mul, one_kronecker_one, Matrix.one_mul] at e
        simpa only [Matrix.mul_assoc] using e
      simp only [D₁, oneM, Matrix.one_mul, legOne, ← kronecker_one_mul, Matrix.mul_assoc]
      rw [hcS']
      simp only [← Matrix.mul_assoc]
      rw [← leg_comm (D.map mu) z fun i j a c => comm _ _]
  let Y := 1 + ((q : k) - ↑q⁻¹) • (X₁ * D₁)
  let A := S * F.map mu * S'
  have hY : Y = S * ((1 : Matrix (Fin N) (Fin N) B) + ((q : k) - ↑q⁻¹) • (X * D)).map mu * S' := by
    have hmu : ((1 : Matrix (Fin N) (Fin N) B) + ((q : k) - ((q⁻¹ : kˣ) : k)) • (X * D)).map mu =
        1 + ((q : k) - ((q⁻¹ : kˣ) : k)) • (X.map mu * D.map mu) := by
      rw [Matrix.map_add _ (map_add mu), map_one_matrix,
        Matrix.map_smul mu _ (map_smul mu _), Matrix.map_mul]
    rw [hmu, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS.t_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [Y, X₁, D₁, oneM, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hinv : ∀ {V W : Matrix (Fin N) (Fin N) B}, V * W = 1 →
      (S * V.map mu * S') * (S * W.map mu * S') = 1 := fun {V W} e => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S' S, hS.t'_mul, Matrix.one_mul, ← Matrix.mul_assoc (V.map mu),
      ← Matrix.map_mul, e, map_one_matrix, Matrix.one_mul, hS.t_mul]
  have hYA : Y * A = 1 := by rw [hY]; exact hinv hF
  have hAY : A * Y = 1 := by rw [hY]; exact hinv hF'
  have href := hpair.momentFactor_reflection
  have hcr := hz.momentFactor_cross
  let φ := reflectionLift F _ (h.momentFactor_inv_reflection hF hF') hF' hF
  let G := reflectionLift A Y (hpair.momentFactor_inv_reflection hYA hAY) hAY hYA
  have hG : (reflGen q N).map G = A := Matrix.ext fun i j => reflectionLift_gen _ _ _ i j
  have hzA : z * Y * A = z := by rw [Matrix.mul_assoc, hYA, Matrix.mul_one]
  have hval : ∀ j, z 0 j ^ ℓ = ∑ i, (z * Y) 0 i ^ ℓ * G (reflectionCoeff q N ℓ i j) := fun j => by
    have e := row_mul_pow hq hℓ h1 (isPlane_mul_of_cross href hcr hplane) G (σ := true)
      (hG ▸ cross_inverse href hcr hAY hYA) j
    rwa [hG, hzA] at e
  have honeP : ∀ c e : Fin M,
      (1 : Matrix (Fin M) (Fin M) (Module.End k (PlaneAlgebra q N))) c e 1 =
        if c = id e then 1 else 0 := fun c e => by
    rw [id_eq]
    rcases eq_or_ne c e with rfl | he
    · rw [Matrix.one_apply_eq, if_pos rfl, Module.End.one_apply]
    · rw [Matrix.one_apply_ne he, if_neg he, LinearMap.zero_apply]
  have psi1 : ∀ a c, planePsi q N false a c 1 = if a = c then 1 else 0 :=
    fun a c => by rw [planePsi_one, Matrix.one_apply]
  have psi1' : ∀ a c, planePsiInv q N false a c 1 = if a = c then 1 else 0 :=
    fun a c => by rw [planePsiInv_one, Matrix.one_apply]
  have hX : ∀ u a b, X₁ u a (1 ⊗ₜ b) = (1 : PlaneAlgebra q N) ⊗ₜ (X u a * b) := fun u a b => by
    have e := gauge_apply_one_tmul (W := X) (S := planePsi q N false)
      (S' := (1 : Matrix (Fin M) (Fin M) (Module.End k (PlaneAlgebra q N)))) id id psi1 honeP u a b
    rw [map_one_matrix] at e
    exact e
  have hD : ∀ a i b, D₁ a i (1 ⊗ₜ b) = (1 : PlaneAlgebra q N) ⊗ₜ (D a i * b) := fun a i b => by
    have e := gauge_apply_one_tmul (W := D) (S' := planePsiInv q N false)
      (S := (1 : Matrix (Fin M) (Fin M) (Module.End k (PlaneAlgebra q N)))) id id honeP psi1' a i b
    rw [map_one_matrix] at e
    exact e
  have hGφ : ∀ r b, G r (1 ⊗ₜ b) = (1 : PlaneAlgebra q N) ⊗ₜ (φ r * b) :=
    apply_one_tmul G φ fun a c b => by
      rw [reflectionLift_gen, reflectionLift_gen]
      exact gauge_apply_one_tmul id id psi1 psi1' a c b
  have hgen : ∀ u b, (z 0 u ^ ℓ) ((1 : PlaneAlgebra q N) ⊗ₜ b) = (planeGen q N 0 u ^ ℓ) ⊗ₜ b :=
    fun u b => modelGen_pow_apply u b ℓ
  set T := 1 + ((q : k) - ↑q⁻¹) ^ ℓ • (X.map (· ^ ℓ) * D.map (· ^ ℓ)) with hT
  set Cy := (reflectionCoeff q N ℓ).map φ with hCy
  have hT₁ : ∀ u x y, ((if u = x then 1 else 0) + ((q : k) - ↑q⁻¹) ^ ℓ •
      ∑ a, X₁ u a ^ ℓ * D₁ a x ^ ℓ : Module.End k (PlaneAlgebra q N ⊗[k] B))
      ((1 : PlaneAlgebra q N) ⊗ₜ y) =
        (1 : PlaneAlgebra q N) ⊗ₜ (T u x * y) := fun u x y => by
    rw [hT, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, pow_apply_one_tmul (hX _ _), pow_apply_one_tmul (hD _ _),
      Matrix.map_apply, add_mul, smul_mul_assoc, Finset.sum_mul, mul_assoc, tmul_add, tmul_smul,
      tmul_sum]
    congr 1
    split_ifs <;> simp
  refine Matrix.ext fun u j => ?_
  have hj : ∀ b, (planeGen q N 0 j ^ ℓ) ⊗ₜ[k] b =
      ∑ u, (planeGen q N 0 u ^ ℓ) ⊗ₜ[k] ((T * Cy) u j * b) := fun b => by
    have e := congrArg (fun f => f ((1 : PlaneAlgebra q N) ⊗ₜ b)) (hval j)
    simp only [hgen, LinearMap.sum_apply, Module.End.mul_apply, hGφ] at e
    simp only [Y, hz.pow_momentFactor_eq_sum hpair hℓ h1 hq, LinearMap.sum_apply,
      Module.End.mul_apply] at e
    rw [e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, tmul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hT₁ u x, hgen, mul_assoc, hCy, Matrix.map_apply]
  have key : ∑ u, (planeGen q N 0 u ^ ℓ) ⊗ₜ[k] ((T * Cy) u j - if u = j then 1 else 0) = 0 := by
    simp only [tmul_sub, Finset.sum_sub_distrib, sub_eq_zero, tmul_ite, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simpa only [mul_one] using (hj 1).symm
  have := eq_zero_of_sum_pow_tmul (by omega) key u
  rw [sub_eq_zero] at this
  rw [this, Matrix.one_apply]

include hℓ h1 hq in
/-- `C (A) (1 + c ^ ℓ X ^ (ℓ) D ^ (ℓ)) = 1`. -/
theorem coeff_mul_momentPowers :
    (reflectionCoeff q N ℓ).map
        (reflectionLift F _ (h.momentFactor_inv_reflection hF hF') hF' hF) *
      (1 + ((q : k) - ↑q⁻¹) ^ ℓ • (X.map (· ^ ℓ) * D.map (· ^ ℓ))) = 1 := by
  have hc : ∀ i j f, Commute (reflectionCoeff q N ℓ i j) f := fun i j f =>
    ((Subalgebra.mem_center_iff.1 (reflectionCoeff_mem_center hq hℓ h1 i j)) f).symm
  set C := reflectionCoeff q N ℓ with hC
  have e := momentPowers_mul_coeff hℓ h1 hq h hF hF'
  rw [← hC] at e
  set φ := reflectionLift F _ (h.momentFactor_inv_reflection hF hF') hF' hF
  set T := 1 + ((q : k) - ↑q⁻¹) ^ ℓ • (X.map (· ^ ℓ) * D.map (· ^ ℓ)) with hT
  set G : Set B := Set.range (fun x : Fin N × Fin M => X x.1 x.2 ^ ℓ) ∪
    Set.range (fun x : Fin M × Fin N => D x.1 x.2 ^ ℓ) with hG
  have hGX : ∀ g ∈ G, (∀ i a, Commute g (X i a)) ∧ ∀ a i, Commute g (D a i) := by
    rintro g (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨fun i a => h.pow_x_commute_x hℓ h1 hq _ _ _ _,
        fun a i => h.pow_x_commute_d hℓ h1 hq _ _ _ _⟩,
      ⟨fun i a => h.pow_d_commute_x hℓ h1 hq _ _ _ _,
        fun a i => h.pow_d_commute_d hℓ h1 hq _ _ _ _⟩]
  have hGY : ∀ g ∈ G, ∀ i j, Commute g
      (((1 : Matrix (Fin N) (Fin N) B) + ((q : k) - ↑q⁻¹) • (X * D)) i j) := fun g hg i j => by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    refine (Commute.add_right (by split_ifs <;> simp) ?_)
    exact (Commute.sum_right _ _ _ fun a _ =>
      ((hGX g hg).1 i a).mul_right ((hGX g hg).2 a j)).smul_right _
  have hGφ : ∀ g ∈ G, ∀ f, Commute g (φ f) := fun g hg f =>
    Subalgebra.mem_centralizer_iff k |>.1 (reflection_induction
      (S := (Subalgebra.centralizer k {g}).comap φ)
      (fun i j => by
        simpa [φ, reflectionLift_gen, Subalgebra.mem_centralizer_iff] using
          (commute_inverse_entry hF hF' (hGY _ hg) i j).eq)
      (fun i j => by
        simpa [φ, reflectionLift_inv, Subalgebra.mem_centralizer_iff] using (hGY _ hg i j).eq)
      f) g rfl
  set K : Subalgebra k B := Algebra.adjoin k (G ∪ Set.range fun x : Fin N × Fin N => φ (C x.1 x.2))
  have hK : IsMulCommutative K := Algebra.isMulCommutative_adjoin k (by
    rintro _ (hx | ⟨x, rfl⟩) _ (hy | ⟨y, rfl⟩)
    · rcases hy with ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [(((hGX _ hx).1 _ _).pow_right ℓ).eq, (((hGX _ hx).2 _ _).pow_right ℓ).eq]
    · exact (hGφ _ hx _).eq
    · exact (hGφ _ hy _).symm.eq
    · exact ((hc x.1 x.2 _).map φ).eq)
  have hCK : ∀ i j, φ (C i j) ∈ K := fun i j => Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)
  have hTK : ∀ i j, T i j ∈ K := fun i j => by
    rw [hT, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    refine K.add_mem (by split_ifs <;> simp) (K.smul_mem (K.sum_mem fun a _ => K.mul_mem ?_ ?_) _)
    exacts [Algebra.subset_adjoin (Or.inl (Or.inl ⟨(i, a), rfl⟩)),
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨(a, j), rfl⟩))]
  let T₀ : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => ⟨T i j, hTK i j⟩
  let C₀ : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => ⟨φ (C i j), hCK i j⟩
  have e₀ : T₀ * C₀ = 1 := by
    refine Matrix.map_injective Subtype.val_injective ?_
    show (T₀ * C₀).map K.val = (1 : Matrix (Fin N) (Fin N) K).map K.val
    rw [Matrix.map_mul, map_one_matrix]
    exact e
  have e₁ := congrArg (fun Z => Z.map K.val) (mul_eq_one_comm.1 e₀)
  rw [Matrix.map_mul, map_one_matrix] at e₁
  exact e₁

include hℓ h1 hq h in
/-- If `1 + c X D` is invertible, so is `1 + c ^ ℓ X ^ (ℓ) D ^ (ℓ)`. -/
theorem isUnit_momentPowers (hu : IsUnit (1 + ((q : k) - ↑q⁻¹) • (X * D))) :
    IsUnit (1 + ((q : k) - ↑q⁻¹) ^ ℓ • (X.map (· ^ ℓ) * D.map (· ^ ℓ))) := by
  obtain ⟨u, hu⟩ := hu
  exact ⟨⟨_, _, momentPowers_mul_coeff hℓ h1 hq h (F := (↑u⁻¹ : Matrix (Fin N) (Fin N) B))
      (hu ▸ u.mul_inv) (hu ▸ u.inv_mul),
    coeff_mul_momentPowers hℓ h1 hq h (F := (↑u⁻¹ : Matrix (Fin N) (Fin N) B))
      (hu ▸ u.mul_inv) (hu ▸ u.inv_mul)⟩, rfl⟩

include hℓ h1 hq h in
/-- If `1 + c D X` is invertible, so is `1 + c ^ ℓ D ^ (ℓ) X ^ (ℓ)`. -/
theorem isUnit_comomentPowers (hu : IsUnit (1 + ((q : k) - ↑q⁻¹) • (D * X))) :
    IsUnit (1 + ((q : k) - ↑q⁻¹) ^ ℓ • (D.map (· ^ ℓ) * X.map (· ^ ℓ))) := by
  set Z : Matrix (Fin M) (Fin M) B := 1 + ((q : k) - ↑q⁻¹) • (D * X) with hZ
  set Z' : Matrix (Fin M) (Fin M) B :=
    1 + ((q : k) - ↑q⁻¹) ^ ℓ • (D.map (· ^ ℓ) * X.map (· ^ ℓ)) with hZ'
  have hneg : (↑q⁻¹ : k) - (q : k) = -((q : k) - ↑q⁻¹) := (neg_sub _ _).symm
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  have e : 1 + (((q⁻¹ : kˣ) : k) - ↑q⁻¹⁻¹) •
      (-D.submatrix Fin.rev Fin.rev * X.submatrix Fin.rev Fin.rev) =
        Z.submatrix Fin.revPerm Fin.revPerm := by
    simp only [hZ, submatrix_add, Pi.add_apply, submatrix_smul, Pi.smul_apply, submatrix_one_equiv,
      inv_inv, hneg, Matrix.neg_mul, smul_neg, neg_smul, neg_neg,
      ← submatrix_mul_equiv D X Fin.revPerm Fin.revPerm Fin.revPerm]
    rfl
  have hu' : IsUnit (1 + (((q⁻¹ : kˣ) : k) - ↑q⁻¹⁻¹) •
      (-D.submatrix Fin.rev Fin.rev * X.submatrix Fin.rev Fin.rev)) := by
    rw [e]
    exact hu.map (Matrix.reindexAlgEquiv k B Fin.revPerm.symm)
  have hu'' := isUnit_momentPowers hℓ h1 hq' h.symm hu'
  have e' : 1 + (((q⁻¹ : kˣ) : k) - ↑q⁻¹⁻¹) ^ ℓ •
      ((-D.submatrix Fin.rev Fin.rev).map (· ^ ℓ) *
        (X.submatrix Fin.rev Fin.rev).map (· ^ ℓ)) =
        Z'.submatrix Fin.revPerm Fin.revPerm := by
    have hmap : (-D.submatrix Fin.rev Fin.rev).map (· ^ ℓ) =
        -((D.map (· ^ ℓ)).submatrix Fin.rev Fin.rev) := by
      ext a b
      simp [hℓ.neg_pow]
    simp only [hZ', submatrix_add, Pi.add_apply, submatrix_smul, Pi.smul_apply, submatrix_one_equiv,
      inv_inv, hneg, hℓ.neg_pow, hmap, Matrix.neg_mul, smul_neg, neg_smul, neg_neg,
      ← submatrix_mul_equiv (D.map (· ^ ℓ)) (X.map (· ^ ℓ)) Fin.revPerm Fin.revPerm Fin.revPerm,
      ← Matrix.submatrix_map]
    rfl
  rw [e'] at hu''
  have := hu''.map (Matrix.reindexAlgEquiv k B Fin.revPerm)
  simpa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, submatrix_submatrix,
    Function.comp_def, show Z'.submatrix (fun x => x) (fun x => x) = Z' from rfl] using this

end Unit

end QuantumGroup.QuiverFrobenius
