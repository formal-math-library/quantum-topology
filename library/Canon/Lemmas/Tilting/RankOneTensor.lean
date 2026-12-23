/-
Tensor products of Weyl modules in rank one.
-/
import Canon.Lemmas.Tilting.RankOneGenerators
import Canon.Lemmas.Tilting.TensorFiltration
import Canon.Lemmas.Tilting.RankOneTilting

/-!
# Tensor products of Weyl modules in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field.
The Weyl module of highest weight `m` has the basis `x_a = F^(a) x_0`, `0 ≤ a ≤ m`.

* `Tilting.weylVec`: the vectors `F^(a) x_0`, for all natural numbers `a`, with the action of
  the divided powers on them.
* `Tilting.hasWeylFiltration_tensorModule_weylModule`: the tensor product of two Weyl modules
  has a Weyl filtration, at every `ζ`.
* `Tilting.hasWeylFiltration_tensorRep`: the tensor product of two representations with Weyl
  filtrations has a Weyl filtration.
-/

namespace Tilting

open QuantumGroup Module Finset
open scoped TensorProduct

section WeylVec

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- The vector `F^(a) x_0` of a Weyl module in rank one, where `x_0` is the highest weight
vector; it is zero when `a` exceeds the highest weight. -/
noncomputable def weylVec (a : ℕ) : WeylModule C B ζ x :=
  RestrictedUq.F (RootDatum.rootLattice C) B ζ default a • WeylModule.highestWeightVector C B ζ x

/-- The vector `F^(0) x_0` is the highest weight vector. -/
theorem weylVec_zero : weylVec C B ζ x 0 = WeylModule.highestWeightVector C B ζ x := by
  rw [weylVec, RestrictedUq.F_zero, one_smul]

/-- `F^(s) F^(a) x_0 = [s + a choose s] F^(s + a) x_0`. -/
theorem F_smul_weylVec (s a : ℕ) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ default s • weylVec C B ζ x a =
      qBinomial (ζ ^ C.d default) (s + a) s • weylVec C B ζ x (s + a) := by
  rw [weylVec, weylVec, smul_smul, RestrictedUq.F_mul_F, smul_assoc]

include hx in
/-- In rank one the divided power `F^(s)` kills the Weyl module of highest weight `n < s`. -/
theorem F_smul_eq_zero_of_lt {s : ℕ} (hs : n < s) (w : WeylModule C B ζ x) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ default s • w = 0 := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  have h0 : Sl2Weyl.FDiv (ζ ^ C.d default) n s = 0 := by
    ext i j
    have hi := i.isLt
    rw [Sl2Weyl.FDiv_apply, if_neg (by omega), Matrix.zero_apply]
  rw [WeylModule.rankOneCoord_F_smul, h0, Matrix.zero_mulVec, map_zero]

include hx in
/-- The vector `F^(a) x_0` is zero when `a` exceeds the highest weight. -/
theorem weylVec_eq_zero {a : ℕ} (ha : n < a) : weylVec C B ζ x a = 0 :=
  F_smul_eq_zero_of_lt C B ζ x n hx ha _

include hx in
/-- The vector `F^(a) x_0` of the Weyl module of highest weight `n` has weight `n - 2 a`. -/
theorem weylVec_mem_weightSpace (a : ℕ) :
    weylVec C B ζ x a ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x)
      (fun _ => (n : ℤ) - 2 * (a : ℤ)) := by
  rcases Nat.lt_or_ge n a with ha | ha
  · rw [weylVec_eq_zero C B ζ x n hx ha]
    exact Submodule.zero_mem _
  · have h := rankOneCoord_symm_single_mem_weightSpace C B ζ x n hx ⟨a, by omega⟩
    rw [← F_smul_highestWeightVector_eq_symm_single C B ζ x n hx default ⟨a, by omega⟩] at h
    exact h

include hx in
/-- `E^(r) F^(a) x_0 = [n + r - a choose r] F^(a - r) x_0` for `r ≤ a`, and `0` otherwise. -/
theorem E_smul_weylVec (r a : ℕ) :
    RestrictedUq.E (RootDatum.rootLattice C) B ζ default r • weylVec C B ζ x a =
      if r ≤ a then
        qBinomialInt (ζ ^ C.d default) ((n : ℤ) + r - a) r • weylVec C B ζ x (a - r)
      else 0 := by
  have h := RestrictedUq.E_apply_F_apply_of_highestWeight
    (WeylModule.highestWeightVector_mem_weightSpace C B ζ x) default
    (fun r hr => WeylModule.E_smul_highestWeightVector C B ζ x default hr) r a
  rw [hx] at h
  exact h

include hx in
/-- `K^(-j)` multiplies `F^(a) x_0` by `ζ^(-j (n - 2 a))`. -/
theorem K_neg_root_pow_smul_weylVec (j a : ℕ) :
    RestrictedUq.K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root default) ^ j •
        weylVec C B ζ x a =
      ((((ζ ^ C.d default) ^ ((n : ℤ) - 2 * (a : ℤ)))⁻¹ : Bˣ) : B) ^ j • weylVec C B ζ x a :=
  RestrictedUq.K_neg_root_pow_apply_of_mem_weightSpace
    (weylVec_mem_weightSpace C B ζ x n hx a) default j

include hx in
/-- `K^j` multiplies `F^(a) x_0` by `ζ^(j (n - 2 a))`. -/
theorem K_root_pow_smul_weylVec (j a : ℕ) :
    RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root default) ^ j •
        weylVec C B ζ x a =
      (((ζ ^ C.d default) ^ ((n : ℤ) - 2 * (a : ℤ)) : Bˣ) : B) ^ j • weylVec C B ζ x a :=
  RestrictedUq.K_root_pow_apply_of_mem_weightSpace
    (weylVec_mem_weightSpace C B ζ x n hx a) default j

include hx in
/-- Every vector of the Weyl module of highest weight `n` is a combination of the vectors
`F^(a) x_0`, `0 ≤ a ≤ n`. -/
theorem eq_sum_smul_weylVec (w : WeylModule C B ζ x) :
    w = ∑ j : Fin (n + 1), WeylModule.rankOneCoord C B ζ x n hx w j • weylVec C B ζ x j := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  rw [map_sum]
  simp only [map_smul, weylVec, F_smul_highestWeightVector_eq_symm_single C B ζ x n hx,
    LinearEquiv.apply_symm_apply]
  exact pi_eq_sum_univ' _

end WeylVec

section Action

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
variable {V X : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [AddCommGroup X] [Module k X] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]

/-- The action of the divided power `E_i^(r)` on a pure tensor of the tensor product module. -/
theorem E_smul_mk_tmul (i : I) (r : ℕ) (v : V) (w : X) :
    RestrictedUq.E (RootDatum.rootLattice C) k ζ i r •
        TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ) V X (v ⊗ₜ[k] w) =
      TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ) V X
        (∑ s ∈ range (r + 1), ((((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (r - s))) •
          ((RestrictedUq.E (RootDatum.rootLattice C) k ζ i s • v) ⊗ₜ[k]
            (RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i) ^ s •
              RestrictedUq.E (RootDatum.rootLattice C) k ζ i (r - s) • w))) :=
  (TensorModule.smul_mk k _ _ _).trans
    (congrArg _ (RestrictedUq.tensorRep_E_tmul _ _ i r v w))

/-- The action of the divided power `F_i^(r)` on a pure tensor of the tensor product module. -/
theorem F_smul_mk_tmul (i : I) (r : ℕ) (v : V) (w : X) :
    RestrictedUq.F (RootDatum.rootLattice C) k ζ i r •
        TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ) V X (v ⊗ₜ[k] w) =
      TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ) V X
        (∑ s ∈ range (r + 1), (((ζ ^ C.d i : kˣ) : k) ^ (s * (r - s))) •
          ((RestrictedUq.F (RootDatum.rootLattice C) k ζ i s •
              RestrictedUq.K (RootDatum.rootLattice C) k ζ
                (-(RootDatum.rootLattice C).root i) ^ (r - s) • v) ⊗ₜ[k]
            (RestrictedUq.F (RootDatum.rootLattice C) k ζ i (r - s) • w))) :=
  (TensorModule.smul_mk k _ _ _).trans
    (congrArg _ (RestrictedUq.tensorRep_F_tmul _ _ i r v w))

end Action

section TensorWeyl

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
  (x y : I → ℤ) (m n : ℕ) (hx : x default = m) (hy : y default = n)

/-- The vector `x_a ⊗ y_b` of the tensor product of two Weyl modules in rank one, for
`x_a = F^(a) x_0` and `y_b = F^(b) y_0`. -/
noncomputable def weylTmul (a b : ℕ) :
    TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ y) :=
  TensorModule.mk k _ _ _ (weylVec C k ζ x a ⊗ₜ[k] weylVec C k ζ y b)

include hx in
/-- The divided power `F^(r)` on `x_a ⊗ y_b`: a combination of the `x_(a + s) ⊗ y_(b + r - s)`,
`0 ≤ s ≤ r`. -/
theorem F_smul_weylTmul (r a b : ℕ) :
    RestrictedUq.F (RootDatum.rootLattice C) k ζ default r • weylTmul C ζ x y a b =
      ∑ s ∈ range (r + 1),
        (((ζ ^ C.d default : kˣ) : k) ^ (s * (r - s)) *
          ((((ζ ^ C.d default) ^ ((m : ℤ) - 2 * (a : ℤ)))⁻¹ : kˣ) : k) ^ (r - s) *
          (qBinomial (ζ ^ C.d default) (s + a) s *
            qBinomial (ζ ^ C.d default) (r - s + b) (r - s))) •
          weylTmul C ζ x y (s + a) (r - s + b) := by
  rw [weylTmul, F_smul_mk_tmul, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [K_neg_root_pow_smul_weylVec C k ζ x m hx,
    smul_comm (RestrictedUq.F (RootDatum.rootLattice C) k ζ default s), F_smul_weylVec,
    F_smul_weylVec, smul_smul, TensorProduct.smul_tmul_smul, smul_smul, map_smul, weylTmul]
  congr 1
  ring

include hy in
/-- The divided power `E^(r)` on `x_0 ⊗ y_b` is `x_0 ⊗ E^(r) y_b`. -/
theorem E_smul_weylTmul_zero_left (r b : ℕ) :
    RestrictedUq.E (RootDatum.rootLattice C) k ζ default r • weylTmul C ζ x y 0 b =
      if r ≤ b then
        qBinomialInt (ζ ^ C.d default) ((n : ℤ) + r - b) r • weylTmul C ζ x y 0 (b - r)
      else 0 := by
  rw [weylTmul, E_smul_mk_tmul, sum_eq_single 0]
  · rw [Nat.zero_mul, pow_zero, one_smul, RestrictedUq.E_zero, one_smul, pow_zero, one_smul,
      Nat.sub_zero, E_smul_weylVec C k ζ y n hy]
    split_ifs
    · rw [TensorProduct.tmul_smul, map_smul, weylTmul]
    · rw [TensorProduct.tmul_zero, map_zero]
  · intro s _ hs
    rw [weylVec_zero, WeylModule.E_smul_highestWeightVector C k ζ x default hs,
      TensorProduct.zero_tmul, smul_zero]
  · intro h
    exact absurd (mem_range.2 (Nat.succ_pos r)) h

include hx hy in
/-- The divided power `E^(r)` on `x_a ⊗ y_0` is a multiple of `x_(a - r) ⊗ y_0` for `r ≤ a`,
and `0` otherwise. -/
theorem E_smul_weylTmul_zero_right (r a : ℕ) :
    ∃ c : k, RestrictedUq.E (RootDatum.rootLattice C) k ζ default r • weylTmul C ζ x y a 0 =
      if r ≤ a then c • weylTmul C ζ x y (a - r) 0 else 0 := by
  refine ⟨(((ζ ^ C.d default) ^ ((n : ℤ) - 2 * ((0 : ℕ) : ℤ)) : kˣ) : k) ^ r *
    qBinomialInt (ζ ^ C.d default) ((m : ℤ) + r - a) r, ?_⟩
  rw [weylTmul, E_smul_mk_tmul, sum_eq_single r]
  · rw [Nat.sub_self, Nat.mul_zero, pow_zero, one_smul, RestrictedUq.E_zero, one_smul,
      K_root_pow_smul_weylVec C k ζ y n hy, E_smul_weylVec C k ζ x m hx]
    split_ifs
    · rw [TensorProduct.smul_tmul_smul, map_smul, weylTmul, mul_comm]
    · rw [TensorProduct.zero_tmul, map_zero]
  · intro s hs hsr
    have hs' := mem_range.1 hs
    rw [weylVec_zero, WeylModule.E_smul_highestWeightVector C k ζ y default (by omega),
      smul_zero, TensorProduct.tmul_zero, smul_zero]
  · intro h
    exact absurd (mem_range.2 (Nat.lt_succ_self r)) h

include hx hy in
/-- The divided powers `F^(s)`, `s > m + n`, kill the tensor product of the Weyl modules of
highest weights `m` and `n`. -/
theorem F_smul_tensorModule_eq_zero {s : ℕ} (hs : m + n < s)
    (t : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ y)) :
    RestrictedUq.F (RootDatum.rootLattice C) k ζ default s • t = 0 := by
  obtain ⟨t, rfl⟩ := (TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
    (WeylModule C k ζ x) (WeylModule C k ζ y)).surjective t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add a b ha hb => rw [map_add, smul_add, ha, hb, add_zero]
  | tmul v w =>
    rw [F_smul_mk_tmul, sum_eq_zero, map_zero]
    intro j _
    by_cases hj : j ≤ m
    · rw [F_smul_eq_zero_of_lt C k ζ y n hy (by omega) w, TensorProduct.tmul_zero, smul_zero]
    · rw [F_smul_eq_zero_of_lt C k ζ x m hx (by omega), TensorProduct.zero_tmul, smul_zero]

include hx hy in
/-- A submodule of the tensor product of two Weyl modules that contains all the vectors
`x_a ⊗ y_b` is everything. -/
theorem eq_top_of_weylTmul_mem
    (S : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y)))
    (h : ∀ a b : ℕ, weylTmul C ζ x y a b ∈ S) : S = ⊤ := by
  suffices H : ∀ t, t ∈ S from eq_top_iff.2 fun t _ => H t
  intro t
  obtain ⟨t, rfl⟩ := (TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
    (WeylModule C k ζ x) (WeylModule C k ζ y)).surjective t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | tmul v w =>
    rw [eq_sum_smul_weylVec C k ζ x m hx v, eq_sum_smul_weylVec C k ζ y n hy w,
      TensorProduct.sum_tmul, map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine S.sum_mem fun j _ => ?_
    rw [TensorProduct.smul_tmul_smul, map_smul]
    exact S.smul_of_tower_mem _ (h i j)

include hx hy in
/-- A submodule of the tensor product of two Weyl modules that contains all the vectors
`x_0 ⊗ y_b` is everything: `x_a ⊗ y_b` is `F^(a) (x_0 ⊗ y_b)` up to vectors
`x_s ⊗ y_c` with `s < a`. -/
theorem eq_top_of_weylTmul_zero_left_mem
    (S : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y)))
    (h : ∀ b : ℕ, weylTmul C ζ x y 0 b ∈ S) : S = ⊤ := by
  refine eq_top_of_weylTmul_mem C ζ x y m n hx hy S fun a => ?_
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b
    have hF := F_smul_weylTmul C ζ x y m hx a 0 b
    rw [sum_range_succ] at hF
    simp only [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.add_zero, qBinomial_self,
      qBinomial_zero_right, one_mul, mul_one, one_smul, Nat.zero_add] at hF
    rw [← sub_eq_iff_eq_add'] at hF
    rw [← hF]
    exact S.sub_mem (S.smul_mem _ (h b)) (S.sum_mem fun s hs =>
      S.smul_of_tower_mem _ (ih s (mem_range.1 hs) _))

include hx hy in
/-- A submodule of the tensor product of two Weyl modules that contains all the vectors
`x_a ⊗ y_0` is everything: `x_a ⊗ y_b` is a unit multiple of `F^(b) (x_a ⊗ y_0)` up to vectors
`x_c ⊗ y_s` with `s < b`. -/
theorem eq_top_of_weylTmul_zero_right_mem
    (S : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y)))
    (h : ∀ a : ℕ, weylTmul C ζ x y a 0 ∈ S) : S = ⊤ := by
  refine eq_top_of_weylTmul_mem C ζ x y m n hx hy S fun a b => ?_
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    have hF := F_smul_weylTmul C ζ x y m hx b a 0
    rw [sum_range_succ'] at hF
    simp only [Nat.zero_mul, pow_zero, Nat.add_zero, Nat.sub_zero, qBinomial_self,
      qBinomial_zero_right, one_mul, mul_one, Nat.zero_add] at hF
    have hmem : ((((ζ ^ C.d default) ^ ((m : ℤ) - 2 * (a : ℤ)))⁻¹ : kˣ) : k) ^ b •
        weylTmul C ζ x y a b ∈ S := by
      rw [eq_sub_of_add_eq' hF.symm]
      exact S.sub_mem (S.smul_mem _ (h a)) (S.sum_mem fun s hs => S.smul_of_tower_mem _
        (ih (b - (s + 1)) (by have := mem_range.1 hs; omega) (s + 1 + a)))
    have h2 := S.smul_of_tower_mem
      ((((((ζ ^ C.d default) ^ ((m : ℤ) - 2 * (a : ℤ)))⁻¹ : kˣ) : k) ^ b)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero b (Units.ne_zero _)), one_smul] at h2

include hx hy in
/-- The vector `x_a ⊗ y_b` has weight `m + n - 2 a - 2 b`. -/
theorem weylTmul_mem_weightSpace (a b : ℕ) :
    weylTmul C ζ x y a b ∈ RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ y)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (fun _ => (m : ℤ) + n - 2 * a - 2 * b) := by
  have h := RestrictedUq.tmul_mem_weightSpace (weylVec_mem_weightSpace C k ζ x m hx a)
    (weylVec_mem_weightSpace C k ζ y n hy b)
  have hwt : ((fun _ : I => (m : ℤ) - 2 * (a : ℤ)) + fun _ : I => (n : ℤ) - 2 * (b : ℤ)) =
      fun _ => (m : ℤ) + n - 2 * a - 2 * b := by
    funext i
    rw [Pi.add_apply]
    ring
  rw [hwt] at h
  exact h

omit [Algebra ℚ k] in
include hx hy in
/-- The tensor product of the Weyl modules of highest weights `m` and `n` has dimension
`(m + 1) (n + 1)`. -/
theorem finrank_tensorModule_weylModule :
    finrank k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ y)) = (m + 1) * (n + 1) := by
  rw [← (TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
    (WeylModule C k ζ y)).finrank_eq, Module.finrank_tensorProduct,
    finrank_weylModule_of_unique C ζ x m hx, finrank_weylModule_of_unique C ζ y n hy]

/-- The dimensions of the Weyl modules of highest weights `m + n, m + n - 2, …, m + n - 2 p`
add up to `(p + 1) (m + n + 1 - p)`. -/
theorem sum_range_add_sub_two_mul (m n p : ℕ) (hm : p ≤ m) (hn : p ≤ n) :
    ∑ b ∈ range (p + 1), (m + n - 2 * b + 1) = (p + 1) * (m + n + 1 - p) := by
  induction p with
  | zero => rw [sum_range_one, Nat.mul_zero, Nat.sub_zero, Nat.sub_zero, Nat.zero_add, one_mul]
  | succ p ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [sum_range_succ, ih (by omega) (by omega)]
    have e1 : p + 1 + m' + (p + 1 + n') + 1 - p = p + 3 + m' + n' := by omega
    have e2 : p + 1 + m' + (p + 1 + n') - 2 * (p + 1) + 1 = m' + n' + 1 := by omega
    have e3 : p + 1 + m' + (p + 1 + n') + 1 - (p + 1) = p + 2 + m' + n' := by omega
    rw [e1, e2, e3]
    ring

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor product of two
Weyl modules of dominant highest weights `m` and `n` has a Weyl filtration, with subquotients
the Weyl modules of highest weights `m + n, m + n - 2, …, |m - n|`. -/
theorem hasWeylFiltration_tensorModule_weylModule {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) :
    HasWeylFiltration C k ζ
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x default = m :=
    ⟨(x default).toNat, (Int.toNat_of_nonneg (hx default)).symm⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y default = n :=
    ⟨(y default).toNat, (Int.toNat_of_nonneg (hy default)).symm⟩
  have hfx : Module.Finite k (WeylModule C k ζ x) := finite_weylModule_of_unique C ζ ⟨x, hx⟩
  have hfy : Module.Finite k (WeylModule C k ζ y) := finite_weylModule_of_unique C ζ ⟨y, hy⟩
  have hfin : Module.Finite k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ y)) :=
    Module.Finite.equiv (TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ y))
  have hF : ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      ∀ w : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y),
        RestrictedUq.F (RootDatum.rootLattice C) k ζ default s • w = 0 :=
    ⟨m + n + 1, fun s hs w => F_smul_tensorModule_eq_zero C ζ x y m n hm hn (by omega) w⟩
  rcases Nat.lt_or_ge m n with hmn | hmn
  · -- generators `x_a ⊗ y_0`, `a ≤ m`
    refine hasWeylFiltration_of_generators C ζ (fun a => weylTmul C ζ x y a 0) m (m + n)
      ?_ ?_ hF ?_ ?_
    · intro a ha
      have h := weylTmul_mem_weightSpace C ζ x y m n hm hn a 0
      have e : (fun _ : I => (m : ℤ) + n - 2 * a - 2 * ((0 : ℕ) : ℤ)) =
          fun _ => ((m + n - 2 * a : ℕ) : ℤ) := by
        funext i
        omega
      rw [e] at h
      exact h
    · intro a ha r hr
      obtain ⟨c, hc⟩ := E_smul_weylTmul_zero_right C ζ x y m n hm hn r a
      rw [hc]
      split_ifs with hra
      · exact Submodule.smul_of_tower_mem _ c
          (Submodule.subset_span ⟨a - r, (by omega : a - r < a), rfl⟩)
      · exact Submodule.zero_mem _
    · refine eq_top_of_weylTmul_zero_right_mem C ζ x y m n hm hn _ fun a => ?_
      rcases Nat.lt_or_ge m a with ha | ha
      · rw [weylTmul, weylVec_eq_zero C k ζ x m hm ha, TensorProduct.zero_tmul, map_zero]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨a, (by omega : a < m + 1), rfl⟩
    · rw [finrank_tensorModule_weylModule C ζ x y m n hm hn,
        sum_range_add_sub_two_mul m n m le_rfl hmn.le]
      congr 1
      omega
  · -- generators `x_0 ⊗ y_b`, `b ≤ n`
    refine hasWeylFiltration_of_generators C ζ (fun b => weylTmul C ζ x y 0 b) n (m + n)
      ?_ ?_ hF ?_ ?_
    · intro b hb
      have h := weylTmul_mem_weightSpace C ζ x y m n hm hn 0 b
      have e : (fun _ : I => (m : ℤ) + n - 2 * ((0 : ℕ) : ℤ) - 2 * b) =
          fun _ => ((m + n - 2 * b : ℕ) : ℤ) := by
        funext i
        omega
      rw [e] at h
      exact h
    · intro b hb r hr
      rw [E_smul_weylTmul_zero_left C ζ x y n hn r b]
      split_ifs with hrb
      · exact Submodule.smul_of_tower_mem _ _
          (Submodule.subset_span ⟨b - r, (by omega : b - r < b), rfl⟩)
      · exact Submodule.zero_mem _
    · refine eq_top_of_weylTmul_zero_left_mem C ζ x y m n hm hn _ fun b => ?_
      rcases Nat.lt_or_ge n b with hb | hb
      · rw [weylTmul, weylVec_eq_zero C k ζ y n hn hb, TensorProduct.tmul_zero, map_zero]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨b, (by omega : b < n + 1), rfl⟩
    · rw [finrank_tensorModule_weylModule C ζ x y m n hm hn,
        sum_range_add_sub_two_mul m n n hmn le_rfl, mul_comm]
      congr 1
      omega

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor product of two
modules with Weyl filtrations has a Weyl filtration. -/
theorem hasWeylFiltration_tensorModule {V X : Type*} [AddCommGroup V] [Module k V]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
    [AddCommGroup X] [Module k X] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
    (hV : HasWeylFiltration C k ζ V) (hX : HasWeylFiltration C k ζ X) :
    HasWeylFiltration C k ζ (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) V X) :=
  HasFiltration.tensor k (RestrictedUq (RootDatum.rootLattice C) k ζ) hV hX
    fun i j => hasWeylFiltration_tensorModule_weylModule C ζ i.2 j.2

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor product of two
representations with Weyl filtrations, on which the restricted quantum group acts through its
coproduct, has a Weyl filtration. -/
theorem hasWeylFiltration_tensorRep {V X : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup X] [Module k X]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasWeylFiltration C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      HasWeylFiltration C k ζ X) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V ⊗[k] X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    HasWeylFiltration C k ζ (V ⊗[k] X) := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    ⟨fun c a v => by
      change ρ (c • a) v = c • ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X := Module.compHom X σ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    ⟨fun c a v => by
      change σ (c • a) v = c • σ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact hasWeylFiltration_tensorModule C ζ hV hX

end TensorWeyl

end Tilting
