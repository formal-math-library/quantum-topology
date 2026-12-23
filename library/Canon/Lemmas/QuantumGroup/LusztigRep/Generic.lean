/-
Objects of `Rep_q(G)` at a transcendental parameter, from modules over the quantum group of
generators and relations.
-/
import Canon.Lemmas.Links3.QuantumGroup.GenericSpecialisation
import Canon.Lemmas.QuantumGroup.LusztigRep.LocallyFinite
import Canon.Lemmas.QuantumGroup.UhIntegral.FieldChange
import Canon.Lemmas.QuantumGroup.RestrictedCartanPower
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence
import Canon.Lemmas.QuantumGroup.SquareSwitch

/-!
# `Rep_q(G)` at a transcendental parameter

At a transcendental element `q` of a field `k`, Lusztig's quantum group maps to the quantum group
`U_q(𝔤)` of generators and relations, and so acts on the modules of `U_q(𝔤)`.  If `q` is not a
root of unity, a representation of Lusztig's quantum group that is spanned by weight vectors and in
which every vector lies in a stable subspace of finite dimension is an object of `Rep_q(G)`.

## Main definitions

* `QuantumGroup.RestrictedUq.toUq R q hq`: the homomorphism from Lusztig's quantum group at a
  transcendental `q` to `U_q(𝔤)` that preserves the generators.
* `QuantumGroup.LusztigRep.torusWeight ρ x`: the vectors on which every `K_μ` acts by
  `q ^ ⟨x, μ⟩`.
* `QuantumGroup.LusztigRep.ofTorusWeight`: the object on such a representation.

## Main statements

* `QuantumGroup.LusztigRep.torusWeight_eq_weight`: if `q` is not a root of unity, the graded pieces
  of an object are determined by the action.
-/

noncomputable section

open TensorProduct

namespace QuantumGroup

namespace RestrictedUq

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) {k : Type*}
  [Field k] (q : kˣ) (hq : Transcendental ℤ (q : k))

/-- The embedding of fields `ℚ(X) → k` sends the parameter to `q`. -/
theorem map_ratFuncEval :
    Units.map (Published3.ratFuncEval q hq : RatFunc ℚ →* k) (genericParameter ℚ) = q :=
  Units.ext (by simpa using Published3.GenericSpecialisation.ratFuncEval_zpow q hq 1)

/-- The homomorphism from Lusztig's form of the generic quantum group to the quantum group of
generators and relations at a transcendental `q`. -/
def formToUq : Uq.lusztigForm ℤ ℚ R →+* Uq k q R :=
  (Uq.fieldChange (Published3.ratFuncEval q hq) _ q R (map_ratFuncEval q hq)).comp
    (Uq.lusztigForm ℤ ℚ R).toSubring.subtype

theorem formToUq_algebraMap (a : laurentSubalgebra ℤ ℚ) :
    formToUq R q hq (algebraMap _ _ a) = algebraMap k _ (specializationHom k q a) := by
  have h := Uq.fieldChange_smul (R := R) (map_ratFuncEval q hq) (a : RatFunc ℚ) 1
  rw [map_one, Published3.GenericSpecialisation.ratFuncEval_coe, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- The homomorphism from Lusztig's quantum group at a transcendental `q` to the quantum group of
generators and relations at `q` that sends the elements `E_i^(1)`, `F_i^(1)` and `K_μ` to the
generators. -/
def toUq : RestrictedUq R k q →ₐ[k] Uq k q R :=
  letI := specializationAlgebra k q
  letI : Algebra (laurentSubalgebra ℤ ℚ) (Uq k q R) :=
    Algebra.compHom (Uq k q R) (specializationHom k q)
  haveI : IsScalarTower (laurentSubalgebra ℤ ℚ) k (Uq k q R) := .of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId k (Uq k q R))
    { formToUq R q hq with commutes' := formToUq_algebraMap R q hq }
    fun _ _ => Algebra.commutes _ _

theorem toUq_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ R) :
    toUq R q hq (ofLusztigForm R k q x) = formToUq R q hq x := by
  let := specializationAlgebra k q
  let : Algebra (laurentSubalgebra ℤ ℚ) (Uq k q R) :=
    Algebra.compHom (Uq k q R) (specializationHom k q)
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) k (Uq k q R) := .of_algebraMap_eq fun _ => rfl
  refine (Algebra.TensorProduct.lift_tmul _ _ _ (1 : k) x).trans ?_
  rw [map_one, one_mul]
  rfl

theorem toUq_E (i : I) : toUq R q hq (E R k q i 1) = Uq.E k q R i := by
  refine (toUq_ofLusztigForm R q hq _).trans
    (Eq.trans ?_ (Uq.fieldChange_E (map_ratFuncEval q hq) i))
  exact congrArg (Uq.fieldChange _ _ q R _) (dividedPower_one _ _)

theorem toUq_F (i : I) : toUq R q hq (F R k q i 1) = Uq.F k q R i := by
  refine (toUq_ofLusztigForm R q hq _).trans
    (Eq.trans ?_ (Uq.fieldChange_F (map_ratFuncEval q hq) i))
  exact congrArg (Uq.fieldChange _ _ q R _) (dividedPower_one _ _)

theorem toUq_K (μ : Λ) : toUq R q hq (K R k q μ) = Uq.K k q R μ :=
  (toUq_ofLusztigForm R q hq _).trans (Uq.fieldChange_K (map_ratFuncEval q hq) μ)

section Weight

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ} {k : Type*}
  [Field k] {q : kˣ} {W : Type*} [AddCommGroup W] [Module k W]

/-- If `q` is not a root of unity, then on a vector on which `K_i` acts by `q_i ^ n` the binomial
element `[K_i; c choose t]` acts by the Gaussian binomial coefficient `[n + c choose t]`. -/
theorem kBinomial_apply_of_K_root_apply (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : RestrictedUq R k q →ₐ[k] Module.End k W) {i : I} {n : ℤ} {v : W}
    (hv : ρ (K R k q (R.root i)) v = (((q ^ C.d i) ^ n : kˣ) : k) • v) (c : ℤ) (t : ℕ) :
    ρ (kBinomial R k q i c t) v = qBinomialInt (q ^ C.d i) (n + c) t • v := by
  set w : kˣ := q ^ C.d i with hw
  have hw1 : ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 := fun m hm => by
    rw [hw, ← pow_mul]
    exact hq _ (mul_ne_zero (C.d_pos i).ne' hm)
  have hneg : ρ (K R k q (-R.root i)) v = ((w ^ (-n) : kˣ) : k) • v := by
    have h1 : ρ (K R k q (-R.root i)) (ρ (K R k q (R.root i)) v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, K_neg_root_mul_K_root, map_one, Module.End.one_apply]
    rw [hv, map_smul] at h1
    conv_rhs => rw [← h1, smul_smul, mul_comm, val_zpow_mul_neg, one_smul]
  induction t with
  | zero => rw [kBinomial_zero, map_one, Module.End.one_apply, qBinomialInt_zero_right, one_smul]
  | succ t ih =>
    have hne : ((w ^ ((t : ℤ) + 1) : kˣ) : k) - ((w ^ (-((t : ℤ) + 1)) : kˣ) : k) ≠ 0 := by
      rw [← sub_inv_mul_qInt, Units.val_inv_eq_inv_val]
      exact mul_ne_zero (KBinomial.sub_inv_ne_zero hw1) (KBinomial.qInt_ne_zero hw1 (by omega))
    have h := congrArg (fun u => ρ u v) (sub_inv_smul_kBinomial_succ R k q i c t)
    simp only [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, map_sub,
      LinearMap.sub_apply, hv, hneg, ih, smul_smul] at h
    refine smul_right_injective W hne ?_
    dsimp only
    rw [← hw] at h
    rw [h, ← sub_smul, smul_smul, ← val_zpow_add, ← val_zpow_add,
      show c - t + n = n + c - t by ring, show -(c - (t : ℤ)) + -n = -(n + c - t) by ring]
    congr 1
    have h1 := qInt_mul_qBinomialInt_succ w (n + c) t
    have h2 := sub_inv_mul_qInt w ((t : ℤ) + 1)
    have h3 := sub_inv_mul_qInt w (n + c - t)
    linear_combination (-qBinomialInt w (n + c) t) * h3 + qBinomialInt w (n + c) (t + 1) * h2 -
      ((w : k) - ((w⁻¹ : kˣ) : k)) * h1

end Weight

end RestrictedUq

namespace LusztigRep

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  {W : Type u} [AddCommGroup W] [Module k W]
  (ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k W)

/-- The vectors on which every `K_μ` acts by `q ^ ⟨x, μ⟩`. -/
def torusWeight (x : Λ) : Submodule k W :=
  ⨅ μ : Λ →+ ℤ, (ρ (RestrictedUq.K G.latticeDatum k q μ)).eigenspace ((q ^ μ x : kˣ) : k)

variable {ρ}

theorem mem_torusWeight {x : Λ} {v : W} : v ∈ torusWeight ρ x ↔
    ∀ μ : Λ →+ ℤ, ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v := by
  simp only [torusWeight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- If `q` is not a root of unity, the characters `μ ↦ q ^ ⟨x, μ⟩` separate the weights. -/
theorem exists_zpow_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x y : Λ} (h : x ≠ y) :
    ∃ μ : Λ →+ ℤ, ((q ^ μ x : kˣ) : k) ≠ ((q ^ μ y : kˣ) : k) := by
  let b := Module.Free.chooseBasis ℤ Λ
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ b.repr y i := by
    by_contra! h'
    exact h (b.ext_elem h')
  refine ⟨(b.coord i).toAddMonoidHom, fun h' => hi (injective_zpow_iff_not_isOfFinOrder.2
    (fun hfin => ?_) (Units.ext h'))⟩
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  exact hq n hn.ne' h1

/-- If `q` is not a root of unity, vectors of different weights are independent. -/
theorem iSupIndep_torusWeight (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) : iSupIndep (torusWeight ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum y hy
  refine eq_zero_of_sum_eq_zero_of_separated
    (fun μ => ρ (RestrictedUq.K G.latticeDatum k q μ)) (fun x μ => ((q ^ μ x : kˣ) : k))
    (fun x x' hx m hm => ?_) S v (fun x hx => mem_torusWeight.1 (hv x hx)) hsum y hy
  obtain ⟨μ, hμ⟩ := exists_zpow_ne hq hx
  by_contra h0
  exact hμ (smul_left_injective k h0 (hm μ))

/-- `E_i^(r)` shifts the weights by `r α_i`. -/
theorem E_apply_mem_torusWeight (i : I) (r : ℕ) {x : Λ} {v : W} (hv : v ∈ torusWeight ρ x) :
    ρ (RestrictedUq.E G.latticeDatum k q i r) v ∈ torusWeight ρ (x + r • G.root i) := by
  refine mem_torusWeight.2 fun μ => ?_
  rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_E, map_smul, LinearMap.smul_apply,
    map_mul, Module.End.mul_apply, mem_torusWeight.1 hv, map_smul, smul_smul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ReductiveDatum.latticeDatum_pairing]
  congr 2
  rw [map_add, map_nsmul, ← zpow_natCast, ← zpow_mul, ← zpow_add, nsmul_eq_mul]
  congr 1
  ring

/-- `F_i^(r)` shifts the weights by `- r α_i`. -/
theorem F_apply_mem_torusWeight (i : I) (r : ℕ) {x : Λ} {v : W} (hv : v ∈ torusWeight ρ x) :
    ρ (RestrictedUq.F G.latticeDatum k q i r) v ∈ torusWeight ρ (x - r • G.root i) := by
  refine mem_torusWeight.2 fun μ => ?_
  rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_F, map_smul, LinearMap.smul_apply,
    map_mul, Module.End.mul_apply, mem_torusWeight.1 hv, map_smul, smul_smul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ReductiveDatum.latticeDatum_pairing]
  congr 2
  rw [map_sub, map_nsmul, ← zpow_natCast, ← zpow_mul, ← zpow_add, nsmul_eq_mul]
  congr 1
  ring

/-- In a representation that is spanned by weight vectors and in which every vector lies in a
stable subspace of finite dimension, a vector is killed by almost all of the operators of a family
that shifts the weights by different amounts. -/
theorem finite_setOf_apply_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hspan : ⨆ x, torusWeight ρ x = ⊤)
    (hfin : ∀ w : W, ∃ N : Submodule k W, w ∈ N ∧ Module.Finite k N ∧ ∀ a, ∀ n ∈ N, ρ a n ∈ N)
    (g : ℕ → RestrictedUq G.latticeDatum k q) {d : ℕ → Λ} (hd : Function.Injective d)
    (hg : ∀ r x, ∀ v ∈ torusWeight ρ x, ρ (g r) v ∈ torusWeight ρ (x + d r)) (v : W) :
    {r : ℕ | ρ (g r) v ≠ 0}.Finite := by
  refine Submodule.iSup_induction (torusWeight ρ) (x := v) (hspan ▸ Submodule.mem_top)
    (fun x v hv => ?_) (by simp) fun a b ha hb => (ha.union hb).subset fun r hr => ?_
  · obtain ⟨N, hvN, _, hN⟩ := hfin v
    have h1 : LinearIndependent k (fun r : {r : ℕ | ρ (g r) v ≠ 0} => ρ (g r) v) :=
      ((iSupIndep_torusWeight hq).comp (f := fun r : {r : ℕ | ρ (g r) v ≠ 0} => x + d r)
        ((add_right_injective x).comp (hd.comp Subtype.val_injective))).linearIndependent _
        (fun r => hg r x v hv) fun r => r.2
    have h2 : LinearIndependent k (fun r : {r : ℕ | ρ (g r) v ≠ 0} =>
        (⟨ρ (g r) v, hN _ v hvN⟩ : N)) := LinearIndependent.of_comp N.subtype h1
    exact Set.finite_coe_iff.1 h2.finite
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hr (by rw [map_add, h.1, h.2, add_zero])

/-- The multiples of a simple root are different. -/
theorem injective_nsmul_root (i : I) : Function.Injective fun r : ℕ => r • G.root i := by
  intro a b h
  have h1 := congrArg (G.coroot i) h
  simp only [map_nsmul, G.coroot_root, G.cartan.cartan_diag, nsmul_eq_mul] at h1
  omega

/-- If `q` is not a root of unity, a representation of Lusztig's quantum group that is spanned by
vectors on which the `K_μ` act by the characters of the weights, and in which every vector lies in
a stable subspace of finite dimension, is an object of `Rep_q(G)`. -/
def ofTorusWeight (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k W) (hspan : ⨆ x, torusWeight ρ x = ⊤)
    (hfin : ∀ w : W, ∃ N : Submodule k W, w ∈ N ∧ Module.Finite k N ∧ ∀ a, ∀ n ∈ N, ρ a n ∈ N) :
    LusztigRep G k q where
  V := W
  ρ := ρ
  weight := torusWeight ρ
  iSupIndep_weight := iSupIndep_torusWeight hq
  iSup_weight := hspan
  K_apply μ x v hv := mem_torusWeight.1 hv μ
  kBinomial_apply i c t x v hv := by
    refine RestrictedUq.kBinomial_apply_of_K_root_apply hq ρ ((mem_torusWeight.1 hv _).trans ?_) c t
    rw [G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul, zpow_natCast]
  E_mem i r x v hv := E_apply_mem_torusWeight i r hv
  F_mem i r x v hv := F_apply_mem_torusWeight i r hv
  finite_E i := finite_setOf_apply_ne_zero hq hspan hfin _ (injective_nsmul_root i)
    fun r _ _ hv => E_apply_mem_torusWeight i r hv
  finite_F i := finite_setOf_apply_ne_zero hq hspan hfin _
    (neg_injective.comp (injective_nsmul_root i)) fun r x _ hv => by
      simpa only [Function.comp_apply, ← sub_eq_add_neg] using F_apply_mem_torusWeight i r hv

/-- If `q` is not a root of unity, the graded pieces of an object are determined by the action:
the piece of degree `x` consists of the vectors on which every `K_μ` acts by `q ^ ⟨x, μ⟩`. -/
theorem torusWeight_eq_weight (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (V : LusztigRep G k q) (x : Λ) :
    torusWeight V.ρ x = V.weight x := by
  have hle y : V.weight y ≤ torusWeight V.ρ y :=
    fun v hv => mem_torusWeight.2 fun μ => V.K_apply μ y v hv
  refine le_antisymm (fun v hv => ?_) (hle x)
  have h : V.weight x ⊔ ⨆ (y) (_ : y ≠ x), V.weight y = ⊤ := by
    refine top_unique (V.iSup_weight ▸ iSup_le fun y => ?_)
    by_cases hy : y = x
    · exact hy ▸ le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le y hy le_rfl)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := v))
  have hb0 : b = 0 := Submodule.disjoint_def.1 (iSupIndep_torusWeight hq x) b
    (by simpa using sub_mem hv (hle x ha)) (iSup₂_mono (fun y _ => hle y) hb)
  rwa [hb0, add_zero]

end LusztigRep

end QuantumGroup

end
