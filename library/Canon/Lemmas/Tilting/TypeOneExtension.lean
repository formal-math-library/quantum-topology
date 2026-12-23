/-
An extension of finite-dimensional modules of type 1 of the restricted quantum group is of type 1.
-/
import Canon.Lemmas.Checks.QuantumGroup.TypeOne
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight
import Canon.Lemmas.Tilting.WeightSeparation
import Canon.Tilting.Category

/-!
# Extensions of modules of type 1

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field in which `2`
does not vanish, roots of unity allowed.  A finite-dimensional `U`-module that has a submodule of
type 1 with a quotient of type 1 is of type 1.  Hence a finite-dimensional module with a Weyl
filtration is of type 1, and a tilting module is a finite-dimensional module that has a Weyl
filtration and a dual Weyl filtration, without a further condition.

For an index `i` let `W n` be the space of the vectors of weight `n`: those which `K_i` multiplies
by `ζ_i ^ n` and the binomial elements `[K_i; 0 choose t]` by `[n choose t]`.  Let `v` be a vector
on which these elements act so up to vectors in `W n`.  By induction the vectors `E_i^(a) v` with
`a > 0` are weight vectors.  Since `F_i^(r) v = 0` for large `r`, the relation between `E_i^(r)` and
`F_i^(r)` writes `[K_i; 0 choose r] v` as a combination of the `[n choose r - a] F_i^(a) E_i^(a) v`.
For `n < 0` this shows that `v` lies in `W n`, because `[n choose r]` does not vanish for all large
`r`.  For `n ≥ 0` it shows that `[K_i; 0 choose r] v = 0` for all large `r`; then it vanishes for
all `r > n`, so that the `[K_i; -n choose r]` with `r > 0` kill `v`, and `v` has weight `n`.

## Main results

* `QuantumGroup.RestrictedUq.rootWeightSpaceTwo_le`: the argument above.
* `QuantumGroup.RestrictedUq.IsTypeOne.of_exact`: an extension of a representation of type 1 by a
  representation of type 1 is of type 1.
* `QuantumGroup.RestrictedUq.IsTypeOne.of_hasFiltration`: so is a module with a finite filtration
  whose successive quotients are of type 1.
* `Tilting.isTilting_iff_isTilting`: the tilting modules among the finite-dimensional
  representations are those with a Weyl filtration and a dual Weyl filtration.
-/

open Finset

namespace QuantumGroup.RestrictedUq

section Root

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [Field k] {ζ : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq R k ζ →ₐ[k] Module.End k V)

/-- The vectors of weight `n` for the index `i`: `K_i` multiplies them by `ζ_i ^ n`, and
`[K_i; 0 choose t]` by the Gaussian binomial coefficient `[n choose t]`. -/
noncomputable def rootWeightSpace (i : I) (n : ℤ) : Submodule k V :=
  (ρ (K R k ζ (R.root i))).eigenspace (((ζ ^ C.d i) ^ n : kˣ) : k) ⊓
    ⨅ t, (ρ (kBinomial R k ζ i 0 t)).eigenspace (qBinomialInt (ζ ^ C.d i) n t)

/-- The second step of the generalised weight space of weight `n` for the index `i`: `K_i` and
`[K_i; 0 choose t]` multiply these vectors by the same scalars up to vectors of weight `n`. -/
noncomputable def rootWeightSpaceTwo (i : I) (n : ℤ) : Submodule k V :=
  (rootWeightSpace ρ i n).comap (ρ (K R k ζ (R.root i)) - (((ζ ^ C.d i) ^ n : kˣ) : k) • 1) ⊓
    ⨅ t, (rootWeightSpace ρ i n).comap
      (ρ (kBinomial R k ζ i 0 t) - qBinomialInt (ζ ^ C.d i) n t • 1)

variable {ρ} {i : I} {n : ℤ} {v : V}

/-- The vectors of weight `n` for the index `i`, by their defining equations. -/
theorem mem_rootWeightSpace : v ∈ rootWeightSpace ρ i n ↔
    ρ (K R k ζ (R.root i)) v = (((ζ ^ C.d i) ^ n : kˣ) : k) • v ∧
      ∀ t, ρ (kBinomial R k ζ i 0 t) v = qBinomialInt (ζ ^ C.d i) n t • v := by
  simp [rootWeightSpace]

/-- The vectors of the second step, by their defining conditions. -/
theorem mem_rootWeightSpaceTwo : v ∈ rootWeightSpaceTwo ρ i n ↔
    ρ (K R k ζ (R.root i)) v - (((ζ ^ C.d i) ^ n : kˣ) : k) • v ∈ rootWeightSpace ρ i n ∧
      ∀ t, ρ (kBinomial R k ζ i 0 t) v - qBinomialInt (ζ ^ C.d i) n t • v ∈
        rootWeightSpace ρ i n := by
  simp [rootWeightSpaceTwo]

/-- Every binomial element acts on a vector of weight `n` by a Gaussian binomial coefficient. -/
theorem kBinomial_apply_of_mem_rootWeightSpace (hv : v ∈ rootWeightSpace ρ i n) (c : ℤ) (t : ℕ) :
    ρ (kBinomial R k ζ i c t) v = qBinomialInt (ζ ^ C.d i) (n + c) t • v :=
  kBinomial_apply_of_zero ρ i n (mem_rootWeightSpace.1 hv).1 (mem_rootWeightSpace.1 hv).2 c t

/-- Every binomial element acts on a vector of the second step by a Gaussian binomial coefficient,
up to vectors of weight `n`. -/
theorem kBinomial_apply_sub_mem (hv : v ∈ rootWeightSpaceTwo ρ i n) (c : ℤ) (t : ℕ) :
    ρ (kBinomial R k ζ i c t) v - qBinomialInt (ζ ^ C.d i) (n + c) t • v ∈
      rootWeightSpace ρ i n := by
  have hK (w : V) (hw : w ∈ rootWeightSpace ρ i n) (j : ℕ) :
      ρ (K R k ζ (R.root i) ^ j) w ∈ rootWeightSpace ρ i n := by
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, (mem_rootWeightSpace.1 ih).1]
      exact Submodule.smul_mem _ _ ih
  have hKv (j : ℕ) : ρ (K R k ζ (R.root i) ^ j) v - (((ζ ^ C.d i) ^ n : kˣ) : k) ^ j • v ∈
      rootWeightSpace ρ i n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := Submodule.add_mem _ (hK _ (mem_rootWeightSpaceTwo.1 hv).1 j)
        (Submodule.smul_mem _ (((ζ ^ C.d i) ^ n : kˣ) : k) ih)
      convert h using 1
      rw [pow_succ, map_mul, Module.End.mul_apply, map_sub, map_smul, smul_sub, smul_smul,
        ← pow_succ']
      abel
  rw [kBinomial_eq_sum, map_sum, LinearMap.sum_apply, qBinomialInt_add, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := Submodule.smul_mem _ (((((ζ ^ C.d i) ^ c)⁻¹ : kˣ) : k) ^ (t - j) *
    qBinomialInt (ζ ^ C.d i) c j) (Submodule.add_mem _
      (hK _ ((mem_rootWeightSpaceTwo.1 hv).2 (t - j)) j)
      (Submodule.smul_mem _ (qBinomialInt (ζ ^ C.d i) n (t - j)) (hKv j)))
  convert h using 1
  simp only [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, map_sub, smul_add,
    smul_sub, smul_smul]
  rw [sub_add_sub_cancel]
  congr 2
  ring

/-- An operator `X` with `K_i X = ζ_i ^ m X K_i` and `[K_i; 0 choose t] X = X [K_i; m choose t]`
raises the weights by `m`. -/
theorem apply_mem_of_commutation {X : Module.End k V} {m : ℤ}
    (hK : ρ (K R k ζ (R.root i)) * X =
      (((ζ ^ C.d i) ^ m : kˣ) : k) • (X * ρ (K R k ζ (R.root i))))
    (hB : ∀ t, ρ (kBinomial R k ζ i 0 t) * X = X * ρ (kBinomial R k ζ i m t)) :
    (v ∈ rootWeightSpace ρ i n → X v ∈ rootWeightSpace ρ i (n + m)) ∧
      (v ∈ rootWeightSpaceTwo ρ i n → X v ∈ rootWeightSpaceTwo ρ i (n + m)) := by
  have hK' (w : V) : ρ (K R k ζ (R.root i)) (X w) =
      (((ζ ^ C.d i) ^ m : kˣ) : k) • X (ρ (K R k ζ (R.root i)) w) := LinearMap.congr_fun hK w
  have hB' (t : ℕ) (w : V) : ρ (kBinomial R k ζ i 0 t) (X w) = X (ρ (kBinomial R k ζ i m t) w) :=
    LinearMap.congr_fun (hB t) w
  have hmul : (((ζ ^ C.d i) ^ (n + m) : kˣ) : k) =
      (((ζ ^ C.d i) ^ m : kˣ) : k) * (((ζ ^ C.d i) ^ n : kˣ) : k) := by
    rw [zpow_add, mul_comm, Units.val_mul]
  have h1 (w : V) (hw : w ∈ rootWeightSpace ρ i n) : X w ∈ rootWeightSpace ρ i (n + m) := by
    refine mem_rootWeightSpace.2 ⟨?_, fun t => ?_⟩
    · rw [hK', (mem_rootWeightSpace.1 hw).1, map_smul, smul_smul, hmul]
    · rw [hB', kBinomial_apply_of_mem_rootWeightSpace hw, map_smul]
  refine ⟨h1 v, fun hv => mem_rootWeightSpaceTwo.2 ⟨?_, fun t => ?_⟩⟩
  · have h := Submodule.smul_mem _ (((ζ ^ C.d i) ^ m : kˣ) : k)
      (h1 _ (mem_rootWeightSpaceTwo.1 hv).1)
    rwa [map_sub, map_smul, smul_sub, smul_smul, ← hmul, ← hK'] at h
  · have h := h1 _ (kBinomial_apply_sub_mem hv m t)
    rwa [map_sub, map_smul, ← hB'] at h

/-- `K_i E_i^(r) = ζ_i ^ (2 r) E_i^(r) K_i`, for the operators of a representation. -/
theorem map_K_root_mul_map_E (r : ℕ) : ρ (K R k ζ (R.root i)) * ρ (E R k ζ i r) =
      (((ζ ^ C.d i) ^ (2 * (r : ℤ)) : kˣ) : k) • (ρ (E R k ζ i r) * ρ (K R k ζ (R.root i))) := by
  rw [← map_mul, K_mul_E, map_smul, map_mul, R.pairing_root, C.cartan_diag,
    ← Units.val_pow_eq_pow_val]
  congr 2
  rw [zpow_mul, zpow_natCast, ← zpow_natCast ((ζ ^ C.d i) ^ (2 : ℤ)) r, ← zpow_mul]

/-- `K_i F_i^(r) = ζ_i ^ (-2 r) F_i^(r) K_i`, for the operators of a representation. -/
theorem map_K_root_mul_map_F (r : ℕ) : ρ (K R k ζ (R.root i)) * ρ (F R k ζ i r) =
      (((ζ ^ C.d i) ^ (-2 * (r : ℤ)) : kˣ) : k) • (ρ (F R k ζ i r) * ρ (K R k ζ (R.root i))) := by
  rw [← map_mul, K_mul_F, map_smul, map_mul, R.pairing_root, C.cartan_diag,
    ← Units.val_pow_eq_pow_val]
  congr 2
  rw [← mul_neg, zpow_mul, zpow_natCast, ← zpow_natCast ((ζ ^ C.d i) ^ (-2 : ℤ)) r, ← zpow_mul]

/-- `E_i^(r)` raises the weight of a vector of the second step by `2 r`. -/
theorem E_apply_mem_rootWeightSpaceTwo (hv : v ∈ rootWeightSpaceTwo ρ i n) (r : ℕ) :
    ρ (E R k ζ i r) v ∈ rootWeightSpaceTwo ρ i (n + 2 * r) :=
  (apply_mem_of_commutation (map_K_root_mul_map_E r) fun t => by
    rw [← map_mul, ← map_mul, kBinomial_mul_E, zero_add]).2 hv

/-- `F_i^(r)` lowers the weight by `2 r`, for weight vectors and for vectors of the second step. -/
theorem F_apply_mem_rootWeightSpace (r : ℕ) : (v ∈ rootWeightSpace ρ i n →
      ρ (F R k ζ i r) v ∈ rootWeightSpace ρ i (n + -2 * r)) ∧
    (v ∈ rootWeightSpaceTwo ρ i n → ρ (F R k ζ i r) v ∈ rootWeightSpaceTwo ρ i (n + -2 * r)) :=
  apply_mem_of_commutation (map_K_root_mul_map_F r) fun t => by
    rw [← map_mul, ← map_mul, kBinomial_mul_F, zero_sub, neg_mul]

variable (ρ i) in
/-- The weight spaces for one index are independent. -/
theorem iSupIndep_rootWeightSpace : iSupIndep (rootWeightSpace ρ i) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S w hw hsum y hy
  refine (Submodule.mem_bot k).1 (Tilting.mem_of_sum_mem_of_separated ⊥
    (fun j : Option ℕ => j.elim (ρ (K R k ζ (R.root i))) fun t => ρ (kBinomial R k ζ i 0 t))
    (fun j w hw => by rw [(Submodule.mem_bot k).1 hw, map_zero]; exact Submodule.zero_mem _)
    (fun m j => j.elim (((ζ ^ C.d i) ^ m : kˣ) : k) fun t => qBinomialInt (ζ ^ C.d i) m t)
    (fun a b hab => ?_) S w (fun m hm j => ?_) (by rw [hsum]; exact Submodule.zero_mem _) y hy)
  · by_contra hcon
    push Not at hcon
    refine one_ne_zero (eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq (ζ ^ C.d i) hab (1 : k) ?_
      fun t => ?_)
    · rw [mul_one, mul_one]
      exact hcon none
    · rw [mul_one, mul_one]
      exact hcon (some t)
  · cases j with
    | none => exact (mem_rootWeightSpace.1 (hw m hm)).1
    | some t => exact (mem_rootWeightSpace.1 (hw m hm)).2 t

/-- A vector of the second step is zero when there is no vector of its weight. -/
theorem eq_zero_of_mem_rootWeightSpaceTwo (hv : v ∈ rootWeightSpaceTwo ρ i n)
    (hn : rootWeightSpace ρ i n = ⊥) : v = 0 := by
  have h := mem_rootWeightSpaceTwo.1 hv
  simp only [hn, Submodule.mem_bot, sub_eq_zero] at h
  rw [← Submodule.mem_bot k, ← hn]
  exact mem_rootWeightSpace.2 h

/-- In a finite-dimensional representation large divided powers of `E_i` and `F_i` kill a vector
of the second step. -/
theorem exists_forall_apply_eq_zero [Module.Finite k V] (hv : v ∈ rootWeightSpaceTwo ρ i n) :
    ∃ N, ∀ r, N ≤ r → ρ (E R k ζ i r) v = 0 ∧ ρ (F R k ζ i r) v = 0 := by
  have hfin : {m : ℤ | rootWeightSpace ρ i m ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_rootWeightSpace ρ i)
  obtain ⟨a, ha⟩ := hfin.bddAbove
  obtain ⟨b, hb⟩ := hfin.bddBelow
  refine ⟨(a - n).toNat + (n - b).toNat + 1, fun r hr => ⟨?_, ?_⟩⟩
  · refine eq_zero_of_mem_rootWeightSpaceTwo (E_apply_mem_rootWeightSpaceTwo hv r) ?_
    by_contra h
    have := ha h
    omega
  · refine eq_zero_of_mem_rootWeightSpaceTwo ((F_apply_mem_rootWeightSpace r).2 hv) ?_
    by_contra h
    have := hb h
    omega

/-- The relation between `E_i^(r)` and `F_i^(r)` on a vector killed by `F_i^(r)` whose images
under the other divided powers of `E_i` are weight vectors. -/
theorem kBinomial_add_sum_eq_zero {r : ℕ} (hF : ρ (F R k ζ i r) v = 0)
    (hE : ∀ a : ℕ, ρ (E R k ζ i (a + 1)) v ∈ rootWeightSpace ρ i (n + 2 * (a + 1 : ℕ))) :
    ρ (kBinomial R k ζ i 0 r) v + ∑ a ∈ range r, qBinomialInt (ζ ^ C.d i) n (r - (a + 1)) •
      ρ (F R k ζ i (a + 1)) (ρ (E R k ζ i (a + 1)) v) = 0 := by
  have h := congrArg (fun u => ρ u v) (E_mul_F R k ζ i r r)
  simp only [map_mul, Module.End.mul_apply, hF, map_zero, min_self, map_sum,
    LinearMap.sum_apply] at h
  rw [← Finset.sum_range_reflect, Finset.sum_range_succ'] at h
  rw [h, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    have e1 : r + 1 - 1 - (a + 1) = r - (a + 1) := by omega
    have e2 : r - (r - (a + 1)) = a + 1 := by omega
    rw [e1, e2, kBinomial_apply_of_mem_rootWeightSpace (hE a), map_smul]
    congr 2
    push_cast [Nat.cast_sub (by omega : a + 1 ≤ r)]
    ring
  · have e1 : r + 1 - 1 - 0 = r := by omega
    have e2 : 2 * (r : ℤ) - r - r = 0 := by ring
    rw [e1, e2, Nat.sub_self, E_zero, F_zero, map_one, Module.End.one_apply, Module.End.one_apply]

/-- A vector of the second step of natural weight that is killed by `[K_i; 0 choose t]` for all
large `t` is a weight vector. -/
theorem mem_rootWeightSpace_of_natCast [NeZero (2 : k)] {m T : ℕ}
    (hv : v ∈ rootWeightSpaceTwo ρ i m)
    (hT : ∀ t, T ≤ t → ρ (kBinomial R k ζ i 0 t) v = 0) : v ∈ rootWeightSpace ρ i m := by
  have hmul (t r : ℕ) : ρ (kBinomial R k ζ i 0 t) (ρ (kBinomial R k ζ i (-t) r) v) =
      qBinomial (ζ ^ C.d i) (t + r) t • ρ (kBinomial R k ζ i 0 (t + r)) v := by
    rw [← Module.End.mul_apply, ← map_mul, ← zero_sub, kBinomial_mul_kBinomial, map_smul,
      LinearMap.smul_apply]
  -- the elements with `t > m` kill `v`
  have ha : ∀ s t : ℕ, m < t → T ≤ t + s → ρ (kBinomial R k ζ i 0 t) v = 0 := by
    intro s
    induction s with
    | zero => exact fun t _ ht => hT t ht
    | succ s ih =>
      intro t hmt ht
      have hw := (mem_rootWeightSpaceTwo.1 hv).2 t
      rw [qBinomialInt_natCast, qBinomial_eq_zero_of_lt _ hmt, zero_smul, sub_zero] at hw
      obtain ⟨p, rfl⟩ : ∃ p, t = m + p + 1 := ⟨t - m - 1, by omega⟩
      by_contra hw0
      refine one_ne_zero (eq_zero_of_qBinomial_add_mul_eq_zero (ζ ^ C.d i) p 1 (1 : k)
        fun r hr => ?_)
      have h := hmul (m + p + 1) r
      rw [ih _ (by omega) (by omega), smul_zero, ← Module.End.mul_apply, ← map_mul,
        (Checks.TypeOne.commute_kBinomial_kBinomial R k ζ i i 0 _ _ _).eq, map_mul,
        Module.End.mul_apply, kBinomial_apply_of_mem_rootWeightSpace hw] at h
      have e : (m : ℤ) + -((m + p + 1 : ℕ) : ℤ) = -((p : ℤ) + 1) := by push_cast; ring
      rw [e, qBinomialInt_neg_succ] at h
      have h2 := (smul_eq_zero.1 h).resolve_right hw0
      rw [mul_one]
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  -- the elements `[K_i; -m choose r]` with `r ≠ 0` kill `v`
  have hb (r : ℕ) (hr : r ≠ 0) : ρ (kBinomial R k ζ i (-m) r) v = 0 := by
    have hu := kBinomial_apply_sub_mem hv (-m) r
    rw [add_neg_cancel, ← Nat.cast_zero, qBinomialInt_natCast,
      qBinomial_eq_zero_of_lt _ (Nat.pos_of_ne_zero hr), zero_smul, sub_zero] at hu
    have h := hmul m r
    rwa [ha T (m + r) (by omega) (by omega), smul_zero, (mem_rootWeightSpace.1 hu).2,
      qBinomialInt_natCast, qBinomial_self, one_smul] at h
  have hc : ρ (K R k ζ (R.root i)) v = (((ζ ^ C.d i) ^ (m : ℤ) : kˣ) : k) • v := by
    have hw := (mem_rootWeightSpaceTwo.1 hv).1
    have h := congrArg (fun u => ρ (K R k ζ (R.root i) * u) v)
      (sub_inv_smul_kBinomial_one R k ζ i (-m))
    simp only [mul_smul_comm, mul_sub, K_mul_K, add_neg_cancel, K_zero, map_smul, map_sub, map_mul,
      map_one, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hb 1 one_ne_zero,
      map_zero, smul_zero, neg_neg, Module.End.one_apply] at h
    rw [← K_mul_K, map_mul, Module.End.mul_apply] at h
    have h3 := (mem_rootWeightSpace.1 hw).1
    rw [map_sub, map_smul] at h3
    set a := (ζ ^ C.d i) ^ (m : ℤ)
    have h1 : ((a : kˣ) : k) * (((ζ ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) = 1 := by
      rw [zpow_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h4 : (2 * (a : k)) • (ρ (K R k ζ (R.root i)) v - (a : k) • v) = 0 := by
      have h5 := congrArg (fun w => (a : k) • w) h
      simp only [smul_zero, smul_sub, smul_smul, h1, one_smul] at h5
      linear_combination (norm := module) (-1 : k) • h3 - h5
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left
      (mul_ne_zero two_ne_zero a.ne_zero))
  refine mem_rootWeightSpace.2 ⟨hc, fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · rw [kBinomial_zero, qBinomialInt_zero_right, map_one, one_smul, Module.End.one_apply]
    · have h := hb t ht
      have h0 := qBinomialInt_add (ζ ^ C.d i) m (-m) t
      rw [add_neg_cancel, ← Nat.cast_zero, qBinomialInt_natCast,
        qBinomial_eq_zero_of_lt _ (Nat.pos_of_ne_zero ht)] at h0
      have hpow (j : ℕ) : ρ (K R k ζ (R.root i) ^ j) v =
          (((ζ ^ C.d i) ^ (m : ℤ) : kˣ) : k) ^ j • v := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, map_mul, Module.End.mul_apply, hc, map_smul, ih, smul_smul,
            ← pow_succ']
      have h1 : ∑ j ∈ range (t + 1), (((((ζ ^ C.d i) ^ (-(m : ℤ)))⁻¹ : kˣ) : k) ^ (t - j) *
          qBinomialInt (ζ ^ C.d i) (-m) j) • (ρ (K R k ζ (R.root i) ^ j)
            (ρ (kBinomial R k ζ i 0 (t - j)) v) - ((((ζ ^ C.d i) ^ (m : ℤ) : kˣ) : k) ^ j *
              qBinomialInt (ζ ^ C.d i) m (t - j)) • v) = 0 := by
        rw [kBinomial_eq_sum, map_sum, LinearMap.sum_apply] at h
        simp only [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply] at h
        simp only [smul_sub, Finset.sum_sub_distrib, h, smul_smul, ← Finset.sum_smul, zero_sub,
          neg_eq_zero]
        rw [← zero_smul k v, h0]
        congr 1
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [Finset.sum_eq_single_of_mem 0 (by simp)] at h1
      · rw [Nat.sub_zero, qBinomialInt_zero_right, mul_one, pow_zero, pow_zero, one_mul, map_one,
          Module.End.one_apply] at h1
        exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
      · intro j hj hj0
        have := Finset.mem_range.1 hj
        rw [ih _ (by omega), map_smul, hpow, smul_smul,
          mul_comm (qBinomialInt (ζ ^ C.d i) m (t - j)), sub_self, smul_zero]

variable (ρ i n) in
/-- In a finite-dimensional representation over a field in which `2` does not vanish the second step
of the generalised weight space is the weight space. -/
theorem rootWeightSpaceTwo_le [NeZero (2 : k)] [Module.Finite k V] :
    rootWeightSpaceTwo ρ i n ≤ rootWeightSpace ρ i n := by
  suffices h : ∀ N : ℕ, ∀ n : ℤ, ∀ v ∈ rootWeightSpaceTwo ρ i n,
      (∀ r, N ≤ r → ρ (E R k ζ i r) v = 0) → v ∈ rootWeightSpace ρ i n by
    intro v hv
    obtain ⟨N, hN⟩ := exists_forall_apply_eq_zero hv
    exact h N n v hv fun r hr => (hN r hr).1
  intro N
  induction N with
  | zero =>
    intro n v _ h
    have h0 := h 0 le_rfl
    rw [E_zero, map_one, Module.End.one_apply] at h0
    rw [h0]
    exact Submodule.zero_mem _
  | succ N ih =>
    intro n v hv h
    have hE (a : ℕ) : ρ (E R k ζ i (a + 1)) v ∈ rootWeightSpace ρ i (n + 2 * (a + 1 : ℕ)) :=
      ih _ _ (E_apply_mem_rootWeightSpaceTwo hv (a + 1)) fun r hr => by
        rw [← Module.End.mul_apply, ← map_mul, E_mul_E, map_smul, LinearMap.smul_apply,
          h _ (by omega), smul_zero]
    obtain ⟨M, hM⟩ := exists_forall_apply_eq_zero hv
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      refine mem_rootWeightSpace_of_natCast hv (T := M + N + m + 1) fun r hr => ?_
      have h1 := kBinomial_add_sum_eq_zero (hM r (by omega)).2 hE
      rwa [Finset.sum_eq_zero, add_zero] at h1
      intro a _
      by_cases ha : N + 1 ≤ a + 1
      · rw [h _ ha, map_zero, smul_zero]
      · rw [qBinomialInt_natCast, qBinomial_eq_zero_of_lt _ (by omega), zero_smul]
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = -((p : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      by_contra hv0
      refine one_ne_zero (eq_zero_of_qBinomial_add_mul_eq_zero (ζ ^ C.d i) p M (1 : k)
        fun r hr => ?_)
      have h1 := eq_neg_of_add_eq_zero_left (kBinomial_add_sum_eq_zero (hM r hr).2 hE)
      have h2 : ρ (kBinomial R k ζ i 0 r) v ∈ rootWeightSpace ρ i (-((p : ℤ) + 1)) := by
        rw [h1]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
        have h3 := (F_apply_mem_rootWeightSpace (a + 1)).1 (hE a)
        rwa [neg_mul, add_neg_cancel_right] at h3
      have h4 := Submodule.sub_mem _ h2 ((mem_rootWeightSpaceTwo.1 hv).2 r)
      rw [sub_sub_cancel, qBinomialInt_neg_succ, mul_smul] at h4
      by_contra h5
      rw [mul_one] at h5
      exact hv0 ((Submodule.smul_mem_iff _ h5).1 ((Submodule.smul_mem_iff _
        (pow_ne_zero r (neg_ne_zero.2 one_ne_zero))).1 h4))

end Root

section Extension

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

variable (ρ) in
/-- The operators that cut out the weight spaces commute. -/
theorem commute_cartanOperator (j j' : I ⊕ I × ℕ) :
    Commute (cartanOperator ρ j) (cartanOperator ρ j') := by
  rcases j with i | ⟨i, t⟩ <;> rcases j' with i' | ⟨i', t'⟩
  · exact (show Commute (K (RootDatum.rootLattice C) k ζ _) (K _ k ζ _) by
      rw [Commute, SemiconjBy, K_mul_K, K_mul_K, add_comm]).map ρ
  · exact (commute_kBinomial_K _ k ζ i' 0 t' _).symm.map ρ
  · exact (commute_kBinomial_K _ k ζ i 0 t _).map ρ
  · exact (Checks.TypeOne.commute_kBinomial_kBinomial _ k ζ i i' 0 0 t t').map ρ

/-- A vector that has weight `x` modulo the sum of the weight spaces can be changed by an element
of that sum so that it has weight `x` modulo the vectors of weight `x`. -/
theorem exists_forall_sub_mem_weightSpace [Module.Finite k V] {x : I → ℤ} {v : V}
    (hv : ∀ j, cartanOperator ρ j v - cartanCharacter C ζ x j • v ∈ ⨆ y, weightSpace ρ y) :
    ∃ w, w - v ∈ ⨆ y, weightSpace ρ y ∧
      ∀ j, cartanOperator ρ j w - cartanCharacter C ζ x j • w ∈ weightSpace ρ x := by
  classical
  have key (S : Finset (I → ℤ)) (hS : x ∉ S) : ∃ w, w - v ∈ ⨆ y, weightSpace ρ y ∧
      ∀ j, cartanOperator ρ j w - cartanCharacter C ζ x j • w ∈
        ⨆ y, ⨆ (_ : y ∉ S), weightSpace ρ y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨v, by simp, by simpa using hv⟩
    | insert y S hy ih =>
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨w, hw, hw'⟩ := ih hS.2
      obtain ⟨j₀, hj₀⟩ := cartanCharacter_separated C ζ hS.1
      have hc := sub_ne_zero.2 hj₀
      have hD : ⨆ z, ⨆ (_ : z ∉ S), weightSpace ρ z ≤
          (⨆ z, ⨆ (_ : z ∉ insert y S), weightSpace ρ z).comap
            (cartanOperator ρ j₀ - cartanCharacter C ζ y j₀ • 1) := by
        refine iSup₂_le fun z hz u hu => ?_
        rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          (mem_weightSpace_iff_cartanOperator ρ z u).1 hu j₀, ← sub_smul]
        rcases eq_or_ne z y with rfl | hzy
        · rw [sub_self, zero_smul]
          exact Submodule.zero_mem _
        · refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem z
            (Submodule.mem_iSup_of_mem ?_ hu))
          rw [Finset.mem_insert, not_or]
          exact ⟨hzy, hz⟩
      refine ⟨(cartanCharacter C ζ x j₀ - cartanCharacter C ζ y j₀)⁻¹ •
        (cartanOperator ρ j₀ w - cartanCharacter C ζ y j₀ • w), ?_, fun j => ?_⟩
      · have h1 : cartanOperator ρ j₀ w - cartanCharacter C ζ y j₀ • w =
            (cartanOperator ρ j₀ w - cartanCharacter C ζ x j₀ • w) +
              (cartanCharacter C ζ x j₀ - cartanCharacter C ζ y j₀) • w := by module
        rw [h1, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, add_sub_assoc]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _
          ((iSup_mono fun z => iSup_le fun _ => le_rfl :
            ⨆ z, ⨆ (_ : z ∉ S), weightSpace ρ z ≤ ⨆ z, weightSpace ρ z) (hw' j₀))) hw
      · have h1 := Submodule.smul_mem _ (cartanCharacter C ζ x j₀ - cartanCharacter C ζ y j₀)⁻¹
          (Submodule.mem_comap.1 (hD (hw' j)))
        have h2 : cartanOperator ρ j (cartanOperator ρ j₀ w) =
          cartanOperator ρ j₀ (cartanOperator ρ j w) :=
          LinearMap.congr_fun (commute_cartanOperator ρ j j₀).eq w
        rw [map_smul, smul_comm, ← smul_sub, map_sub, map_smul, h2]
        convert h1 using 2
        simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply]
  have hfin := finite_setOf_weightSpace_ne_bot ρ
  obtain ⟨w, hw, hw'⟩ := key (hfin.toFinset.erase x) (Finset.notMem_erase _ _)
  refine ⟨w, hw, fun j => ?_⟩
  have hle : ⨆ y, ⨆ (_ : y ∉ hfin.toFinset.erase x), weightSpace ρ y ≤ weightSpace ρ x := by
    refine iSup₂_le fun y hy => ?_
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    · have : weightSpace ρ y = ⊥ := by
        by_contra hne
        exact hy (Finset.mem_erase.2 ⟨hyx, hfin.mem_toFinset.2 hne⟩)
      rw [this]
      exact bot_le
  exact hle (hw' j)

/-- A representation of the restricted quantum group on a finite-dimensional vector space, over a
field in which `2` does not vanish, is of type 1 when it is an extension of a representation of
type 1 by another one: a subrepresentation and the quotient by it are of type 1. -/
theorem IsTypeOne.of_exact [NeZero (2 : k)] [Module.Finite k V] {V' V'' : Type*}
    [AddCommGroup V'] [Module k V'] [AddCommGroup V''] [Module k V'']
    {ρ' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V'}
    {ρ'' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V''}
    {f : V' →ₗ[k] V} {g : V →ₗ[k] V''} (hf : Hopf.IsRepHom ρ' ρ f) (hg : Hopf.IsRepHom ρ ρ'' g)
    (hfg : LinearMap.ker g ≤ LinearMap.range f) (h' : IsTypeOne ρ') (h'' : IsTypeOne ρ'') :
    IsTypeOne ρ := by
  have hker : LinearMap.ker g ≤ ⨆ y, weightSpace ρ y := by
    refine hfg.trans ?_
    rw [IsTypeOne] at h'
    rw [LinearMap.range_eq_map, ← h', Submodule.map_iSup]
    exact iSup_mono fun y => map_weightSpace_le hf y
  refine eq_top_iff.2 fun v _ => ?_
  have hv : g v ∈ ⨆ y, weightSpace ρ'' y := by
    rw [show ⨆ y, weightSpace ρ'' y = ⊤ from h'']
    exact Submodule.mem_top
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  have hmem : ∀ y ∈ c.support, c y ∈ LinearMap.range g := by
    refine mem_of_sum_weightSpace_mem ρ'' (LinearMap.range g) ?_ c.support c (fun y _ => hc y) ?_
    · rintro (i | ⟨i, t⟩) _ ⟨u, rfl⟩
      · exact ⟨_, hg.apply _ u⟩
      · exact ⟨_, hg.apply _ u⟩
    · exact ⟨v, hsum.symm⟩
  choose! u hu using hmem
  have hg' (j : I ⊕ I × ℕ) (w : V) : g (cartanOperator ρ j w) = cartanOperator ρ'' j (g w) := by
    rcases j with i | ⟨i, t⟩ <;> exact hg.apply _ w
  have hu' (y : I → ℤ) (hy : y ∈ c.support) : u y ∈ ⨆ y, weightSpace ρ y := by
    obtain ⟨w, hw, hw'⟩ := exists_forall_sub_mem_weightSpace (ρ := ρ) (x := y) (v := u y)
      fun j => hker (by
        rw [LinearMap.mem_ker, map_sub, map_smul, hg', hu y hy,
          (mem_weightSpace_iff_cartanOperator ρ'' y (c y)).1 (hc y) j, sub_self])
    have hwy : w ∈ weightSpace ρ y := fun i =>
      mem_rootWeightSpace.1 (rootWeightSpaceTwo_le ρ i (y i) (mem_rootWeightSpaceTwo.2
        ⟨mem_rootWeightSpace.2 (hw' (Sum.inl i) i),
          fun t => mem_rootWeightSpace.2 (hw' (Sum.inr (i, t)) i)⟩))
    have h1 := Submodule.sub_mem _ (Submodule.mem_iSup_of_mem y hwy) hw
    rwa [sub_sub_cancel] at h1
  have h1 : v - ∑ y ∈ c.support, u y ∈ ⨆ y, weightSpace ρ y := hker (by
    rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_congr rfl hu, ← hsum]
    exact sub_self _)
  have h2 := Submodule.add_mem _ h1 (Submodule.sum_mem _ hu')
  rwa [sub_add_cancel] at h2

/-- A finite-dimensional module over the restricted quantum group that has a filtration whose
successive quotients are of type 1 is of type 1. -/
theorem IsTypeOne.of_hasFiltration [NeZero (2 : k)] [Module.Finite k V]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
    {ι : Type*} {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    [∀ j, Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (W j)]
    [∀ j, IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (W j)]
    (hW : ∀ j, IsTypeOne (Algebra.lsmul k k (W j) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (W j)))
    (h : Tilting.HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ) W V) :
    IsTypeOne (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) := by
  rw [Tilting.hasFiltration_iff_reflTransGen] at h
  have key (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V)
      (hN : Relation.ReflTransGen (Tilting.IsFiltrationStep W) ⊥ N) :
      IsTypeOne (Algebra.lsmul k k N :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N) := by
    induction hN with
    | refl => exact Subsingleton.elim _ _
    | @tail N N' _ hstep ih =>
      obtain ⟨hle, j, ⟨e⟩⟩ := hstep
      have : Module.Finite k N' :=
        Module.Finite.of_injective (N'.subtype.restrictScalars k) N'.injective_subtype
      exact IsTypeOne.of_exact (ρ'' := Algebra.lsmul k k (W j))
        (f := (Submodule.inclusion hle).restrictScalars k)
        (g := (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).restrictScalars k)
        (fun a => LinearMap.ext fun w => (Submodule.inclusion hle).map_smul a w)
        (fun a => LinearMap.ext fun w => (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).map_smul a w)
        (fun w hw => ⟨⟨w, (Submodule.Quotient.mk_eq_zero (N.submoduleOf N')).1
          ((LinearEquiv.map_eq_zero_iff e).1 hw)⟩, rfl⟩) ih (hW j)
  exact IsTypeOne.of_surjective
    (f := (⊤ : Submodule (RestrictedUq _ k ζ) V).subtype.restrictScalars k)
    (fun a => LinearMap.ext fun w => rfl) (fun v => ⟨⟨v, Submodule.mem_top⟩, rfl⟩) (key ⊤ h)

end Extension

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup

universe u

/-- A finite-dimensional representation `M` of the restricted quantum group at a unit of a field of
characteristic zero is a tilting module exactly when its underlying module, on which the quantum
group acts by `M.ρ`, has a Weyl filtration and a dual Weyl filtration.  That it is of type 1 follows
from the Weyl filtration. -/
theorem isTilting_iff_isTilting {I : Type*} (C : CartanDatum I) {k : Type u} [Field k]
    [Algebra ℚ k] (ζ : kˣ) (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    isTilting C ζ M ↔
      @IsTilting I C k _ ζ _ M.V _ (Module.compHom M.V M.ρ.toRingHom) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun a u v => by
      change M.ρ (a • u) v = a • M.ρ u v
      rw [map_smul, LinearMap.smul_apply]⟩
  have : CharZero k := algebraRat.charZero k
  exact RestrictedUq.IsTypeOne.of_surjective (f := LinearMap.id) (fun a => rfl)
    Function.surjective_id (RestrictedUq.IsTypeOne.of_hasFiltration
      (W := fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1)
      (fun x => WeylModule.isTypeOne C k ζ x.1) h.1)

end Tilting
