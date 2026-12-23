/-
Simple representations of restricted highest weight under the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergSimple
import Canon.Lemmas.QuantumGroup.FrobeniusHigherSerre
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Canon.Lemmas.Tilting.Ribbon.WeylSpan
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Simple representations of restricted highest weight

Let every `ζ_i` be a primitive root of unity of odd order `ℓ`, at least all Serre exponents, and
`ρ` an irreducible finite-dimensional representation of the restricted quantum group with a
highest vector `v` of weight `x`, `x i < ℓ` for all `i`.

* `QuantumGroup.RestrictedUq.eq_top_of_F_one_mem_of_restricted`: `v` generates the space under
  the `F_i` alone.
* `QuantumGroup.RestrictedUq.mem_span_of_E_one_apply_eq_zero`: the vectors killed by all the
  `E_i` form the line of `v`.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

open Tilting Finset

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {x y : I → ℤ} {v : V} {ℓ : ℕ}

omit [Fintype I] [Algebra ℚ k] in
/-- A subspace stable under `F_i` is stable under `F_i^(r)` for `[r]! ≠ 0`. -/
theorem F_apply_mem_of_F_one_mem {N : Submodule k V} {i : I}
    (hN : ∀ w ∈ N, ρ (F (RootDatum.rootLattice C) k ζ i 1) w ∈ N) {r : ℕ}
    (hr : qFactorial (ζ ^ C.d i) r ≠ 0) {w : V} (hw : w ∈ N) :
    ρ (F (RootDatum.rootLattice C) k ζ i r) w ∈ N := by
  have hpow : ∀ n, ρ (F (RootDatum.rootLattice C) k ζ i 1 ^ n) w ∈ N := by
    intro n
    induction n with
    | zero => rwa [pow_zero, map_one, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply]
      exact hN _ ih
  have h := hpow r
  rw [F_one_pow, map_smul, LinearMap.smul_apply] at h
  exact (N.smul_mem_iff hr).1 h

omit [Fintype I] [Algebra ℚ k] in
/-- The products of the `F_i` span from a vector that the `F_i^(n)`, `n ≥ ℓ`, kill a subspace
that is stable under all divided powers `F_i^(n)`. -/
theorem F_apply_mem_span_foldr (hodd : Odd ℓ) (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ)
    (hS : ∀ i j, i ≠ j → C.serreExp i j ≤ ℓ)
    (hF : ∀ i (n : ℕ), ℓ ≤ n → ρ (F (RootDatum.rootLattice C) k ζ i n) v = 0) (n : ℕ) (i : I)
    {w : V} (hw : w ∈ Submodule.span k (Set.range fun L : List I =>
      L.foldr (fun i w => ρ (F (RootDatum.rootLattice C) k ζ i 1) w) v)) :
    ρ (F (RootDatum.rootLattice C) k ζ i n) w ∈ Submodule.span k (Set.range fun L : List I =>
      L.foldr (fun i w => ρ (F (RootDatum.rootLattice C) k ζ i 1) w) v) := by
  set T := Submodule.span k (Set.range fun L : List I =>
    L.foldr (fun i w => ρ (F (RootDatum.rootLattice C) k ζ i 1) w) v) with hT
  have hT1 : ∀ i, ∀ w ∈ T, ρ (F (RootDatum.rootLattice C) k ζ i 1) w ∈ T := by
    intro i w hw
    refine (Submodule.span_le (p := T.comap (ρ (F (RootDatum.rootLattice C) k ζ i 1)))).2 ?_ hw
    rintro _ ⟨L, rfl⟩
    exact Submodule.subset_span ⟨i :: L, rfl⟩
  induction n using Nat.strong_induction_on generalizing i w with
  | _ n ihn =>
    rcases Nat.lt_or_ge n ℓ with hnl | hnl
    · exact F_apply_mem_of_F_one_mem (hT1 i)
        (qFactorial_ne_zero_of_isPrimitiveRoot _ hodd (hprim i) hnl) hw
    refine (Submodule.span_le (p := T.comap (ρ (F (RootDatum.rootLattice C) k ζ i n)))).2 ?_ hw
    rintro _ ⟨L, rfl⟩
    change ρ (F (RootDatum.rootLattice C) k ζ i n) _ ∈ T
    induction L with
    | nil =>
      change ρ (F (RootDatum.rootLattice C) k ζ i n) v ∈ T
      rw [hF i n hnl]
      exact T.zero_mem
    | cons j L ihL =>
      set u := L.foldr (fun i w => ρ (F (RootDatum.rootLattice C) k ζ i 1) w) v
      have huT : u ∈ T := Submodule.subset_span ⟨L, rfl⟩
      change ρ (F (RootDatum.rootLattice C) k ζ i n)
        (ρ (F (RootDatum.rootLattice C) k ζ j 1) u) ∈ T
      rw [← Module.End.mul_apply, ← map_mul]
      by_cases hji : i = j
      · subst hji
        rw [show F (RootDatum.rootLattice C) k ζ i n * F (RootDatum.rootLattice C) k ζ i 1 =
            F (RootDatum.rootLattice C) k ζ i 1 * F (RootDatum.rootLattice C) k ζ i n by
          rw [F_mul_F, F_mul_F, Nat.add_comm 1, ← qBinomial_symm _ (Nat.le_add_right n 1),
            Nat.add_sub_cancel_left], map_mul, Module.End.mul_apply]
        exact hT1 i _ ihL
      · have h := congrArg (fun a => ρ a u)
          (sum_higherSerre_F (RootDatum.rootLattice C) k ζ hji ((hS i j hji).trans hnl))
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_zero,
          LinearMap.zero_apply] at h
        rw [Finset.sum_range_succ, Nat.sub_self, F_zero, mul_one] at h
        set c := ((-1 : k) ^ n * (((ζ ^ C.d i) ^ ((n : ℤ) * ((C.serreExp i j : ℤ) - n)) : kˣ) :
          k))
        have hc : c ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Units.ne_zero _)
        refine (T.smul_mem_iff hc).1 ?_
        rw [eq_neg_of_add_eq_zero_right h]
        refine T.neg_mem (T.sum_mem fun r hr => T.smul_mem _ ?_)
        rw [Finset.mem_range] at hr
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        refine ihn r hr i (hT1 j _ ?_)
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rw [Nat.sub_zero]
          exact ihL
        · exact ihn (n - r) (by omega) i huT

/-- If the divided powers `F_i^(n)` with `n ≥ ℓ` kill a vector, then the span of its images under
the `F_i` is stable under all the `F_i^(n)`. -/
theorem exists_F_apply_mem_of_order_le (hodd : Odd ℓ) (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ)
    (hS : ∀ i j, i ≠ j → C.serreExp i j ≤ ℓ)
    (h0 : ∀ i (n : ℕ), ℓ ≤ n → ρ (F (RootDatum.rootLattice C) k ζ i n) v = 0) :
    ∃ T : Submodule k V, v ∈ T ∧
      (∀ i (n : ℕ), ∀ w ∈ T, ρ (F (RootDatum.rootLattice C) k ζ i n) w ∈ T) ∧
      ∀ N : Submodule k V, v ∈ N →
        (∀ i, ∀ w ∈ N, ρ (F (RootDatum.rootLattice C) k ζ i 1) w ∈ N) → T ≤ N := by
  classical
  set T := Submodule.span k (Set.range fun L : List I =>
    L.foldr (fun i w => ρ (F (RootDatum.rootLattice C) k ζ i 1) w) v) with hT
  have hvT : v ∈ T := Submodule.subset_span ⟨[], rfl⟩
  have hT1 : ∀ i, ∀ w ∈ T, ρ (F (RootDatum.rootLattice C) k ζ i 1) w ∈ T := by
    intro i w hw
    refine (Submodule.span_le (p := T.comap (ρ (F (RootDatum.rootLattice C) k ζ i 1)))).2 ?_ hw
    rintro _ ⟨L, rfl⟩
    exact Submodule.subset_span ⟨i :: L, rfl⟩
  have hstab : ∀ (n : ℕ) (i : I), ∀ w ∈ T, ρ (F (RootDatum.rootLattice C) k ζ i n) w ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro i w hw
      rcases Nat.lt_or_ge n ℓ with hnl | hnl
      · exact F_apply_mem_of_F_one_mem (hT1 i)
          (qFactorial_ne_zero_of_isPrimitiveRoot _ hodd (hprim i) hnl) hw
      refine (Submodule.span_le (p := T.comap (ρ (F (RootDatum.rootLattice C) k ζ i n)))).2 ?_ hw
      rintro _ ⟨L, rfl⟩
      change ρ (F (RootDatum.rootLattice C) k ζ i n) _ ∈ T
      induction L with
      | nil =>
        change ρ (F (RootDatum.rootLattice C) k ζ i n) v ∈ T
        rw [h0 i n hnl]
        exact T.zero_mem
      | cons j L ihL =>
        set u := L.foldr (fun i w => ρ (F (RootDatum.rootLattice C) k ζ i 1) w) v
        have huT : u ∈ T := Submodule.subset_span ⟨L, rfl⟩
        change ρ (F (RootDatum.rootLattice C) k ζ i n)
          (ρ (F (RootDatum.rootLattice C) k ζ j 1) u) ∈ T
        rw [← Module.End.mul_apply, ← map_mul]
        by_cases hji : i = j
        · subst hji
          rw [show F (RootDatum.rootLattice C) k ζ i n * F (RootDatum.rootLattice C) k ζ i 1 =
              F (RootDatum.rootLattice C) k ζ i 1 * F (RootDatum.rootLattice C) k ζ i n by
            rw [F_mul_F, F_mul_F, Nat.add_comm 1, ← qBinomial_symm _ (Nat.le_add_right n 1),
              Nat.add_sub_cancel_left], map_mul, Module.End.mul_apply]
          exact hT1 i _ ihL
        · have h := congrArg (fun a => ρ a u)
            (sum_higherSerre_F (RootDatum.rootLattice C) k ζ hji ((hS i j hji).trans hnl))
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_zero,
            LinearMap.zero_apply] at h
          rw [Finset.sum_range_succ, Nat.sub_self, F_zero, mul_one] at h
          set c := ((-1 : k) ^ n * (((ζ ^ C.d i) ^ ((n : ℤ) * ((C.serreExp i j : ℤ) - n)) : kˣ) :
            k))
          have hc : c ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Units.ne_zero _)
          refine (T.smul_mem_iff hc).1 ?_
          rw [eq_neg_of_add_eq_zero_right h]
          refine T.neg_mem (T.sum_mem fun r hr => T.smul_mem _ ?_)
          rw [Finset.mem_range] at hr
          rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
          refine ihn r hr i _ (hT1 j _ ?_)
          rcases Nat.eq_zero_or_pos r with rfl | hr0
          · rw [Nat.sub_zero]
            exact ihL
          · exact ihn (n - r) (by omega) i u huT
  refine ⟨T, hvT, fun i n => hstab n i, fun N hvN hN => Submodule.span_le.2 ?_⟩
  rintro _ ⟨L, rfl⟩
  induction L with
  | nil => exact hvN
  | cons i L ih => exact hN i _ ih

variable (hC : C.IsFiniteType) [Module.Finite k V] (hirr : Hopf.IsIrreducibleRep ρ)
  (hv : v ∈ weightSpace ρ x) (hv0 : v ≠ 0)
  (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) k ζ i r) v = 0)
include hC hirr hv hv0 hE

omit [Fintype I] [Algebra ℚ k] hC hirr hv0 in
/-- Above the coordinate `x i` the divided powers of `F_i` kill the highest vector. -/
theorem F_apply_eq_zero_of_lt_of_highest (i : I) {r : ℕ} (hr : x i < r) :
    ρ (F (RootDatum.rootLattice C) k ζ i r) v = 0 := by
  refine F_apply_eq_zero_of_highestWeight hv i (hE i) ?_ hr
  have hinj : Function.Injective (fun (s : ℕ) (l : I) => x l - C.cartan l i * (s : ℤ)) := by
    intro s s' h
    have hi := congrFun h i
    simp only [C.cartan_diag] at hi
    omega
  obtain ⟨S, hS⟩ := ((finite_setOf_weightSpace_ne_bot ρ).preimage hinj.injOn).bddAbove
  refine ⟨S + 1, fun s hs => ?_⟩
  by_contra hcon
  have := hS ((Submodule.ne_bot_iff _).2 ⟨_, F_apply_mem_weightSpace_sub hv i s, hcon⟩ :
    s ∈ (fun (s : ℕ) (l : I) => x l - C.cartan l i * (s : ℤ)) ⁻¹'
      {z | weightSpace ρ z ≠ ⊥})
  omega

/-- Below the highest weight, a step `x - n α_i` carries only the multiples of `F_i ^ n v`,
once the `F_i` generate. -/
theorem weightSpace_sub_nsmul_le
    (hgen : ∀ N : Submodule k V, v ∈ N →
      (∀ i, ∀ w ∈ N, ρ (F (RootDatum.rootLattice C) k ζ i 1) w ∈ N) → N = ⊤) (i : I) (n : ℕ) :
    weightSpace ρ (x - (n : ℤ) • C.simpleRoot i) ≤
      Submodule.span k {ρ (F (RootDatum.rootLattice C) k ζ i 1 ^ n) v} := by
  classical
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul, sub_zero, pow_zero, map_one, Module.End.one_apply,
      weightSpace_eq_span_of_irreducible hC hirr hv hv0 hE]
  | succ n ih =>
    set yn : I → ℤ := x - ((n + 1 : ℕ) : ℤ) • C.simpleRoot i with hyn
    set u := ρ (F (RootDatum.rootLattice C) k ζ i 1 ^ (n + 1)) v with hu
    have hne : x ≠ yn := fun h => by
      have := congrFun h i
      simp only [hyn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CartanDatum.simpleRoot,
        C.cartan_diag] at this
      omega
    have huw : u ∈ weightSpace ρ yn := by
      have : ∀ m : ℕ, ρ (F (RootDatum.rootLattice C) k ζ i 1 ^ m) v ∈
          weightSpace ρ (x - (m : ℤ) • C.simpleRoot i) := by
        intro m
        induction m with
        | zero => simpa using hv
        | succ m ihm =>
          rw [pow_succ', map_mul, Module.End.mul_apply]
          convert F_apply_mem_weightSpace_sub ihm i 1 using 2
          funext l
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CartanDatum.simpleRoot]
          push_cast
          ring
      exact this (n + 1)
    let L := ⨆ z : {z : I → ℤ // z ≠ yn}, weightSpace ρ z
    have hstab : ∀ j, ∀ w ∈ L ⊔ Submodule.span k {u},
        ρ (F (RootDatum.rootLattice C) k ζ j 1) w ∈ L ⊔ Submodule.span k {u} := by
      intro j w hw
      rw [Submodule.mem_sup] at hw
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      rw [map_add]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.iSup_induction _ (motive := fun a =>
          ρ (F (RootDatum.rootLattice C) k ζ j 1) a ∈ L ⊔ Submodule.span k {u}) ha ?_ ?_ ?_
        · rintro ⟨z, hz⟩ c hc
          have hm := F_apply_mem_weightSpace_sub hc j 1
          by_cases hzy : (fun l => z l - C.cartan l j * ((1 : ℕ) : ℤ)) = yn
          · by_cases hji : j = i
            · subst hji
              have hzn : z = x - (n : ℤ) • C.simpleRoot j := by
                funext l
                have := congrFun hzy l
                simp only [hyn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  CartanDatum.simpleRoot] at this ⊢
                push_cast at this
                linarith
              subst hzn
              obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (ih hc)
              refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨a, ?_⟩)
              rw [map_smul, hu, pow_succ', map_mul, Module.End.mul_apply]
            · by_cases hc0 : c = 0
              · rw [hc0, map_zero]
                exact Submodule.zero_mem _
              exfalso
              obtain ⟨β, hβ, hβeq⟩ := C.mem_closure_range_simpleRoot_iff.1
                (sub_mem_closure_of_irreducible hC hirr hv hv0 hE
                  ((Submodule.ne_bot_iff _).2 ⟨c, hc, hc0⟩))
              have heq : C.toWeight β =
                  C.toWeight (((n + 1 : ℕ) : ℤ) • Pi.single i 1 - Pi.single j 1) := by
                rw [CartanDatum.toWeight_sub, CartanDatum.toWeight_smul,
                  CartanDatum.toWeight_single, CartanDatum.toWeight_single, ← hβeq]
                funext l
                have := congrFun hzy l
                simp only [hyn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  CartanDatum.simpleRoot] at this ⊢
                push_cast at this ⊢
                linarith
              have h0 := C.eq_zero_of_toWeight_eq_zero hC
                (β := β - (((n + 1 : ℕ) : ℤ) • Pi.single i 1 - Pi.single j 1))
                (by rw [CartanDatum.toWeight_sub, heq, sub_self])
              have hj := congrFun h0 j
              have := hβ j
              simp [hji] at hj
              simp only [Pi.zero_apply] at this
              omega
          · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨_, hzy⟩ hm)
        · rw [map_zero]
          exact Submodule.zero_mem _
        · intro a b ha hb
          rw [map_add]
          exact Submodule.add_mem _ ha hb
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
        rw [map_smul]
        refine Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨_, ?_⟩
          (F_apply_mem_weightSpace_sub huw j 1)))
        intro h
        have := congrFun h j
        simp only [C.cartan_diag] at this
        omega
    intro w hw
    have htop := hgen _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨x, hne⟩ hv)) hstab
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (htop ▸ Submodule.mem_top : w ∈ L ⊔ Submodule.span k {u})
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    have ha' : a ∈ weightSpace ρ yn := by
      rw [show a = w - c • u by rw [← hab, add_sub_cancel_right]]
      exact Submodule.sub_mem _ hw (Submodule.smul_mem _ _ huw)
    have hd : Disjoint (weightSpace ρ yn) L := by
      have h := iSupIndep_weightSpace ρ yn
      rwa [iSup_subtype'] at h
    rw [← hab, Submodule.disjoint_def.1 hd a ha' ha, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

variable (hl : 1 < ℓ) (hodd : Odd ℓ) (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ)
  (hS : ∀ i j, i ≠ j → C.serreExp i j ≤ ℓ) (hx : ∀ i, x i < ℓ)
include hl hodd hprim hS hx

omit hl in
/-- For a restricted highest weight the `F_i` generate the space from the highest vector. -/
theorem eq_top_of_F_one_mem_of_restricted (N : Submodule k V) (hvN : v ∈ N)
    (hN : ∀ i, ∀ w ∈ N, ρ (F (RootDatum.rootLattice C) k ζ i 1) w ∈ N) : N = ⊤ := by
  obtain ⟨T, hvT, hstab, hT⟩ := exists_F_apply_mem_of_order_le hodd hprim hS fun i n hn =>
    F_apply_eq_zero_of_lt_of_highest hv hE i (lt_of_lt_of_le (hx i) (Int.ofNat_le.2 hn))
  obtain ⟨-, f, hf, hfs, hfv⟩ := exists_surjective_weylModule_of_irreducible hC hirr hv hv0 hE
  refine eq_top_iff.2 fun w _ => hT N hvN hN ?_
  obtain ⟨z, rfl⟩ := hfs w
  have htop : T.comap f = ⊤ := by
    refine WeylModule.eq_top_of_forall_F_apply_mem C ζ x (by rwa [Submodule.mem_comap, hfv])
      fun i r z hz => ?_
    rw [Submodule.mem_comap, hf.apply]
    exact hstab i r _ hz
  exact Submodule.mem_comap.1 (htop ▸ Submodule.mem_top (x := z))

omit hl in
/-- For a restricted highest weight the weight space of `x - ℓ α_i` is zero. -/
theorem weightSpace_sub_order_eq_bot (i : I) :
    weightSpace ρ (x - (ℓ : ℤ) • C.simpleRoot i) = ⊥ := by
  refine le_antisymm ((weightSpace_sub_nsmul_le hC hirr hv hv0 hE
    (eq_top_of_F_one_mem_of_restricted hC hirr hv hv0 hE hodd hprim hS hx) i ℓ).trans ?_) bot_le
  rw [F_one_pow, map_smul, LinearMap.smul_apply,
    F_apply_eq_zero_of_lt_of_highest hv hE i (hx i), smul_zero,
    Submodule.span_zero_singleton]

omit [Fintype I] [Module.Finite k V] hC hirr hv hv0 hE hS hx in
/-- A vector killed by the `E_i` and the `E_i^(ℓ)` is killed by every `E_i^(n)`, `n ≠ 0`. -/
theorem E_apply_eq_zero_of_one_of_order {w : V} {i : I}
    (h1 : ρ (E (RootDatum.rootLattice C) k ζ i 1) w = 0)
    (hlw : ρ (E (RootDatum.rootLattice C) k ζ i ℓ) w = 0) (n : ℕ) (hn : n ≠ 0) :
    ρ (E (RootDatum.rootLattice C) k ζ i n) w = 0 := by
  have : CharZero k := Algebra.charZero_of_charZero ℚ k
  rcases Nat.lt_or_ge n ℓ with hnl | hnl
  · have h := congrArg (fun a => ρ a w) (E_one_pow (RootDatum.rootLattice C) k ζ i n)
    simp only [map_smul, LinearMap.smul_apply] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, map_mul, Module.End.mul_apply, h1, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left
      (qFactorial_ne_zero_of_isPrimitiveRoot _ hodd (hprim i) hnl)
  · have h := congrArg (fun a => ρ a w) (E_mul_E (RootDatum.rootLattice C) k ζ i (n - ℓ) ℓ)
    simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hlw, map_zero,
      Nat.sub_add_cancel hnl] at h
    refine (smul_eq_zero.1 h.symm).resolve_left ?_
    rw [← qBinomial_symm _ (Nat.sub_le n ℓ), Nat.sub_sub_self hnl, ← Nat.div_add_mod n ℓ,
      qBinomial_mul_order_add (hprim i) hl hodd _ (Nat.mod_lt _ (by omega))]
    exact Nat.cast_ne_zero.2 (Nat.div_pos hnl (by omega)).ne'

/-- For a restricted highest weight, the vectors killed by all `E_i` are the multiples of the
highest vector. -/
theorem mem_span_of_E_one_apply_eq_zero {w : V}
    (hw : ∀ i, ρ (E (RootDatum.rootLattice C) k ζ i 1) w = 0) : w ∈ Submodule.span k {v} := by
  classical
  let N : Submodule k V := ⨅ i, LinearMap.ker (ρ (E (RootDatum.rootLattice C) k ζ i 1))
  have hmemN : ∀ u, u ∈ N ↔ ∀ i, ρ (E (RootDatum.rootLattice C) k ζ i 1) u = 0 := fun u => by
    simp [N, Submodule.mem_iInf]
  have hwt : ∀ (n : ℕ) (y β : I → ℤ), 0 ≤ β → x - y = C.toWeight β → ∑ l, β l ≤ (n : ℤ) →
      ∀ u ∈ weightSpace ρ y, u ∈ N → u ≠ 0 → y = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y β hβ hyβ hsum u hu huN hu0
      by_cases hall : ∀ i, ρ (E (RootDatum.rootLattice C) k ζ i ℓ) u = 0
      · exact eq_of_highest_of_irreducible hC hirr hv hv0 hE hu hu0 fun i r hr =>
          E_apply_eq_zero_of_one_of_order hl hodd hprim ((hmemN u).1 huN i) (hall i) r hr
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hwi := E_apply_mem_weightSpace_add hu i ℓ
      have hNi : ρ (E (RootDatum.rootLattice C) k ζ i ℓ) u ∈ N := by
        refine (hmemN _).2 fun j => ?_
        by_cases hji : i = j
        · subst hji
          rw [← Module.End.mul_apply, ← map_mul,
            show E (RootDatum.rootLattice C) k ζ i 1 * E (RootDatum.rootLattice C) k ζ i ℓ =
              E (RootDatum.rootLattice C) k ζ i ℓ * E (RootDatum.rootLattice C) k ζ i 1 by
            rw [E_mul_E, E_mul_E, Nat.add_comm 1, ← qBinomial_symm _ (Nat.le_add_right ℓ 1),
              Nat.add_sub_cancel_left], map_mul, Module.End.mul_apply, (hmemN u).1 huN, map_zero]
        · have h := congrArg (fun a => ρ a u)
            (sum_higherSerre_E (RootDatum.rootLattice C) k ζ hji (hS i j hji))
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
            Module.End.mul_apply, map_zero, LinearMap.zero_apply] at h
          rw [Finset.sum_eq_single 0] at h
          · simpa [E_zero] using h
          · intro r hr hr0
            rw [Finset.mem_range] at hr
            by_cases hrl : r = ℓ
            · rw [hrl, Nat.sub_self, E_zero, map_one, Module.End.one_apply, (hmemN u).1 huN,
                map_zero, smul_zero]
            · have hlt : ℓ - r < ℓ := by omega
              have h' := congrArg (fun a => ρ a u)
                (E_one_pow (RootDatum.rootLattice C) k ζ i (ℓ - r))
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show ℓ - r ≠ 0 by omega)
              rw [hm] at h'
              simp only [pow_succ, map_mul, map_smul, Module.End.mul_apply, (hmemN u).1 huN,
                map_zero, LinearMap.smul_apply] at h'
              rw [hm, (smul_eq_zero.1 h'.symm).resolve_left
                (qFactorial_ne_zero_of_isPrimitiveRoot _ hodd (hprim i) (hm ▸ hlt)), map_zero,
                map_zero, smul_zero]
          · exact fun h' => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h'
      obtain ⟨γ, hγ, hγeq⟩ := C.mem_closure_range_simpleRoot_iff.1
        (sub_mem_closure_of_irreducible hC hirr hv hv0 hE
          ((Submodule.ne_bot_iff _).2 ⟨_, hwi, hi⟩))
      have hrel : γ = β - (ℓ : ℤ) • Pi.single i 1 := by
        refine sub_eq_zero.1 (C.eq_zero_of_toWeight_eq_zero hC ?_)
        rw [CartanDatum.toWeight_sub, CartanDatum.toWeight_sub, CartanDatum.toWeight_smul,
          CartanDatum.toWeight_single, ← hγeq, ← hyβ]
        funext l
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CartanDatum.simpleRoot,
          Pi.zero_apply]
        ring
      have hsum' : ∑ l, γ l = (∑ l, β l) - ℓ := by
        rw [hrel]
        simp [Finset.sum_sub_distrib, Pi.single_apply]
      have hγ0 : 0 ≤ ∑ l, γ l := Finset.sum_nonneg fun l _ => hγ l
      have hy' := ih (n - ℓ) (by omega) _ γ hγ hγeq (by omega) _ hwi hNi hi
      refine absurd ?_ hu0
      have hy : y = x - (ℓ : ℤ) • C.simpleRoot i := by
        funext l
        have := congrFun hy' l
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CartanDatum.simpleRoot]
        linarith
      rw [hy, weightSpace_sub_order_eq_bot hC hirr hv hv0 hE hodd hprim hS hx i,
        Submodule.mem_bot] at hu
      exact hu
  obtain ⟨-, f, hf, hfs, -⟩ := exists_surjective_weylModule_of_irreducible hC hirr hv hv0 hE
  have htype : IsTypeOne ρ := IsTypeOne.of_surjective hf hfs (WeylModule.isTypeOne C k ζ x)
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (htype ▸ Submodule.mem_top : w ∈ ⨆ z, weightSpace ρ z)
  have hsum' : ∑ z ∈ c.support, c z = w := hsum
  have hNcartan : ∀ j, ∀ u ∈ N, cartanOperator ρ j u ∈ N := by
    rintro (l | ⟨l, t⟩) u hu <;> refine (hmemN _).2 fun i => ?_
    · change ρ _ (ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root l)) u) = 0
      have h := congrArg (fun a => ρ a u)
        (K_mul_E (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root l) i 1)
      simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, (hmemN u).1 hu i,
        map_zero] at h
      exact (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (Units.ne_zero _))
    · change ρ _ (ρ (kBinomial (RootDatum.rootLattice C) k ζ l 0 t) u) = 0
      have h := kBinomial_mul_E_of (RootDatum.rootLattice C) k ζ l i (-C.cartan l i) t 1
      rw [show -C.cartan l i + C.cartan l i * ((1 : ℕ) : ℤ) = 0 by push_cast; ring] at h
      rw [← Module.End.mul_apply, ← map_mul, ← h, map_mul, Module.End.mul_apply,
        (hmemN u).1 hu i, map_zero]
  have hcN := mem_of_sum_weightSpace_mem ρ N hNcartan c.support c (fun z _ => hc z)
    (hsum'.symm ▸ (hmemN w).2 hw)
  rw [← hsum']
  refine Submodule.sum_mem _ fun z hz => ?_
  have hz0 : c z ≠ 0 := Finsupp.mem_support_iff.1 hz
  obtain ⟨β, hβ, hβeq⟩ := C.mem_closure_range_simpleRoot_iff.1
    (sub_mem_closure_of_irreducible hC hirr hv hv0 hE
      ((Submodule.ne_bot_iff _).2 ⟨_, hc z, hz0⟩))
  have hzx := hwt (∑ l, β l).toNat z β hβ hβeq (Int.self_le_toNat _) _ (hc z) (hcN z hz) hz0
  exact (weightSpace_eq_span_of_irreducible hC hirr hv hv0 hE) ▸ hzx ▸ hc z

end QuantumGroup.RestrictedUq

end
