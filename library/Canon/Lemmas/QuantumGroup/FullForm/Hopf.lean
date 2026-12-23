/-
The full integral form of a quantum group is stable under the Hopf structure maps.
-/
import Canon.QuantumGroup.FullForm
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# The full integral form and the Hopf structure maps

The coproduct of `[K_μ; 0 choose n]` is given by Vandermonde's identity, its antipode is
`[K_(-μ); 0 choose n]` and its counit is `0` for `n > 0`.  So the full integral form
`Uq.fullFormOver` satisfies the hypotheses of `Subalgebra.hopfAlgebraOfFractionRing`.
-/

open scoped TensorProduct

namespace Subalgebra

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [Ring H] [Algebra K H] [Algebra A H]
  [IsScalarTower A K H]

/-- The map from the tensor square of a subalgebra to that of the algebra factors through the
tensor square of a larger subalgebra. -/
theorem tensorVal_map_inclusion {S T : Subalgebra A H} (h : S ≤ T) (w : S ⊗[A] S) :
    T.tensorVal (K := K) (Algebra.TensorProduct.map (inclusion h) (inclusion h) w) =
      S.tensorVal (K := K) w := by
  have : (T.tensorVal (K := K)).comp (Algebra.TensorProduct.map (inclusion h) (inclusion h)) =
      S.tensorVal (K := K) := Algebra.TensorProduct.ext' fun _ _ => rfl
  exact congrArg (fun g => g w) this

section Inclusion

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Ring H]
  [HopfAlgebra K H] [Algebra A H] [IsScalarTower A K H] {S T : Subalgebra A H} (h : S ≤ T)
  [Module.Flat A S] [Module.Flat A T]
  (hΔ : ∀ x : S, Coalgebra.comul (R := K) (x : H) ∈ (S.tensorVal (K := K)).range)
  (hε : ∀ x : S, Coalgebra.counit (R := K) (x : H) ∈ (algebraMap A K).range)
  (hS : ∀ x : S, HopfAlgebra.antipode K (x : H) ∈ S)
  (hΔ' : ∀ x : T, Coalgebra.comul (R := K) (x : H) ∈ (T.tensorVal (K := K)).range)
  (hε' : ∀ x : T, Coalgebra.counit (R := K) (x : H) ∈ (algebraMap A K).range)
  (hT : ∀ x : T, HopfAlgebra.antipode K (x : H) ∈ T)

/-- The inclusion of a subalgebra in a larger one commutes with the restricted counits. -/
theorem counit_comp_inclusion :
    letI := S.hopfAlgebraOfFractionRing (K := K) hΔ hε hS
    letI := T.hopfAlgebraOfFractionRing (K := K) hΔ' hε' hT
    (Bialgebra.counitAlgHom A T).comp (inclusion h) = Bialgebra.counitAlgHom A S :=
  AlgHom.ext fun x => IsFractionRing.injective A K
    ((T.algebraMap_counitOfFractionRing hε' (inclusion h x)).trans
      (S.algebraMap_counitOfFractionRing hε x).symm)

/-- The inclusion of a subalgebra in a larger one commutes with the restricted coproducts. -/
theorem map_inclusion_comp_comul :
    letI := S.hopfAlgebraOfFractionRing (K := K) hΔ hε hS
    letI := T.hopfAlgebraOfFractionRing (K := K) hΔ' hε' hT
    (Algebra.TensorProduct.map (inclusion h) (inclusion h)).comp (Bialgebra.comulAlgHom A S) =
      (Bialgebra.comulAlgHom A T).comp (inclusion h) :=
  AlgHom.ext fun x => T.tensorVal_injective (K := K)
    ((tensorVal_map_inclusion h _).trans ((S.tensorVal_comulOfFractionRing hΔ x).trans
      (T.tensorVal_comulOfFractionRing hΔ' (inclusion h x)).symm))

end Inclusion

end Subalgebra

namespace HopfAlgebra

variable {R A B : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] [Ring B] [Algebra R B]
  (e : A ≃ₐ[R] B)

/-- The inverse of an isomorphism along which a Hopf algebra structure is carried over, as a map of
bialgebras. -/
noncomputable def bialgHomOfAlgEquiv :
    letI := ofAlgEquiv e
    B →ₐc[R] A :=
  letI := ofAlgEquiv e
  BialgHom.ofAlgHom e.symm.toAlgHom
    (AlgHom.ext fun b => by
      obtain ⟨a, rfl⟩ := e.surjective b
      refine Eq.trans ?_ (counit_ofAlgEquiv e a).symm
      exact congrArg _ (e.symm_apply_apply a))
    (AlgHom.ext fun b => by
      obtain ⟨a, rfl⟩ := e.surjective b
      have h : ∀ t : A ⊗[R] A, Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
          (TensorProduct.map e.toLinearMap e.toLinearMap t) = t := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => exact congrArg₂ (· ⊗ₜ ·) (e.symm_apply_apply x) (e.symm_apply_apply y)
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      exact ((congrArg _ (comul_ofAlgEquiv e a)).trans (h _)).trans
        (congrArg Coalgebra.comul (e.symm_apply_apply a).symm))

end HopfAlgebra

namespace QuantumGroup.Uq

open AddMonoidAlgebra KBinomial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {A : Type*} [CommRing A] {k : Type*} [Field k]
  [Algebra A k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The restricted integral form is contained in the full form. -/
theorem lusztigFormOver_le_fullFormOver : lusztigFormOver A q R ≤ fullFormOver A q R :=
  le_sup_left

/-- The binomial elements `[K_μ; 0 choose n]` lie in the full form. -/
theorem kBinom_mem_fullFormOver (μ : Λ) (n : ℕ) :
    kBinom q (K k q R μ) (K k q R (-μ)) 0 n ∈ fullFormOver A q R :=
  le_sup_right (a := lusztigFormOver A q R) (Algebra.subset_adjoin ⟨μ, n, rfl⟩)

/-- The coproduct of `[K_μ; 0 choose n]`. -/
theorem comul_kBinom_K (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (μ : Λ) (n : ℕ) :
    Coalgebra.comul (R := k) (kBinom q (K k q R μ) (K k q R (-μ)) 0 n) =
      ∑ j ∈ Finset.range (n + 1),
        (K k q R μ ^ j * kBinom q (K k q R μ) (K k q R (-μ)) 0 (n - j)) ⊗ₜ[k]
          (K k q R (-μ) ^ (n - j) * kBinom q (K k q R μ) (K k q R (-μ)) 0 j) := by
  change comul k q R _ = _
  rw [map_kBinom, comul_K, comul_K]
  exact kBinom_tmul_eq_sum hq _ _ (by rw [K_mul_K, K_mul_K, add_comm]) n

/-- The counit of `[K_μ; 0 choose n]` is `1` for `n = 0` and `0` otherwise. -/
theorem counit_kBinom_K (μ : Λ) (n : ℕ) :
    Coalgebra.counit (R := k) (kBinom q (K k q R μ) (K k q R (-μ)) 0 n) =
      if n = 0 then 1 else 0 := by
  change counit k q R _ = _
  rw [map_kBinom, counit_K, counit_K]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kBinom, ih, if_neg n.succ_ne_zero]
    split_ifs with h
    · rw [h, Nat.cast_zero, sub_zero, kBracket, neg_zero, sub_self, smul_zero, smul_zero, mul_zero]
    · exact zero_mul _

/-- The antipode on the images of an algebra map from the group algebra with `μ ↦ K_μ`. -/
theorem antipode_apply_of_eq_K {f : AddMonoidAlgebra k Λ →ₐ[k] Uq k q R}
    (hf : ∀ μ, f (single μ 1) = K k q R μ) (t : AddMonoidAlgebra k Λ) :
    HopfAlgebra.antipode k (f t) = f (mapDomain (fun μ => -μ) t) := by
  induction t using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, mapDomain_add, map_add]
  | single μ a =>
    have h : ∀ ν, f (single ν a) = a • K k q R ν := fun ν => by
      rw [← hf, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rw [mapDomain_single, h, h, map_smul]
    congr 1
    change (antipode k q R _).unop = _
    rw [antipode_K]
    rfl

/-- The antipode of `[K_μ; 0 choose n]` is `[K_(-μ); 0 choose n]`. -/
theorem antipode_kBinom_K (μ : Λ) (n : ℕ) :
    HopfAlgebra.antipode k (kBinom q (K k q R μ) (K k q R (-μ)) 0 n) =
      kBinom q (K k q R (-μ)) (K k q R (- -μ)) 0 n := by
  let f : AddMonoidAlgebra k Λ →ₐ[k] Uq k q R := AddMonoidAlgebra.lift k (Uq k q R) Λ
    { toFun := fun μ => K k q R μ.toAdd
      map_one' := K_zero
      map_mul' := fun μ ν => (K_mul_K μ.toAdd ν.toAdd).symm }
  have hf : ∀ μ, f (single μ 1) = K k q R μ := fun μ => by
    rw [lift_single, one_smul]
    rfl
  have h := antipode_apply_of_eq_K hf (kBinom q (single μ 1) (single (-μ) 1) 0 n)
  have e : mapDomain (fun μ => -μ) (kBinom q (single μ 1) (single (-μ) 1) 0 n) =
      (kBinom q (single (-μ) 1) (single (- -μ) 1) 0 n : AddMonoidAlgebra k Λ) := by
    have := map_kBinom (mapDomainAlgHom k k (negAddMonoidHom : Λ →+ Λ)) q
      (single μ 1) (single (-μ) 1) 0 n
    simpa [mapDomainAlgHom_apply, mapDomain_single] using this
  rw [e, map_kBinom, map_kBinom] at h
  simpa only [hf] using h

/-- **Closure of the full form under the coproduct.** -/
theorem comul_mem_range_tensorVal_fullForm (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqA : (q : k) ∈ (algebraMap A k).range) (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range)
    (x : fullFormOver A q R) :
    haveI := isScalarTower A q R
    Coalgebra.comul (R := k) (x : Uq k q R) ∈ ((fullFormOver A q R).tensorVal (K := k)).range := by
  have := isScalarTower A q R
  suffices fullFormOver A q R ≤ ((fullFormOver A q R).tensorVal (K := k)).range.comap
      ((Bialgebra.comulAlgHom k (Uq k q R)).restrictScalars A) from this x.2
  refine sup_le (fun y hy => ?_) (Algebra.adjoin_le ?_)
  · obtain ⟨w, hw⟩ := comul_mem_range_tensorVal_lusztigForm hqA hqA' ⟨y, hy⟩
    exact ⟨_, (Subalgebra.tensorVal_map_inclusion lusztigFormOver_le_fullFormOver w).trans hw⟩
  · rintro _ ⟨μ, n, rfl⟩
    have hK : ∀ μ, K k q R μ ∈ fullFormOver A q R := fun μ =>
      lusztigFormOver_le_fullFormOver (K_mem_lusztigForm μ)
    refine (Subalgebra.mem_comap _ _ _).2 ?_
    rw [AlgHom.restrictScalars_apply, Bialgebra.comulAlgHom_apply, comul_kBinom_K hq]
    exact sum_mem fun j _ => Subalgebra.tmul_mem_range_tensorVal _
      (mul_mem (pow_mem (hK μ) _) (kBinom_mem_fullFormOver μ _))
      (mul_mem (pow_mem (hK (-μ)) _) (kBinom_mem_fullFormOver μ _))

/-- **Closure of the full form under the counit.** -/
theorem counit_mem_range_fullForm (x : fullFormOver A q R) :
    Coalgebra.counit (R := k) (x : Uq k q R) ∈ (algebraMap A k).range := by
  have := isScalarTower A q R
  suffices fullFormOver A q R ≤ (Algebra.ofId A k).range.comap
      ((Bialgebra.counitAlgHom k (Uq k q R)).restrictScalars A) from this x.2
  refine sup_le (fun y hy => counit_mem_range_lusztigForm ⟨y, hy⟩) (Algebra.adjoin_le ?_)
  rintro _ ⟨μ, n, rfl⟩
  refine (Subalgebra.mem_comap _ _ _).2 ?_
  rw [AlgHom.restrictScalars_apply, Bialgebra.counitAlgHom_apply, counit_kBinom_K]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- **Closure of the full form under the antipode.** -/
theorem antipode_mem_fullForm (hqA : (q : k) ∈ (algebraMap A k).range)
    (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (x : fullFormOver A q R) :
    HopfAlgebra.antipode k (x : Uq k q R) ∈ fullFormOver A q R := by
  have := isScalarTower A q R
  have hS : fullFormOver A q R = Algebra.adjoin A ((lusztigFormOver A q R : Set (Uq k q R)) ∪
      {x | ∃ (μ : Λ) (n : ℕ), x = kBinom q (K k q R μ) (K k q R (-μ)) 0 n}) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq, fullFormOver]
  have h := Subalgebra.antipode_mem_of_adjoin (A := A) (K := k)
    (G := (lusztigFormOver A q R : Set (Uq k q R)) ∪
      {x | ∃ (μ : Λ) (n : ℕ), x = kBinom q (K k q R μ) (K k q R (-μ)) 0 n}) ?_ ⟨x, hS ▸ x.2⟩
  · exact hS.ge h
  · rw [← hS]
    rintro g (hg | ⟨μ, n, rfl⟩)
    · exact lusztigFormOver_le_fullFormOver (antipode_mem_lusztigForm hqA hqA' ⟨g, hg⟩)
    · rw [antipode_kBinom_K]
      exact kBinom_mem_fullFormOver (-μ) n

/-- The binomial elements of `K_(μ + ν)` lie in the restricted integral form if those of `K_μ` and
of `K_ν` do. -/
theorem kBinom_add_mem_lusztigForm (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {μ ν : Λ}
    (hμ : ∀ n, kBinom q (K k q R μ) (K k q R (-μ)) 0 n ∈ lusztigFormOver A q R)
    (hν : ∀ n, kBinom q (K k q R ν) (K k q R (-ν)) 0 n ∈ lusztigFormOver A q R) (n : ℕ) :
    kBinom q (K k q R (μ + ν)) (K k q R (-(μ + ν))) 0 n ∈ lusztigFormOver A q R := by
  let f : AddMonoidAlgebra k Λ →ₐ[k] Uq k q R := AddMonoidAlgebra.lift k (Uq k q R) Λ
    { toFun := fun μ => K k q R μ.toAdd
      map_one' := K_zero
      map_mul' := fun μ ν => (K_mul_K μ.toAdd ν.toAdd).symm }
  have hf : ∀ μ, f (single μ 1) = K k q R μ := fun μ => by
    rw [lift_single, one_smul]
    rfl
  have h := congrArg f (kBinom_mul_eq_sum hq (single μ 1) (single (-μ) 1) (single ν 1)
    (single (-ν) 1 : AddMonoidAlgebra k Λ) n)
  rw [single_mul_single, single_mul_single, mul_one, ← neg_add] at h
  simp only [map_sum, map_mul, map_pow, map_kBinom, hf] at h
  rw [h]
  exact sum_mem fun j _ => mul_mem (mul_mem (pow_mem (K_mem_lusztigForm μ) j) (hμ _))
    (mul_mem (pow_mem (K_mem_lusztigForm (-ν)) _) (hν j))

/-- If the simple roots with symmetrizer `1` generate the lattice of the `K_μ`, as for the simply
connected group with a simply laced root system, then the binomial elements of all the `K_μ` lie in
the restricted integral form. -/
theorem lusztigFormOver_eq_fullFormOver (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqA : (q : k) ∈ (algebraMap A k).range) (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range)
    (hR : AddSubgroup.closure {μ | ∃ i, C.d i = 1 ∧ R.root i = μ} = ⊤) :
    lusztigFormOver A q R = fullFormOver A q R := by
  refine le_antisymm lusztigFormOver_le_fullFormOver (sup_le le_rfl (Algebra.adjoin_le ?_))
  rintro _ ⟨μ, n, rfl⟩
  have hμ : μ ∈ AddSubgroup.closure {μ | ∃ i, C.d i = 1 ∧ R.root i = μ} :=
    hR.symm ▸ AddSubgroup.mem_top μ
  induction hμ using AddSubgroup.closure_induction generalizing n with
  | mem μ h =>
    obtain ⟨i, hi, rfl⟩ := h
    have h := kBinom_mem_lusztigForm q R A hqA (by rwa [← Units.val_inv_eq_inv_val]) i
      (by rwa [hi, pow_one]) 0 n
    rwa [hi, pow_one] at h
  | zero =>
    have h : ∀ n, kBinom q (1 : Uq k q R) 1 0 (n + 1) = 0 := fun n => by
      induction n with
      | zero => simp [kBinom, kBracket]
      | succ n ih => rw [kBinom, ih, zero_mul]
    rw [neg_zero, K_zero]
    rcases n with _ | n
    · exact one_mem _
    · rw [h]
      exact zero_mem _
  | add μ ν _ _ hμ hν => exact kBinom_add_mem_lusztigForm hq hμ hν n
  | neg μ _ hμ =>
    rw [← antipode_kBinom_K]
    exact antipode_mem_lusztigForm hqA hqA' ⟨_, hμ n⟩

end QuantumGroup.Uq
