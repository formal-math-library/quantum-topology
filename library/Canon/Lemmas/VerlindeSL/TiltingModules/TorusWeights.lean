/-
The weights of the comodules of `O_q(SL_n)`, for the diagonal matrices and for the quantum group.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.Links3.QuantumGroup.OqSLDiagonal
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.Tilting.WeightSeparation
import Canon.Lemmas.VerlindeSL.TiltingModules.Representation

/-!
# The weights of a comodule

Let `q` be a complex unit.  The diagonal matrices and the quantum group act on every comodule of
`O_q(SL_(n+1))`, and the weights for the two actions are the same.

* `VerlindeSL.isTypeOne_toRep`: every comodule is the sum of its weight spaces for the quantum
  group.
* `VerlindeSL.forall_act_eq_iff`: these are the weight spaces for the diagonal matrices.
-/

open QuantumGroup Bialgebra

open scoped TensorProduct

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The restriction of functions to the diagonal matrices. -/
theorem exists_restriction (q : ℂˣ) (n : ℕ) :
    ∃ τ : (OqSL ℂ q (n + 1)).1 →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ), ∀ i j, τ (OqSL.x i j) =
      if i = j then .single (CartanDatum.typeAWeight n (Pi.single i 1)) 1 else 0 := by
  have h : ∑ i, CartanDatum.typeAWeight n (Pi.single i 1) = 0 := by
    rw [← map_sum, Finset.univ_sum_single fun _ : Fin (n + 1) => (1 : ℤ)]
    ext i
    simp
  exact ⟨.ofAlgHom _ (Published3.Links.OqSLDiagonal.counit_comp q h)
    (Published3.Links.OqSLDiagonal.map_comp_comul q h), fun i j => OqSL.lift_x _ _ i j⟩

/-- The entries of a diagonal matrix have product `1`. -/
theorem prod_diagonal (t : (OqSL ℂ q (n + 1)).1 →ₐ[ℂ] ℂ)
    (ht : ∀ i j, i ≠ j → t (OqSL.x i j) = 0) : ∏ i, t (OqSL.x i i) = 1 := by
  have h := (rel_iff.1 (rel_map t fun _ _ => OqSL.rel_x)).2
  have hd : (fun i j => t (OqSL.x i j)) = fun i j => if i = j then t (OqSL.x i i) else 0 := by
    funext i j
    split_ifs with h
    · rw [h]
    · exact ht i j h
  rwa [hd, qdet_diagonal, List.prod_ofFn] at h

/-- The monomials are homogeneous for the diagonal matrices and for the quantum group. -/
theorem exists_weight {τ : (OqSL ℂ q (n + 1)).1 →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hτ : ∀ i j, τ (OqSL.x i j) =
      if i = j then .single (CartanDatum.typeAWeight n (Pi.single i 1)) 1 else 0)
    {a : (OqSL ℂ q (n + 1)).1}
    (ha : a ∈ Submonoid.closure (Set.range fun p : Fin (n + 1) × Fin (n + 1) => OqSL.x p.1 p.2)) :
    ∃ μ : Fin (n + 1) → ℤ,
      τ a = .single (CartanDatum.typeAWeight n μ) (Coalgebra.counit (R := ℂ) a) ∧
      TypeAVector.toFunctional q a ∈ RestrictedUq.weightSpace (translateRight ℂ _)
        (CartanDatum.typeAWeight n μ) ∧
      ∀ t : (OqSL ℂ q (n + 1)).1 →ₐ[ℂ] ℂ, (∀ i j, i ≠ j → t (OqSL.x i j) = 0) →
        t a = Coalgebra.counit (R := ℂ) a * ∏ i, t (OqSL.x i i) ^ μ i := by
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨⟨i, j⟩, rfl⟩ := ha
    refine ⟨Pi.single j 1, ?_, ?_, fun t ht => ?_⟩
    · rw [hτ, OqSL.coalgebra_counit_x]
      split_ifs with h
      · rw [h]
      · rw [AddMonoidAlgebra.single_zero]
    · rw [TypeAVector.toFunctional_x]
      exact TypeAVector.coord_mem_weightSpace q i j
    · rw [OqSL.coalgebra_counit_x]
      split_ifs with h
      · obtain rfl : i = j := h
        rw [one_mul, Finset.prod_eq_single i
          (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zpow_zero])
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]
      · rw [ht i j h, zero_mul]
  | one =>
    refine ⟨0, ?_, ?_, fun t _ => ?_⟩
    · rw [map_one, map_zero, Bialgebra.counit_one]
      rfl
    · simpa using TypeAVector.prod_coord_mem_weightSpace q []
    · simp
  | mul a b _ _ ha hb =>
    obtain ⟨μ, h1, h2, h3⟩ := ha
    obtain ⟨ν, h1', h2', h3'⟩ := hb
    refine ⟨μ + ν, ?_, ?_, fun t ht => ?_⟩
    · rw [map_mul, h1, h1', AddMonoidAlgebra.single_mul_single, map_add, Bialgebra.counit_mul]
    · rw [map_mul, map_add]
      exact RestrictedUq.map_weightSpace_le isRepHom_mul'_translateRight _
        ⟨_, RestrictedUq.tmul_mem_weightSpace h2 h2', rfl⟩
    · have h0 : ∀ i, t (OqSL.x i i) ≠ 0 := fun i h =>
        one_ne_zero ((prod_diagonal t ht).symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
      simp only [map_mul, h3 t ht, h3' t ht, Bialgebra.counit_mul, Pi.add_apply, zpow_add₀ (h0 _),
        Finset.prod_mul_distrib]
      ring

/-- A functional `f` that depends only on the restriction to the diagonal matrices, where it takes
the value `c χ` at the character `χ`, multiplies the vectors of weight `χ` by `c χ`. -/
theorem act_apply_eq_smul {τ : (OqSL ℂ q (n + 1)).1 →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ)}
    {f : (OqSL ℂ q (n + 1)).1 →ₗ[ℂ] ℂ} {c : (Fin n → ℤ) → ℂ}
    (hf : ∀ a ∈ Submonoid.closure
        (Set.range fun p : Fin (n + 1) × Fin (n + 1) => (OqSL.x p.1 p.2 : (OqSL ℂ q (n + 1)).1)),
      ∃ χ, τ a = .single χ (Coalgebra.counit (R := ℂ) a) ∧
        f a = Coalgebra.counit (R := ℂ) a * c χ)
    {X : FDComod ℂ (OqSL ℂ q (n + 1)).1} {χ : Fin n → ℤ} {v : X}
    (hv : τ.toCoalgHom.toLinearMap.lTensor X (X.coact v) = v ⊗ₜ .single χ 1) :
    FDComod.act f X v = c χ • v := by
  let κ : AddMonoidAlgebra ℂ (Fin n → ℤ) →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ c ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hκ : ∀ y r, κ (.single y r) = r * c y := fun y r => Finsupp.linearCombination_single ℂ r y
  have hs : Submodule.span ℂ (Submonoid.closure (Set.range fun p : Fin (n + 1) × Fin (n + 1) =>
      (OqSL.x p.1 p.2 : (OqSL ℂ q (n + 1)).1)) : Set (OqSL ℂ q (n + 1)).1) = ⊤ := by
    rw [← Algebra.adjoin_eq_span, OqSL.adjoin_range_x, Algebra.top_toSubmodule]
  have h : f = κ ∘ₗ τ.toCoalgHom.toLinearMap := by
    refine LinearMap.ext_on hs fun a ha => ?_
    obtain ⟨y, h1, h2⟩ := hf a ha
    rw [h2, ← hκ, ← h1]
    rfl
  rw [FDComod.act_apply, h, LinearMap.lTensor_comp, LinearMap.comp_apply, hv,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hκ, one_mul]

/-- A vector of weight `χ` for the diagonal matrices has this weight for the quantum group. -/
theorem mem_weightSpace_of_coact
    {τ : (OqSL ℂ q (n + 1)).1 →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hτ : ∀ i j, τ (OqSL.x i j) =
      if i = j then .single (CartanDatum.typeAWeight n (Pi.single i 1)) 1 else 0)
    {X : FDComod ℂ (OqSL ℂ q (n + 1)).1} {χ : Fin n → ℤ} {v : X}
    (hv : τ.toCoalgHom.toLinearMap.lTensor X (X.coact v) = v ⊗ₜ .single χ 1) :
    v ∈ RestrictedUq.weightSpace (C := CartanDatum.typeA n) ((toRep q n).obj X).ρ χ := by
  have key (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
      (c : (Fin n → ℤ) → ℂ) (h : ∀ y, ∀ f ∈ RestrictedUq.weightSpace (translateRight ℂ _) y,
        translateRight ℂ _ u f = c y • f) : ((toRep q n).obj X).ρ u v = c χ • v := by
    refine act_apply_eq_smul (f := TypeAVector.pairing q u) (fun a ha => ?_) hv
    obtain ⟨μ, h1, h2, -⟩ := exists_weight hτ ha
    refine ⟨_, h1, ?_⟩
    have h3 := congrArg (fun f => f 1) (h _ _ h2)
    rw [translateRight_apply, one_mul] at h3
    rw [TypeAVector.pairing_apply, h3]
    change c _ * TypeAVector.toFunctional q a 1 = _
    rw [TypeAVector.toFunctional_apply_one, mul_comm]
  refine fun i => ⟨key _ (fun y => (((q ^ (CartanDatum.typeA n).d i) ^ y i : ℂˣ) : ℂ))
    fun y f hf => (hf i).1, fun t => key _ (fun y => qBinomialInt (q ^ (CartanDatum.typeA n).d i)
      (y i) t) fun y f hf => (hf i).2 t⟩

/-- Every vector is a sum of vectors with a weight for the diagonal matrices. -/
theorem exists_finsupp_coact (τ : (OqSL ℂ q (n + 1)).1 →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ))
    (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) (v : X) :
    ∃ f : (Fin n → ℤ) →₀ X, (∀ χ, τ.toCoalgHom.toLinearMap.lTensor X (X.coact (f χ)) =
      f χ ⊗ₜ .single χ 1) ∧ ∑ χ ∈ f.support, f χ = v := by
  obtain ⟨f, hf, h⟩ :=
    FDComod.exists_finsupp_weight (BialgHom.id ℂ _) (X.restrict τ.toCoalgHom) v
  refine ⟨f, fun χ => ?_, h⟩
  exact (LinearMap.congr_fun (LinearMap.lTensor_id X _) _).symm.trans
    (FDComod.mem_weightSpace.1 (hf χ))

/-- **Every comodule of `O_q(SL_(n+1))` is a representation of type 1**: it is the sum of its weight
spaces for the quantum group. -/
theorem isTypeOne_toRep (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    RestrictedUq.IsTypeOne ((toRep q n).obj X).ρ := by
  obtain ⟨τ, hτ⟩ := exists_restriction q n
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_coact τ X v
  exact Submodule.sum_mem _ fun χ _ =>
    Submodule.mem_iSup_of_mem χ (mem_weightSpace_of_coact hτ (hf χ))

/-- For every index `i` there is a diagonal matrix on which the characters `μ` take the values
`2 ^ (μ i - μ (i + 1))`. -/
theorem exists_diagonal (q : ℂˣ) (i : Fin n) :
    ∃ t : (OqSL ℂ q (n + 1)).1 →ₐ[ℂ] ℂ, (∀ a b, a ≠ b → t (OqSL.x a b) = 0) ∧
      ∀ μ, ∏ a, t (OqSL.x a a) ^ μ a = 2 ^ CartanDatum.typeAWeight n μ i := by
  let d : Fin (n + 1) → ℂ := fun a => if a = i.castSucc then 2 else if a = i.succ then 2⁻¹ else 1
  have hd (μ : Fin (n + 1) → ℤ) : ∏ a, d a ^ μ a = 2 ^ CartanDatum.typeAWeight n μ i := by
    have hi : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
    rw [Finset.prod_eq_mul i.castSucc i.succ hi.symm
      (fun a _ ha => by simp only [d, if_neg ha.1, if_neg ha.2, one_zpow])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [d, if_true, if_neg hi]
    rw [inv_zpow', ← zpow_add₀ two_ne_zero, ← sub_eq_add_neg, CartanDatum.typeAWeight_apply]
  have h1 : (List.ofFn d).prod = 1 := by
    rw [List.prod_ofFn]
    simpa using hd 1
  refine ⟨OqSL.lift _ (rel_diagonal q d (fun _ _ => mul_comm _ _) h1), fun a b h => ?_, fun μ => ?_⟩
  · rw [OqSL.lift_x, if_neg h]
  · simp only [OqSL.lift_x, if_true, hd]

/-- A vector has weight `χ₀` for the diagonal matrices as soon as it is an eigenvector, with the
right eigenvalues, of operators that separate the weights. -/
theorem coact_eq_of_separated
    (τ : (OqSL ℂ q (n + 1)).1 →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ))
    {X : FDComod ℂ (OqSL ℂ q (n + 1)).1} {J : Type*} {T : J → Module.End ℂ X}
    {c : (Fin n → ℤ) → J → ℂ} (hc : ∀ χ ψ, χ ≠ ψ → ∃ j, c χ j ≠ c ψ j)
    (hT : ∀ χ (w : X), τ.toCoalgHom.toLinearMap.lTensor X (X.coact w) = w ⊗ₜ .single χ 1 →
      ∀ j, T j w = c χ j • w)
    {χ₀ : Fin n → ℤ} {v : X} (hv : ∀ j, T j v = c χ₀ j • v) :
    τ.toCoalgHom.toLinearMap.lTensor X (X.coact v) = v ⊗ₜ .single χ₀ 1 := by
  obtain ⟨f, hf, hfv⟩ := exists_finsupp_coact τ X v
  have h := Tilting.mem_of_sum_mem_of_separated (⊥ : Submodule ℂ X) T (by simp) c hc
    (insert χ₀ f.support) (fun χ => f χ - if χ = χ₀ then v else 0) (fun χ _ j => ?_) ?_ χ₀
    (Finset.mem_insert_self _ _)
  · rw [if_pos rfl, Submodule.mem_bot, sub_eq_zero] at h
    exact h ▸ hf χ₀
  · rw [map_sub, hT χ _ (hf χ), smul_sub]
    split_ifs with hχ
    · rw [hχ, hv]
    · rw [map_zero, smul_zero]
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self _ _),
      ← Finset.sum_subset (Finset.subset_insert _ _)
        (fun χ _ hχ => Finsupp.notMem_support_iff.1 hχ), hfv, sub_self]
    exact Submodule.zero_mem _

/-- The value of a character at a diagonal matrix of determinant `1`. -/
theorem prod_zpow_eq {s : Fin (n + 1) → ℂ} (hs : ∏ i, s i = 1) {μ ν : Fin (n + 1) → ℤ}
    (h : CartanDatum.typeAWeight n μ = CartanDatum.typeAWeight n ν) :
    ∏ i, s i ^ μ i = ∏ i, s i ^ ν i := by
  have h0 : ∀ i, s i ≠ 0 := fun i h =>
    one_ne_zero (hs.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
  have hμ : ∀ i, μ i = ν i + (μ 0 - ν 0) := fun i => by
    induction i using Fin.induction with
    | zero => ring
    | succ i ih =>
      have hi := congrFun h i
      simp only [CartanDatum.typeAWeight_apply] at hi
      omega
  rw [Finset.prod_congr rfl fun i _ => by rw [hμ i, zpow_add₀ (h0 i)], Finset.prod_mul_distrib,
    Finset.prod_zpow, hs, one_zpow, mul_one]

/-- A diagonal matrix acts on the vectors of a weight by the value of the character. -/
theorem act_eq_of_coact {τ : (OqSL ℂ q (n + 1)).1 →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hτ : ∀ i j, τ (OqSL.x i j) =
      if i = j then .single (CartanDatum.typeAWeight n (Pi.single i 1)) 1 else 0)
    {t : (OqSL ℂ q (n + 1)).1 →ₐ[ℂ] ℂ} (ht : ∀ i j, i ≠ j → t (OqSL.x i j) = 0)
    {X : FDComod ℂ (OqSL ℂ q (n + 1)).1} {μ : Fin (n + 1) → ℤ} {v : X}
    (hv : τ.toCoalgHom.toLinearMap.lTensor X (X.coact v) =
      v ⊗ₜ .single (CartanDatum.typeAWeight n μ) 1) :
    FDComod.act t.toLinearMap X v = (∏ i, t (OqSL.x i i) ^ μ i) • v := by
  choose σ hσ using fun χ => (CartanDatum.exists_typeAWeight_eq (n := n) χ)
  rw [prod_zpow_eq (prod_diagonal t ht) (hσ (CartanDatum.typeAWeight n μ)).1.symm]
  refine act_apply_eq_smul (c := fun χ => ∏ i, t (OqSL.x i i) ^ σ χ i) (fun a ha => ?_) hv
  obtain ⟨ν, h1, -, h3⟩ := exists_weight hτ ha
  exact ⟨_, h1, (h3 t ht).trans
    (congrArg _ (prod_zpow_eq (prod_diagonal t ht) (hσ (CartanDatum.typeAWeight n ν)).1.symm))⟩

/-- **The weights of a comodule of `O_q(SL_(n+1))`** for the diagonal matrices are those for the
quantum group. -/
theorem forall_act_eq_iff (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) (μ : Fin (n + 1) → ℤ) (v : X) :
    (∀ t : (OqSL ℂ q (n + 1)).1 →ₐ[ℂ] ℂ, (∀ i j, i ≠ j → t (OqSL.x i j) = 0) →
      FDComod.act t.toLinearMap X v = (∏ i, t (OqSL.x i i) ^ μ i) • v) ↔
    v ∈ RestrictedUq.weightSpace (C := CartanDatum.typeA n) ((toRep q n).obj X).ρ
      (CartanDatum.typeAWeight n μ) := by
  obtain ⟨τ, hτ⟩ := exists_restriction q n
  refine ⟨fun h => mem_weightSpace_of_coact hτ ?_, fun h t ht => act_eq_of_coact hτ ht ?_⟩
  · choose t ht h2 using exists_diagonal q (n := n)
    refine coact_eq_of_separated τ (T := fun i => FDComod.act (t i).toLinearMap X)
      (c := fun χ i => 2 ^ χ i) (fun χ ψ hne => ?_) (fun χ w hw i => ?_) fun i => ?_
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      refine ⟨i, fun h => hi (zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num) ?_)⟩
      simpa using congrArg norm h
    · obtain ⟨ν, rfl, -⟩ := CartanDatum.exists_typeAWeight_eq χ
      rw [act_eq_of_coact hτ (ht i) hw, h2]
    · rw [h _ (ht i), h2]
  · exact coact_eq_of_separated τ (T := RestrictedUq.cartanOperator ((toRep q n).obj X).ρ)
      (fun _ _ => RestrictedUq.cartanCharacter_separated _ _)
      (fun χ w hw => (RestrictedUq.mem_weightSpace_iff_cartanOperator _ _ _).1
        (mem_weightSpace_of_coact hτ hw))
      ((RestrictedUq.mem_weightSpace_iff_cartanOperator _ _ _).1 h)

end VerlindeSL
