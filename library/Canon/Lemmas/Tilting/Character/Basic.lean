/-
The formal character of a representation of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# Formal characters of representations of the restricted quantum group

The formal character of a representation of the restricted quantum group at a unit `ζ` of a
field is the element of the group ring of the weight lattice that records the dimensions of
the weight spaces.

* `QuantumGroup.RestrictedUq.character ρ`: the formal character of `ρ`.
* `QuantumGroup.RestrictedUq.coeff_character`: its coefficients are the dimensions of the
  weight spaces, for a finite-dimensional representation.
* `QuantumGroup.RestrictedUq.finrank_weightSpace_of_basis`,
  `QuantumGroup.RestrictedUq.character_eq_sum_of_basis`: in a finite basis of weight vectors
  the dimension of a weight space is the number of basis vectors of that weight, and the formal
  character is the sum of the exponentials of the weights of the basis vectors.
* `QuantumGroup.RestrictedUq.character_eq_of_isRepHom`: isomorphic representations have the
  same formal character.
* `QuantumGroup.RestrictedUq.character_prodRep`: the formal character of a direct sum is the
  sum of the formal characters.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- The formal character of a representation of the restricted quantum group: the element of
the group ring of the weight lattice whose coefficient at a weight is the dimension of the
weight space.  It is meant for finite-dimensional representations, which have finitely many
weights (`coeff_character`). -/
noncomputable def character
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) :
    AddMonoidAlgebra ℤ (I → ℤ) :=
  ∑ᶠ μ : I → ℤ, AddMonoidAlgebra.single μ (Module.finrank k (weightSpace ρ μ) : ℤ)

variable (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')

/-- The coefficients of the formal character of a finite-dimensional representation are the
dimensions of its weight spaces. -/
theorem coeff_character [Module.Finite k V] (μ : I → ℤ) :
    (character ρ).coeff μ = Module.finrank k (weightSpace ρ μ) := by
  classical
  have h1 := finite_setOf_weightSpace_ne_bot ρ
  have hsub : (Function.support fun x : I → ℤ =>
      AddMonoidAlgebra.single x (Module.finrank k (weightSpace ρ x) : ℤ)) ⊆
      ↑h1.toFinset := by
    intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro hb
    apply hx
    show AddMonoidAlgebra.single x _ = 0
    rw [hb, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]
  rw [character, finsum_eq_sum_of_support_subset _ hsub, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    rw [h, finrank_bot, Nat.cast_zero]

/-- In a basis of weight vectors the `K_i` and the binomial elements act diagonally: the
coordinate of the image of `v` at a basis vector of weight `wt i` is the eigenvalue of the
weight `wt i` times the coordinate of `v`. -/
theorem repr_cartanOperator_of_mem_weightSpace {ι : Type*} (b : Module.Basis ι k V)
    (wt : ι → I → ℤ) (hb : ∀ i, b i ∈ weightSpace ρ (wt i)) (j : I ⊕ I × ℕ) (v : V) (i : ι) :
    b.repr (cartanOperator ρ j v) i = cartanCharacter C ζ (wt i) j * b.repr v i := by
  classical
  have h : (b.coord i) ∘ₗ (cartanOperator ρ j) = cartanCharacter C ζ (wt i) j • b.coord i := by
    refine b.ext fun i' => ?_
    rw [LinearMap.comp_apply, (mem_weightSpace_iff_cartanOperator ρ (wt i') (b i')).1 (hb i') j,
      map_smul, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with hi
    · rw [hi]
    · rw [smul_zero, smul_zero]
  have h2 := LinearMap.congr_fun h v
  rw [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    Module.Basis.coord_apply, smul_eq_mul] at h2
  exact h2

/-- A vector of weight `c` has zero coordinates, in a basis of weight vectors, at the basis
vectors of the other weights. -/
theorem repr_eq_zero_of_mem_weightSpace {ι : Type*} (b : Module.Basis ι k V) (wt : ι → I → ℤ)
    (hb : ∀ i, b i ∈ weightSpace ρ (wt i)) {c : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ c)
    {i : ι} (hi : wt i ≠ c) : b.repr v i = 0 := by
  obtain ⟨j, hj⟩ := cartanCharacter_separated C ζ hi
  have h1 := repr_cartanOperator_of_mem_weightSpace ρ b wt hb j v i
  rw [(mem_weightSpace_iff_cartanOperator ρ c v).1 hv j, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at h1
  have h2 : (cartanCharacter C ζ (wt i) j - cartanCharacter C ζ c j) * b.repr v i = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hj)

/-- The dimension of a weight space of a representation with a finite basis of weight vectors
is the number of basis vectors of that weight. -/
theorem finrank_weightSpace_of_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (wt : ι → I → ℤ) (hb : ∀ i, b i ∈ weightSpace ρ (wt i)) (c : I → ℤ) :
    Module.finrank k (weightSpace ρ c) = Nat.card {i // wt i = c} := by
  classical
  have hspan : weightSpace ρ c =
      Submodule.span k (Set.range fun i : {i // wt i = c} => b i) := by
    refine le_antisymm (fun v hv => ?_) ?_
    · rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : wt i = c
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [repr_eq_zero_of_mem_weightSpace ρ b wt hb hv hi, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact hi ▸ hb i
  have hli : LinearIndependent k fun i : {i // wt i = c} => b i :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [hspan, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- A finite basis of weight vectors computes the formal character: it is the sum of the
exponentials of the weights of the basis vectors. -/
theorem character_eq_sum_of_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (wt : ι → I → ℤ) (hb : ∀ j, b j ∈ weightSpace ρ (wt j)) :
    character ρ = ∑ j, AddMonoidAlgebra.single (wt j) (1 : ℤ) := by
  classical
  have : Module.Finite k V := Module.Finite.of_basis b
  apply AddMonoidAlgebra.coeff_injective
  ext c
  rw [coeff_character, finrank_weightSpace_of_basis ρ b wt hb, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {ρ σ} in
/-- Isomorphic representations have the same formal character. -/
theorem character_eq_of_isRepHom (e : V ≃ₗ[k] V')
    (he : Hopf.IsRepHom ρ σ (e : V →ₗ[k] V')) : character ρ = character σ := by
  have h : ∀ μ, (weightSpace ρ μ).map (e : V →ₗ[k] V') = weightSpace σ μ := fun μ =>
    le_antisymm (map_weightSpace_le he μ) fun w hw =>
      ⟨e.symm w, map_weightSpace_le he.symm μ ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  unfold character
  congr 1
  funext μ
  rw [← h μ, LinearEquiv.finrank_map_eq]

/-- The weight spaces of a direct sum are the products of the weight spaces. -/
theorem weightSpace_prodRep (μ : I → ℤ) :
    weightSpace (Hopf.prodRep ρ σ) μ = (weightSpace ρ μ).prod (weightSpace σ μ) := by
  ext ⟨v, w⟩
  rw [Submodule.mem_prod]
  constructor
  · intro h
    exact ⟨fun i => ⟨congrArg Prod.fst (h i).1, fun t => congrArg Prod.fst ((h i).2 t)⟩,
      fun i => ⟨congrArg Prod.snd (h i).1, fun t => congrArg Prod.snd ((h i).2 t)⟩⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨Prod.ext (h1 i).1 (h2 i).1, fun t => Prod.ext ((h1 i).2 t) ((h2 i).2 t)⟩

/-- The formal character of a direct sum is the sum of the formal characters. -/
theorem character_prodRep [Module.Finite k V] [Module.Finite k V'] :
    character (Hopf.prodRep ρ σ) = character ρ + character σ := by
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  let e : ↥((weightSpace ρ μ).prod (weightSpace σ μ)) ≃ₗ[k]
      weightSpace ρ μ × weightSpace σ μ :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_character, coeff_character,
    coeff_character, weightSpace_prodRep, e.finrank_eq, Module.finrank_prod, Nat.cast_add]

end QuantumGroup.RestrictedUq
