import Canon.Lemmas.Tilting.Linkage.CentralMaximal

/-!
# The twist on vectors of maximal weight

Let `M` be a finite-dimensional representation of type 1 of the restricted quantum group at
`q = s ^ D`, of a Cartan datum of finite type, and `w` a reduced word of the longest element of
the Weyl group.  If `m` is a vector of weight `x` of `M` and no weight of `M` lies above `x`,
then the twist of `M`, the action of the inverse of the ribbon element, multiplies `m` by
`s ^ (D (x, x) + 2 D (x, ρ))`, that is, by `q ^ (x, x + 2ρ)`
(`Tilting.twist_apply_of_maximal`).

The twist is `∑ β K_{2ρ} α` for the R-matrix `R = ∑ α ⊗ β`; in a basis `b` of `M` it is the sum
over `i` of the contraction of the first factor of `(K_{2ρ} ⊗ 1) R (m ⊗ bᵢ)` against the
coordinate `bᵢ*` (`Tilting.mul'_comm_tmul_one_mul_apply`), and on `m ⊗ u` only the diagonal
factor of the R-matrix acts.
-/

universe u

namespace Tilting

open QuantumGroup TensorProduct

/-- For a two-tensor `Z = ∑ α ⊗ β` of endomorphisms of `V`, an endomorphism `G` and a basis `b`
of `V`, the endomorphism `∑ β G α` sends `m` to the sum over `i` of the contraction of the first
factor of `(G ⊗ 1) Z (m ⊗ bᵢ)` against the coordinate `bᵢ*`. -/
theorem mul'_comm_tmul_one_mul_apply {k : Type*} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (G : Module.End k V)
    (Z : Module.End k V ⊗[k] Module.End k V) (m : V) :
    LinearMap.mul' k (Module.End k V)
        (TensorProduct.comm k (Module.End k V) (Module.End k V) ((G ⊗ₜ[k] 1) * Z)) m =
      ∑ i, TensorProduct.lid k V (LinearMap.rTensor V (b.coord i ∘ₗ G)
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z (m ⊗ₜ[k] b i))) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul α β =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.comm_tmul,
      LinearMap.mul'_apply, Module.End.mul_apply, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      TensorProduct.lid_tmul]
    conv_lhs => rw [← b.sum_repr (G (α m)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Module.Basis.coord_apply]
  | add Z₁ Z₂ h₁ h₂ =>
    rw [mul_add, map_add, map_add, LinearMap.add_apply, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, LinearMap.add_apply, map_add, map_add]

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- **The twist on vectors of maximal weight.**  Let `M` be a finite-dimensional representation
of type 1 of the restricted quantum group of finite type, over a field of characteristic zero
and at every unit `s`, and `w` a reduced word of the longest element.  If `m` has weight `x` in
`M` and no weight of `M` lies above `x`, the twist of `M` multiplies `m` by
`s ^ (D (x, x) + 2 D (x, ρ))`. -/
theorem twist_apply_of_maximal (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : RestrictedUq.IsTypeOne M.ρ) {x : I → ℤ} {m : M.V}
    (hm : m ∈ RestrictedUq.weightSpace M.ρ x)
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x) :
    RestrictedUq.twist C s M.ρ w m =
      ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : kˣ) : k) • m := by
  classical
  -- the weights of `M` and a basis of weight vectors
  have hfin := RestrictedUq.finite_setOf_weightSpace_ne_bot M.ρ
  set S : Finset (I → ℤ) := hfin.toFinset with hS
  have hind : iSupIndep (fun μ : S => RestrictedUq.weightSpace M.ρ μ.1) :=
    (RestrictedUq.iSupIndep_weightSpace M.ρ).comp Subtype.val_injective
  have hsup : (⨆ μ : S, RestrictedUq.weightSpace M.ρ μ.1) = ⊤ := by
    have hM' : (⨆ μ : I → ℤ, RestrictedUq.weightSpace M.ρ μ) = ⊤ := hM
    rw [eq_top_iff, ← hM']
    refine iSup_le fun μ => ?_
    by_cases hμ : RestrictedUq.weightSpace M.ρ μ = ⊥
    · rw [hμ]
      exact bot_le
    · exact le_iSup (fun μ : S => RestrictedUq.weightSpace M.ρ μ.1)
        ⟨μ, hfin.mem_toFinset.2 hμ⟩
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  let v : ∀ μ : S, Module.Basis (Fin (Module.finrank k (RestrictedUq.weightSpace M.ρ μ.1))) k
      (RestrictedUq.weightSpace M.ρ μ.1) := fun μ => Module.finBasis k _
  let b := hint.collectedBasis v
  rw [RestrictedUq.twist, mul'_comm_tmul_one_mul_apply b]
  -- the contribution of one basis vector
  have hterm : ∀ a : (Σ μ : S, Fin (Module.finrank k (RestrictedUq.weightSpace M.ρ μ.1))),
      TensorProduct.lid k M.V (LinearMap.rTensor M.V
        (b.coord a ∘ₗ M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho))
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (RestrictedUq.rMatrix C s M.ρ M.ρ w) (m ⊗ₜ[k] b a))) =
        ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : kˣ) : k) •
          (b.coord a m • b a) := by
    intro a
    have hba : b a ∈ RestrictedUq.weightSpace M.ρ a.1.1 := hint.collectedBasis_mem v a
    have h := RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC hM hM
      hw.1 (fun r t _ _ hu' => RestrictedUq.braidConjugate_E_apply_mem_weightSpace w r t hu')
      hm hba
    rw [higherPart_eq_bot_of_maximal hC M.V hmax, Submodule.mem_bot, sub_eq_zero] at h
    rw [RestrictedUq.rMatrix_eq_rMatrixAlong s M.ρ M.ρ hw, h, map_smul, map_smul,
      LinearMap.rTensor_tmul, LinearMap.comp_apply,
      K_twoRho_apply_of_mem_weightSpace C s hC hm, map_smul, TensorProduct.lid_tmul,
      smul_smul, smul_smul]
    by_cases hax : a.1.1 = x
    · rw [hax, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    · have h0 : b.coord a m = 0 := by
        by_cases hx : x ∈ S
        · exact hint.collectedBasis_repr_of_mem_ne v (i := ⟨x, hx⟩) (j := a.1)
            (fun h => hax (congrArg Subtype.val h).symm) hm
        · have hbot : RestrictedUq.weightSpace M.ρ x = ⊥ := by
            by_contra hne'
            exact hx (hfin.mem_toFinset.2 hne')
          rw [hbot, Submodule.mem_bot] at hm
          rw [hm, map_zero]
      rw [h0]
      simp
  rw [Fintype.sum_congr _ _ hterm, ← Finset.smul_sum]
  congr 1
  simpa only [Module.Basis.coord_apply] using b.sum_repr m

end Tilting
