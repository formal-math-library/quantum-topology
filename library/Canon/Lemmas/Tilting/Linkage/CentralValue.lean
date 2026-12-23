/-
The value of a central operator on a vector on which the two braidings are triangular.
-/
import Canon.Lemmas.Tilting.Linkage.CentralOperator
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Lemmas.Tilting.WeightSeparation
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The value of a central operator

Let `W` and `M` be finite-dimensional representations of type 1 of the restricted quantum
group at `q = s ^ D`, and let `m` be a vector of `M` such that, for a weight `x`,

* the braiding `M ⊗ W → W ⊗ M` sends `m ⊗ u` to `s ^ (D (x, μ)) • u ⊗ m` for every vector `u`
  of weight `μ` of `W`, and
* the braiding `W ⊗ M → M ⊗ W` sends `u ⊗ m` to `s ^ (D (μ, x)) • m ⊗ u` plus a sum of tensors
  `m' ⊗ u'` with `u'` of a weight other than `μ`.

Then the central operator `z_W(M)` multiplies `m` by
`∑_μ dim W_μ · s ^ (2 D (μ, x + ρ))` (`Tilting.centralOperator_apply_of_triangular`): in a
basis of weight vectors of `W` only the diagonal terms contribute to the partial trace, and
`K_{2ρ}` multiplies the vectors of weight `μ` by `s ^ (2 D (μ, ρ))`
(`Tilting.K_twoRho_apply_of_mem_weightSpace`).
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ)

/-- For a Cartan datum of finite type, the element `K_{2ρ}` multiplies the vectors of weight
`μ` of a module of the restricted quantum group at `q = s ^ D` by `s ^ (2 D (μ, ρ))`. -/
theorem K_twoRho_apply_of_mem_weightSpace (hC : C.IsFiniteType) {V : Type*} [AddCommGroup V]
    [Module k V]
    {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
    {μ : I → ℤ} {u : V} (hu : u ∈ RestrictedUq.weightSpace σ μ) :
    σ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) u =
      ((s ^ (2 * C.scaledWeightForm μ C.rho) : kˣ) : k) • u := by
  rw [RestrictedUq.K_apply_of_mem_weightSpace hu, ← zpow_mul]
  have h1 : C.weight μ C.twoRho = C.form C.twoRho μ := by
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
    rfl
  have h2 : C.index * C.form C.twoRho μ = 2 * C.scaledWeightForm μ C.rho := by
    rw [← C.scaledWeightForm_toWeight_left, hC.toWeight_twoRho, C.scaledWeightForm_comm,
      show (2 • C.rho : I → ℤ) = (2 : ℤ) • C.rho from (natCast_zsmul _ _).symm,
      C.scaledWeightForm_smul_right]
  rw [h1, h2]

variable [Algebra ℚ k]

/-- **The value of a central operator from triangularity.**  Let `W` and `M` be
finite-dimensional representations of type 1, `w` a reduced word of the longest element and
`m` a vector of `M` such that, for a weight `x`: the braiding `M ⊗ W → W ⊗ M` sends `m ⊗ u` to
`s ^ (D (x, μ)) • u ⊗ m` for every vector `u` of weight `μ` of `W`, and the braiding
`W ⊗ M → M ⊗ W` sends `u ⊗ m` to `s ^ (D (μ, x)) • m ⊗ u` plus a combination of tensors
`m' ⊗ u'` with `u'` of a weight other than `μ`.  Then the central operator `z_W(M)` multiplies
`m` by `∑_μ dim W_μ · s ^ (2 D (μ, x + ρ))`. -/
theorem centralOperator_apply_of_triangular (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w)
    {W M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hW : RestrictedUq.IsTypeOne W.ρ) (hM : RestrictedUq.IsTypeOne M.ρ) {x : I → ℤ} {m : M.V}
    (h₁ : ∀ (μ : I → ℤ) (u : W.V), u ∈ RestrictedUq.weightSpace W.ρ μ →
      RestrictedUq.braiding C s M.ρ W.ρ w (m ⊗ₜ[k] u) =
        ((s ^ C.scaledWeightForm x μ : kˣ) : k) • (u ⊗ₜ[k] m))
    (h₂ : ∀ (μ : I → ℤ) (u : W.V), u ∈ RestrictedUq.weightSpace W.ρ μ →
      RestrictedUq.braiding C s W.ρ M.ρ w (u ⊗ₜ[k] m) -
          ((s ^ C.scaledWeightForm μ x : kˣ) : k) • (m ⊗ₜ[k] u) ∈
        Submodule.span k {t : M.V ⊗[k] W.V | ∃ (m' : M.V) (μ' : I → ℤ) (u' : W.V),
          μ' ≠ μ ∧ u' ∈ RestrictedUq.weightSpace W.ρ μ' ∧ t = m' ⊗ₜ[k] u'}) :
    (centralOperator C s hC w W M).1 m =
      (∑ᶠ μ : I → ℤ, (Module.finrank k (RestrictedUq.weightSpace W.ρ μ) : k) *
        ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k)) • m := by
  classical
  -- the weights of `W` and a basis of weight vectors
  have hfin := RestrictedUq.finite_setOf_weightSpace_ne_bot W.ρ
  set S : Finset (I → ℤ) := hfin.toFinset with hS
  have hind : iSupIndep (fun μ : S => RestrictedUq.weightSpace W.ρ μ.1) :=
    (RestrictedUq.iSupIndep_weightSpace W.ρ).comp Subtype.val_injective
  have hsup : (⨆ μ : S, RestrictedUq.weightSpace W.ρ μ.1) = ⊤ := by
    have hW' : (⨆ μ : I → ℤ, RestrictedUq.weightSpace W.ρ μ) = ⊤ := hW
    rw [eq_top_iff, ← hW']
    refine iSup_le fun μ => ?_
    by_cases hμ : RestrictedUq.weightSpace W.ρ μ = ⊥
    · rw [hμ]
      exact bot_le
    · exact le_iSup (fun μ : S => RestrictedUq.weightSpace W.ρ μ.1)
        ⟨μ, hfin.mem_toFinset.2 hμ⟩
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  let v : ∀ μ : S, Module.Basis (Fin (Module.finrank k (RestrictedUq.weightSpace W.ρ μ.1))) k
      (RestrictedUq.weightSpace W.ρ μ.1) := fun μ => Module.finBasis k _
  let b := hint.collectedBasis v
  rw [centralOperator_apply C s hC hw hW hM b m]
  -- the contribution of one basis vector
  have hterm : ∀ a : (Σ μ : S, Fin (Module.finrank k (RestrictedUq.weightSpace W.ρ μ.1))),
      TensorProduct.rid k M.V
        (LinearMap.lTensor M.V
          (b.coord a ∘ₗ W.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho))
          (RestrictedUq.braiding C s W.ρ M.ρ w
            (RestrictedUq.braiding C s M.ρ W.ρ w (m ⊗ₜ[k] b a)))) =
        ((s ^ (2 * C.scaledWeightForm a.1.1 (x + C.rho)) : kˣ) : k) • m := by
    intro a
    have hba : b a ∈ RestrictedUq.weightSpace W.ρ a.1.1 := hint.collectedBasis_mem v a
    have hkill : ∀ t ∈ Submodule.span k {t : M.V ⊗[k] W.V | ∃ (m' : M.V) (μ' : I → ℤ)
        (u' : W.V), μ' ≠ a.1.1 ∧ u' ∈ RestrictedUq.weightSpace W.ρ μ' ∧ t = m' ⊗ₜ[k] u'},
        TensorProduct.rid k M.V (LinearMap.lTensor M.V (b.coord a ∘ₗ
          W.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho)) t) = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨m', μ', u', hne, hu', rfl⟩ := ht
        rw [LinearMap.lTensor_tmul, LinearMap.comp_apply,
          K_twoRho_apply_of_mem_weightSpace C s hC hu', map_smul]
        have h0 : b.coord a u' = 0 := by
          by_cases hμ' : μ' ∈ S
          · exact hint.collectedBasis_repr_of_mem_ne v (i := ⟨μ', hμ'⟩) (j := a.1)
              (fun h => hne (congrArg Subtype.val h)) hu'
          · have hbot : RestrictedUq.weightSpace W.ρ μ' = ⊥ := by
              by_contra hne'
              exact hμ' (hfin.mem_toFinset.2 hne')
            rw [hbot, Submodule.mem_bot] at hu'
            rw [hu', map_zero]
        rw [h0, smul_zero, TensorProduct.tmul_zero, map_zero]
      | zero => rw [map_zero, map_zero]
      | add t₁ t₂ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
      | smul c t _ h => rw [map_smul, map_smul, h, smul_zero]
    have hsplit : RestrictedUq.braiding C s W.ρ M.ρ w (b a ⊗ₜ[k] m) =
        ((s ^ C.scaledWeightForm a.1.1 x : kˣ) : k) • (m ⊗ₜ[k] b a) +
          (RestrictedUq.braiding C s W.ρ M.ρ w (b a ⊗ₜ[k] m) -
            ((s ^ C.scaledWeightForm a.1.1 x : kˣ) : k) • (m ⊗ₜ[k] b a)) := by
      abel
    rw [h₁ a.1.1 (b a) hba, map_smul, hsplit]
    simp only [map_smul, map_add]
    rw [hkill _ (h₂ a.1.1 (b a) hba), add_zero, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, K_twoRho_apply_of_mem_weightSpace C s hC hba, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      TensorProduct.rid_tmul, smul_smul, smul_smul, smul_eq_mul, mul_one, ← Units.val_mul,
      ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 3
    rw [C.scaledWeightForm_add_right, C.scaledWeightForm_comm x a.1.1]
    ring
  -- the sum over the basis
  rw [Fintype.sum_congr _ _ hterm, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_coe_sort S (fun μ => Module.finrank k (RestrictedUq.weightSpace W.ρ μ) •
    (((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k) • m))]
  rw [finsum_eq_sum_of_support_subset (s := S), Finset.sum_smul]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
  · intro μ hμ
    rw [Function.mem_support] at hμ
    rw [hS, Finset.mem_coe, hfin.mem_toFinset]
    intro hbot
    apply hμ
    change (Module.finrank k (RestrictedUq.weightSpace W.ρ μ) : k) * _ = 0
    rw [hbot, finrank_bot, Nat.cast_zero, zero_mul]

end Tilting
