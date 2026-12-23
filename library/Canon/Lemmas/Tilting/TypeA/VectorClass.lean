/-
The class of the vector module in the category of the quantum group of type A.
-/
import Canon.Lemmas.Tilting.LowRank.Dimension
import Canon.Lemmas.Tilting.LowRank.Twist
import Canon.Lemmas.Tilting.TypeA.VectorModule
import Canon.TensorCat.SemisimpleSpherical

/-!
# The vector object of the category of the quantum group of type `A_n`

* `Tilting.quantumGroupCategory.trace_id_vectorModule`: the quantum trace of the identity of a
  module with a basis of the weights `ε_a` is `[n + 1]_q`.
* `Tilting.quantumGroupCategory.exists_vectorClass`: for the ribbon structure of the R-matrix
  the class of the vector module is a simple object, its braiding is the class of the braiding
  of the vector representation, its twist is `s ^ ((n + 1) ^ 2 - 1)` and its dimension is
  `[n + 1]_q`.
-/

open CategoryTheory MonoidalCategory

namespace Tilting

open QuantumGroup

variable (n : ℕ) (s : ℂˣ)

/-- The exponent of `K_{2ρ}` at the weight `ε_a` is `(n + 1) (n - 2 a)`. -/
theorem two_mul_scaledWeightForm_typeAWeight_single_rho (a : Fin (n + 1)) :
    2 * (CartanDatum.typeA n).scaledWeightForm (CartanDatum.typeAWeight n (Pi.single a 1))
        (CartanDatum.typeA n).rho =
      (CartanDatum.typeA n).index * ((n : ℤ) - 2 * (a : ℕ)) := by
  set C := CartanDatum.typeA n with hC
  rw [← CartanDatum.form_twoRho_typeAWeight_single a, ← hC,
    ← C.scaledWeightForm_toWeight_left, (CartanDatum.isFiniteType_typeA n).toWeight_twoRho,
    C.scaledWeightForm_comm, show (2 • C.rho : Fin n → ℤ) = (2 : ℤ) • C.rho from
      (natCast_zsmul _ _).symm, C.scaledWeightForm_smul_left]

/-- The quantum trace of the identity of a module with a basis of the weights `ε_a` is the
quantum integer `[n + 1]_q`. -/
theorem quantumGroupCategory.trace_id_vectorModule
    {T : (quantumGroupCategory.tilting (CartanDatum.typeA n)
      (s ^ (CartanDatum.typeA n).index)).FullSubcategory}
    (e : Module.Basis (Fin (n + 1)) ℂ T.obj.V)
    (he : ∀ a, e a ∈ RestrictedUq.weightSpace T.obj.ρ
      (CartanDatum.typeAWeight n (Pi.single a 1))) :
    quantumGroupCategory.trace (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index) T (𝟙 T) =
      QuantumGroup.qInt (s ^ (CartanDatum.typeA n).index) ((n : ℤ) + 1) := by
  have htr : quantumGroupCategory.trace (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index) T (𝟙 T) = LinearMap.trace ℂ T.obj.V
      (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ
        (s ^ (CartanDatum.typeA n).index) (CartanDatum.typeA n).twoRho)) := by
    change LinearMap.trace ℂ T.obj.V (T.obj.ρ _ ∘ₗ LinearMap.id) = _
    rw [LinearMap.comp_id]
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace, QuantumGroup.qInt,
    show ((n : ℤ) + 1).natAbs = n + 1 by omega, Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < n + 1),
    Int.cast_one, one_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
    K_twoRho_apply_of_mem_weightSpace _ s (CartanDatum.isFiniteType_typeA n) (he a), map_smul,
    Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    two_mul_scaledWeightForm_typeAWeight_single_rho, zpow_mul]
  congr 3
  push_cast
  ring

/-- The quantum integer `[n + 1]_q` is not zero when the order of `q ^ 2` exceeds `n + 1`. -/
theorem qInt_succ_ne_zero_of_lt_orderOf {q : ℂˣ} (h : n + 1 < orderOf (q ^ 2)) :
    QuantumGroup.qInt q ((n : ℤ) + 1) ≠ 0 := by
  have hne : ((((q ^ 2)⁻¹ : ℂˣ)) : ℂ) ^ (n + 1) ≠ 1 := by
    rw [← Units.val_pow_eq_pow_val, Ne, Units.val_eq_one]
    refine fun h1 => ?_
    have := orderOf_le_of_pow_eq_one n.succ_pos (by rwa [inv_pow, inv_eq_one] at h1 :
      (q ^ 2) ^ (n + 1) = 1)
    omega
  have hsum : QuantumGroup.qInt q ((n : ℤ) + 1) = ((q ^ (n : ℤ) : ℂˣ) : ℂ) *
      ∑ k ∈ Finset.range (n + 1), ((((q ^ 2)⁻¹ : ℂˣ)) : ℂ) ^ k := by
    rw [QuantumGroup.qInt, show ((n : ℤ) + 1).natAbs = n + 1 by omega,
      Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < n + 1), Int.cast_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← pow_mul, ← zpow_natCast q (2 * k),
      ← zpow_neg, ← zpow_add]
    congr 2
    push_cast
    ring
  rw [hsum]
  refine mul_ne_zero (Units.ne_zero _) fun h0 => hne (sub_eq_zero.1 ?_)
  rw [← geom_sum_mul, h0, zero_mul]

/-- **The vector object.**  In the category of the quantum group of type `A_n` at `q = s ^ (n+1)`,
with the braiding and twist of the R-matrix, the class `X` of the vector module is a simple
object, its braiding is the class of the braiding of the vector representation with `u = s⁻¹`,
its twist is `s ^ ((n + 1) ^ 2 - 1)` and its dimension is `[n + 1]_q`. -/
theorem quantumGroupCategory.exists_vectorClass (hn : 1 ≤ n)
    (hx : CartanDatum.typeAWeight n (Pi.single 0 1) ∈
      (CartanDatum.typeA n).alcove (orderOf ((s ^ (CartanDatum.typeA n).index) ^ 2)))
    [BraidedCategory
      (quantumGroupCategory (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index))]
    [RightRigidCategory
      (quantumGroupCategory (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index))]
    {θ : 𝟭 (quantumGroupCategory (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index)) ≅
      𝟭 (quantumGroupCategory (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA n) s θ) :
    ∃ (T : (quantumGroupCategory.tilting (CartanDatum.typeA n)
        (s ^ (CartanDatum.typeA n).index)).FullSubcategory)
      (e : Module.Basis (Fin (n + 1)) ℂ T.obj.V) (b : T ⊗ T ⟶ T ⊗ T),
      let X := (quantumGroupCategory.functor (CartanDatum.typeA n)
        (s ^ (CartanDatum.typeA n).index)).obj T
      let q := s ^ (CartanDatum.typeA n).index
      (∀ i a, T.obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q i 1)
            (e a) = if a = i.succ then e i.castSucc else 0) ∧
        (∀ i a, T.obj.ρ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q i 1)
            (e a) = if a = i.castSucc then e i.succ else 0) ∧
        (∀ a, e a ∈ RestrictedUq.weightSpace T.obj.ρ
            (CartanDatum.typeAWeight n (Pi.single a 1))) ∧
        IsSimpleObject ℂ X ∧
        b.hom.1 = TypeAVector.vectorBraiding e ((s⁻¹ : ℂˣ) : ℂ) ((q : ℂˣ) : ℂ) ∧
        (β_ X X).hom = (quantumGroupCategory.functor (CartanDatum.typeA n)
            (s ^ (CartanDatum.typeA n).index)).map b ∧
        θ.hom.app X = ((s ^ (((n : ℤ) + 1) ^ 2 - 1) : ℂˣ) : ℂ) • 𝟙 X ∧
        TensorCat.ribbonDim θ X = QuantumGroup.qInt q ((n : ℤ) + 1) • 𝟙 (𝟙_ _) := by
  have hC : (CartanDatum.typeA n).IsSimple := CartanDatum.isSimple_typeA hn
  obtain ⟨M, hM, e, hE, hF, hwt, hbr⟩ := exists_vectorModule n s hn hx
  let T : (quantumGroupCategory.tilting (CartanDatum.typeA n)
      (s ^ (CartanDatum.typeA n).index)).FullSubcategory := ⟨M, fun P _ hle => hle M hM.1⟩
  obtain ⟨w, hw, hwθ⟩ := hθ
  have hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA n) s θ := ⟨w, hw, hwθ⟩
  let b : T ⊗ T ⟶ T ⊗ T := ObjectProperty.homMk
    (RestrictedUq.braidingIso (CartanDatum.typeA n) s
      (quantumGroupCategory.isTypeOne_of_tilting (CartanDatum.typeA n) _ T.property)
      (quantumGroupCategory.isTypeOne_of_tilting (CartanDatum.typeA n) _ T.property) hw).hom
  have hdim : TensorCat.ribbonDim θ ((quantumGroupCategory.functor (CartanDatum.typeA n)
      (s ^ (CartanDatum.typeA n).index)).obj T) =
      QuantumGroup.qInt (s ^ (CartanDatum.typeA n).index) ((n : ℤ) + 1) • 𝟙 (𝟙_ _) := by
    rw [TensorCat.ribbonDim, ← CategoryTheory.Functor.map_id,
      quantumGroupCategory.ribbonTrace_functor_map _ s hθ,
      quantumGroupCategory.trace_id_vectorModule n s e hwt]
  refine ⟨T, e, b, hE, hF, hwt, ?_, hbr w hw, (hwθ T T).1, ?_, hdim⟩
  · have h0 : 𝟙 ((quantumGroupCategory.functor (CartanDatum.typeA n)
        (s ^ (CartanDatum.typeA n).index)).obj T) ≠ 0 := by
      intro h0
      have hlt : n + 1 < orderOf ((s ^ (CartanDatum.typeA n).index) ^ 2) := by
        have h := ((CartanDatum.mem_alcove_typeA hn _ _).1 hx).2
        rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi => by
          simp [Fin.ext_iff, Fin.val_ne_of_ne hi]) (by simp)] at h
        simp [Fin.ext_iff] at h
        omega
      have h := quantumGroupCategory.ribbonTrace_functor_map (CartanDatum.typeA n) s hθ (0 : T ⟶ T)
      rw [show (quantumGroupCategory.functor (CartanDatum.typeA n)
          (s ^ (CartanDatum.typeA n).index)).map (0 : T ⟶ T) = 0 from
        (quantumGroupCategory.negligible (CartanDatum.typeA n)
          (s ^ (CartanDatum.typeA n).index)).quotientFunctor.map_zero _ _,
        map_zero, zero_smul] at h
      have h2 := hdim
      rw [TensorCat.ribbonDim, h0, h] at h2
      exact smul_ne_zero (qInt_succ_ne_zero_of_lt_orderOf n hlt)
        (quantumGroupCategory.id_unit_ne_zero (CartanDatum.typeA n) _) h2.symm
    refine ⟨fun a c hac => ?_, fun f => ?_⟩
    · have h : (a - c) • 𝟙 ((quantumGroupCategory.functor (CartanDatum.typeA n)
          (s ^ (CartanDatum.typeA n).index)).obj T) = 0 := by
        rw [sub_smul, sub_eq_zero]
        rwa [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hac
      exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right h0)
    · obtain ⟨t, ht⟩ : ∃ t : T ⟶ T, (quantumGroupCategory.functor (CartanDatum.typeA n)
          (s ^ (CartanDatum.typeA n).index)).map t = f :=
        (quantumGroupCategory.negligible (CartanDatum.typeA n)
          (s ^ (CartanDatum.typeA n).index)).quotientFunctor_map_surjective T T f
      obtain ⟨c, hc⟩ := hM.exists_eq_smul_id_of_mem_alcove (CartanDatum.typeA n) hC s hx t.hom
      refine ⟨c, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, ← ht,
        show t = c • 𝟙 T from ObjectProperty.hom_ext _ hc]
      exact (((quantumGroupCategory.negligible (CartanDatum.typeA n)
        (s ^ (CartanDatum.typeA n).index)).quotientFunctor.map_smul _ _).trans
          (congrArg _ (CategoryTheory.Functor.map_id _ _))).symm
  · rw [quantumGroupCategory.twist_app_functor_obj _ s hC hθ hx hM]
    congr 3
    rw [TypeAVector.scaledWeightForm_typeAWeight_single, if_pos rfl,
      two_mul_scaledWeightForm_typeAWeight_single_rho, CartanDatum.index_typeA]
    simp
    ring

end Tilting
