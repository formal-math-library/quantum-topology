/-
The half-twist in the completion of a quantum group and its coproduct.
-/
import Canon.Lemmas.QuantumGroup.HalfTwist.Conjugation
import Canon.Lemmas.QuantumGroup.HalfTwist.TensorProduct
import Canon.Lemmas.QuantumGroup.QuantumWeyl.TensorSimpleSpan
import Canon.QuantumGroup.QuantumWeylGroup

/-!
# The half-twist in the completion of a quantum group

The operators `J T_w` of the modules of a quantum group commute with the homomorphisms of modules,
so that their coproduct in the completion acts on `V_λ ⊗ V_μ` as the operator `J T_w` of this
module.

## Main results

* `QuantumGroup.Uq.lusztigT_map`: Lusztig's operators commute with the homomorphisms of modules.
* `QuantumGroup.HalfTwist.operator_map`: so do the operators `J T_w`.
* `QuantumGroup.HalfTwist.isUnit_operator`: the operators `J T_w` are invertible.
* `QuantumGroup.HalfTwist.isUnit_and_isCoproduct_operator`: for the longest element of the Weyl
  group their coproduct gives the universal R-matrix.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k]

namespace Uq

variable {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module (Uq k q (RootDatum.rootLattice C)) N]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) N] [FiniteDimensional k N]

/-- Lusztig's operators `T''_{i,1}` commute with the homomorphisms of modules. -/
theorem lusztigT_map (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace q (RootDatum.rootLattice C) N wt = ⊤)
    (φ : M →ₗ[Uq k q (RootDatum.rootLattice C)] N) (i : I) (x : M) :
    lusztigT q (RootDatum.rootLattice C) N i (φ x) =
      φ (lusztigT q (RootDatum.rootLattice C) M i x) := by
  have hsmul (c : k) (x : M) : φ (c • x) = c • φ x := (φ.restrictScalars k).map_smul c x
  refine string_induction_of_iSup_weightSpace hq hM i
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hq i)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hq i)
    (P := fun x => lusztigT q (RootDatum.rootLattice C) N i (φ x) =
      φ (lusztigT q (RootDatum.rootLattice C) M i x)) (by simp)
    (fun x y hx hy => by simp only [map_add, hx, hy]) (fun m j η hj hEη hKη => ?_) x
  rw [lusztigT_dividedPower_smul hq hM i (exists_E_pow_smul_eq_zero_of_finiteDimensional hq i)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hq i) hj hEη hKη, φ.map_smul, hsmul, φ.map_smul]
  exact lusztigT_dividedPower_smul hq hN i (exists_E_pow_smul_eq_zero_of_finiteDimensional hq i)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hq i) hj
    (by rw [← φ.map_smul, hEη, φ.map_zero]) (by rw [← φ.map_smul, hKη, hsmul])

end Uq

namespace HalfTwist

variable [Fintype I] [DecidableEq I] {t : kˣ}

section Module

variable {M : Type*} [AddCommGroup M] [Module k M]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M] [FiniteDimensional k M]
  {N : Type*} [AddCommGroup N] [Module k N]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) N]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) N] [FiniteDimensional k N]
  (hq : ∀ n : ℕ, n ≠ 0 → ((t ^ 2) ^ C.index) ^ n ≠ 1)

include hq

/-- The operators `J T_w` commute with the homomorphisms of modules. -/
theorem operator_map
    (hM : ⨆ wt, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) N wt = ⊤)
    (φ : M →ₗ[Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)] N) (w : List I) (v : M) :
    operator C t N w (φ v) = φ (operator C t M w v) := by
  have hT : (w.map (Uq.lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) N)).prod (φ v) =
      φ ((w.map (Uq.lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod v) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
        Module.End.mul_apply, ih, Uq.lusztigT_map hq hM hN]
  rw [operator, Module.End.mul_apply, hT, operator, Module.End.mul_apply]
  generalize (w.map (Uq.lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod v = u
  refine Submodule.iSup_induction _ (motive := fun u => diagonal C t N (φ u) =
    φ (diagonal C t M u)) (hM ▸ Submodule.mem_top : u ∈ _) (fun wt u hu => ?_) (by simp)
    fun u u' hu hu' => by simp only [map_add, hu, hu']
  rw [diagonal, diagonal, Uq.weightwise_apply_of_mem (iSupIndep_weightSpace hq) hM _ hu,
    Uq.weightwise_apply_of_mem (iSupIndep_weightSpace hq) hN _ (map_mem_weightSpace φ hu)]
  exact ((φ.restrictScalars k).map_smul _ u).symm

/-- The operators `J T_w` are invertible. -/
theorem isUnit_operator
    (hM : ⨆ wt, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M wt = ⊤)
    (w : List I) : IsUnit (operator C t M w) := by
  have hT : IsUnit (w.map (Uq.lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod := by
    have h := Uq.prod_lusztigT_injective hq hM w
    exact (Module.End.isUnit_iff _).2 ⟨h, LinearMap.injective_iff_surjective.1 h⟩
  refine IsUnit.mul ?_ hT
  have hJ : Function.Surjective (diagonal C t M) := fun u => by
    refine Submodule.iSup_induction _ (motive := fun u => ∃ v, diagonal C t M v = u)
      (hM ▸ Submodule.mem_top : u ∈ _) (fun wt u hu => ?_) ⟨0, map_zero _⟩
      fun u u' ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', by rw [map_add, hv, hv']⟩
    refine ⟨((t ^ exponent C fun i => wt (Finsupp.single i 1) / C.d i : kˣ) : k)⁻¹ • u, ?_⟩
    rw [map_smul, diagonal, Uq.weightwise_apply_of_mem (iSupIndep_weightSpace hq) hM _ hu]
    exact inv_smul_smul₀ (Units.ne_zero _) u
  exact (Module.End.isUnit_iff _).2 ⟨LinearMap.injective_iff_surjective.2 hJ, hJ⟩

end Module

/-- **The coproduct of the half-twist.** Let `q = t ^ (2 D)` be transcendental over `ℚ`. The element
`X = J T_(w₀)` of the completion is invertible, and `Δ(X) = (X ⊗ X) R` for the universal R-matrix
`R`. -/
theorem isUnit_and_isCoproduct_operator [Algebra ℚ k] (hC : C.IsFiniteType)
    (ht : Transcendental ℚ (((t ^ 2) ^ C.index : kˣ) : k))
    (w : {w : List I // C.IsLongestWord w}) :
    (∀ x : {x : I → ℤ // C.IsDominant x}, IsUnit
      (operator C t (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x)) w)) ∧
    Uq.IsCoproduct (C := C) (q := (t ^ 2) ^ C.index)
      (fun _ => operator C t _ w) fun x y =>
        TensorProduct.map (operator C t _ w) (operator C t _ w) ∘ₗ
          FurtherNotions.universalRMatrix C (t ^ 2)
            (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x))
            (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight y)) w := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X ht
  have hq := Uq.pow_ne_one_of_map_X hσ
  have : CharZero k := algebraRat.charZero k
  have hfin (x : {x : I → ℤ // C.IsDominant x}) :=
    finiteDimensional_simpleModule (k := k) (q := (t ^ 2) ^ C.index) hC hq x.2
  have htype (x : {x : I → ℤ // C.IsDominant x}) :=
    isTypeOne_simpleModule (k := k) (q := (t ^ 2) ^ C.index) (C := C) x.1
  have hsup (x : {x : I → ℤ // C.IsDominant x}) :=
    Uq.iSup_weightSpace_eq_top_of_isTypeOne (htype x)
  refine ⟨fun x => isUnit_operator hq (hsup x) w, fun x y => ?_⟩
  obtain ⟨τ, hτ, -⟩ := CartanDatum.existsUnique_isOppositionInvolution hC
  let ρ : Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) →ₐ[k] Module.End k
      (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight y)) :=
    Hopf.tensorRep (Algebra.lsmul k k _) (Algebra.lsmul k k _)
  have : FiniteDimensional k (RepModule ρ) := inferInstanceAs (FiniteDimensional k
    (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight y)))
  have hρ := Uq.iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_tensorRep hq (htype x) (htype y))
  -- on `V_λ ⊗ V_μ` the half-twist of this module is `(X ⊗ X) R`
  have h := eq_map_comp_universalRMatrix two_ne_zero
    (fun n hn h => hq n hn (by rw [← zpow_natCast, zpow_comm, zpow_natCast, h, one_zpow])) w
    (htype x) (htype y) (hτ.wordProd_single w.2) (reversesGenerators_operator hC ht (hsup x) hτ w.2)
    (reversesGenerators_operator hC ht (hsup y) hτ w.2) (Y := operator C t (RepModule ρ) w)
    (reversesGenerators_operator hC ht hρ hτ w.2)
    fun _ _ _ _ hv hE hu => operator_tmul hC hq (htype x) (htype y) w.2.1 hv hE hu
  refine ⟨fun z φ hφ => (congrArg (· ∘ₗ φ) h.symm).trans (LinearMap.ext fun v => ?_),
    span_range_isRepHom_tensorRep_eq_top two_ne_zero hC hq x y⟩
  exact operator_map hq (hsup z) hρ (N := RepModule ρ)
    { toFun := φ, map_add' := φ.map_add, map_smul' := hφ.apply } w v

end HalfTwist

end QuantumGroup
