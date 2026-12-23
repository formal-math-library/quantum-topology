/-
The weights of a tensor product of representations.
-/
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# The weights of a tensor product of representations
-/

namespace QuantumGroup.RestrictedUq

open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- If the weight spaces of the weights in a set `T` span a representation over a field, then
every weight of the representation lies in `T`. -/
theorem mem_of_weightSpace_ne_bot_of_biSup_eq_top
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) {T : Set (I → ℤ)}
    (hT : ⨆ y ∈ T, weightSpace ρ y = ⊤) {z : I → ℤ} (hz : weightSpace ρ z ≠ ⊥) : z ∈ T := by
  by_contra hzT
  have hle : ⨆ y ∈ T, weightSpace ρ y ≤ ⨆ y, ⨆ (_ : y ≠ z), weightSpace ρ y :=
    iSup₂_mono' fun y hy => ⟨y, fun h => hzT (h ▸ hy), le_rfl⟩
  have hd := (iSupIndep_weightSpace ρ z).mono_right hle
  rw [hT] at hd
  exact hz (disjoint_top.1 hd)

/-- Over a field, every weight of the tensor product of two representations of type 1 is the
sum of a weight of the first and a weight of the second. -/
theorem exists_add_eq_of_weightSpace_tensorRep_ne_bot [Algebra ℚ k]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {z : I → ℤ}
    (hz : weightSpace (Hopf.tensorRep ρ σ) z ≠ ⊥) :
    ∃ a b : I → ℤ, weightSpace ρ a ≠ ⊥ ∧ weightSpace σ b ≠ ⊥ ∧ a + b = z := by
  refine mem_of_weightSpace_ne_bot_of_biSup_eq_top (Hopf.tensorRep ρ σ)
    (T := {z | ∃ a b : I → ℤ, weightSpace ρ a ≠ ⊥ ∧ weightSpace σ b ≠ ⊥ ∧ a + b = z}) ?_ hz
  rw [eq_top_iff]
  rintro t -
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul v w =>
    have hv : v ∈ ⨆ x : I → ℤ, weightSpace ρ x := by rw [hρ]; exact Submodule.mem_top
    have hw : w ∈ ⨆ x : I → ℤ, weightSpace σ x := by rw [hσ]; exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      induction hw using Submodule.iSup_induction' with
      | mem y w hw =>
        by_cases hv0 : v = 0
        · rw [hv0, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
        by_cases hw0 : w = 0
        · rw [hw0, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
        exact Submodule.mem_iSup_of_mem (x + y) (Submodule.mem_iSup_of_mem
          ⟨x, y, (Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩, (Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩,
            rfl⟩ (tmul_mem_weightSpace hv hw))
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb

/-- Greatest weights add under tensor products: if `a` is a weight of a representation of type 1
such that every weight is `a` minus a sum of simple roots, and `b` is such a weight of a second
representation of type 1, then `a + b` is such a weight of the tensor product. -/
theorem weightSpace_tensorRep_add_ne_bot_and_sub_mem_closure [Algebra ℚ k]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {a b : I → ℤ}
    (ha : weightSpace ρ a ≠ ⊥)
    (hamax : ∀ y : I → ℤ, weightSpace ρ y ≠ ⊥ →
      a - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    (hb : weightSpace σ b ≠ ⊥)
    (hbmax : ∀ y : I → ℤ, weightSpace σ y ≠ ⊥ →
      b - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    weightSpace (Hopf.tensorRep ρ σ) (a + b) ≠ ⊥ ∧
      ∀ z : I → ℤ, weightSpace (Hopf.tensorRep ρ σ) z ≠ ⊥ →
        a + b - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  constructor
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 ha
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hb
    exact (Submodule.ne_bot_iff _).2 ⟨_, tmul_mem_weightSpace hv hw,
      TensorCat.tmul_ne_zero_of_ne_zero hv0 hw0⟩
  · intro z hz
    obtain ⟨y, y', hy, hy', rfl⟩ := exists_add_eq_of_weightSpace_tensorRep_ne_bot hρ hσ hz
    rw [add_sub_add_comm]
    exact AddSubmonoid.add_mem _ (hamax y hy) (hbmax y' hy')

end QuantumGroup.RestrictedUq
