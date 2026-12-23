/-
Modules of Lusztig's integral form at `exp X` as weight representations of the h-adic quantum group.
-/
import Canon.Lemmas.SharedLemmasB.HadicLusztigTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading

/-!
# Weight representations from Lusztig's integral form

Let the weights `x` of a reductive group be read as linear forms `χ x`, with the simple roots `α i`
and the values of the form of the group.  Then every module of Lusztig's integral form over `ℂ⟦X⟧`
at `q = exp X` that is free of finite rank is a weight representation of the h-adic quantum group,
so the tensor product of these modules is a case of that of weight representations.

## Main results

* `SharedLemmasB.HadicLusztig.exists_isSameModule`: every such module is a weight representation.
* `SharedLemmasB.HadicLusztig.exists_isSameModule_tensor`: with the same tensor products.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace SharedLemmasB.HadicLusztig

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
  (χ : Λ →+ Module.Dual ℂ 𝔥) (V W : LusztigRep G ℂ⟦X⟧ (hadicPow 1)) [Module.Finite ℂ⟦X⟧ V.V]
  [Module.Finite ℂ⟦X⟧ W.V]

/-- The operator that multiplies the vectors of degree `x` by `c x`. -/
def scale (c : Λ → ℂ⟦X⟧) : Module.End ℂ⟦X⟧ V.V :=
  ∑ x ∈ V.exists_finset_weight.choose, c x • V.proj x

/-- The operator multiplies a vector of degree `x` by `c x`. -/
theorem scale_apply (c : Λ → ℂ⟦X⟧) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    scale V c v = c x • v := by
  classical
  have hS := V.exists_finset_weight.choose_spec
  simp only [scale, LinearMap.sum_apply, LinearMap.smul_apply]
  have h := LinearMap.congr_fun (V.sum_proj hS) v
  rw [LinearMap.sum_apply, LinearMap.id_apply] at h
  conv_rhs => rw [← h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = x
  · rw [hy]
  · rw [V.proj_of_mem_of_ne hv (Ne.symm hy), smul_zero, smul_zero]

/-- The action of the Cartan subalgebra: `y` multiplies the vectors of degree `x` by `χ x y`. -/
def torus : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ V.V where
  toFun y := scale V fun x => C (χ x y)
  map_add' y z := V.linearMap_ext fun x v hv => by
    rw [LinearMap.add_apply, scale_apply V _ hv, scale_apply V _ hv, scale_apply V _ hv, map_add,
      map_add, add_smul]
  map_smul' c y := V.linearMap_ext fun x v hv => by
    rw [LinearMap.smul_apply, scale_apply V _ hv, scale_apply V _ hv, map_smul, smul_eq_mul,
      map_mul, mul_smul]

/-- An element `y` of the Cartan subalgebra multiplies a vector of degree `x` by `χ x y`. -/
theorem torus_apply (y : 𝔥) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    torus χ V y v = C (χ x y) • v :=
  scale_apply V _ hv

/-- The vectors of degree `x` are weight vectors of the Cartan subalgebra, of weight `χ x`. -/
theorem mem_weightSpace_torus {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    v ∈ weightSpace (torus χ V) (χ x) :=
  mem_weightSpace.2 fun y => torus_apply χ V y hv

/-- A weight vector of the Cartan subalgebra has components only in degrees of its weight. -/
theorem proj_eq_zero_or [Module.Free ℂ⟦X⟧ V.V] {l : Module.Dual ℂ 𝔥} {v : V.V}
    (hv : v ∈ weightSpace (torus χ V) l) (x : Λ) : V.proj x v = 0 ∨ χ x = l := by
  by_cases h0 : V.proj x v = 0
  · exact Or.inl h0
  refine Or.inr (LinearMap.ext fun y => ?_)
  have hcomm : torus χ V y ∘ₗ V.proj x = V.proj x ∘ₗ torus χ V y :=
    V.linearMap_ext fun z w hw => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, torus_apply χ V y hw, map_smul]
      by_cases hz : z = x
      · subst hz
        rw [V.proj_of_mem hw, torus_apply χ V y hw]
      · rw [V.proj_of_mem_of_ne hw hz, map_zero, smul_zero]
  have h1 : C (χ x y) • V.proj x v = C (l y) • V.proj x v := by
    rw [← torus_apply χ V y (V.proj_mem x v)]
    exact (LinearMap.congr_fun hcomm v).trans (by
      rw [LinearMap.comp_apply, mem_weightSpace.1 hv y, map_smul])
  exact C_injective (smul_left_injective ℂ⟦X⟧ h0 h1)

variable [Module.Free ℂ⟦X⟧ V.V] [Module.Free ℂ⟦X⟧ W.V] [DecidableEq I]
  {L : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : I → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ L)] {χ}
  (hχ : ∀ i x, pairing B (χ x) (α i) = G.rootPairing i x) (hα : ∀ i, χ (G.root i) = α i)
  (hL : ∀ x, χ x ∈ L)
include hχ hα hL

/-- **Every module of Lusztig's integral form over `ℂ⟦X⟧` at `q = exp X` that is free of finite rank
is a weight representation** of the h-adic quantum group. -/
theorem exists_isSameModule :
    ∃ (M : HadicWeightRep L B α) (e : V.V ≃ₗ[ℂ⟦X⟧] M.M), IsSameModule χ V M e := by
  have hpair : ∀ i j, pairing B (α i) (α j) = (G.cartan.d i : ℂ) * G.cartan.cartan i j :=
    fun i j => by
      rw [pairing_comm, ← hα j, hχ, G.rootPairing_root]
      push_cast
      rfl
  have hself : ∀ i, B (α i) (α i) / 2 = G.cartan.d i := fun i => by
    rw [← pairing_self, hpair, G.cartan.cartan_diag]
    push_cast
    ring
  have hq : ∀ i, hadicPow (B (α i) (α i) / 2) = hadicPow 1 ^ G.cartan.d i := fun i => by
    rw [hself, ← hadicPow_nat_mul, mul_one]
  have hn : ∀ i j, i ≠ j → ∀ n : ℕ,
      (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) → n = G.cartan.serreExp i j := by
    intro i j hij n h
    have hB : B (α i) (α i) = 2 * G.cartan.d i := by rw [← hself]; ring
    have hd : (G.cartan.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (G.cartan.d_pos i).ne'
    have h2 : (n : ℂ) = ((1 - G.cartan.cartan i j : ℤ) : ℂ) := by
      rw [h, hpair, hB]
      push_cast
      field_simp
    have h3 : (n : ℤ) = 1 - G.cartan.cartan i j := by exact_mod_cast h2
    rw [CartanDatum.serreExp, ← h3, Int.toNat_natCast]
  have hK : ∀ (μ : Λ →+ ℤ) (ν : Module.Dual ℂ 𝔥), (∀ x, pairing B (χ x) ν = μ x) →
      V.ρ (RestrictedUq.K G.latticeDatum ℂ⟦X⟧ (hadicPow 1) μ) =
        scale V fun x => (hadicPow (pairing B (χ x) ν) : ℂ⟦X⟧) := fun μ ν h =>
    V.linearMap_ext fun x v hv => by
      rw [V.K_apply μ x v hv, scale_apply V _ hv, h, ← hadicPow_int_mul, mul_one]
  refine ⟨{
    M := V.V
    H := torus χ V
    E := fun i => V.ρ (RestrictedUq.E G.latticeDatum ℂ⟦X⟧ (hadicPow 1) i 1)
    F := fun i => V.ρ (RestrictedUq.F G.latticeDatum ℂ⟦X⟧ (hadicPow 1) i 1)
    K := fun μ => scale V fun x => (hadicPow (pairing B (χ x) μ) : ℂ⟦X⟧)
    iSup_weightSpace := ?_
    mem_of_weightSpace_ne_bot := ?_
    K_apply := ?_
    lie_H_E := ?_
    lie_H_F := ?_
    lie_E_F := ?_
    serre_E := ?_
    serre_F := ?_ }, LinearEquiv.refl _ _,
    fun x v hv => mem_weightSpace_torus χ V hv, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact top_le_iff.1 (V.iSup_weight ▸ iSup_le fun x =>
      le_iSup_of_le (χ x) fun v hv => mem_weightSpace_torus χ V hv)
  · intro l hl
    obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
    by_contra hlL
    refine h0 ?_
    have h := LinearMap.congr_fun (V.sum_proj V.exists_finset_weight.choose_spec) v
    rw [LinearMap.sum_apply, LinearMap.id_apply] at h
    rw [← h]
    exact Finset.sum_eq_zero fun x _ => (proj_eq_zero_or χ V hv x).resolve_right
      fun hx => hlL (hx ▸ hL x)
  · intro μ l v hv
    have h := LinearMap.congr_fun (V.sum_proj V.exists_finset_weight.choose_spec) v
    rw [LinearMap.sum_apply, LinearMap.id_apply] at h
    conv_rhs => rw [← h, Finset.smul_sum]
    simp only [scale, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases proj_eq_zero_or χ V hv x with h | h
    · rw [h, smul_zero, smul_zero]
    · rw [h]
  · intro y i
    refine V.linearMap_ext fun x v hv => ?_
    have h := V.E_mem i 1 x v hv
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, torus_apply χ V y h,
      torus_apply χ V y hv, map_smul, ← sub_smul, ← map_sub, one_smul, map_add, LinearMap.add_apply,
      add_sub_cancel_left, hα, LinearMap.smul_apply]
  · intro y i
    refine V.linearMap_ext fun x v hv => ?_
    have h := V.F_mem i 1 x v hv
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, torus_apply χ V y h,
      torus_apply χ V y hv, map_smul, ← sub_smul, one_smul, map_sub χ, LinearMap.sub_apply, hα,
      ← map_sub, sub_sub_cancel_left, map_neg, neg_smul, LinearMap.neg_apply, LinearMap.smul_apply]
  · intro i j
    split_ifs with hij
    · subst hij
      have h := congrArg V.ρ (RestrictedUq.sub_inv_smul_kBinomial_one G.latticeDatum ℂ⟦X⟧
        (hadicPow 1) i 0)
      rw [← RestrictedUq.E_mul_F_sub] at h
      simp only [map_sub, map_smul, map_mul, zpow_zero, neg_zero, Units.val_one, one_smul] at h
      rw [hadicPow_neg, hq, h, hK (G.latticeDatum.root i) (α i) (hχ i),
        hK (-G.latticeDatum.root i) (-α i) fun x => by
          rw [pairing_neg_right, hχ, AddMonoidHom.neg_apply, Int.cast_neg]
          rfl]
    · rw [← map_mul, RestrictedUq.E_mul_F_comm _ _ _ hij, map_mul, sub_self, smul_zero]
  · intro i j hij n h
    rw [hn i j hij n h, hq, ← map_qSerre, RestrictedUq.qSerre_E _ _ _ hij, map_zero]
  · intro i j hij n h
    rw [hn i j hij n h, hq, ← map_qSerre, RestrictedUq.qSerre_F _ _ _ hij, map_zero]

/-- **The tensor product of modules of Lusztig's integral form is one of weight representations**:
two modules that are free of finite rank over `ℂ⟦X⟧`, at `q = exp X`, are weight representations
whose tensor product is that of the modules. -/
theorem exists_isSameModule_tensor :
    ∃ (M N : HadicWeightRep L B α) (e : V.V ≃ₗ[ℂ⟦X⟧] M.M) (f : W.V ≃ₗ[ℂ⟦X⟧] N.M),
      IsSameModule χ V M e ∧ IsSameModule χ W N f ∧
        IsSameModule χ (V.tensorObj W) (M.tensorObj N) (TensorProduct.congr e f) := by
  obtain ⟨M, e, he⟩ := exists_isSameModule V hχ hα hL
  obtain ⟨N, f, hf⟩ := exists_isSameModule W hχ hα hL
  exact ⟨M, N, e, f, he, hf, he.tensor hf hχ⟩

end SharedLemmasB.HadicLusztig
