/-
Representations of type 1 of the restricted quantum group over a field: weight vectors span, the
weight spaces are complementary, and in rank one the divided powers are nilpotent.
-/
import Canon.Lemmas.Tilting.WeightSeparation
import Canon.Lemmas.QuantumGroup.RestrictedWeightShift
import Canon.QuantumGroup.RestrictedBraiding

/-!
# Representations of type 1 over a field

Let `ρ` be a representation of type 1 of the restricted quantum group at a unit of a field.

* `QuantumGroup.RestrictedUq.IsTypeOne.ext`, `IsTypeOne.ext_tmul`, `IsTypeOne.ext_tmul_tmul`:
  linear maps out of the module, out of a tensor product of two such modules and out of a tensor
  product of three that agree on the weight vectors, or on the tensors of weight vectors, are
  equal.
* `QuantumGroup.RestrictedUq.IsTypeOne.isCompl_weightSpace`: every weight space is complementary
  to the sum of the others, so that the weight projections `weightProj` are the projections of
  the weight decomposition.
* `QuantumGroup.RestrictedUq.finite_support_weightProj`: on a finite-dimensional representation
  only finitely many weight projections are not zero.
* `QuantumGroup.RestrictedUq.IsTypeOne.exists_forall_E_F_eq_zero`: in rank one the divided powers
  `E^(t)` and `F^(t)` vanish on a finite-dimensional representation of type 1 for large `t`.
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V W X M : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup M] [Module k M]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
  {τ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}

omit [Field k] in
/-- A property of the vectors of a representation of type 1 that holds of `0`, of the weight
vectors, and of sums holds of every vector. -/
theorem IsTypeOne.induction {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V]
    [Module B V] {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
    (h : IsTypeOne ρ) {p : V → Prop} (h0 : p 0)
    (hadd : ∀ a b, p a → p b → p (a + b)) (hw : ∀ x, ∀ v ∈ weightSpace ρ x, p v) (v : V) :
    p v := by
  have hv : v ∈ ⨆ x : I → ℤ, weightSpace ρ x := by rw [h]; exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := p) hv hw h0 hadd

/-- Two linear maps out of a representation of type 1 that agree on the weight vectors are
equal. -/
theorem IsTypeOne.ext (h : IsTypeOne ρ) {f g : V →ₗ[k] M}
    (hfg : ∀ x, ∀ v ∈ weightSpace ρ x, f v = g v) : f = g :=
  LinearMap.ext fun v => h.induction (p := fun v => f v = g v) (by rw [map_zero, map_zero])
    (fun a b ha hb => by rw [map_add, map_add, ha, hb]) hfg v

/-- Two linear maps out of the tensor product of two representations of type 1 that agree on the
tensors of weight vectors are equal. -/
theorem IsTypeOne.ext_tmul (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {f g : V ⊗[k] W →ₗ[k] M}
    (hfg : ∀ x y, ∀ v ∈ weightSpace ρ x, ∀ w ∈ weightSpace σ y, f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w)) :
    f = g := by
  refine TensorProduct.ext' fun v w => ?_
  refine hρ.induction (p := fun v => f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w))
    (by rw [TensorProduct.zero_tmul, map_zero, map_zero])
    (fun a b ha hb => by rw [TensorProduct.add_tmul, map_add, map_add, ha, hb])
    (fun x v hv => ?_) v
  exact hσ.induction (p := fun w => f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w))
    (by rw [TensorProduct.tmul_zero, map_zero, map_zero])
    (fun a b ha hb => by rw [TensorProduct.tmul_add, map_add, map_add, ha, hb])
    (fun y w hw => hfg x y v hv w hw) w

/-- Two linear maps out of the tensor product `(V ⊗ W) ⊗ X` of three representations of type 1
that agree on the tensors of weight vectors are equal. -/
theorem IsTypeOne.ext_tmul_tmul (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hτ : IsTypeOne τ)
    {f g : (V ⊗[k] W) ⊗[k] X →ₗ[k] M}
    (hfg : ∀ x y z, ∀ v ∈ weightSpace ρ x, ∀ w ∈ weightSpace σ y, ∀ u ∈ weightSpace τ z,
      f ((v ⊗ₜ[k] w) ⊗ₜ[k] u) = g ((v ⊗ₜ[k] w) ⊗ₜ[k] u)) : f = g := by
  refine TensorProduct.ext_threefold fun v w u => ?_
  refine hρ.induction (p := fun v => f ((v ⊗ₜ[k] w) ⊗ₜ[k] u) = g ((v ⊗ₜ[k] w) ⊗ₜ[k] u))
    (by rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero])
    (fun a b ha hb => by
      rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, ha, hb])
    (fun x v hv => ?_) v
  refine hσ.induction (p := fun w => f ((v ⊗ₜ[k] w) ⊗ₜ[k] u) = g ((v ⊗ₜ[k] w) ⊗ₜ[k] u))
    (by rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero])
    (fun a b ha hb => by
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, ha, hb])
    (fun y w hw => ?_) w
  exact hτ.induction (p := fun u => f ((v ⊗ₜ[k] w) ⊗ₜ[k] u) = g ((v ⊗ₜ[k] w) ⊗ₜ[k] u))
    (by rw [TensorProduct.tmul_zero, map_zero, map_zero])
    (fun a b ha hb => by rw [TensorProduct.tmul_add, map_add, map_add, ha, hb])
    (fun z u hu => hfg x y z v hv w hw u hu) u

/-- For a representation of type 1 over a field every weight space is complementary to the sum
of the weight spaces of the other weights. -/
theorem IsTypeOne.isCompl_weightSpace (h : IsTypeOne ρ) (x : I → ℤ) :
    IsCompl (weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x}, weightSpace ρ y) := by
  refine ⟨?_, ?_⟩
  · have hi := iSupIndep_weightSpace ρ x
    rwa [iSup_subtype'] at hi
  · rw [codisjoint_iff]
    refine top_unique ?_
    rw [← h]
    refine iSup_le fun y => ?_
    by_cases hy : y = x
    · rw [hy]
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun z : {z : I → ℤ // z ≠ x} => weightSpace ρ z) ⟨y, hy⟩)

/-- On a finite-dimensional representation over a field only finitely many weight projections
are not zero. -/
theorem finite_support_weightProj [Module.Finite k V] :
    (Function.support (weightProj ρ)).Finite := by
  refine (finite_setOf_weightSpace_ne_bot ρ).subset fun x hx hbot => hx ?_
  rw [weightProj]
  split_ifs with hc
  · refine LinearMap.ext fun v => ?_
    rw [(Submodule.eq_bot_iff _).1 hbot _ (Submodule.projection_apply_mem hc v),
      LinearMap.zero_apply]
  · rfl

/-- In rank one the divided powers `E^(t)` and `F^(t)` vanish on a finite-dimensional
representation of type 1 over a field for large `t`. -/
theorem IsTypeOne.exists_forall_E_F_eq_zero [Unique I] [Module.Finite k V] (h : IsTypeOne ρ) :
    ∃ N : ℕ, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) = 0 ∧
      ρ (F (RootDatum.rootLattice C) k ζ default t) = 0 := by
  classical
  have hfin := finite_setOf_weightSpace_ne_bot ρ
  have hbound : ∀ x : I → ℤ, weightSpace ρ x ≠ ⊥ →
      (x default).natAbs ≤ hfin.toFinset.sup fun x => (x default).natAbs := fun x hx =>
    Finset.le_sup (f := fun x : I → ℤ => (x default).natAbs) (hfin.mem_toFinset.2 hx)
  refine ⟨hfin.toFinset.sup (fun x => (x default).natAbs) + 1, fun t ht => ⟨?_, ?_⟩⟩
  · refine h.ext fun x v hv => ?_
    rw [LinearMap.zero_apply]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]
    have hx := hbound x fun hbot => hv0 (by rwa [hbot, Submodule.mem_bot] at hv)
    have hmem := E_apply_mem_weightSpace hv t
    by_contra hne
    have hx' : (x default + 2 * (t : ℤ)).natAbs ≤ _ :=
      hbound _ fun hbot => hne (by rwa [hbot, Submodule.mem_bot] at hmem)
    omega
  · refine h.ext fun x v hv => ?_
    rw [LinearMap.zero_apply]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]
    have hx := hbound x fun hbot => hv0 (by rwa [hbot, Submodule.mem_bot] at hv)
    have hmem := F_apply_mem_weightSpace hv t
    by_contra hne
    have hx' : (x default - 2 * (t : ℤ)).natAbs ≤ _ :=
      hbound _ fun hbot => hne (by rwa [hbot, Submodule.mem_bot] at hmem)
    omega

end QuantumGroup.RestrictedUq
