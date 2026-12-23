/-
Derivations of the finite-dimensional small quantum group, and the subobjects of its objects.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.Normal
import Canon.Lemmas.StatementNotions.SmallHopf.Basic
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# Commutators with the small quantum group

The commutators with the divided powers `E_i ^ (ℓ)`, `F_i ^ (ℓ)` and with the degrees map the small
quantum group into itself. Together with it these operators generate the quantum group and the
grading.

* `StatementNotions.SmallHopf.exists_commutator`: the three families of derivations.
* `StatementNotions.SmallHopf.mem_of_generators`: a subspace that is stable under the generators is a
  subobject.
-/

open QuantumGroup

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The commutator with the degree on the small quantum group. -/
private theorem exists_degree (μ : Λ →+ ℤ) {a : RestrictedUq G.latticeDatum ℂ q}
    (ha : a ∈ G.smallSubalgebra q) : ∃ b ∈ G.smallSubalgebra q, ∀ V : FreeLusztigRep G ℂ q,
      V.obj.ρ b = V.obj.degreeScale (fun x => (μ x : ℂ)) * V.obj.ρ a -
        V.obj.ρ a * V.obj.degreeScale (fun x => (μ x : ℂ)) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    have h {a : RestrictedUq G.latticeDatum ℂ q} (ha : a ∈ G.smallSubalgebra q) (s : Λ)
        (hs : ∀ (V : FreeLusztigRep G ℂ q) (y : Λ), ∀ v ∈ V.obj.weight y,
          V.obj.ρ a v ∈ V.obj.weight (y + s)) :
        ∃ b ∈ G.smallSubalgebra q, ∀ V : FreeLusztigRep G ℂ q,
          V.obj.ρ b = V.obj.degreeScale (fun x => (μ x : ℂ)) * V.obj.ρ a -
            V.obj.ρ a * V.obj.degreeScale (fun x => (μ x : ℂ)) :=
      ⟨(μ s : ℂ) • a, Subalgebra.smul_mem _ ha _, fun V => V.obj.linearMap_ext fun y v hv => by
        rw [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply, V.obj.degreeScale_of_mem _ hv, map_smul,
          V.obj.degreeScale_of_mem _ (hs V y v hv), ← sub_smul, map_add, Int.cast_add,
          add_sub_cancel_left]⟩
    have hm : x ∈ G.smallSubalgebra q := Algebra.subset_adjoin hx
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨ν, rfl⟩
    · exact h hm _ fun V => V.obj.E_mem i 1
    · exact h hm (-(1 • G.root i)) fun V y v hv => sub_eq_add_neg y _ ▸ V.obj.F_mem i 1 y v hv
    · refine h hm 0 fun V y v hv => ?_
      rw [add_zero, V.obj.K_apply ν y v hv]
      exact Submodule.smul_mem _ _ hv
  | algebraMap c =>
    exact ⟨0, zero_mem _, fun V => by
      rw [map_zero, AlgHom.commutes, Algebra.commutes, sub_self]⟩
  | add a b _ _ iha ihb =>
    obtain ⟨a', ha, iha⟩ := iha
    obtain ⟨b', hb, ihb⟩ := ihb
    exact ⟨a' + b', add_mem ha hb, fun V => by
      rw [map_add, map_add, iha, ihb, mul_add, add_mul, add_sub_add_comm]⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨a', ha', iha⟩ := iha
    obtain ⟨b', hb', ihb⟩ := ihb
    exact ⟨a' * b + a * b', add_mem (mul_mem ha' hb) (mul_mem ha hb'), fun V => by
      rw [map_add, map_mul, map_mul, map_mul, iha, ihb]
      noncomm_ring⟩

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- Operators on all objects whose commutators with the small quantum group lie in it. -/
private theorem exists_linearMap (X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V)
    (hX : ∀ a ∈ G.smallSubalgebra q, ∃ b ∈ G.smallSubalgebra q, ∀ V : FreeLusztigRep G ℂ q,
      V.obj.ρ b = X V * V.obj.ρ a - V.obj.ρ a * X V) :
    ∃ D : SmallHopf G q →ₗ[ℂ] SmallHopf G q, ∀ (V : FreeLusztigRep G ℂ q) h,
      rep V (D h) = X V * rep V h - rep V h * X V := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  have h (h : SmallHopf G q) : ∃ h', ∀ V : FreeLusztigRep G ℂ q,
      rep V h' = X V * rep V h - rep V h * X V := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
    obtain ⟨b, hb, h⟩ := hX a a.2
    exact ⟨Ideal.Quotient.mk _ ⟨b, hb⟩, h⟩
  choose D hD using h
  refine ⟨⟨⟨D, fun a b => hP ?_⟩, fun c a => hP ?_⟩, fun V h => hD h V⟩
  · rw [map_add, hD, hD, hD, map_add, mul_add, add_mul, add_sub_add_comm]
  · rw [RingHom.id_apply, map_smul, hD, hD, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- **Derivations of the small quantum group**: the commutators with `E_i ^ (ℓ)`, with `F_i ^ (ℓ)`
and with the degree. -/
theorem exists_commutator :
    (∀ i, ∃ D : SmallHopf G q →ₗ[ℂ] SmallHopf G q, ∀ (V : FreeLusztigRep G ℂ q) h, rep V (D h) =
      V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q)) * rep V h -
        rep V h * V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q))) ∧
    (∀ i, ∃ D : SmallHopf G q →ₗ[ℂ] SmallHopf G q, ∀ (V : FreeLusztigRep G ℂ q) h, rep V (D h) =
      V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q)) * rep V h -
        rep V h * V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q))) ∧
    ∀ μ : Λ →+ ℤ, ∃ D : SmallHopf G q →ₗ[ℂ] SmallHopf G q, ∀ (V : FreeLusztigRep G ℂ q) h,
      rep V (D h) = V.obj.degreeScale (fun x => (μ x : ℂ)) * rep V h -
        rep V h * V.obj.degreeScale (fun x => (μ x : ℂ)) := by
  have hs (i j : I) (hij : i ≠ j) : -G.cartan.cartan i j < orderOf q := by
    have h := hq.1.serreExp_le hij
    rw [CartanDatum.serreExp] at h
    omega
  refine ⟨fun i => exists_linearMap _ fun a ha => ⟨_, RestrictedUq.commutator_E_order_mem
      G.latticeDatum hq.1.one_lt hq.1.odd hq.1.isPrimitiveRoot_pow_d (pow_orderOf_eq_one q) hs i ha,
      fun V => by rw [map_sub, map_mul, map_mul]⟩,
    fun i => exists_linearMap _ fun a ha => ⟨_, RestrictedUq.commutator_F_order_mem
      G.latticeDatum hq.1.one_lt hq.1.odd hq.1.isPrimitiveRoot_pow_d (pow_orderOf_eq_one q) hs i ha,
      fun V => by rw [map_sub, map_mul, map_mul]⟩,
    fun μ => exists_linearMap _ fun a ha => exists_degree μ ha⟩

/-- A subspace of an object is a subobject if it is stable under the small quantum group, the
`E_i ^ (ℓ)`, the `F_i ^ (ℓ)` and the degrees. -/
theorem mem_of_generators {V : FreeLusztigRep G ℂ q} (P : Submodule ℂ V.obj.V)
    (hP : ∀ h, ∀ w ∈ P, rep V h w ∈ P)
    (hE : ∀ i, ∀ w ∈ P, V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q)) w ∈ P)
    (hF : ∀ i, ∀ w ∈ P, V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q)) w ∈ P)
    (hμ : ∀ μ : Λ →+ ℤ, ∀ w ∈ P, V.obj.degreeScale (fun x => (μ x : ℂ)) w ∈ P) {w : V.obj.V}
    (hw : w ∈ P) : (∀ a, V.obj.ρ a w ∈ P) ∧ ∀ x, V.obj.proj x w ∈ P := by
  refine ⟨fun a => ?_, fun x => ?_⟩
  · have ha : a ∈ Algebra.adjoin ℂ
        (RestrictedUq.orderGenerators G.latticeDatum ℂ q (orderOf q)) := by
      rw [RestrictedUq.adjoin_order_generators hq.1.one_lt hq.1.odd hq.1.isPrimitiveRoot_pow_d]
      exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction generalizing w with
    | mem a ha =>
      rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨μ, rfl⟩
      · exact hP (Ideal.Quotient.mk _ ⟨_, RestrictedUq.E_one_mem_firstPowers _ _ _ i⟩) w hw
      · exact hE i w hw
      · exact hP (Ideal.Quotient.mk _ ⟨_, RestrictedUq.F_one_mem_firstPowers _ _ _ i⟩) w hw
      · exact hF i w hw
      · exact hP (Ideal.Quotient.mk _ ⟨_, RestrictedUq.K_mem_firstPowers _ _ _ μ⟩) w hw
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact P.smul_mem c hw
    | add a b _ _ ha hb =>
      rw [map_add]
      exact P.add_mem (ha hw) (hb hw)
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact ha (hb hw)
  · classical
    by_cases hx : V.obj.proj x w = 0
    · rw [hx]
      exact P.zero_mem
    refine Tilting.mem_of_sum_mem_of_separated P
      (fun μ : Λ →+ ℤ => V.obj.degreeScale fun x => (μ x : ℂ)) hμ (fun (y : Λ) μ => (μ y : ℂ))
      (fun y z hyz => ?_) (V.obj.finite_support_proj w).toFinset (fun y => V.obj.proj y w)
      (fun y _ μ => V.obj.degreeScale_of_mem _ (V.obj.proj_mem y w)) ?_ x
      ((V.obj.finite_support_proj w).mem_toFinset.2 hx)
    · by_contra! h
      exact hyz ((Module.Free.chooseBasis ℤ Λ).ext_elem fun j => Int.cast_injective
        (h ((Module.Free.chooseBasis ℤ Λ).coord j).toAddMonoidHom))
    · rwa [← finsum_eq_sum _ (V.obj.finite_support_proj w), V.obj.finsum_proj w]

end StatementNotions.SmallHopf
