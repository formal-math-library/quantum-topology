/-
Morphisms of `Rep_q(G)` are determined by the highest weight vectors.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.FractionKernel
import Canon.Lemmas.QuantumGroup.RepFd.HighestWeight

/-!
# Morphisms of `Rep_q(G)` and highest weight vectors

Let `k` be a commutative ring contained in an algebraically closed field `L` that is flat over
`k`, in which `2 ≠ 0` and `q` is not a root of unity; for instance an integral domain in which
`2 ≠ 0` and `q` is not a root of unity, with an algebraic closure of its field of fractions.
Two morphisms of `Rep_q(G)` from a finitely generated object to a flat object that agree on the
homogeneous vectors killed by all `E_i^(1)` are equal
(`QuantumGroup.LusztigRep.hom_ext_of_forall_E_apply_eq_zero`): such vectors generate the generic
fibre, by complete reducibility.
-/

universe u

open scoped TensorProduct

open CategoryTheory

namespace QuantumGroup

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {L : Type*} [Field L] [Algebra k L] [FaithfulSMul k L] [Module.Flat k L] {qL : Lˣ}
  (hqL : (qL : L) = algebraMap k L q) (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)

include hqL hq

/-- **Morphisms are determined by the highest weight vectors.**  Let `k` be a ring contained in
an algebraically closed field `L` that is flat over `k`, in which `2 ≠ 0` and `q` is not a root
of unity.  Two morphisms of `Rep_q(G)` from a finitely generated object to a flat object that
agree on every homogeneous vector killed by all `E_i^(1)` are equal: such vectors generate the
generic fibre. -/
theorem hom_ext_of_forall_E_apply_eq_zero [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {V W : LusztigRep G k q} [Module.Finite k V.V] [Module.Flat k W.V] {f g : V ⟶ W}
    (h : ∀ x, ∀ v ∈ V.weight x,
      (∀ i, V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) → f.1 v = g.1 v) :
    f = g := by
  classical
  have h' : ∀ v, (∀ i, V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) →
      (f - g).1 v = 0 := by
    intro v hv
    obtain ⟨S, hS⟩ := V.exists_finset_weight
    have hsum := LinearMap.congr_fun (V.sum_proj hS) v
    rw [LinearMap.sum_apply, LinearMap.id_apply] at hsum
    rw [← hsum, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h1 : ∀ i, V.ρ (RestrictedUq.E G.latticeDatum k q i 1) (V.proj x v) = 0 := fun i => by
      have h1 := LinearMap.congr_fun (V.proj_comp_rho_E i 1 x) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
      rw [← h1, hv i, map_zero]
    exact sub_eq_zero.2 (h x _ (V.proj_mem x v) h1)
  have hcomm : ∀ a, (f - g).1.baseChange L ∘ₗ V.fractionRep hqL hq a =
      W.fractionRep hqL hq a ∘ₗ (f - g).1.baseChange L :=
    RestrictedUq.baseChange_comp_fractionRep G.latticeDatum q hqL _ V.ρ W.ρ (f - g).1
      (fun i => (f - g).2.1 _) (fun i => (f - g).2.1 _) (fun μ => (f - g).2.1 _)
  have htop := Uq.eq_top_of_forall_E_apply_eq_zero_mem h2 hq (V.fractionRep hqL hq)
    (LinearMap.ker ((f - g).1.baseChange L))
    (fun a v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hv, map_zero])
    (fun v hv => by
      have hle : (LinearMap.ker (LinearMap.pi fun i =>
          V.ρ (RestrictedUq.E G.latticeDatum k q i 1))).baseChange L ≤
          LinearMap.ker ((f - g).1.baseChange L) := by
        rw [Submodule.baseChange_eq_span, Submodule.span_le]
        rintro _ ⟨v₀, hv₀, rfl⟩
        change (f - g).1.baseChange L ((1 : L) ⊗ₜ[k] v₀) = 0
        rw [LinearMap.baseChange_tmul, h' v₀ fun i => congrFun (LinearMap.mem_ker.1 hv₀) i,
          TensorProduct.tmul_zero]
      exact hle (V.mem_baseChange_ker_of_forall_fractionRep_E hqL hq hv))
  refine sub_eq_zero.1 (LusztigRep.hom_ext (LinearMap.ext fun v => ?_))
  refine Module.Flat.tensorProduct_mk_injective k W.V L ?_
  have h3 : (1 : L) ⊗ₜ[k] v ∈ LinearMap.ker ((f - g).1.baseChange L) := by
    rw [htop]
    trivial
  exact (LinearMap.mem_ker.1 h3).trans (map_zero (TensorProduct.mk k L W.V 1)).symm

end LusztigRep

end QuantumGroup
