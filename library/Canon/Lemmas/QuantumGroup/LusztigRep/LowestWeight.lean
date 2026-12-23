/-
Lowest weight vectors of the objects of `Rep_q(G)` over a ring contained in a field.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.FractionKernel
import Canon.Lemmas.QuantumGroup.RepFd.LowestWeight

/-!
# Lowest weight vectors of the objects of `Rep_q(G)`

Let `k` be a commutative ring contained in a field `L` that is flat over `k` and in which `q` is
not a root of unity, for instance an integral domain in which `q` is not a root of unity, with
an algebraic closure of its field of fractions.  The results on lowest weight vectors of weight
modules of the quantum group over `L` descend to the objects of `Rep_q(G)` over `k`, through the
generic fibre:

* `QuantumGroup.LusztigRep.apply_eq_smul_of_forall_F_apply_eq_zero`: an endomorphism of a
  finitely generated flat object that multiplies by `c x` the vectors of degree `x` killed by
  all `E_i^(1)` multiplies by `c (w₀ y)` the vectors of degree `y` killed by all `F_i^(1)`;
* `QuantumGroup.LusztigRep.hom_ext_of_forall_F_apply_eq_zero`: when `L` is algebraically closed
  and `2 ≠ 0` in `L`, two morphisms from a finitely generated object to a flat object that agree
  on the homogeneous vectors killed by all `F_i^(1)` are equal.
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

/-- **Lowest weight vectors and the longest element of the Weyl group, over a ring.**  Let `V`
be a finitely generated flat object of `Rep_q(G)` over a ring `k` contained in a field that is
flat over `k` and in which `q` is not a root of unity.  If an endomorphism of `V` multiplies by
`c x` every vector of degree `x` killed by all `E_i^(1)`, then it multiplies by `c (w₀ y)` every
vector of degree `y` killed by all `F_i^(1)`, where `w₀` is the element of the Weyl group
spelled by a longest reduced word. -/
theorem apply_eq_smul_of_forall_F_apply_eq_zero (V : LusztigRep G k q) [Module.Finite k V.V]
    [Module.Flat k V.V] {u : List I} (hu : G.cartan.IsLongestWord u) (t : V ⟶ V) (c : Λ → k)
    (ht : ∀ x, ∀ v ∈ V.weight x,
      (∀ i, V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) → t.1 v = c x • v)
    {y : Λ} {g : V.V} (hg : g ∈ V.weight y)
    (hF : ∀ i, V.ρ (RestrictedUq.F G.latticeDatum k q i 1) g = 0) :
    t.1 g = c (G.weightWord u y) • g := by
  classical
  have hW : Uq.IsWeightRep (V.fractionRep hqL hq) (V.fractionWeight L) :=
    V.isWeightRep_fractionRep hqL _
  have hcomm : ∀ a, t.1.baseChange L ∘ₗ V.fractionRep hqL hq a =
      V.fractionRep hqL hq a ∘ₗ t.1.baseChange L :=
    RestrictedUq.baseChange_comp_fractionRep G.latticeDatum q hqL _ V.ρ V.ρ t.1
      (fun i => t.2.1 _) (fun i => t.2.1 _) (fun μ => t.2.1 _)
  have key := hW.apply_eq_smul_of_forall_F_apply_eq_zero hq hu (t.1.baseChange L)
    (fun i => hcomm _) (fun i => hcomm _) (fun x v hv => baseChange_mem_fractionWeight t L hv)
    (fun x => algebraMap k L (c x)) (fun x v hv hE => ?_) (y := y) (v := (1 : L) ⊗ₜ[k] g)
    (Submodule.tmul_mem_baseChange_of_mem 1 hg) (fun i => ?_)
  · refine Module.Flat.tensorProduct_mk_injective k V.V L ?_
    change (1 : L) ⊗ₜ[k] t.1 g = (1 : L) ⊗ₜ[k] (c (G.weightWord u y) • g)
    rw [TensorProduct.tmul_smul, ← algebraMap_smul L (c (G.weightWord u y)) ((1 : L) ⊗ₜ[k] g)]
    exact key
  · have hle : (LinearMap.ker (LinearMap.pi fun i =>
        V.ρ (RestrictedUq.E G.latticeDatum k q i 1))).baseChange L ≤
        LinearMap.eqLocus (t.1.baseChange L ∘ₗ (V.proj x).baseChange L)
          (algebraMap k L (c x) • (V.proj x).baseChange L) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨v₀, hv₀, rfl⟩
      have hv₀' : ∀ i, V.ρ (RestrictedUq.E G.latticeDatum k q i 1) (V.proj x v₀) = 0 :=
        fun i => by
          have h1 := LinearMap.congr_fun (V.proj_comp_rho_E i 1 x) v₀
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
          rw [← h1, show V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v₀ = 0 from
            congrFun (LinearMap.mem_ker.1 hv₀) i, map_zero]
      change t.1.baseChange L ((V.proj x).baseChange L ((1 : L) ⊗ₜ[k] v₀)) =
        algebraMap k L (c x) • (V.proj x).baseChange L ((1 : L) ⊗ₜ[k] v₀)
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        ht x _ (V.proj_mem x v₀) hv₀', TensorProduct.tmul_smul, algebraMap_smul]
    have h2 := hle (V.mem_baseChange_ker_of_forall_fractionRep_E hqL hq hE)
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply,
      V.baseChange_proj_of_mem hv] at h2
    exact h2
  · rw [RestrictedUq.fractionRep_F, LinearMap.baseChange_tmul, hF, TensorProduct.tmul_zero]

/-- **Morphisms are determined by the lowest weight vectors.**  Let `k` be a ring contained in
an algebraically closed field `L` that is flat over `k`, in which `2 ≠ 0` and `q` is not a root
of unity.  Two morphisms of `Rep_q(G)` from a finitely generated object to a flat object that
agree on every homogeneous vector killed by all `F_i^(1)` are equal: such vectors generate the
generic fibre. -/
theorem hom_ext_of_forall_F_apply_eq_zero [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {V W : LusztigRep G k q} [Module.Finite k V.V] [Module.Flat k W.V] {f g : V ⟶ W}
    (h : ∀ y, ∀ v ∈ V.weight y,
      (∀ i, V.ρ (RestrictedUq.F G.latticeDatum k q i 1) v = 0) → f.1 v = g.1 v) :
    f = g := by
  classical
  have h' : ∀ v, (∀ i, V.ρ (RestrictedUq.F G.latticeDatum k q i 1) v = 0) →
      (f - g).1 v = 0 := by
    intro v hv
    obtain ⟨S, hS⟩ := V.exists_finset_weight
    have hsum := LinearMap.congr_fun (V.sum_proj hS) v
    rw [LinearMap.sum_apply, LinearMap.id_apply] at hsum
    rw [← hsum, map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h1 : ∀ i, V.ρ (RestrictedUq.F G.latticeDatum k q i 1) (V.proj y v) = 0 := fun i => by
      have h1 := LinearMap.congr_fun (V.proj_comp_rho_F i 1 y) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
      rw [← h1, hv i, map_zero]
    exact sub_eq_zero.2 (h y _ (V.proj_mem y v) h1)
  have hcomm : ∀ a, (f - g).1.baseChange L ∘ₗ V.fractionRep hqL hq a =
      W.fractionRep hqL hq a ∘ₗ (f - g).1.baseChange L :=
    RestrictedUq.baseChange_comp_fractionRep G.latticeDatum q hqL _ V.ρ W.ρ (f - g).1
      (fun i => (f - g).2.1 _) (fun i => (f - g).2.1 _) (fun μ => (f - g).2.1 _)
  have htop := Uq.eq_top_of_forall_F_apply_eq_zero_mem h2 hq (V.fractionRep hqL hq)
    (LinearMap.ker ((f - g).1.baseChange L))
    (fun a v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hv, map_zero])
    (fun v hv => by
      have hle : (LinearMap.ker (LinearMap.pi fun i =>
          V.ρ (RestrictedUq.F G.latticeDatum k q i 1))).baseChange L ≤
          LinearMap.ker ((f - g).1.baseChange L) := by
        rw [Submodule.baseChange_eq_span, Submodule.span_le]
        rintro _ ⟨v₀, hv₀, rfl⟩
        change (f - g).1.baseChange L ((1 : L) ⊗ₜ[k] v₀) = 0
        rw [LinearMap.baseChange_tmul, h' v₀ fun i => congrFun (LinearMap.mem_ker.1 hv₀) i,
          TensorProduct.tmul_zero]
      exact hle (V.mem_baseChange_ker_of_forall_fractionRep_F hqL hq hv))
  refine sub_eq_zero.1 (LusztigRep.hom_ext (LinearMap.ext fun v => ?_))
  refine Module.Flat.tensorProduct_mk_injective k W.V L ?_
  have h3 : (1 : L) ⊗ₜ[k] v ∈ LinearMap.ker ((f - g).1.baseChange L) := by
    rw [htop]
    trivial
  exact (LinearMap.mem_ker.1 h3).trans (map_zero (TensorProduct.mk k L W.V 1)).symm

end LusztigRep

end QuantumGroup
