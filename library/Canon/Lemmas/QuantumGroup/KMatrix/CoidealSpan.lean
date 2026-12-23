/-
Spanning a representation by a coideal subalgebra.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Finite
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrixExists
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coideal
import Canon.QuantumGroup.CoOpposite
import Canon.RingTheory.Bialgebra.RightCoideal

/-!
# Coideal subalgebras on a tensor product

* `QuantumGroup.OIntRep.eq_top_of_highest_mem_of_stable`: a subspace of an object of `O_int`
  that contains the highest weight vectors and is stable under elements `G_i` in
  `F_i + U⁺U⁰` is the whole space.
* `QuantumGroup.OIntRep.forall_apply_tmul_eq_zero`: if the vanishing of a linear map on
  `M ⊗ N` passes from `t` to `Δh(b) t` for `b` in a right coideal subalgebra `B` of
  `Uq.bialgebraCop`, then the vectors `n` with `D (M ⊗ n) = 0` are stable under `B`.

For the second, `m ⊗ b n = ∑ Δh(b₁) (S(b₂) m ⊗ n)` for the coproduct `Δ b = ∑ b₁ ⊗ b₂` and
antipode `S` of `Uq.bialgebraCop`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- A subspace that contains the highest weight vectors and is stable under elements `G i` in
`F i + U⁺U⁰` is the whole space. -/
theorem eq_top_of_highest_mem_of_stable
    (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType) (M : OIntRep C q) {S : Submodule k M.V}
    (hS : ∀ x, ∀ v ∈ M.weightPiece x,
      (∀ i, M.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = 0) → v ∈ S)
    {G : I → Uq k q (RootDatum.rootLattice C)}
    (hG : ∀ i, G i - Uq.F k q (RootDatum.rootLattice C) i ∈ Uq.borelPart k q C)
    (hstable : ∀ i, ∀ v ∈ S, M.ρ (G i) v ∈ S) : S = ⊤ := by
  set P := {p : Submodule k M.V |
    p ≤ S ∧ ∀ a ∈ Uq.borelPart k q C, ∀ v ∈ p, M.ρ a v ∈ p} with hP
  have hTS : sSup P ≤ S := sSup_le fun p hp => hp.1
  have hTb : ∀ a ∈ Uq.borelPart k q C, sSup P ≤ (sSup P).comap (M.ρ a) := fun a ha =>
    sSup_le fun p hp v hv => le_sSup hp (hp.2 a ha v hv)
  set f := fun i : I => M.ρ (Uq.F k q (RootDatum.rootLattice C) i)
  set T := sSup P ⊔ ⨆ i, (sSup P).map (f i) with hT
  have h0 : sSup P ≤ T := le_sup_left
  have h1 : ∀ i, ∀ v ∈ sSup P, f i v ∈ T := fun i v hv =>
    (le_iSup (fun i => (sSup P).map (f i)) i).trans le_sup_right ⟨v, hv, rfl⟩
  have hTP : T ∈ P := by
    refine ⟨sup_le hTS (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun v hv => ?_),
      fun a ha => ?_⟩
    · have h := S.sub_mem (hstable i v (hTS hv)) (hTS (hTb _ (hG i) hv))
      rwa [← LinearMap.sub_apply, ← map_sub, sub_sub_cancel] at h
    change T ≤ T.comap (M.ρ a)
    induction ha using Algebra.adjoin_induction with
    | algebraMap r =>
      intro v hv
      rw [Submodule.mem_comap, AlgHom.commutes, Module.algebraMap_end_apply]
      exact T.smul_mem r hv
    | add a b _ _ ha hb =>
      intro v hv
      rw [Submodule.mem_comap, map_add, LinearMap.add_apply]
      exact T.add_mem (ha hv) (hb hv)
    | mul a b _ _ ha hb =>
      intro v hv
      rw [Submodule.mem_comap, map_mul, Module.End.mul_apply]
      exact ha (hb hv)
    | mem a ha =>
      refine sup_le (fun v hv => h0 (hTb a (Algebra.subset_adjoin ha) hv))
        (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun v hv => ?_)
      have hav : M.ρ a v ∈ sSup P := hTb a (Algebra.subset_adjoin ha) hv
      have hKv : ∀ μ, M.ρ (Uq.K k q (RootDatum.rootLattice C) μ) v ∈ sSup P := fun μ =>
        hTb _ (Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)) hv
      rw [Submodule.mem_comap, Submodule.mem_comap]
      change M.ρ a (M.ρ _ v) ∈ T
      rw [← Module.End.mul_apply, ← map_mul]
      rcases ha with ⟨j, rfl⟩ | ⟨μ, rfl⟩
      · by_cases hij : j = i
        · subst hij
          rw [eq_add_of_sub_eq (Uq.E_mul_F_sub (R := RootDatum.rootLattice C) j), map_add,
            LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
            map_mul, Module.End.mul_apply]
          exact T.add_mem (T.smul_mem _ (T.sub_mem (h0 (hKv _)) (h0 (hKv _)))) (h1 j _ hav)
        · rw [Uq.E_mul_F_comm hij, map_mul, Module.End.mul_apply]
          exact h1 i _ hav
      · rw [Uq.K_mul_F, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply]
        exact T.smul_mem _ (h1 i _ hav)
  have htop : sSup P = ⊤ := by
    refine eq_top_of_highest_mem h2 hC M (fun x v hv hE => ?_)
      fun i v hv => le_sSup hTP (h1 i v hv)
    refine le_sSup (show Submodule.span k {v} ∈ P from ⟨?_, fun a ha => ?_⟩)
      (Submodule.mem_span_singleton_self v)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hS x v hv hE)
    change Submodule.span k {v} ≤ (Submodule.span k {v}).comap (M.ρ a)
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, Submodule.mem_span_singleton]
    induction ha using Algebra.adjoin_induction with
    | algebraMap r => exact ⟨r, by rw [AlgHom.commutes, Module.algebraMap_end_apply]⟩
    | add a b _ _ ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      exact ⟨r + r', by rw [add_smul, hr, hr', map_add, LinearMap.add_apply]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      exact ⟨r' * r, by rw [map_mul, Module.End.mul_apply, ← hr', map_smul, ← hr, smul_smul]⟩
    | mem a ha =>
      rcases ha with ⟨j, rfl⟩ | ⟨μ, rfl⟩
      · exact ⟨0, by rw [zero_smul, hE j]⟩
      · exact ⟨_, (mem_weightPiece.1 hv μ).symm⟩
  exact top_le_iff.1 (htop ▸ hTS)

section Unflip

/-- `x ⊗ y ↦ Δh(x) (S(y) m ⊗ n)`, with `S` the antipode of `Uq.bialgebraCop`. -/
noncomputable def unflip (M N : OIntRep C q) (m : M.V) (n : N.V) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₗ[k]
      M.V ⊗[k] N.V :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x y => Hopf.tensorRep M.ρ N.ρ x
      (M.ρ (MulOpposite.unop (Uq.antipodeOp k q (RootDatum.rootLattice C) y)) m ⊗ₜ[k] n))
    (fun x x' y => by rw [map_add, LinearMap.add_apply])
    (fun r x y => by rw [map_smul, LinearMap.smul_apply])
    (fun x y y' => by
      simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, TensorProduct.add_tmul])
    (fun r x y => by
      simp only [map_smul, MulOpposite.unop_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
        map_smul]))

omit [DecidableEq I] in
/-- The value of `unflip` on a pure tensor. -/
theorem unflip_tmul (M N : OIntRep C q) (m : M.V) (n : N.V)
    (x y : Uq k q (RootDatum.rootLattice C)) :
    unflip M N m n (x ⊗ₜ[k] y) = Hopf.tensorRep M.ρ N.ρ x
      (M.ρ (MulOpposite.unop (Uq.antipodeOp k q (RootDatum.rootLattice C) y)) m ⊗ₜ[k] n) :=
  rfl

omit [DecidableEq I] in
/-- `Δh` through `Uq.comulOp`: the factors are exchanged. -/
theorem tensorRep_apply_tmul_eq_sum (M N : OIntRep C q)
    (u : Uq k q (RootDatum.rootLattice C)) (m : M.V) (n : N.V) :
    Hopf.tensorRep M.ρ N.ρ u (m ⊗ₜ[k] n) = TensorProduct.comm k N.V M.V
      (tensorAct N M (Uq.comulOp k q (RootDatum.rootLattice C) u) (n ⊗ₜ[k] m)) := by
  apply (TensorProduct.comm k M.V N.V).injective
  rw [TensorProduct.comm_comm]
  exact LinearMap.congr_fun (comm_comp_tensorRep M N u) (m ⊗ₜ[k] n)

omit [DecidableEq I] in
/-- `m ⊗ u n` in terms of `Δh` and the antipode. -/
theorem unflip_comulOp (M N : OIntRep C q) (u : Uq k q (RootDatum.rootLattice C)) (m : M.V)
    (n : N.V) :
    unflip M N m n (Uq.comulOp k q (RootDatum.rootLattice C) u) = m ⊗ₜ[k] N.ρ u n := by
  induction u using Uq.induction_on generalizing m n with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, unflip_tmul,
      map_one, MulOpposite.unop_one, map_one, Module.End.one_apply, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, TensorProduct.tmul_smul]
  | E i =>
    simp only [Uq.comulOp_E, map_add, unflip_tmul, tensorRep_apply_tmul_eq_sum, Uq.comulOp_K,
      Uq.antipodeOp_E, map_one, MulOpposite.unop_one, MulOpposite.unop_op, map_neg, map_mul,
      LinearMap.add_apply, tensorAct_tmul, TensorProduct.comm_tmul, LinearMap.neg_apply,
      Module.End.mul_apply, Module.End.one_apply]
    rw [← Module.End.mul_apply (f := M.ρ (Uq.K k q _ _)), ← map_mul, Uq.K_mul_K,
      add_neg_cancel, Uq.K_zero, map_one, Module.End.one_apply, TensorProduct.neg_tmul,
      add_neg_cancel_right]
  | F i =>
    simp only [Uq.comulOp_F, map_add, unflip_tmul, tensorRep_apply_tmul_eq_sum,
      Uq.antipodeOp_F, Uq.antipodeOp_K, map_one, MulOpposite.unop_op, map_neg, map_mul, neg_neg,
      LinearMap.add_apply, tensorAct_tmul, TensorProduct.comm_tmul, LinearMap.neg_apply,
      Module.End.mul_apply, Module.End.one_apply]
    rw [← Module.End.mul_apply (f := M.ρ (Uq.K k q _ _)), ← map_mul, Uq.K_mul_K,
      neg_add_cancel, Uq.K_zero, map_one, Module.End.one_apply, TensorProduct.neg_tmul,
      add_neg_cancel_right]
  | K μ =>
    simp only [Uq.comulOp_K, unflip_tmul, tensorRep_apply_tmul_eq_sum, Uq.antipodeOp_K,
      MulOpposite.unop_op, tensorAct_tmul, TensorProduct.comm_tmul]
    rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one,
      Module.End.one_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, LinearMap.add_apply,
      TensorProduct.tmul_add]
  | mul a b ha hb =>
    rw [map_mul (Uq.comulOp k q _), map_mul N.ρ, Module.End.mul_apply, ← ha]
    induction Uq.comulOp k q (RootDatum.rootLattice C) a using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, map_zero]
    | add z z' hz hz' => rw [add_mul, map_add, map_add, hz, hz']
    | tmul x y =>
      rw [unflip_tmul, ← hb]
      induction Uq.comulOp k q (RootDatum.rootLattice C) b using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, map_zero, map_zero]
      | add z z' hz hz' => rw [mul_add, map_add, map_add, hz, hz', map_add]
      | tmul x' y' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, unflip_tmul, map_mul,
          MulOpposite.unop_mul, Module.End.mul_apply]

omit [DecidableEq I] in
/-- The vectors `n` with `D (M ⊗ n) = 0` are stable under a right coideal subalgebra `B` when
the vanishing of `D` passes from `t` to `Δh(b) t`. -/
theorem forall_apply_tmul_eq_zero (M N : OIntRep C q) {W : Type*} [AddCommGroup W] [Module k W]
    {B : Subalgebra k (Uq k q (RootDatum.rootLattice C))}
    (hB : @Bialgebra.IsRightCoideal k _ _ _
      (Uq.bialgebraCop k q (RootDatum.rootLattice C)) B)
    {D : M.V ⊗[k] N.V →ₗ[k] W}
    (hD : ∀ b ∈ B, ∀ t, D t = 0 → D (Hopf.tensorRep M.ρ N.ρ b t) = 0)
    {n : N.V} (hn : ∀ m, D (m ⊗ₜ[k] n) = 0) {b : Uq k q (RootDatum.rootLattice C)} (hb : b ∈ B)
    (m : M.V) : D (m ⊗ₜ[k] N.ρ b n) = 0 := by
  have h : Uq.comulOp k q (RootDatum.rootLattice C) b ∈
      (Algebra.TensorProduct.map B.val
        (AlgHom.id k (Uq k q (RootDatum.rootLattice C)))).range := hB b hb
  obtain ⟨z, hz⟩ := h
  rw [← unflip_comulOp M N b m n, ← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz', add_zero]
  | tmul x y => exact hD x.1 x.2 _ (hn _)

end Unflip

end QuantumGroup.OIntRep
