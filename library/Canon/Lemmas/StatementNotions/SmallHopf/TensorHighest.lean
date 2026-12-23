/-
Powers of the lowering operators of the small quantum group on a product.
-/
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleTensor
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# Powers of `F_i` on a product

On the product of a vector `v` of degree `x` with a vector `w` the component of `F_i ^ c` of degree
`x - c α_i` in the first factor is `(F_i ^ c v) ⊗ w`.  So a power of `F_i` that kills `v ⊗ w` kills
`v`.

* `StatementNotions.SmallHopf.rep_F_pow_apply_eq_zero`
-/

open QuantumGroup ChainFactorization TensorProduct

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The component of `F_i t` in one degree of the first factor. -/
theorem rTensor_proj_comp_tensorRep_F (L W : LusztigRep G ℂ q) (i : I) (x : Λ) :
    (L.proj x).rTensor W.V ∘ₗ RestrictedUq.tensorRep G.isFiniteType L.ρ W.ρ
        (RestrictedUq.F G.latticeDatum ℂ q i 1) =
      (L.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1)).rTensor W.V ∘ₗ
          (L.proj (x + G.root i)).rTensor W.V +
        TensorProduct.map (L.ρ (RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i)))
          (W.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1)) ∘ₗ (L.proj x).rTensor W.V := by
  have hF := L.proj_comp_rho_F i 1 (x + G.root i)
  rw [one_smul, add_sub_cancel_right] at hF
  have hK : L.proj x ∘ₗ L.ρ (RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i)) =
      L.ρ (RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i)) ∘ₗ L.proj x := by
    refine L.linearMap_ext fun z a ha => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, L.K_apply _ z a ha, map_smul]
    by_cases hz : z = x
    · subst hz
      rw [L.proj_of_mem ha, L.K_apply _ z a ha]
    · rw [L.proj_of_mem_of_ne ha hz, smul_zero, map_zero]
  rw [RestrictedUq.tensorRep_F_one, LinearMap.comp_add, LinearMap.rTensor, LinearMap.rTensor,
    LinearMap.rTensor, ← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, hF, hK]
  simp only [LinearMap.id_comp, LinearMap.comp_id]

/-- A power of `F_i` that kills a product of two weight vectors kills the first of them. -/
theorem rep_F_pow_apply_eq_zero {L W : FreeLusztigRep G ℂ q} {x : Λ} {v : L.obj.V}
    (hv : v ∈ L.obj.weight x) {w : W.obj.V} (hw0 : w ≠ 0) {i : I} {c : ℕ}
    (h : rep (ModuliGenerators.tensorObj L W) (F G q i ^ c) (v ⊗ₜ w) = 0) :
    rep L (F G q i ^ c) v = 0 := by
  let T : Module.End ℂ (L.obj.V ⊗[ℂ] W.obj.V) := RestrictedUq.tensorRep G.isFiniteType L.obj.ρ
    W.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1)
  have key (c : ℕ) : (L.obj.proj (x - c • G.root i)).rTensor W.obj.V ((T ^ c) (v ⊗ₜ w)) =
      rep L (F G q i ^ c) v ⊗ₜ w ∧
      ∀ n > c, (L.obj.proj (x - n • G.root i)).rTensor W.obj.V ((T ^ c) (v ⊗ₜ w)) = 0 := by
    induction c with
    | zero =>
      refine ⟨by simp [L.obj.proj_of_mem hv], fun n hn => ?_⟩
      rw [pow_zero, Module.End.one_apply, LinearMap.rTensor_tmul,
        L.obj.proj_of_mem_of_ne hv fun h => ?_, TensorProduct.zero_tmul]
      have h1 := congrArg (G.coroot i) h
      rw [map_sub, map_nsmul, G.coroot_root, G.cartan.cartan_diag, nsmul_eq_mul] at h1
      omega
    | succ c ih =>
      have h1 (n : ℕ) (h2 : (L.obj.proj (x - (n + 1) • G.root i)).rTensor W.obj.V
          ((T ^ c) (v ⊗ₜ w)) = 0) : (L.obj.proj (x - (n + 1) • G.root i)).rTensor W.obj.V
            ((T ^ (c + 1)) (v ⊗ₜ w)) = (L.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1)).rTensor
              W.obj.V ((L.obj.proj (x - n • G.root i)).rTensor W.obj.V ((T ^ c) (v ⊗ₜ w))) := by
        have h3 := LinearMap.congr_fun (rTensor_proj_comp_tensorRep_F L.obj W.obj i
          (x - (n + 1) • G.root i)) ((T ^ c) (v ⊗ₜ w))
        rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          h2, map_zero, add_zero, succ_nsmul, ← sub_sub, sub_add_cancel] at h3
        rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
        exact h3
      refine ⟨?_, fun n hn => ?_⟩
      · rw [h1 c (ih.2 _ c.lt_succ_self), ih.1, LinearMap.rTensor_tmul, pow_succ', map_mul]
        rfl
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hn)
        rw [h1 n (ih.2 _ (by omega)), ih.2 n (by omega), map_zero]
  by_contra h0
  have h1 := (key c).1
  rw [map_pow] at h
  rw [show (T ^ c) (v ⊗ₜ w) = 0 from h, map_zero] at h1
  exact SatakeTheory.tmul_ne_zero h0 hw0 h1.symm

end StatementNotions.SmallHopf

end
