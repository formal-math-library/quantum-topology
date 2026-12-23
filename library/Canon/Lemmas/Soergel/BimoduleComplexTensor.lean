/-
The tensor product of complexes of bimodules over polynomial rings.
-/
import Canon.Soergel.Singular.Basic

/-!
# The tensor product of complexes of bimodules

The modules over polynomial rings of a complex of bimodules are given by commuting operators, one
for each variable.  The tensor product of two complexes over the ring in the middle is Mathlib's
tensor product of modules over this polynomial ring, with the outer operators on the two factors,
the total degrees and the differential with the sign of the homological degree of the first factor.

## Main results

* `Soergel.GradedBimoduleComplex.exists_linearEquiv_tensor`.
-/

open TensorProduct MvPolynomial

namespace Soergel.GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}

/-- **The tensor product over the polynomial ring in the middle**: an element `m ⊗ n` goes to its
class.  The left variables act on `m` and the right ones on `n`, the degrees are added, and the
differential is `d m ⊗ n + (-1) ^ b m ⊗ d n` for `m` of homological degree `b`. -/
theorem exists_linearEquiv_tensor (M : GradedBimoduleComplex k wl wm) (N : GradedBimoduleComplex k wm wr)
    [Module (MvPolynomial κ k) M.carrier] [IsScalarTower k (MvPolynomial κ k) M.carrier]
    [Module (MvPolynomial κ k) N.carrier] [IsScalarTower k (MvPolynomial κ k) N.carrier]
    (hM : ∀ j (m : M.carrier), (X j : MvPolynomial κ k) • m = M.xr j m)
    (hN : ∀ j (n : N.carrier), (X j : MvPolynomial κ k) • n = N.xl j n) :
    ∃ e : M.carrier ⊗[MvPolynomial κ k] N.carrier ≃ₗ[k] (M.tensor N).carrier, ∀ m n,
      (∀ i, (M.tensor N).xl i (e (m ⊗ₜ n)) = e (M.xl i m ⊗ₜ n)) ∧
      (∀ i, (M.tensor N).xr i (e (m ⊗ₜ n)) = e (m ⊗ₜ N.xr i n)) ∧
      ∀ a b, m ∈ M.piece a b →
        (M.tensor N).d (e (m ⊗ₜ n)) = e (M.d m ⊗ₜ n) + b.negOnePow • e (m ⊗ₜ N.d n) ∧
        ∀ a' b', n ∈ N.piece a' b' → e (m ⊗ₜ n) ∈ (M.tensor N).piece (a + a') (b + b') := by
  let π : M.carrier ⊗[k] N.carrier →ₗ[k] (M.tensor N).carrier := (tensorKer M N).mkQ
  have hπ : Function.Surjective π := (tensorKer M N).mkQ_surjective
  have hq (p : MvPolynomial κ k) : ∀ m n, π ((p • m) ⊗ₜ n) = π (m ⊗ₜ (p • n)) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro m n
      rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul, smul_tmul]
    | add p p' h h' => exact fun m n => by simp [add_smul, add_tmul, tmul_add, h, h']
    | mul_X p j h =>
      intro m n
      rw [mul_smul, h, hM, mul_comm, mul_smul, hN]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨j, m, p • n, rfl⟩)
  let g : M.carrier ⊗[MvPolynomial κ k] N.carrier →+ (M.tensor N).carrier :=
    liftAddHom (.mk' (fun m => (π ∘ₗ TensorProduct.mk k _ _ m).toAddMonoidHom)
      fun m m' => by ext; simp) hq
  let f : (M.tensor N).carrier →ₗ[k] M.carrier ⊗[MvPolynomial κ k] N.carrier :=
    (tensorKer M N).liftQ (mapOfCompatibleSMul (MvPolynomial κ k) k k _ _) (Submodule.span_le.2 (by
      rintro _ ⟨j, m, n, rfl⟩
      simp [← hM, ← hN, smul_tmul]))
  have hg : Function.LeftInverse g f := fun x => by
    obtain ⟨t, rfl⟩ := hπ x
    induction t with
    | zero => simp
    | add t t' h h' => rw [map_add, map_add, map_add, h, h']
    | tmul m n => rfl
  have hf : Function.Surjective f := .of_comp (g := π)
    (mapOfCompatibleSMul_surjective (MvPolynomial κ k) k k M.carrier N.carrier)
  let e := (LinearEquiv.ofBijective f ⟨hg.injective, hf⟩).symm
  have he m n : e (m ⊗ₜ n) = π (m ⊗ₜ n) := (LinearEquiv.symm_apply_eq _).2 rfl
  refine ⟨e, fun m n => ⟨fun i => ?_, fun i => ?_, fun a b hm => ⟨?_, fun a' b' hn => ?_⟩⟩⟩
  · rw [he, he]
    rfl
  · rw [he, he]
    rfl
  · rw [he, he, he, Units.smul_def, ← Int.cast_smul_eq_zsmul k, ← map_smul, ← map_add, smul_tmul',
      ← M.sign_of_mem hm]
    rfl
  · rw [he]
    exact ⟨_, tmul_mem_internalPiece M N hm hn rfl rfl, rfl⟩

end Soergel.GradedBimoduleComplex
