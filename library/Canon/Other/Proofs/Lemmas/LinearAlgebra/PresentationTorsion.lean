import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.ParityVanishing
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Congruence
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Groups presented by a symmetric integer matrix

A group presented by a matrix congruent to `B ⊕ 0`, `B` non-singular with `k` zero rows, has the
cokernel of `B` as torsion and rank `k`; the form of the matrix on witnesses of torsion classes is
the form `B⁻¹`. Its homomorphisms to `ℤ/2` are the kernel of the matrix modulo two.

## Main results

* `Canon.exists_torsion_equiv_matrixCokernel`
* `Canon.finrank_addMonoidHom_zmod_two`
-/

noncomputable section

open Finset Matrix

namespace Canon

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] {A : Matrix ι ι ℤ}
  {φ : (ι → ℤ) →+ G}

/-- The torsion of a group presented by a matrix congruent to `B ⊕ 0` is the cokernel of `B`, with
the form of `B⁻¹` on witnesses, and the rank is the number of zero rows. -/
theorem exists_torsion_equiv_matrixCokernel (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) {r k : ℕ} {B : Matrix (Fin r) (Fin r) ℤ}
    (hB0 : B.det ≠ 0)
    (hc : MatrixCongruent A (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ))) :
    Module.finrank ℤ G = k ∧
      ∃ e : MatrixCokernel B ≃+ Submodule.torsion ℤ G, ∀ y : Fin r → ℤ,
        ∃ (x w : ι → ℤ) (c : ℤ), c ≠ 0 ∧ φ x = e (Submodule.Quotient.mk y) ∧
          A *ᵥ w = c • x ∧ ((x ⬝ᵥ w : ℤ) : ℚ) / c = dualPairing B y y := by
  classical
  obtain ⟨P, Q, hPQ, hQP, hD⟩ := hc
  set D : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ := fromBlocks B 0 0 0 with hDdef
  have hAQ : A = Qᵀ * D * Q := by
    calc A = (P * Q)ᵀ * A * (P * Q) := by simp [hPQ]
      _ = Qᵀ * (Pᵀ * A * P) * Q := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * D * Q := by rw [hD]
  have hQt : Pᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQP, transpose_one]
  have hPt : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  have hAP : ∀ v : Fin r ⊕ Fin k → ℤ, A *ᵥ (P *ᵥ v) = Qᵀ *ᵥ (D *ᵥ v) := fun v => by
    rw [hAQ, mulVec_mulVec, Matrix.mul_assoc, hQP, Matrix.mul_one, mulVec_mulVec]
  let ψ : (Fin r ⊕ Fin k → ℤ) →ₗ[ℤ] G :=
    (φ.comp Qᵀ.mulVecLin.toAddMonoidHom).toIntLinearMap
  have hψ : ∀ z, ψ z = φ (Qᵀ *ᵥ z) := fun _ => rfl
  have hψsurj : Function.Surjective ψ := fun g => by
    obtain ⟨x, rfl⟩ := hφ g
    exact ⟨Pᵀ *ᵥ x, by rw [hψ, mulVec_mulVec, hPt, one_mulVec]⟩
  have hψ0 : ∀ (a : Fin r → ℤ) (b : Fin k → ℤ),
      ψ (Sum.elim a b) = 0 ↔ (∃ v, B *ᵥ v = a) ∧ b = 0 := by
    intro a b
    rw [hψ, hker]
    constructor
    · rintro ⟨u, hu⟩
      have h : D *ᵥ (Q *ᵥ u) = Sum.elim a b := by
        have h := congrArg (Pᵀ *ᵥ ·) hu
        rw [hAQ] at h
        simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hQt, Matrix.one_mul, one_mulVec] using h
      rw [hDdef, fromBlocks_mulVec] at h
      refine ⟨⟨(Q *ᵥ u) ∘ Sum.inl, funext fun i => ?_⟩, funext fun j => ?_⟩
      · simpa using congrFun h (Sum.inl i)
      · simpa using (congrFun h (Sum.inr j)).symm
    · rintro ⟨⟨v, rfl⟩, rfl⟩
      refine ⟨P *ᵥ Sum.elim v 0, ?_⟩
      rw [hAP, hDdef, fromBlocks_mulVec]
      simp
  -- the two projections
  let ψl : (Fin r → ℤ) →ₗ[ℤ] G := ψ ∘ₗ
    { toFun := fun a => Sum.elim a 0
      map_add' := fun a a' => by funext i; rcases i with i | i <;> simp
      map_smul' := fun c a => by funext i; rcases i with i | i <;> simp }
  have hψl : ∀ a, ψl a = 0 ↔ a ∈ LinearMap.range B.mulVecLin := fun a => by
    rw [mem_range_mulVecLin, show ψl a = ψ (Sum.elim a 0) from rfl, hψ0]
    simp
  let em : MatrixCokernel B →ₗ[ℤ] G := (LinearMap.range B.mulVecLin).liftQ ψl fun a ha =>
    LinearMap.mem_ker.2 ((hψl a).2 ha)
  have hem : ∀ a, em (Submodule.Quotient.mk a) = ψ (Sum.elim a 0) := fun _ => rfl
  have hinj : Function.Injective em := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a
    induction a using Submodule.Quotient.induction_on with | H a => ?_
    exact fun ha => (Submodule.Quotient.mk_eq_zero _).2 ((hψl a).1 ha)
  have hdet : ∀ a : Fin r → ℤ, B.det • em (Submodule.Quotient.mk a) = 0 := fun a => by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2
      (mem_range_mulVecLin.2 ⟨B.adjugate *ᵥ a, by
        rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩), map_zero]
  have hrange : LinearMap.range em = Submodule.torsion ℤ G := by
    refine le_antisymm ?_ fun g hg => ?_
    · rintro _ ⟨a, rfl⟩
      induction a using Submodule.Quotient.induction_on with | H a => ?_
      exact ⟨⟨B.det, mem_nonZeroDivisors_of_ne_zero hB0⟩, hdet a⟩
    · obtain ⟨z, rfl⟩ := hψsurj g
      obtain ⟨⟨c, hc0⟩, hcz⟩ := hg
      have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
      have h0 : ψ (Sum.elim (c • (z ∘ Sum.inl)) (c • (z ∘ Sum.inr))) = 0 := by
        rw [show Sum.elim (c • (z ∘ Sum.inl)) (c • (z ∘ Sum.inr)) = c • z from
          funext fun i => by rcases i with i | i <;> rfl, map_smul]
        exact hcz
      have hb : z ∘ Sum.inr = 0 :=
        (smul_eq_zero.1 ((hψ0 _ _).1 h0).2).resolve_left (nonZeroDivisors.ne_zero hc0)
      exact ⟨Submodule.Quotient.mk (z ∘ Sum.inl), by rw [hem, ← hb, ← hz]⟩
  let e : MatrixCokernel B ≃+ Submodule.torsion ℤ G :=
    ((LinearEquiv.ofInjective em hinj).trans (LinearEquiv.ofEq _ _ hrange)).toAddEquiv
  have he : ∀ a, ((e a : Submodule.torsion ℤ G) : G) = em a := fun _ => rfl
  refine ⟨?_, e, fun y => ?_⟩
  · -- the rank
    let pr : (Fin r ⊕ Fin k → ℤ) →ₗ[ℤ] (Fin k → ℤ) := LinearMap.funLeft ℤ ℤ Sum.inr
    have hle : LinearMap.ker ψ ≤ LinearMap.ker pr := fun z hz => by
      rw [LinearMap.mem_ker, ← Sum.elim_comp_inl_inr z, hψ0] at hz
      exact LinearMap.mem_ker.2 hz.2
    let π : G →ₗ[ℤ] (Fin k → ℤ) :=
      ((LinearMap.ker ψ).liftQ pr hle) ∘ₗ (ψ.quotKerEquivOfSurjective hψsurj).symm.toLinearMap
    have hπ : ∀ z, π (ψ z) = z ∘ Sum.inr := fun z => by
      show (LinearMap.ker ψ).liftQ pr hle ((ψ.quotKerEquivOfSurjective hψsurj).symm (ψ z)) = _
      rw [show ψ z = ψ.quotKerEquivOfSurjective hψsurj (Submodule.Quotient.mk z) from rfl,
        LinearEquiv.symm_apply_apply]
      rfl
    have hπsurj : Function.Surjective π := fun b => ⟨ψ (Sum.elim 0 b), by rw [hπ]; rfl⟩
    have hπker : LinearMap.ker π = Submodule.torsion ℤ G := by
      rw [← hrange]
      refine le_antisymm (fun g hg => ?_) ?_
      · obtain ⟨z, rfl⟩ := hψsurj g
        rw [LinearMap.mem_ker, hπ] at hg
        exact ⟨Submodule.Quotient.mk (z ∘ Sum.inl), by rw [hem, ← hg, Sum.elim_comp_inl_inr]⟩
      · rintro _ ⟨a, rfl⟩
        induction a using Submodule.Quotient.induction_on with | H a => ?_
        rw [hem, LinearMap.mem_ker, hπ]
        rfl
    have : Module.Finite ℤ G := Module.Finite.of_surjective ψ hψsurj
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker π)
    rw [(π.quotKerEquivOfSurjective hπsurj).finrank_eq, Module.finrank_fin_fun, hπker,
      Module.finrank_eq_zero_iff_isTorsion.2 Submodule.torsion_isTorsion, add_zero] at h
    exact h.symm
  · refine ⟨Qᵀ *ᵥ Sum.elim y 0, P *ᵥ Sum.elim (B.adjugate *ᵥ y) 0, B.det, hB0, rfl, ?_, ?_⟩
    · rw [hAP, hDdef, fromBlocks_mulVec, ← mulVec_smul]
      congr 1
      funext i
      rcases i with i | i <;> simp [mulVec_mulVec, mul_adjugate]
    · have hd : (Qᵀ *ᵥ Sum.elim y 0) ⬝ᵥ (P *ᵥ Sum.elim (B.adjugate *ᵥ y) 0) =
          y ⬝ᵥ B.adjugate *ᵥ y := by
        rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hQP, one_mulVec]
        simp [dotProduct, Fintype.sum_sum_type]
      rw [hd, ← dualPairing_mulVec_right hB0, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        dualPairing_smul_right, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hB0)]

/-- The homomorphisms to `ℤ/2` of a group presented by a symmetric matrix are as many as the
vectors in the kernel of the matrix modulo two. -/
theorem finrank_addMonoidHom_zmod_two (hA : A.IsSymm) (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) :
    Module.finrank (ZMod 2) (G →+ ZMod 2) = Module.finrank (ZMod 2) (parityKernel A) := by
  classical
  let res : (G →+ ZMod 2) →+ (ι → ZMod 2) :=
    { toFun := fun f i => f (φ (Pi.single i 1))
      map_zero' := rfl
      map_add' := fun f g => rfl }
  have hval : ∀ (f : G →+ ZMod 2) (v : ι → ℤ), f (φ v) = ∑ i, (v i : ZMod 2) * res f i := by
    intro f v
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => zsmul_eq_mul _ _
  have hmem : ∀ c : ι → ZMod 2, c ∈ parityKernel A ↔
      ∀ u, ∑ i, (((A *ᵥ u) i : ℤ) : ZMod 2) * c i = 0 := by
    intro c
    simp only [parityKernel, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
    refine ⟨fun h u => ?_, fun h j => ?_⟩
    · calc ∑ i, (((A *ᵥ u) i : ℤ) : ZMod 2) * c i
          = ∑ j, (u j : ZMod 2) * (A.map Int.cast *ᵥ c) j := by
            simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
              Finset.mul_sum, Matrix.map_apply]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [hA.apply j i]; ring
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]
    · have hj := h (Pi.single j 1)
      rw [mulVec_single_one] at hj
      simpa [mulVec, dotProduct, Matrix.col_apply, hA.apply] using hj
  let res' : (G →+ ZMod 2) →ₗ[ZMod 2] parityKernel A :=
    LinearMap.codRestrict (parityKernel A) (res.toZModLinearMap 2) fun f => (hmem _).2 fun u => by
      show ∑ i, _ * res f i = 0
      rw [← hval, (hker _).2 ⟨u, rfl⟩, map_zero]
  refine (LinearEquiv.ofBijective res' ⟨fun f g h => ?_, fun c => ?_⟩).finrank_eq
  · refine AddMonoidHom.ext fun a => ?_
    obtain ⟨v, rfl⟩ := hφ a
    have h' : res f = res g := congrArg Subtype.val h
    rw [hval, hval, h']
  · let f : (ι → ℤ) →+ ZMod 2 :=
      { toFun := fun v => ∑ i, (v i : ZMod 2) * c.1 i
        map_zero' := by simp
        map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib] }
    have hf : φ.ker ≤ f.ker := fun v hv => by
      obtain ⟨u, rfl⟩ := (hker v).1 hv
      exact (hmem _).1 c.2 u
    refine ⟨φ.liftOfSurjective hφ ⟨f, hf⟩, Subtype.ext (funext fun i => ?_)⟩
    show φ.liftOfSurjective hφ ⟨f, hf⟩ (φ (Pi.single i 1)) = c.1 i
    rw [AddMonoidHom.liftOfSurjective]
    refine (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_
    simp [f, Pi.single_apply]

omit [DecidableEq ι] in
/-- A vector with even image under a symmetric matrix and value not divisible by four is the
same as a vector in the kernel modulo two on which `i ^ (v A v)` is not one. -/
theorem exists_parityForm_ne_one_iff (hA : A.IsSymm) :
    (∃ x ∈ parityKernel A, parityForm A x ≠ 1) ↔
      ∃ y : ι → ℤ, (∀ i, (2 : ℤ) ∣ (A *ᵥ y) i) ∧ ¬(4 : ℤ) ∣ y ⬝ᵥ (A *ᵥ y) := by
  have hone : ∀ y : ι → ℤ, parityWeight A y = 1 ↔ (4 : ℤ) ∣ y ⬝ᵥ (A *ᵥ y) := fun y => by
    exact Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd _
  refine ⟨fun ⟨x, hx, hne⟩ => ⟨zmodTwoVec x, fun i => even_iff_two_dvd.1 (mem_parityKernel.1 hx i),
    fun h => hne ((hone _).2 h)⟩, fun ⟨y, hy, h4⟩ => ⟨fun i => (y i : ZMod 2), ?_, ?_⟩⟩
  · simp only [parityKernel, LinearMap.mem_ker, mulVecLin_apply]
    funext i
    rw [Pi.zero_apply, ← (ZMod.intCast_zmod_eq_zero_iff_dvd ((A *ᵥ y) i) 2).2 (hy i)]
    simp [mulVec, dotProduct]
  · obtain ⟨w, hw⟩ : ∃ w, y = zmodTwoVec (fun i => (y i : ZMod 2)) + (2 : ℤ) • w :=
      ⟨fun i => y i / 2, funext fun i => by
        simp only [zmodTwoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_intCast]
        exact (Int.emod_add_mul_ediv (y i) 2).symm⟩
    rw [parityForm, ← parityWeight_add_two_smul hA _ w, ← hw]
    exact fun h => h4 ((hone y).1 h)

end Canon

end
