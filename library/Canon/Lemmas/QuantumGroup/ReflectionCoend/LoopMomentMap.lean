/-
The moment map of a loop is the quantum moment map of the torus with one hole.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.Checks.ChainFactorization.TwistValue
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Canon.Lemmas.QuantumGroup.ReflectionCoend.PuncturedTorus

/-!
# The moment map of a loop and the boundary of the punctured torus

At a root of unity of odd order the algebra of a loop is the moduli algebra of the torus with one
hole for `GL_N`.  The moment map of the loop is then the matrix of the boundary, read the other way
round, times `q ^ (2 N)`.

* `QuantumGroup.ReflectionCoend.twistSqInv_glVector`: the inverse square of the twist on `ℂ ^ N`.
* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.exists_algEquiv_momentMap`: the two moment maps.
-/

open SourceTargetQuiver TensorProduct ChainFactorization FurtherNotions.ModuliAlgebra
open FurtherTheory.CharacterVariety QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open ShortProofs

namespace QuantumGroup.ReflectionCoend

/-- The sum of the positive roots of `GL_N` is `(N - 1, N - 3, …, 1 - N)`. -/
theorem twoRho_gl {N : ℕ} (a : Fin N) : (gl N).twoRho a = N - 1 - 2 * a := by
  have h1 (p : Fin (N - 1)) : (gl N).twoRho (lowIdx p) - (gl N).twoRho (highIdx p) = 2 :=
    (gl N).coroot_sum_twoRho_smul_root p
  obtain ⟨c, hc⟩ : ∃ c, ∀ b : Fin N, (gl N).twoRho b = c - 2 * b := by
    refine ⟨(gl N).twoRho ⟨0, a.pos⟩, fun ⟨n, hn⟩ => ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      have h := h1 ⟨n, by omega⟩
      have h' := ih (by omega)
      change (gl N).twoRho ⟨n, _⟩ - (gl N).twoRho ⟨n + 1, hn⟩ = 2 at h
      push_cast at h' ⊢
      linarith
  have h2 : ∑ b, (gl N).twoRho b = 0 := by
    simp_rw [ReductiveDatum.twoRho, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.smul_sum]
    simp [gl]
  have h3 : (N : ℤ) * (c - (N - 1)) = 0 := by
    have h := Finset.sum_range_id_mul_two N
    simp_rw [hc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    rw [Fin.sum_univ_eq_sum_range fun i => (i : ℤ)] at h2
    have h' : (∑ i ∈ Finset.range N, (i : ℤ)) * 2 = N * (N - 1) := by
      rw [← Nat.cast_sum, ← Nat.cast_pred a.pos]
      exact_mod_cast h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  rw [hc, sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by exact_mod_cast a.pos.ne'))]

variable (N : ℕ) (q : ℂˣ)

/-- The inverse square of the twist on the vector representation of `GL_N` is the scalar
`q ^ (2 N)`. -/
theorem twistSqInv_glVector : twistSqInv (glData N q) (glVector N q) = (q : ℂ) ^ (2 * N) • 1 := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv (glData N q) (glVector N q)
  have key (m : ℕ) : ∀ a : Fin N, (a : ℕ) + m + 1 = N →
      twistSqInv (glData N q) (glVector N q) (basisVec q a) =
        (q : ℂ) ^ (2 * N) • basisVec q a := by
    induction m with
    | zero =>
      intro a ha
      have hF (p n) (hn : n ≠ 0) : (glVector N q).obj.ρ
          (RestrictedUq.F (gl N).latticeDatum ℂ q p n) (basisVec q a) = 0 := by
        match n with
        | 0 => exact absurd rfl hn
        | 1 =>
          refine (rho_F_basisVec N q p a).trans (if_neg fun h => ?_)
          have := p.isLt
          have : (a : ℕ) = p := congrArg Fin.val h
          omega
        | n + 2 =>
          exact (congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M.mulVec (Pi.single a 1 : Fin N → ℂ))
            (vectorRep_F_two q p n)).trans (Matrix.zero_mulVec _)
      have hd := Checks.TwistValue.drinfeldOperator_apply_of_forall_F_eq_zero (glData N q)
        (glVector N q) (basisVec_mem_weight N q a) hF
      have hz := finsum_smul_proj_apply (glVector N q)
        (fun x => ((((glData N q).bicharacter x (gl N).twoRho)⁻¹ : ℂˣ) : ℂ))
        (basisVec_mem_weight N q a)
      have e1 : (glData N q).bicharacter (Pi.single a 1) (Pi.single a 1) = q := by
        simp [RibbonDatum.bicharacter, glData, Pi.single_apply]
      have e2 : (glData N q).bicharacter (Pi.single a 1) (gl N).twoRho = q ^ ((1 : ℤ) - N) := by
        have h : (N : ℤ) - 1 - 2 * a = 1 - N := by omega
        simp [RibbonDatum.bicharacter, glData, Pi.single_apply, twoRho_gl, h]
      rw [e1] at hd
      rw [e2] at hz
      simp only [twistSqInv, Module.End.mul_apply, hd, hz, map_smul, smul_smul]
      congr 1
      have e3 : q * (q ^ ((1 : ℤ) - N))⁻¹ = q ^ N := by
        rw [← zpow_neg, ← zpow_one_add, ← zpow_natCast]
        congr 1
        omega
      have e4 := congrArg Units.val (congrArg (· ^ 2) e3)
      push_cast at e4 ⊢
      rw [pow_mul', ← e4]
      ring
    | succ m ih =>
      intro a ha
      let p : Fin (N - 1) := ⟨a, by omega⟩
      have hE : (glVector N q).obj.ρ (RestrictedUq.E (gl N).latticeDatum ℂ q p 1)
          (basisVec q (highIdx p)) = basisVec q a := by
        refine (congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M.mulVec
          (Pi.single (highIdx p) 1 : Fin N → ℂ)) (vectorRep_E q p 1)).trans ?_
        rw [eMat, Matrix.single_mulVec_eq, Pi.single_eq_same, one_mul, one_smul]
        rfl
      have h := LinearMap.congr_fun (f.hom.2.1 (RestrictedUq.E (gl N).latticeDatum ℂ q p 1))
        (basisVec q (highIdx p))
      rw [hf, LinearMap.comp_apply, LinearMap.comp_apply, hE,
        ih (highIdx p) (by rw [val_highIdx]; change (a : ℕ) + 1 + m + 1 = N; omega), map_smul,
        hE] at h
      exact h
  exact (Pi.basisFun ℂ (Fin N)).ext fun a => by
    have h := key (N - 1 - a) a (by omega)
    rw [Pi.basisFun_apply]
    exact h

end QuantumGroup.ReflectionCoend

namespace QuantumGroup

open ReflectionCoend

/-- `DetLocalizedQuantumQuiverAlgebra.momentMap` at a loop is **the quantum moment map of the torus
with one hole**, the boundary read the other way round and multiplied by `q ^ (2 N)`: at a root of
unity of odd order the algebra of the loop is the moduli algebra of that surface for `GL_N`, and
there the two matrices on the vector representation have the product `q ^ (2 N)`. -/
theorem DetLocalizedQuantumQuiverAlgebra.exists_algEquiv_momentMap {N ℓ : ℕ} {q : ℂˣ}
    (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ φ : DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => N) ≃ₐ[ℂ]
        moduliAlgebra (glData N q) 1,
      (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)).map φ =
          vectorMatrix N q (.bInv 0) ∧
        (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)).map φ =
          vectorMatrix N q (.aInv 0) ∧
        (DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => N) 0).map φ *
          FurtherNotions.ModuliAlgebra.entryMatrix (revBasis N q)
            (momentMatrix (glData N q) 1 (glVector N q)) = (q : ℂ) ^ (2 * N) • 1 := by
  obtain ⟨φ, hφ, hφ'⟩ := LocalizedQuantumQuiverAlgebra.exists_algEquiv_moduliAlgebra hℓ hℓ1 hq
    (N := N)
  let e := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q oneLoop fun _ => N
  have he (x) : (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) x).map
      (e.symm.trans φ) = (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) x).map φ :=
    Matrix.ext fun i j => congrArg φ (e.symm_apply_eq.2
      (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q oneLoop (fun _ => N) x i j).symm)
  refine ⟨e.symm.trans φ, (he _).trans hφ, (he _).trans hφ', ?_⟩
  let ψ := (e.symm.trans φ).toAlgHom.mapMatrix (m := Fin N)
  let A : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) :=
    DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)
  let D : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) :=
    DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)
  have hu := DetLocalizedQuantumQuiverAlgebra.isUnit_factors (q := q) (Q := oneLoop)
    (d := fun _ => N) 0
  have hM : DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => N) 0 =
      D * Ring.inverse A * Ring.inverse D * A := by
    ext i j
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
      sourceFactor, targetFactor, A, D]
  have hinv {M l} (hM : IsUnit M) (h : ψ M = vectorMatrix N q l) :
      ψ (Ring.inverse M) = vectorMatrix N q l.inv :=
    left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel M hM, map_one])
      (h ▸ vectorMatrix_mul_inv N q l)
  have hA : ψ A = vectorMatrix N q (.bInv 0) := (he _).trans hφ
  have hD : ψ D = vectorMatrix N q (.aInv 0) := (he _).trans hφ'
  have hA' := hinv (M := A) (by convert hu.1; simp [sourceFactor, A]) hA
  have hD' := hinv (M := D) (by convert hu.2; simp [targetFactor, D]) hD
  have hm : FurtherNotions.ModuliAlgebra.entryMatrix (revBasis N q)
      (momentMatrix (glData N q) 1 (glVector N q)) = (q : ℂ) ^ (2 * N) •
        (vectorMatrix N q (.b 0) * vectorMatrix N q (.aInv 0) * vectorMatrix N q (.bInv 0) *
          vectorMatrix N q (.a 0)) := by
    rw [momentMatrix, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, handleMatrix,
      twistSqInv_glVector, ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def]
    simp only [smul_mul_assoc, one_mul, map_smul, map_mul]
    rfl
  let α : (Matrix (Fin N) (Fin N) (moduliAlgebra (glData N q) 1))ˣ :=
    ⟨vectorMatrix N q (.aInv 0), vectorMatrix N q (.a 0), vectorMatrix_mul_inv N q (.aInv 0),
      vectorMatrix_mul_inv N q (.a 0)⟩
  let β : (Matrix (Fin N) (Fin N) (moduliAlgebra (glData N q) 1))ˣ :=
    ⟨vectorMatrix N q (.b 0), vectorMatrix N q (.bInv 0), vectorMatrix_mul_inv N q (.b 0),
      vectorMatrix_mul_inv N q (.bInv 0)⟩
  have hαβ : α * β * α⁻¹ * β⁻¹ * (β * α * β⁻¹ * α⁻¹) = 1 := by group
  change ψ _ * _ = _
  rw [hM, map_mul, map_mul, map_mul, hA, hA', hD, hD', hm, mul_smul_comm]
  exact congrArg ((q : ℂ) ^ (2 * N) • ·) (congrArg Units.val hαβ)

end QuantumGroup
