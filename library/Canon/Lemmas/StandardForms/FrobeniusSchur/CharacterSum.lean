/-
The regular character of a semisimple algebra and the trace of the antipode of a Hopf algebra.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Canon.Lemmas.Hopf.SplitTraceForm
import Canon.Lemmas.Hopf.SweedlerPeriod
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# The irreducible characters and the trace of the antipode

For a semisimple algebra of finite dimension over an algebraically closed field the trace of left
multiplication is `∑ χ 1 * χ` over the irreducible characters. For an involutory semisimple Hopf
algebra whose dimension is non-zero in the field this character is a left integral with value `1`
at the normalised integral, so Radford's trace formula turns it into the formula of Linchenko and
Montgomery for the trace of the antipode.

## Main results

* `StandardForms.FrobeniusSchur.exists_irreducible_regularCharacter`: the irreducible
  representations and the regular character.
* `StandardForms.FrobeniusSchur.exists_trace_antipode_eq_sum`: the trace of the antipode.
-/

open Coalgebra Matrix

namespace StandardForms.FrobeniusSchur

section Split

open SplitAlgebra

variable {k A ι : Type*} [Field k] [Ring A] [Algebra k A] {d : ι → ℕ} [∀ i, NeZero (d i)]
  (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

/-- The representation on the column space of one block. -/
noncomputable def blockRep (i : ι) : A →ₐ[k] Module.End k (Fin (d i) → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin (d i))).toAlgHom.comp (blockHom e i)

omit [∀ i, NeZero (d i)] in
/-- A block acts by multiplication of a vector by its matrix. -/
theorem blockRep_apply (i : ι) (a : A) (v : Fin (d i) → k) :
    blockRep e i a v = blockHom e i a *ᵥ v := by
  simp [blockRep]

omit [∀ i, NeZero (d i)] in
/-- The character of a block is its trace. -/
theorem trace_blockRep (i : ι) (a : A) :
    LinearMap.trace k (Fin (d i) → k) (blockRep e i a) = blockTrace e i a := by
  rw [blockTrace_apply, ← Matrix.trace_toLin'_eq]
  rfl

/-- The representation on the column space of a block is irreducible. -/
theorem isIrreducibleRep_blockRep (i : ι) : Hopf.IsIrreducibleRep (blockRep e i) := by
  classical
  refine ⟨inferInstance, fun W hW => ?_⟩
  rcases eq_or_ne W ⊥ with h | h
  · exact Or.inl h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  refine Or.inr (Submodule.eq_top_iff'.2 fun u => ?_)
  have hu := hW (e.symm (Pi.single i (vecMulVec u (Pi.single j (v j)⁻¹)))) v hv
  rwa [blockRep_apply, blockHom_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same,
    vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ hj, MulOpposite.op_one, one_smul] at hu

/-- The irreducible characters of the blocks are distinct. -/
theorem injective_trace_blockRep :
    Function.Injective fun i (a : A) => LinearMap.trace k (Fin (d i) → k) (blockRep e i a) := by
  classical
  intro i j h
  have h' := congrFun h (blockUnit e i)
  simp only [trace_blockRep, blockTrace_blockUnit, if_true] at h'
  by_contra hij
  rw [if_neg (Ne.symm hij)] at h'
  exact one_ne_zero h'

/-- A column in the block `i`, as an element of the algebra. -/
noncomputable def blockColumn [DecidableEq ι] (i : ι) : (Fin (d i) → k) →ₗ[k] A :=
  e.symm.toLinearMap ∘ₗ LinearMap.single k (fun i => Matrix (Fin (d i)) (Fin (d i)) k) i ∘ₗ
    (vecMulVecBilin k k).flip (Pi.single (0 : Fin (d i)) (1 : k))

/-- A column of a block, evaluated. -/
theorem blockColumn_apply [DecidableEq ι] (i : ι) (c : Fin (d i) → k) :
    blockColumn e i c = e.symm (Pi.single i (vecMulVec c (Pi.single 0 1))) := rfl

/-- The columns of a block are carried to one another by left multiplication. -/
theorem mul_blockColumn [DecidableEq ι] (i : ι) (a : A) (c : Fin (d i) → k) :
    a * blockColumn e i c = blockColumn e i (blockHom e i a *ᵥ c) := by
  apply e.injective
  simp only [blockColumn_apply, map_mul, AlgEquiv.apply_symm_apply]
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [mul_vecMulVec, blockHom_apply]
  · simp [Pi.single_eq_of_ne h]

/-- An irreducible representation is equivalent to the one on the column space of some block. -/
theorem exists_blockRep_equiv [Finite ι] {V : Type*} [AddCommGroup V] [Module k V]
    (σ : A →ₐ[k] Module.End k V) (hσ : Hopf.IsIrreducibleRep σ) :
    ∃ (i : ι) (f : (Fin (d i) → k) ≃ₗ[k] V), ∀ a c, σ a (f c) = f (blockRep e i a c) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i, c, v, hv⟩ : ∃ i c v, σ (blockColumn e i c) v ≠ 0 := by
    by_contra! h
    have h0 : ∀ i c, σ (blockColumn e i c) = 0 := fun i c => LinearMap.ext (h i c)
    have h1 : (1 : A) = ∑ i, ∑ u,
        blockColumn e i (Pi.single u 1) * e.symm (Pi.single i (Matrix.single 0 u 1)) := by
      simp only [blockColumn_apply, ← map_mul, ← Pi.single_mul,
        ← Matrix.single_eq_single_vecMulVec_single,
        Matrix.single_mul_single_same, mul_one, ← map_sum]
      apply e.injective
      rw [map_one, AlgEquiv.apply_symm_apply]
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
        simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hj)]) (by simp)]
      simp only [Finset.sum_apply, Pi.single_eq_same, Pi.one_apply]
      ext a b
      rw [Matrix.one_apply, Matrix.sum_apply, Finset.sum_eq_single a
        (fun u _ hu => by simp [hu]) (by simp)]
      by_cases hab : a = b <;> simp [hab]
    have := hσ.1
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    apply hw
    have h2 : σ 1 = 0 := by
      rw [h1, map_sum]
      simp [map_sum, map_mul, h0]
    simpa using LinearMap.congr_fun h2 w
  let φ : (Fin (d i) → k) →ₗ[k] V :=
    LinearMap.applyₗ v ∘ₗ σ.toLinearMap ∘ₗ blockColumn e i
  have hφ : ∀ a c, σ a (φ c) = φ (blockRep e i a c) := fun a c => by
    simp [φ, blockRep_apply, ← mul_blockColumn, ← Module.End.mul_apply, ← map_mul]
  have hker : LinearMap.ker φ = ⊥ := by
    refine ((isIrreducibleRep_blockRep e i).2 _ fun a w hw => ?_).resolve_right fun h => hv ?_
    · rw [LinearMap.mem_ker] at hw ⊢
      rw [← hφ, hw, map_zero]
    · exact LinearMap.mem_ker.1 (show c ∈ LinearMap.ker φ by rw [h]; trivial)
  have hrange : LinearMap.range φ = ⊤ := by
    refine (hσ.2 _ ?_).resolve_left fun h => hv ?_
    · rintro a _ ⟨w, rfl⟩
      exact ⟨_, (hφ a w).symm⟩
    · exact (Submodule.mem_bot k).1 (h ▸ LinearMap.mem_range_self φ c)
  exact ⟨i, LinearEquiv.ofBijective φ
    ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩, hφ⟩

/-- The trace of left multiplication is `∑ (d i) t i` over the block traces `t i`. -/
theorem trace_mulLeft_eq_sum [Fintype ι] (a : A) :
    LinearMap.trace k A (LinearMap.mulLeft k a) = ∑ i, (d i : k) * blockTrace e i a := by
  classical
  have : FiniteDimensional k A := e.symm.toLinearEquiv.finiteDimensional
  let p : Module.Dual k A := LinearMap.trace k A ∘ₗ LinearMap.mul k A
  have hp : ∀ x y, p (x * y) = p (y * x) := fun x y => by
    change LinearMap.trace k A (LinearMap.mulLeft k (x * y)) =
      LinearMap.trace k A (LinearMap.mulLeft k (y * x))
    rw [LinearMap.mulLeft_mul, LinearMap.mulLeft_mul, LinearMap.trace_comp_comm']
  have hunit : ∀ i, p (blockUnit e i) = (d i : k) := fun i => by
    have hL : LinearMap.mulLeft k (blockUnit e i) = ∑ u, dualTensorHom k A A
        (((Matrix.entryLinearMap k k (0 : Fin (d i)) u) ∘ₗ (blockHom e i).toLinearMap) ⊗ₜ[k]
          e.symm (Pi.single i (Matrix.single 0 u 1))) := by
      refine LinearMap.ext fun x => e.injective ?_
      simp only [LinearMap.sum_apply, dualTensorHom_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, blockUnit, map_mul, map_sum, map_smul,
        AlgEquiv.apply_symm_apply, AlgHom.toLinearMap_apply, blockHom_apply]
      funext j
      rcases eq_or_ne j i with rfl | h
      · ext a b
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_eq_same,
          Matrix.sum_apply, Matrix.smul_apply, Matrix.entryLinearMap_apply]
        by_cases ha : (0 : Fin (d j)) = a
        · subst ha
          rw [Finset.sum_eq_single b (fun u _ hu => by simp [hu]) (by simp)]
          simp
        · simp [Matrix.mul_apply, ha]
      · simp [Pi.single_eq_of_ne h]
    change LinearMap.trace k A (LinearMap.mulLeft k _) = _
    rw [hL, map_sum]
    simp [LinearMap.trace_eq_contract_apply, contractLeft_apply, blockHom_apply]
  have h := LinearMap.congr_fun (eq_sum_smul_blockTrace e hp) a
  simp only [p, hunit, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  exact h

end Split

/-- A semisimple algebra of finite dimension over an algebraically closed field has finitely many
irreducible characters, all realised on spaces `k ^ d`, and the trace of left multiplication is
`∑ χ 1 * χ` over them. -/
theorem exists_irreducible_regularCharacter (k A : Type*) [Field k] [IsAlgClosed k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [IsSemisimpleRing A] :
    ∃ (m : ℕ) (d : Fin m → ℕ) (ρ : ∀ i, A →ₐ[k] Module.End k (Fin (d i) → k)),
      (∀ i, Hopf.IsIrreducibleRep (ρ i)) ∧
      (Function.Injective fun i (a : A) => LinearMap.trace k (Fin (d i) → k) (ρ i a)) ∧
      (∀ (e : ℕ) (σ : A →ₐ[k] Module.End k (Fin e → k)),
        Hopf.IsIrreducibleRep σ → ∃ i, ∀ a : A,
          LinearMap.trace k (Fin e → k) (σ a) = LinearMap.trace k (Fin (d i) → k) (ρ i a)) ∧
      ∀ a : A, LinearMap.trace k A (LinearMap.mulLeft k a) =
        ∑ i, LinearMap.trace k (Fin (d i) → k) (ρ i 1) *
          LinearMap.trace k (Fin (d i) → k) (ρ i a) := by
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  refine ⟨m, d, blockRep e, isIrreducibleRep_blockRep e, injective_trace_blockRep e,
    fun n σ hσ => ?_, fun a => ?_⟩
  · obtain ⟨i, f, hf⟩ := exists_blockRep_equiv e σ hσ
    refine ⟨i, fun a => ?_⟩
    rw [← LinearMap.trace_conj' (blockRep e i a) f]
    exact congrArg _ (LinearMap.ext fun v => by simp [LinearEquiv.conj_apply, ← hf])
  · rw [trace_mulLeft_eq_sum e a]
    simp [trace_blockRep]

/-- In a semisimple Hopf algebra over an algebraically closed field whose antipode is an
involution and whose dimension is non-zero in the field there are finitely many irreducible
characters, and the trace of the antipode is the sum over them of `ν₂ χ * χ 1`. -/
theorem exists_trace_antipode_eq_sum {k H : Type*} [Field k] [IsAlgClosed k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (ρ : ∀ i, H →ₐ[k] Module.End k (Fin (d i) → k)),
      (∀ i, Hopf.IsIrreducibleRep (ρ i)) ∧
      (Function.Injective fun i (h : H) => LinearMap.trace k (Fin (d i) → k) (ρ i h)) ∧
      (∀ (e : ℕ) (σ : H →ₐ[k] Module.End k (Fin e → k)),
        Hopf.IsIrreducibleRep σ → ∃ i, ∀ h : H,
          LinearMap.trace k (Fin e → k) (σ h) = LinearMap.trace k (Fin (d i) → k) (ρ i h)) ∧
      LinearMap.trace k H (HopfAlgebra.antipode k) =
        ∑ i, Hopf.frobeniusSchurIndicator 2 (ρ i) *
          LinearMap.trace k (Fin (d i) → k) (ρ i 1) := by
  obtain ⟨m, d, ρ, hirr, hinj, hall, hreg⟩ := exists_irreducible_regularCharacter k H
  refine ⟨m, d, ρ, hirr, hinj, hall, ?_⟩
  have hμ : Hopf.IsLeftIntegralOn k (Hopf.traceFunctional k H) :=
    Hopf.rid_lTensor_traceFunctional_comul_of_field
  have h1 : Hopf.traceFunctional k H (Hopf.normalizedIntegral k H) = 1 := by
    rw [Hopf.traceFunctional_apply_of_right_integral
      (Hopf.isRightIntegral_normalizedIntegral k H), Hopf.counit_normalizedIntegral]
  rw [← Hopf.apply_mul'_comul_eq_trace_antipode hS hd
      (Hopf.isLeftIntegral_normalizedIntegral k H) hμ h1,
    Hopf.traceFunctional_apply, Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id,
    hreg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hopf.frobeniusSchurIndicator, Hopf.sweedlerPower, Hopf.convPow_id_two_apply, mul_comm]

end StandardForms.FrobeniusSchur
