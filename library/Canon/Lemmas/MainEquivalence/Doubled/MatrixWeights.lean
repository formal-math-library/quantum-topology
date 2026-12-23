import Canon.Lemmas.MainEquivalence.Doubled.BlockLevi
import Canon.Lemmas.MainEquivalence.Doubled.PairWeights
import Canon.Lemmas.MainEquivalence.Groups.IndependentCoefficients
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.MainEquivalence.GeneralLinear

/-!
# Matrices as a representation of pairs of matrices

Pairs `(a, b)` of invertible matrices act on matrices `x` by `x ↦ a x b⁻¹`.  The coefficients of
this representation are linearly independent.  So it is irreducible also as a representation of the
dual group of a doubled group of type `A`, where its highest weight is the sum of all simple roots.

## Main results

* `MainEquivalence.linearIndependent_pairEntries`: the coefficients are independent.
* `MainEquivalence.DoubledGroup.IsBlockLevi.simple_and_isHighestWeight`: the highest weight.
-/

noncomputable section

open CategoryTheory HopfAlgebra SatakeTheory.Parabolic
open HopfAlgebra.SpecialLinearFunctions (entry)
open scoped TensorProduct

universe u

namespace MainEquivalence

section Entries

variable {k : Type u} [Field k] {n : ℕ}

/-- Functions that take the values of all matrices of determinant one are independent. -/
theorem linearIndependent_of_det_eq_one {A : Type*} [AddCommGroup A] [Module k A]
    {v : Fin (n + 1) → Fin (n + 1) → A}
    (h : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) k, N.det = 1 →
      ∃ f : A →ₗ[k] k, ∀ i j, f (v i j) = N i j) :
    LinearIndependent k fun x : Fin (n + 1) × Fin (n + 1) => v x.1 x.2 := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) k →ₗ[k] k := ∑ x : Fin (n + 1) × Fin (n + 1),
    c x • Matrix.entryLinearMap k k x.1 x.2
  have hF (N) : F N = ∑ x : Fin (n + 1) × Fin (n + 1), c x * N x.1 x.2 := by
    simp [F, LinearMap.sum_apply]
  have hs (i j) : F (Matrix.single i j 1) = c (i, j) := by
    rw [hF, Fintype.sum_eq_single (i, j)]
    · simp
    · rintro ⟨a, b⟩ hab
      rw [Matrix.single_apply_of_ne, mul_zero]
      rintro ⟨rfl, rfl⟩
      exact hab rfl
  have key {N} (hN : N.det = 1) : F N = 0 := by
    obtain ⟨f, hf⟩ := h N hN
    simpa [hF, hf] using congrArg f hc
  have h₁ := key Matrix.det_one
  have h₂ {i j} (hij : i ≠ j) : F (Matrix.single i j 1) = 0 := by
    have := key (Matrix.det_transvection_of_ne i j hij 1)
    rwa [Matrix.transvection, map_add, h₁, zero_add] at this
  rintro ⟨i, j⟩
  rw [← hs]
  rcases ne_or_eq i j with hij | rfl
  · exact h₂ hij
  by_cases hj : ∃ j, i ≠ j
  · obtain ⟨j, hij⟩ := hj
    have := key (N := Matrix.transvection i j 1 * Matrix.transvection j i 1) (by
      rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij,
        Matrix.det_transvection_of_ne j i hij.symm, one_mul])
    rw [Matrix.transvection, Matrix.transvection, add_mul, mul_add, mul_add, one_mul, one_mul,
      mul_one, Matrix.single_mul_single_same, map_add, map_add, map_add, h₁, h₂ hij, h₂ hij.symm]
      at this
    simpa using this
  · push Not at hj
    rw [← h₁]
    congr 1
    ext a b
    rw [← hj a, ← hj b]
    simp

/-- **The coefficients of the action `x ↦ a x b⁻¹`** are linearly independent. -/
theorem linearIndependent_pairEntries {C : Type u} [CommRing C] [HopfAlgebra k C]
    {u : Fin (n + 1) → Fin (n + 1) → C} (hu : IsGeneralLinear (k := k) u) :
    LinearIndependent k fun x : (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) × Fin (n + 1) =>
      u x.1.1 x.2.1 ⊗ₜ[k] antipode k (entry k (n + 1) x.2.2 x.1.2) := by
  have h₁ : LinearIndependent k fun x : Fin (n + 1) × Fin (n + 1) => u x.1 x.2 :=
    linearIndependent_of_det_eq_one fun N hN => by
      obtain ⟨f, hf, -⟩ := hu.existsUnique_map
        ((Matrix.isUnit_iff_isUnit_det N).2 (hN ▸ isUnit_one))
      exact ⟨f.toLinearMap, fun i j => congr($hf i j)⟩
  have h₂ : LinearIndependent k fun x : Fin (n + 1) × Fin (n + 1) =>
      antipode k (entry k (n + 1) x.1 x.2) :=
    linearIndependent_of_det_eq_one (v := fun i j => antipode k (entry k (n + 1) i j))
      fun N hN => by
        have hM : N.adjugate.det = 1 := by rw [Matrix.det_adjugate, hN, one_pow]
        have h : N.adjugate.adjugate = N := by
          have h₁ := N.adjugate.mul_adjugate
          have h₂ := N.mul_adjugate
          rw [hM, one_smul] at h₁
          rw [hN, one_smul] at h₂
          rw [← one_mul N.adjugate.adjugate, ← h₂, mul_assoc, h₁, mul_one]
        let f := SpecialLinearFunctions.lift (k := k) N.adjugate hM
        have hf : f.mapMatrix (SpecialLinearFunctions.generic k (n + 1)) = N.adjugate :=
          Matrix.ext fun i j => SpecialLinearFunctions.lift_entry _ hM i j
        refine ⟨f.toLinearMap, fun i j => ?_⟩
        have := congr($(AlgHom.map_adjugate f (SpecialLinearFunctions.generic k (n + 1))) i j)
        rw [hf, h] at this
        exact (congrArg f (SpecialLinearFunctions.antipodeAlg_entry k _ i j)).trans this
  let s (x : (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) × Fin (n + 1)) :
      (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) × Fin (n + 1) := ((x.1.1, x.2.1), (x.2.2, x.1.2))
  have hs : Function.Injective s := fun x y h => by
    simp only [s, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.2.2) (Prod.ext h.1.2 h.2.1)
  exact (h₁.tmul_of_flat_left h₂).comp s hs

end Entries

/-- The weight of the matrix with one entry in the corner is the sum of all simple roots. -/
theorem pairWeight_zero_last {X : Type*} [AddCommGroup X] {n : ℕ} (β' : Fin (2 * n + 1) → X) :
    pairWeight β' (0, Fin.last n) = ∑ l, β' l :=
  Finset.sum_congr (Finset.filter_true_of_mem fun l _ => by simp; omega) fun _ _ => rfl

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ₂ : Type u} [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P' : Pinning k H' Λ₂}
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {m : Module.Dual ℤ Λ₂ →+ ℤ}

/-- **The matrices are an irreducible representation** of the dual group of a doubled group of
type `A`, and its highest weight is the sum of all simple roots. -/
theorem DoubledGroup.IsBlockLevi.simple_and_isHighestWeight (hGd₂ : IsReductive k Hd₂)
    (hm : Pd₂.IsDominant m) {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ}
    {β : Fin n → Module.Dual ℤ Λ} {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂}
    (hM : M.IsBlockLevi Pd₂ m β β')
    {J : FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m)}
    (b : Module.Basis (Fin (n + 1) × Fin (n + 1)) k J)
    {w : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Fin (n + 1) →
      Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m}
    (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
    (hw : LinearIndependent k fun x : (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) × Fin (n + 1) =>
      w x.1 x.2)
    (ht : ∀ q p, (leviPinning hGd₂ Pd₂ hm).torus (w q p) =
      if q = p then AddMonoidAlgebra.single (pairWeight β' p) 1 else 0) :
    Simple J ∧ (leviPinning hGd₂ Pd₂ hm).toBorelTorus.IsHighestWeight J (∑ i, β' i) := by
  have hJ : Simple J := FDComod.simple_of_linearIndependent b hb hw
  have hν (p) : b p ∈ FDComod.weightSpace (leviPinning hGd₂ Pd₂ hm).torus J (pairWeight β' p) := by
    rw [FDComod.mem_weightSpace, hb, map_sum]
    have h (q) : (leviPinning hGd₂ Pd₂ hm).torus.toCoalgHom.toLinearMap.lTensor J (b q ⊗ₜ w q p) =
        if q = p then b p ⊗ₜ AddMonoidAlgebra.single (pairWeight β' p) 1 else 0 := by
      refine (congrArg (b q ⊗ₜ ·) (ht q p)).trans ?_
      split_ifs with hq
      · rw [hq]
      · exact TensorProduct.tmul_zero _ _
    exact (Finset.sum_congr rfl fun q _ => h q).trans (by simp)
  refine ⟨hJ, isHighestWeight_of_forall_sub_mem (isReductive_levi hGd₂ Pd₂.toBorelTorus m)
    ((Submodule.ne_bot_iff _).2 ⟨b (0, Fin.last n), pairWeight_zero_last β' ▸ hν _, b.ne_zero _⟩)
    fun χ hχ => ?_⟩
  obtain ⟨p, rfl⟩ := FDComod.exists_weight_eq b hν hχ
  have hs : (leviPinning hGd₂ Pd₂ hm).simpleRoots = {α ∈ Pd₂.simpleRoots | m α = 0} :=
    simpleRoots_leviBorelTorus hGd₂ _ hm
  rw [hs, pairWeight, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    fun l : Fin (2 * n + 1) => (p.1 : ℕ) ≤ l ∧ (l : ℕ) < n + 1 + p.2, add_sub_cancel_left]
  refine sum_mem fun l hl => AddSubmonoid.subset_closure
    ⟨hM.isTypeA'.range_eq ▸ ⟨l, rfl⟩, (hM.apply_eq_zero_iff l).2 ?_⟩
  have := (Finset.mem_filter.1 hl).2
  omega

end MainEquivalence

end
