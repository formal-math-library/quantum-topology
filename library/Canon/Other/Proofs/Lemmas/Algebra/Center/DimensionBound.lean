import Canon.Other.Proofs.Lemmas.Algebra.Center.PrimeRing
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix quotients of an algebra and its rank over the centre

An alternating product of Capelli type shows that lifts of the matrix units of a matrix quotient
are linearly independent over the centre of a prime algebra.
-/

namespace Canon

variable {k A : Type*} [Field k] [Ring A] [IsPrimeRing A] {n : ℕ}

/-- Lifts of all matrix units under a ring map onto a matrix algebra are linearly independent over
the centre of a prime algebra. -/
theorem linearIndependent_center_of_map_eq_single (π : A →+* Matrix (Fin n) (Fin n) k)
    (x : Fin n × Fin n → A) (hx : ∀ p, π (x p) = Matrix.single p.1 p.2 1) :
    LinearIndependent (Subring.center A) x := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact linearIndependent_empty_type
  have i₀ : Fin n := ⟨0, hn⟩
  let φ : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  rw [← linearIndependent_equiv φ]
  by_contra hdep
  let u : Fin (n * n) → A := fun i => x (i₀, (φ i).1)
  let w : Fin (n * n) → A := fun i => x ((φ i).2, i₀)
  let g : MultilinearMap (Subring.center A) (fun _ : Fin (n * n) => A) A :=
    (MultilinearMap.mkPiAlgebraFin (Subring.center A) (n * n) A).compLinearMap fun i =>
      LinearMap.mulLeft (Subring.center A) (u i) ∘ₗ
        LinearMap.mulRight (Subring.center A) (w i)
  have hzero : MultilinearMap.alternatization g (x ∘ φ) = 0 :=
    (MultilinearMap.alternatization g).map_linearDependent _ hdep
  have hterm : ∀ σ : Equiv.Perm (Fin (n * n)),
      π (g fun i => (x ∘ φ) (σ i)) = if σ = 1 then Matrix.single i₀ i₀ 1 else 0 := by
    intro σ
    have hfac : ∀ i, π (u i * ((x ∘ φ) (σ i) * w i)) =
        if σ i = i then Matrix.single i₀ i₀ 1 else 0 := by
      intro i
      simp only [map_mul, u, w, Function.comp_apply, hx]
      split_ifs with h
      · simp [h, Matrix.single_mul_single_same]
      · have h' : φ (σ i) ≠ φ i := fun e => h (φ.injective e)
        by_cases h1 : (φ i).1 = (φ (σ i)).1
        · by_cases h2 : (φ (σ i)).2 = (φ i).2
          · exact absurd (Prod.ext h1.symm h2) h'
          · simp [Matrix.single_mul_single_of_ne _ _ _ _ h2]
        · rw [← mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ h1, zero_mul]
    have hg : g (fun i => (x ∘ φ) (σ i)) =
        (List.ofFn fun i => u i * ((x ∘ φ) (σ i) * w i)).prod := rfl
    rw [hg, map_list_prod, List.map_ofFn]
    split_ifs with h
    · subst h
      rw [show (π ∘ fun i => u i * ((x ∘ φ) ((1 : Equiv.Perm (Fin (n * n))) i) * w i)) =
        fun _ => Matrix.single i₀ i₀ 1 from funext fun i => (hfac i).trans (if_pos rfl),
        List.ofFn_const, List.prod_replicate]
      exact (show IsIdempotentElem (Matrix.single i₀ i₀ (1 : k)) by
        simp [IsIdempotentElem]).pow_eq (Nat.mul_pos hn hn).ne'
    · refine List.prod_eq_zero (List.mem_ofFn.2 ?_)
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := not_forall.1 fun e => h (Equiv.ext e)
      exact ⟨i, (hfac i).trans (if_neg hi)⟩
  have h := congrArg π hzero
  rw [MultilinearMap.alternatization_apply, map_sum, map_zero,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin (n * n)))] at h
  · have h1 := hterm 1
    simp only [Equiv.Perm.sign_one, one_smul, MultilinearMap.domDomCongr_apply] at h
    rw [h1, if_pos rfl] at h
    exact one_ne_zero (α := k) (by simpa using congrFun (congrFun h i₀) i₀)
  · intro σ _ hσ
    simp only [MultilinearMap.domDomCongr_apply, Units.smul_def, map_zsmul]
    rw [hterm σ, if_neg hσ, smul_zero]
  · simp

/-- A prime algebra with a surjection onto `n × n` matrices has rank at least `n ^ 2` over its
centre. -/
theorem sq_le_rank_center (π : A →+* Matrix (Fin n) (Fin n) k) (hπ : Function.Surjective π) :
    ((n ^ 2 : ℕ) : Cardinal) ≤ Module.rank (Subring.center A) A := by
  choose x hx using fun p : Fin n × Fin n => hπ (Matrix.single p.1 p.2 1)
  simpa [sq] using (linearIndependent_center_of_map_eq_single π x hx).cardinal_lift_le_rank

end Canon
