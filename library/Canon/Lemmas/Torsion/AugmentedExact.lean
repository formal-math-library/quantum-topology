/-
Chain maps into exact augmented complexes of matrices over a ring.
-/
import Canon.Lemmas.Torsion.MappingCone

/-!
# Exact augmented complexes of matrices

Let `ε : Λ → ℤ` be a ring homomorphism, for example the augmentation of a group ring, and let
`D n` be matrices over `Λ` whose consecutive products vanish and whose first one has columns of
augmentation zero: a complex of based free right modules with the augmentation that sends every
basis vector of degree `0` to `1`. Such a complex is exact if every chain of degree `0` and
augmentation zero is a boundary and every cycle of positive degree is a boundary.

This is the comparison theorem of homological algebra for based complexes: into an exact
augmented complex every augmented complex has a chain map that keeps the augmentation, and two
such chain maps are homotopic.

* `Torsion.IsAugmentedExact`: exactness of an augmented complex of matrices.
* `Torsion.IsAugmentedExact.submatrix`: exactness does not depend on the names of the bases.
* `Torsion.exists_augmented_chainMap`: existence of a chain map.
* `Torsion.exists_augmented_homotopy`: uniqueness up to homotopy.
-/

namespace Torsion

variable {Λ : Type*} [Ring Λ] (ε : Λ →+* ℤ) {ι ι' : ℕ → Type*} [∀ n, Fintype (ι n)]
  [∀ n, Fintype (ι' n)]

/-- The sums of the augmentations of the columns of a product of two matrices. -/
theorem sum_map_mul_apply {l m k : Type*} [Fintype l] [Fintype m] (A : Matrix l m Λ)
    (B : Matrix m k Λ) (j : k) :
    ∑ i, ε ((A * B) i j) = ∑ y, (∑ i, ε (A i y)) * ε (B y j) := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
  exact Finset.sum_comm

/-- A complex of matrices over `Λ`, augmented by `ε` in degree `0`, is exact. -/
structure IsAugmentedExact (D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ) : Prop where
  /-- Consecutive differentials compose to zero. -/
  mul_succ : ∀ n, D n * D (n + 1) = 0
  /-- The first differential has augmentation zero. -/
  aug_column : ∀ q, ∑ p, ε (D 0 p q) = 0
  /-- There is a chain of degree zero. -/
  nonempty : Nonempty (ι 0)
  /-- A chain of degree zero and augmentation zero is a boundary. -/
  exact_zero : ∀ x : ι 0 → Λ, ∑ p, ε (x p) = 0 → ∃ y, (D 0).mulVec y = x
  /-- A cycle of positive degree is a boundary. -/
  exact_succ : ∀ n (x : ι (n + 1) → Λ), (D n).mulVec x = 0 → ∃ y, (D (n + 1)).mulVec y = x

namespace IsAugmentedExact

variable {ε} {D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ} (hD : IsAugmentedExact ε D)
include hD

/-- A matrix with columns of augmentation zero factors through the first differential. -/
theorem exists_mul_eq_zero {k : Type*} (B : Matrix (ι 0) k Λ) (hB : ∀ j, ∑ p, ε (B p j) = 0) :
    ∃ Y, D 0 * Y = B := by
  choose y hy using fun j => hD.exact_zero (fun p => B p j) (hB j)
  exact ⟨Matrix.of fun a j => y j a, Matrix.ext fun p j => congrFun (hy j) p⟩

/-- A matrix killed by a differential factors through the next one. -/
theorem exists_mul_eq_succ {k : Type*} (n : ℕ) (B : Matrix (ι (n + 1)) k Λ) (hB : D n * B = 0) :
    ∃ Y, D (n + 1) * Y = B := by
  choose y hy using fun j => hD.exact_succ n (fun p => B p j)
    (funext fun p => congrFun (congrFun hB p) j)
  exact ⟨Matrix.of fun a j => y j a, Matrix.ext fun p j => congrFun (hy j) p⟩

/-- Renaming the bases keeps an augmented complex exact. -/
theorem submatrix (e : ∀ n, ι' n ≃ ι n) :
    IsAugmentedExact ε fun n => (D n).submatrix (e n) (e (n + 1)) where
  mul_succ n := by rw [Matrix.submatrix_mul_equiv, hD.mul_succ]; rfl
  aug_column q := by
    simpa using (Equiv.sum_comp (e 0) fun p => ε (D 0 p (e 1 q))).trans (hD.aug_column _)
  nonempty := (e 0).nonempty_congr.2 hD.nonempty
  exact_zero x hx := by
    obtain ⟨y, hy⟩ := hD.exact_zero (x ∘ (e 0).symm)
      ((Equiv.sum_comp (e 0).symm fun p => ε (x p)).trans hx)
    refine ⟨y ∘ e 1, ?_⟩
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id, hy, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact_succ n x hx := by
    rw [Matrix.submatrix_mulVec_equiv] at hx
    have hx' : (D n).mulVec (x ∘ (e (n + 1)).symm) = 0 := funext fun p => by
      simpa using congrFun hx ((e n).symm p)
    obtain ⟨y, hy⟩ := hD.exact_succ n _ hx'
    refine ⟨y ∘ e (n + 2), ?_⟩
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id, hy, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

end IsAugmentedExact

variable {D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ} {D' : ∀ n, Matrix (ι' n) (ι' (n + 1)) Λ}

omit [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)] in
/-- A sequence chosen by dependent recursion from a property that can always be continued. -/
theorem exists_seq_with_steps {α : ℕ → Type*} (P : ∀ i, α i → Prop)
    (Q : ∀ i, α i → α (i + 1) → Prop) (h0 : ∃ a, P 0 a)
    (hstep : ∀ i a, P i a → ∃ b, P (i + 1) b ∧ Q i a b) :
    ∃ s : ∀ i, α i, P 0 (s 0) ∧ ∀ i, Q i (s i) (s (i + 1)) :=
  let ⟨s, hP, hQ⟩ := exists_seq_of_forall_exists P Q h0 hstep
  ⟨s, hP 0, hQ⟩

/-- **Chain maps into exact augmented complexes exist.** -/
theorem exists_augmented_chainMap (hD : IsAugmentedExact ε D)
    (hD' : ∀ n, D' n * D' (n + 1) = 0) (haug : ∀ q, ∑ p, ε (D' 0 p q) = 0) :
    ∃ f : ∀ n, Matrix (ι n) (ι' n) Λ,
      (∀ n, D n * f (n + 1) = f n * D' n) ∧ ∀ q, ∑ p, ε (f 0 p q) = 1 := by
  classical
  obtain ⟨p₀⟩ := hD.nonempty
  have h0 : ∃ X : Matrix (ι 0) (ι' 0) Λ,
      (∃ Y, D 0 * Y = X * D' 0) ∧ ((0 : ℕ) = 0 → ∀ q, ∑ p, ε (X p q) = 1) := by
    let X : Matrix (ι 0) (ι' 0) Λ := Matrix.of fun p _ => if p = p₀ then 1 else 0
    have hX : ∀ q, ∑ p, ε (X p q) = 1 := fun q => by simp [X, apply_ite ε]
    refine ⟨X, hD.exists_mul_eq_zero _ fun j => ?_, fun _ => hX⟩
    simp_rw [sum_map_mul_apply, hX, one_mul]
    exact haug j
  obtain ⟨f, hf0, hf⟩ := exists_seq_with_steps (α := fun n => Matrix (ι n) (ι' n) Λ)
    (fun n X => (∃ Y, D n * Y = X * D' n) ∧ (n = 0 → ∀ q, ∑ p, ε (X p q) = 1))
    (fun n X X' => D n * X' = X * D' n) h0 fun n X hX => by
      obtain ⟨⟨Y, hY⟩, -⟩ := hX
      refine ⟨Y, ⟨hD.exists_mul_eq_succ n _ ?_, fun h => absurd h (Nat.succ_ne_zero n)⟩, hY⟩
      rw [← Matrix.mul_assoc, hY, Matrix.mul_assoc, hD' n, Matrix.mul_zero]
  exact ⟨f, hf, hf0.2 rfl⟩

/-- **Chain maps into exact augmented complexes are unique up to homotopy.** -/
theorem exists_augmented_homotopy (hD : IsAugmentedExact ε D)
    (hD' : ∀ n, D' n * D' (n + 1) = 0) (f f' : ∀ n, Matrix (ι n) (ι' n) Λ)
    (hf : ∀ n, D n * f (n + 1) = f n * D' n) (hf' : ∀ n, D n * f' (n + 1) = f' n * D' n)
    (haug : ∀ q, ∑ p, ε (f 0 p q) = ∑ p, ε (f' 0 p q)) :
    ∃ H : ∀ n, Matrix (ι (n + 1)) (ι' n) Λ, D 0 * H 0 = f 0 - f' 0 ∧
      ∀ n, D (n + 1) * H (n + 1) + H n * D' n = f (n + 1) - f' (n + 1) := by
  have h0 : ∃ H : Matrix (ι 1) (ι' 0) Λ,
      (f 0 - f' 0 - D 0 * H) * D' 0 = 0 ∧ ((0 : ℕ) = 0 → D 0 * H = f 0 - f' 0) := by
    obtain ⟨H, hH⟩ := hD.exists_mul_eq_zero (f 0 - f' 0) fun j => by
      simp [Finset.sum_sub_distrib, haug j]
    exact ⟨H, by rw [hH, sub_self, Matrix.zero_mul], fun _ => hH⟩
  obtain ⟨H, hH0, hH⟩ := exists_seq_with_steps (α := fun n => Matrix (ι (n + 1)) (ι' n) Λ)
    (fun n H => (f n - f' n - D n * H) * D' n = 0 ∧ (n = 0 → D n * H = f n - f' n))
    (fun n H H' => D (n + 1) * H' + H * D' n = f (n + 1) - f' (n + 1)) h0 fun n H hH => by
      have hP := hH.1
      obtain ⟨H', hH'⟩ := hD.exists_mul_eq_succ n (f (n + 1) - f' (n + 1) - H * D' n) (by
        rw [Matrix.mul_sub, Matrix.mul_sub, hf, hf', ← Matrix.mul_assoc, ← Matrix.sub_mul,
          ← Matrix.sub_mul, hP])
      refine ⟨H', ⟨?_, fun h => absurd h (Nat.succ_ne_zero n)⟩, by rw [hH', sub_add_cancel]⟩
      rw [hH', sub_sub_cancel, Matrix.mul_assoc, hD' n, Matrix.mul_zero]
  exact ⟨H, hH0.2 rfl, hH⟩

end Torsion
