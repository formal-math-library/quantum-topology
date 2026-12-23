import Canon.Lemmas.LambdaLattice.Shift

/-!
# One click between two rows of a standard λ-lattice

Right multiplication by an ascending word of Jones projections identifies the algebra
`A (i + 2) (i + k + 2)` with `A (i + 1) (i + k + 1)`, as vector spaces. In a standard λ-lattice
the first algebra commutes with `A i (i + 2)`, so products equal to zero in it give elements of the
second algebra whose sandwiches around `A i (i + 2)` have expectation zero one level down. For a
lattice with commutative `A 0 2` this says that elements of the next row have disjoint supports.

## Main results

* `SmallIndexSubfactors.exists_mul_asc_eq_mul_e`, `exists_mul_e_eq_mul_asc`: the click and its
  inverse.
* `SmallIndexSubfactors.cond_star_mul_mul_eq_zero`: orthogonality after the click.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- For `y` in `A (i + 2) (i + k + 2)` there is `η` in `A (i + 1) (i + k + 1)` with
`y * (e (i + 2) ⋯ e (i + k + 1)) = η * e (i + k + 1)`. -/
theorem exists_mul_asc_eq_mul_e (i : ℕ) {k : ℕ} (hk : 1 ≤ k) {y : 𝔄}
    (hy : y ∈ L.alg (i + 2) (i + k + 2)) :
    ∃ η ∈ L.alg (i + 1) (i + k + 1), y * L.asc (i + 1) k = η * L.e (i + k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hz : y * L.asc (i + 1) m ∈ L.alg (i + 1) (i + m + 2 + 1) :=
    mul_mem (L.alg_mono _ _ _ _ (by omega) (by omega) hy)
      (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem (i + 1) m))
  obtain ⟨η, hη, h⟩ := L.exists_mem_mul_e_eq (j := i + m + 2) (by omega) hz
  refine ⟨η, L.alg_mono _ _ _ _ le_rfl (by omega) hη, ?_⟩
  rw [L.asc_succ, ← mul_assoc, show i + 1 + m + 1 = i + m + 2 by omega, ← h,
    show i + (m + 1) + 1 = i + m + 2 by omega]

/-- For `η` in `A (i + 1) (i + k + 1)` there is `y` in `A (i + 2) (i + k + 2)` with
`y * (e (i + 2) ⋯ e (i + k + 1)) = η * e (i + k + 1)`. -/
theorem exists_mul_e_eq_mul_asc (i : ℕ) {k : ℕ} (hk : 1 ≤ k) {η : 𝔄}
    (hη : η ∈ L.alg (i + 1) (i + k + 1)) :
    ∃ y ∈ L.alg (i + 2) (i + k + 2), y * L.asc (i + 1) k = η * L.e (i + k + 1) := by
  have := L.alg_finite (i + 2) (i + k + 2)
  have := L.alg_finite (i + 1) (i + k + 1)
  choose f hf hfe using fun y : L.alg (i + 2) (i + k + 2) => exists_mul_asc_eq_mul_e i hk y.2
  have heq : ∀ a ∈ L.alg (i + 1) (i + k + 1), ∀ b ∈ L.alg (i + 1) (i + k + 1),
      a * L.e (i + k + 1) = b * L.e (i + k + 1) → a = b := fun a ha b hb h =>
    sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero (by omega) (sub_mem ha hb)
      (by rw [sub_mul, h, sub_self]))
  let F : L.alg (i + 2) (i + k + 2) →ₗ[ℂ] L.alg (i + 1) (i + k + 1) :=
    { toFun := fun y => ⟨f y, hf y⟩
      map_add' := fun a b => Subtype.ext (heq _ (hf _) _ (add_mem (hf a) (hf b))
        (show f (a + b) * _ = (f a + f b) * _ by
          rw [add_mul, ← hfe, ← hfe, ← hfe, AddMemClass.coe_add, add_mul]))
      map_smul' := fun c a => Subtype.ext (heq _ (hf _) _ (SMulMemClass.smul_mem c (hf a))
        (show f (c • a) * _ = (c • f a) * _ by
          rw [smul_mul_assoc, ← hfe, ← hfe, SetLike.val_smul, smul_mul_assoc])) }
  have hinj : Function.Injective F := fun a b h => by
    refine Subtype.ext (eq_of_mul_asc_eq (i := i + 1) (m := k - 1) (n := i + k + 2) a.2 b.2 ?_)
    rw [show k - 1 + 1 = k by omega, hfe, hfe]
    exact congrArg (fun z : L.alg (i + 1) (i + k + 1) => (z : 𝔄) * L.e (i + k + 1)) h
  have hrank : finrank ℂ (L.alg (i + 2) (i + k + 2)) = finrank ℂ (L.alg (i + 1) (i + k + 1)) :=
    (L.finrank_alg_succ (i + 1) (i + k + 1) (by omega)).symm
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj ⟨η, hη⟩
  refine ⟨y, y.2, ?_⟩
  rw [hfe]
  exact congrArg (fun z : L.alg (i + 1) (i + k + 1) => (z : 𝔄) * L.e (i + k + 1)) hy

/-- **Orthogonality after the click.** In a standard λ-lattice, if `η` and `η'` correspond to
`y` and `y'` with `star y * y' = 0`, then `cond i (i + k)` kills `star η * x * η'` for every `x`
in `A i (i + 2)`. -/
theorem cond_star_mul_mul_eq_zero (hL : L.IsStandard) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) {x y y' η η' : 𝔄}
    (hx : x ∈ L.alg i (i + 2)) (hy : y ∈ L.alg (i + 2) (i + k + 2))
    (hη : η ∈ L.alg (i + 1) (i + k + 1)) (hη' : η' ∈ L.alg (i + 1) (i + k + 1))
    (he : y * L.asc (i + 1) k = η * L.e (i + k + 1))
    (he' : y' * L.asc (i + 1) k = η' * L.e (i + k + 1)) (hyy : star y * y' = 0) :
    L.cond i (i + k) (star η * x * η') = 0 := by
  have hxy : star y * x = x * star y :=
    (hL i (i + 2) (i + 2) (i + k + 2) le_rfl (by omega) (by omega) x hx _ (star_mem hy)).symm
  have hz : star η * x * η' ∈ L.alg i (i + k + 1) :=
    mul_mem (mul_mem (star_mem (L.alg_mono _ _ _ _ (by omega) le_rfl hη))
      (L.alg_mono _ _ _ _ le_rfl (by omega) hx)) (L.alg_mono _ _ _ _ (by omega) le_rfl hη')
  have h0 : L.e (i + k + 1) * (star η * x * η') * L.e (i + k + 1) = 0 := by
    calc L.e (i + k + 1) * (star η * x * η') * L.e (i + k + 1)
        = star (η * L.e (i + k + 1)) * x * (η' * L.e (i + k + 1)) := by
          rw [star_mul, (L.e_isStarProjection (i + k + 1) (by omega)).isSelfAdjoint.star_eq]
          simp only [mul_assoc]
      _ = star (L.asc (i + 1) k) * (star y * x * y') * L.asc (i + 1) k := by
          rw [← he, ← he', star_mul]
          simp only [mul_assoc]
      _ = 0 := by rw [hxy, mul_assoc x, hyy, mul_zero, mul_zero, zero_mul]
  rw [L.e_mul_mul_e i (i + k + 1) (by omega) _ hz, show i + k + 1 - 1 = i + k by omega] at h0
  exact L.eq_zero_of_mul_e_eq_zero (by omega)
    (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) (L.cond_mem i (i + k) _)) h0

end SmallIndexSubfactors
