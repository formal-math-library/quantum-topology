/-
Sums and scalar multiples of intertwining operators among modules of a vertex operator algebra.
-/
import Canon.Algebra.Vertex.OperatorAlgebra.Basic

/-!
# The intertwining operators of a given type form a vector space

The conditions on an intertwining operator `𝒴` of type `(M₁, M₂; M₃)` among modules of a vertex
operator algebra (truncation, the Jacobi identity and the `L(-1)`-derivative property) are linear
in its family of modes `𝒴.mode`, and an intertwining operator is determined by its modes.

* `VertexOperatorAlgebra.IntertwiningOperator.mode_injective`: an intertwining operator is
  determined by its family of modes.
* The instances `Zero`, `Add` and `SMul ℂ` on `IntertwiningOperator M₁ M₂ M₃`: the zero operator,
  the sum of two intertwining operators and the multiple of one by a complex number, taken mode
  by mode (`mode_zero`, `mode_add`, `mode_smul`).

The Jacobi identity is a relation between two sums over `j : ℕ` with finitely many nonzero terms;
the finiteness, used to add two such relations, is `hasFiniteSupport_jacobi_left` and
`hasFiniteSupport_jacobi_right`.
-/

open VertexOperator

noncomputable section

namespace VertexOperatorAlgebra

/-- The modes `A_(r + k)` of a field kill a given vector for all large `k`. -/
theorem exists_ncoeff_add_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : VertexOperator ℂ M) (r : ℤ) (x : M) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ncoeff A (r + k) x = 0 := by
  refine ⟨(-r - HahnSeries.order ((HahnModule.of ℂ).symm (A x))).toNat, fun k hk => ?_⟩
  refine ncoeff_eq_zero_of_lt_order A (r + k) x ?_
  have := Int.self_le_toNat (-r - HahnSeries.order ((HahnModule.of ℂ).symm (A x)))
  omega

namespace IntertwiningOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V}
  {M₁ M₂ M₃ : A.ModuleCat}

/-- An intertwining operator is determined by its family of modes. -/
theorem mode_injective :
    Function.Injective fun 𝒴 : IntertwiningOperator M₁ M₂ M₃ => 𝒴.mode := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simpa using h

/-- The left-hand sum of the Jacobi identity of an intertwining operator has finitely many
nonzero terms. -/
theorem hasFiniteSupport_jacobi_left (𝒴 : IntertwiningOperator M₁ M₂ M₃) (a : V)
    (x₁ : M₁.carrier) (x₂ : M₂.carrier) (m r : ℤ) (n : ℂ) :
    (Function.support fun j : ℕ => Ring.choose (m : ℂ) j •
      𝒴.mode ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) x₁) x₂).Finite := by
  obtain ⟨N, hN⟩ := exists_ncoeff_add_eq_zero (M₁.Y a) r x₁
  refine (Finset.range N).finite_toSet.subset fun j hj => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (by
    change Ring.choose (m : ℂ) j • 𝒴.mode ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) x₁) x₂ = 0
    rw [hN j (not_lt.1 h), map_zero, LinearMap.zero_apply, smul_zero])

/-- The right-hand sum of the Jacobi identity of an intertwining operator has finitely many
nonzero terms. -/
theorem hasFiniteSupport_jacobi_right (𝒴 : IntertwiningOperator M₁ M₂ M₃) (a : V)
    (x₁ : M₁.carrier) (x₂ : M₂.carrier) (m r : ℤ) (n : ℂ) :
    (Function.support fun j : ℕ => ((-1) ^ j * Ring.choose (r : ℂ) j) •
      (ncoeff (M₃.Y a) (m + r - j) (𝒴.mode (n + j) x₁ x₂) -
        (-1 : ℂ) ^ r • 𝒴.mode (n + (r : ℂ) - j) x₁ (ncoeff (M₂.Y a) (m + j) x₂))).Finite := by
  obtain ⟨N, hN⟩ := 𝒴.mode_eq_zero n x₁ x₂
  obtain ⟨N', hN'⟩ := exists_ncoeff_add_eq_zero (M₂.Y a) m x₂
  refine (Finset.range (max N N')).finite_toSet.subset fun j hj => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [not_lt, max_le_iff] at h
  exact hj (by
    change ((-1) ^ j * Ring.choose (r : ℂ) j) •
      (ncoeff (M₃.Y a) (m + r - j) (𝒴.mode (n + j) x₁ x₂) -
        (-1 : ℂ) ^ r • 𝒴.mode (n + (r : ℂ) - j) x₁ (ncoeff (M₂.Y a) (m + j) x₂)) = 0
    rw [hN j h.1, hN' j h.2, map_zero, map_zero, smul_zero, sub_zero, smul_zero])

/-- The zero intertwining operator. -/
instance : Zero (IntertwiningOperator M₁ M₂ M₃) where
  zero :=
    { mode := 0
      mode_eq_zero := fun _ _ _ => ⟨0, fun _ _ => rfl⟩
      jacobi := fun a x₁ x₂ m r n => by
        simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero, smul_zero, sub_zero,
          finsum_zero]
      mode_translation := fun h x₁ => by
        simp only [Pi.zero_apply, LinearMap.zero_apply, smul_zero] }

/-- The sum of two intertwining operators, mode by mode. -/
instance : Add (IntertwiningOperator M₁ M₂ M₃) where
  add 𝒴 𝒴' :=
    { mode := 𝒴.mode + 𝒴'.mode
      mode_eq_zero := fun h x₁ x₂ => by
        obtain ⟨N, hN⟩ := 𝒴.mode_eq_zero h x₁ x₂
        obtain ⟨N', hN'⟩ := 𝒴'.mode_eq_zero h x₁ x₂
        exact ⟨max N N', fun k hk => by
          rw [Pi.add_apply, LinearMap.add_apply, LinearMap.add_apply,
            hN k (le_trans (le_max_left _ _) hk), hN' k (le_trans (le_max_right _ _) hk),
            add_zero]⟩
      jacobi := fun a x₁ x₂ m r n => by
        have hl : ∀ j : ℕ, Ring.choose (m : ℂ) j •
            (𝒴.mode + 𝒴'.mode) ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) x₁) x₂ =
            Ring.choose (m : ℂ) j • 𝒴.mode ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) x₁) x₂ +
              Ring.choose (m : ℂ) j •
                𝒴'.mode ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) x₁) x₂ := fun j => by
          rw [Pi.add_apply, LinearMap.add_apply, LinearMap.add_apply, smul_add]
        have hr : ∀ j : ℕ, ((-1) ^ j * Ring.choose (r : ℂ) j) •
            (ncoeff (M₃.Y a) (m + r - j) ((𝒴.mode + 𝒴'.mode) (n + j) x₁ x₂) -
              (-1 : ℂ) ^ r •
                (𝒴.mode + 𝒴'.mode) (n + (r : ℂ) - j) x₁ (ncoeff (M₂.Y a) (m + j) x₂)) =
            ((-1) ^ j * Ring.choose (r : ℂ) j) •
              (ncoeff (M₃.Y a) (m + r - j) (𝒴.mode (n + j) x₁ x₂) -
                (-1 : ℂ) ^ r • 𝒴.mode (n + (r : ℂ) - j) x₁ (ncoeff (M₂.Y a) (m + j) x₂)) +
            ((-1) ^ j * Ring.choose (r : ℂ) j) •
              (ncoeff (M₃.Y a) (m + r - j) (𝒴'.mode (n + j) x₁ x₂) -
                (-1 : ℂ) ^ r • 𝒴'.mode (n + (r : ℂ) - j) x₁ (ncoeff (M₂.Y a) (m + j) x₂)) :=
          fun j => by
            rw [Pi.add_apply, Pi.add_apply, LinearMap.add_apply, LinearMap.add_apply,
              LinearMap.add_apply, LinearMap.add_apply, map_add, smul_add, add_sub_add_comm,
              smul_add]
        beta_reduce
        rw [finsum_congr hl, finsum_congr hr,
          finsum_add_distrib (hasFiniteSupport_jacobi_left 𝒴 a x₁ x₂ m r n)
            (hasFiniteSupport_jacobi_left 𝒴' a x₁ x₂ m r n),
          finsum_add_distrib (hasFiniteSupport_jacobi_right 𝒴 a x₁ x₂ m r n)
            (hasFiniteSupport_jacobi_right 𝒴' a x₁ x₂ m r n)]
        exact congrArg₂ (· + ·) (𝒴.jacobi a x₁ x₂ m r n) (𝒴'.jacobi a x₁ x₂ m r n)
      mode_translation := fun h x₁ => by
        rw [Pi.add_apply, Pi.add_apply, LinearMap.add_apply, 𝒴.mode_translation,
          𝒴'.mode_translation, LinearMap.add_apply, smul_add] }

/-- The multiple of an intertwining operator by a complex number, mode by mode. -/
instance : SMul ℂ (IntertwiningOperator M₁ M₂ M₃) where
  smul c 𝒴 :=
    { mode := c • 𝒴.mode
      mode_eq_zero := fun h x₁ x₂ => by
        obtain ⟨N, hN⟩ := 𝒴.mode_eq_zero h x₁ x₂
        exact ⟨N, fun k hk => by
          rw [Pi.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hN k hk, smul_zero]⟩
      jacobi := fun a x₁ x₂ m r n => by
        have hl : ∀ j : ℕ, Ring.choose (m : ℂ) j •
            (c • 𝒴.mode) ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) x₁) x₂ =
            c • (Ring.choose (m : ℂ) j •
              𝒴.mode ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) x₁) x₂) := fun j => by
          rw [Pi.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_comm]
        have hr : ∀ j : ℕ, ((-1) ^ j * Ring.choose (r : ℂ) j) •
            (ncoeff (M₃.Y a) (m + r - j) ((c • 𝒴.mode) (n + j) x₁ x₂) -
              (-1 : ℂ) ^ r • (c • 𝒴.mode) (n + (r : ℂ) - j) x₁ (ncoeff (M₂.Y a) (m + j) x₂)) =
            c • (((-1) ^ j * Ring.choose (r : ℂ) j) •
              (ncoeff (M₃.Y a) (m + r - j) (𝒴.mode (n + j) x₁ x₂) -
                (-1 : ℂ) ^ r • 𝒴.mode (n + (r : ℂ) - j) x₁ (ncoeff (M₂.Y a) (m + j) x₂))) :=
          fun j => by
            rw [Pi.smul_apply, Pi.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
              LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
              smul_comm ((-1 : ℂ) ^ r) c, ← smul_sub, smul_comm]
        beta_reduce
        rw [finsum_congr hl, finsum_congr hr, ← smul_finsum, ← smul_finsum]
        exact congrArg (c • ·) (𝒴.jacobi a x₁ x₂ m r n)
      mode_translation := fun h x₁ => by
        rw [Pi.smul_apply, Pi.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          𝒴.mode_translation, smul_comm] }

/-- The modes of the zero intertwining operator are zero. -/
@[simp]
theorem mode_zero : (0 : IntertwiningOperator M₁ M₂ M₃).mode = 0 :=
  rfl

/-- The modes of a sum of two intertwining operators are the sums of their modes. -/
@[simp]
theorem mode_add (𝒴 𝒴' : IntertwiningOperator M₁ M₂ M₃) : (𝒴 + 𝒴').mode = 𝒴.mode + 𝒴'.mode :=
  rfl

/-- The modes of a multiple of an intertwining operator are the multiples of its modes. -/
@[simp]
theorem mode_smul (c : ℂ) (𝒴 : IntertwiningOperator M₁ M₂ M₃) : (c • 𝒴).mode = c • 𝒴.mode :=
  rfl

end IntertwiningOperator

end VertexOperatorAlgebra
