import Canon.Lemmas.VonNeumann.HyperfiniteUnique.ChainIso
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Expectation
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.MatrixModel

/-!
# The levels of a dyadic tower

For a dyadic tower `E` the matrix models of its systems of units give an increasing chain of
finite-dimensional star-subalgebras, `VonNeumannAlgebra.IsDyadicTower.level`, copies of the
matrices of size `2 ^ n`; the inclusion of the level `n` into the level `n + 1` is `m ↦ m ⊗ 1`
(`VonNeumannAlgebra.refineMat`, `VonNeumannAlgebra.IsDyadicTower.matrixHom_refineMat`).

For two dyadic towers on non-zero spaces, the isomorphisms
`VonNeumannAlgebra.IsDyadicTower.levelEquiv` of the levels that match the units are compatible
with the inclusions (`VonNeumannAlgebra.IsDyadicTower.levelEquiv_succ`) and, in algebras with
trace vectors, keep the trace (`VonNeumannAlgebra.IsDyadicTower.vecSum_levelEquiv`). Hence two
von Neumann algebras with trace vectors and with dyadic towers that are dense for the norms of
the trace vectors are isomorphic as star-algebras
(`VonNeumannAlgebra.nonempty_starAlgEquiv_of_isDyadicTower`).
-/

namespace VonNeumannAlgebra

universe u u₁ u₂

section Tower

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}
variable {E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H →L[ℂ] H}

/-- The matrix of size `2 ^ (n + 1)` with the block `m` for each value of the last letter: the
matrix `m ⊗ 1`, indexed by words. -/
def refineMat {n : ℕ} (m : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
  fun a b => if a (Fin.last n) = b (Fin.last n) then m (Fin.init a) (Fin.init b) else 0

/-- The entries of the refined matrix at two words with given last letters. -/
theorem refineMat_snoc {n : ℕ} (m : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a b : Fin n → Bool) (c d : Bool) :
    refineMat m (Fin.snoc (α := fun _ => Bool) a c) (Fin.snoc (α := fun _ => Bool) b d) =
      if c = d then m a b else 0 := by
  simp [refineMat]

/-- In a dyadic tower the matrix model of level `n + 1` takes the refined matrix to the value of
the matrix model of level `n`. -/
theorem IsDyadicTower.matrixHom_refineMat (hE : IsDyadicTower M E) (n : ℕ)
    (m : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (hE.units (n + 1)).matrixHom (refineMat m) = (hE.units n).matrixHom m := by
  have key : ∀ F : (Fin (n + 1) → Bool) → (H →L[ℂ] H),
      ∑ a', F a' = ∑ c : Bool, ∑ a : Fin n → Bool, F (Fin.snoc (α := fun _ => Bool) a c) := by
    intro F
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [IsMatrixUnitsOf.matrixHom_apply, IsMatrixUnitsOf.matrixHom_apply, key]
  simp_rw [key, refineMat_snoc]
  simp_rw [hE.refine n, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hdc
    simp [hdc.symm]
  · simp

/-- The level `n` of a dyadic tower: the star-subalgebra spanned by its units of level `n`, a
copy of the matrices of size `2 ^ n`. -/
noncomputable def IsDyadicTower.level (hE : IsDyadicTower M E) (n : ℕ) :
    StarSubalgebra ℂ (H →L[ℂ] H) :=
  (hE.units n).starSubalgebra

/-- The level `n` of a dyadic tower is the span of its units of level `n`. -/
theorem IsDyadicTower.mem_level_iff (hE : IsDyadicTower M E) {n : ℕ} {x : H →L[ℂ] H} :
    x ∈ hE.level n ↔ x ∈ unitsSpan (E n) :=
  (hE.units n).mem_starSubalgebra

/-- The levels of a dyadic tower increase. -/
theorem IsDyadicTower.level_mono (hE : IsDyadicTower M E) : Monotone hE.level := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨refineMat m, hE.matrixHom_refineMat n m⟩

/-- The levels of a dyadic tower are finite-dimensional. -/
theorem IsDyadicTower.finiteDimensional_level (hE : IsDyadicTower M E) (n : ℕ) :
    FiniteDimensional ℂ (hE.level n) :=
  (hE.units n).finiteDimensional_starSubalgebra

/-- The levels of a dyadic tower of `M` lie in `M`. -/
theorem IsDyadicTower.level_le (hE : IsDyadicTower M E) (n : ℕ) {x : H →L[ℂ] H}
    (hx : x ∈ hE.level n) : x ∈ M := by
  obtain ⟨m, rfl⟩ := hx
  exact sum_mem fun a _ => sum_mem fun b _ => M.toStarSubalgebra.smul_mem (hE.mem n a b) _

end Tower

section TwoTowers

variable {H₁ : Type u₁} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type u₂} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
variable {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
variable {Ξ₁ : lp (fun _ : ℕ => H₁) 2} {Ξ₂ : lp (fun _ : ℕ => H₂) 2}
variable {E₁ : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H₁ →L[ℂ] H₁}
variable {E₂ : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H₂ →L[ℂ] H₂}

/-- The isomorphism between the levels `n` of two dyadic towers on non-zero spaces that sends
each unit of the first to the unit of the second with the same indices. -/
noncomputable def IsDyadicTower.levelEquiv (hE₁ : IsDyadicTower M₁ E₁)
    (hE₂ : IsDyadicTower M₂ E₂) (h₁ : (1 : H₁ →L[ℂ] H₁) ≠ 0) (h₂ : (1 : H₂ →L[ℂ] H₂) ≠ 0)
    (n : ℕ) : hE₁.level n ≃⋆ₐ[ℂ] hE₂.level n :=
  (StarAlgEquiv.ofInjective _ ((hE₁.units n).matrixHom_injective h₁)).symm.trans
    (StarAlgEquiv.ofInjective _ ((hE₂.units n).matrixHom_injective h₂))

/-- The isomorphism of levels sends the value of the first matrix model at a matrix to the value
of the second at the same matrix. -/
theorem IsDyadicTower.levelEquiv_matrixHom (hE₁ : IsDyadicTower M₁ E₁)
    (hE₂ : IsDyadicTower M₂ E₂) (h₁ : (1 : H₁ →L[ℂ] H₁) ≠ 0) (h₂ : (1 : H₂ →L[ℂ] H₂) ≠ 0)
    (n : ℕ) (m : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hm : (hE₁.units n).matrixHom m ∈ hE₁.level n) :
    (hE₁.levelEquiv hE₂ h₁ h₂ n ⟨(hE₁.units n).matrixHom m, hm⟩ : H₂ →L[ℂ] H₂) =
      (hE₂.units n).matrixHom m := by
  change ((StarAlgEquiv.ofInjective _ ((hE₂.units n).matrixHom_injective h₂))
    ((StarAlgEquiv.ofInjective _ ((hE₁.units n).matrixHom_injective h₁)).symm
      (StarAlgEquiv.ofInjective _ ((hE₁.units n).matrixHom_injective h₁) m)) : H₂ →L[ℂ] H₂) = _
  rw [StarAlgEquiv.symm_apply_apply]
  rfl

/-- The isomorphisms of the levels of two dyadic towers are compatible with the inclusions of
the levels. -/
theorem IsDyadicTower.levelEquiv_succ (hE₁ : IsDyadicTower M₁ E₁) (hE₂ : IsDyadicTower M₂ E₂)
    (h₁ : (1 : H₁ →L[ℂ] H₁) ≠ 0) (h₂ : (1 : H₂ →L[ℂ] H₂) ≠ 0) (n : ℕ) (a : hE₁.level n) :
    (hE₁.levelEquiv hE₂ h₁ h₂ (n + 1) ⟨a, hE₁.level_mono n.le_succ a.2⟩ : H₂ →L[ℂ] H₂) =
      hE₁.levelEquiv hE₂ h₁ h₂ n a := by
  obtain ⟨_, m, rfl⟩ := a
  have hm' : (hE₁.units (n + 1)).matrixHom (refineMat m) ∈ hE₁.level (n + 1) :=
    ⟨refineMat m, rfl⟩
  have key : (⟨(hE₁.units n).matrixHom m, hE₁.level_mono n.le_succ ⟨m, rfl⟩⟩ :
      hE₁.level (n + 1)) = ⟨(hE₁.units (n + 1)).matrixHom (refineMat m), hm'⟩ :=
    Subtype.ext (hE₁.matrixHom_refineMat n m).symm
  calc ((hE₁.levelEquiv hE₂ h₁ h₂ (n + 1)
        ⟨(hE₁.units n).matrixHom m, hE₁.level_mono n.le_succ ⟨m, rfl⟩⟩ : hE₂.level (n + 1)) :
        H₂ →L[ℂ] H₂)
      = (hE₁.levelEquiv hE₂ h₁ h₂ (n + 1)
          ⟨(hE₁.units (n + 1)).matrixHom (refineMat m), hm'⟩ : hE₂.level (n + 1)) := by
        rw [key]
    _ = (hE₂.units (n + 1)).matrixHom (refineMat m) :=
        hE₁.levelEquiv_matrixHom hE₂ h₁ h₂ (n + 1) (refineMat m) hm'
    _ = (hE₂.units n).matrixHom m := hE₂.matrixHom_refineMat n m
    _ = _ := (hE₁.levelEquiv_matrixHom hE₂ h₁ h₂ n m ⟨m, rfl⟩).symm

/-- The isomorphisms of the levels of two dyadic towers preserve the traces given by trace
vectors. -/
theorem IsDyadicTower.vecSum_levelEquiv (hE₁ : IsDyadicTower M₁ E₁) (hE₂ : IsDyadicTower M₂ E₂)
    (hΞ₁ : M₁.IsTraceSeq Ξ₁) (hΞ₂ : M₂.IsTraceSeq Ξ₂) (n : ℕ) (a : hE₁.level n) :
    vecSum Ξ₂ (hE₁.levelEquiv hE₂ hΞ₁.one_ne_zero hΞ₂.one_ne_zero n a : H₂ →L[ℂ] H₂) =
      vecSum Ξ₁ (a : H₁ →L[ℂ] H₁) := by
  obtain ⟨_, m, rfl⟩ := a
  change vecSum Ξ₂ (hE₁.levelEquiv hE₂ hΞ₁.one_ne_zero hΞ₂.one_ne_zero n
    ⟨(hE₁.units n).matrixHom m, ⟨m, rfl⟩⟩ : H₂ →L[ℂ] H₂) = vecSum Ξ₁ ((hE₁.units n).matrixHom m)
  rw [hE₁.levelEquiv_matrixHom hE₂ _ _ n m ⟨m, rfl⟩,
    (hE₂.units n).vecSum_matrixHom hΞ₂ (hE₂.mem n), (hE₁.units n).vecSum_matrixHom hΞ₁ (hE₁.mem n)]

/-- Two von Neumann algebras with trace vectors, each with a dyadic tower whose levels are dense
for the norm of the trace vector, are isomorphic as star-algebras. -/
theorem nonempty_starAlgEquiv_of_isDyadicTower (hΞ₁ : M₁.IsTraceSeq Ξ₁)
    (hΞ₂ : M₂.IsTraceSeq Ξ₂) (hE₁ : IsDyadicTower M₁ E₁) (hE₂ : IsDyadicTower M₂ E₂)
    (hd₁ : ∀ x ∈ M₁, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ y ∈ unitsSpan (E₁ n), ‖ampApply Ξ₁ (x - y)‖ < ε)
    (hd₂ : ∀ x ∈ M₂, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ y ∈ unitsSpan (E₂ n), ‖ampApply Ξ₂ (x - y)‖ < ε) :
    Nonempty (M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) := by
  have hfin₁ := hE₁.finiteDimensional_level
  have hfin₂ := hE₂.finiteDimensional_level
  refine nonempty_starAlgEquiv_of_chain_of_closest hΞ₁ hΞ₂ hE₁.level hE₂.level hE₁.level_mono
    hE₂.level_mono hfin₁ hfin₂ (fun n _ => hE₁.level_le n) (fun n _ => hE₂.level_le n)
    (fun x hx ε hε => ?_) (fun x hx ε hε => ?_) (fun n x hx => ?_) (fun n x hx => ?_)
    (hE₁.levelEquiv hE₂ hΞ₁.one_ne_zero hΞ₂.one_ne_zero)
    (hE₁.levelEquiv_succ hE₂ hΞ₁.one_ne_zero hΞ₂.one_ne_zero) (hE₁.vecSum_levelEquiv hE₂ hΞ₁ hΞ₂)
  · obtain ⟨n, y, hy, h⟩ := hd₁ x hx ε hε
    exact ⟨n, y, hE₁.mem_level_iff.mpr hy, h⟩
  · obtain ⟨n, y, hy, h⟩ := hd₂ x hx ε hε
    exact ⟨n, y, hE₂.mem_level_iff.mpr hy, h⟩
  · obtain ⟨y, hy, hnorm, -, hmin⟩ :=
      hΞ₁.exists_expectation (hE₁.level n) (fun _ => hE₁.level_le n) hx
    exact ⟨y, hy, hnorm, hmin⟩
  · obtain ⟨y, hy, hnorm, -, hmin⟩ :=
      hΞ₂.exists_expectation (hE₂.level n) (fun _ => hE₂.level_le n) hx
    exact ⟨y, hy, hnorm, hmin⟩

end TwoTowers

end VonNeumannAlgebra
