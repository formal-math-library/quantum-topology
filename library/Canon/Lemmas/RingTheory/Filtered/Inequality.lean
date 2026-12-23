import Canon.Lemmas.RingTheory.Filtered.SymbolHomology
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The componentwise inequality for filtered rings

Let `F` be a filtered ring with Noetherian commutative ring of symbols `S`. Suppose that the duals
of free resolutions over `S` are exact at a prime `q` in places beyond the height of `q`, and, when
`q` is a minimal prime of the support, exactly away from that height, as they are for a regular
ring. Suppose also that every non-zero finitely presented module over the opposite filtered ring
has a prime of height at most `n` in the support of its symbols. Then every minimal prime of the
support of the symbols of a module over the filtered ring has height at most `n`: no component of
the characteristic variety is smaller than the weak inequality allows.
-/

namespace FilteredAlgebra

open Matrix

/-- The matrix over the opposite ring of the dual of the linear map of a matrix. -/
def dualMatrix {D ι κ : Type*} [Ring D] (A : Matrix ι κ D) : Matrix κ ι Dᵐᵒᵖ :=
  (A.map MulOpposite.op)ᵀ

theorem dualMatrix_mul {D ι κ μ : Type*} [Ring D] [Fintype κ] (A : Matrix ι κ D)
    (B : Matrix κ μ D) : dualMatrix B * dualMatrix A = dualMatrix (A * B) := by
  ext i j
  simp [dualMatrix, Matrix.mul_apply]

namespace SymbolRing

variable {D S : Type*} [Ring D] [CommRing S] (F : SymbolRing D S)

theorem IsFilteredMatrix.dualMatrix {ι κ : Type*} {F : SymbolRing D S} {d : ι → ℤ} {e : κ → ℤ}
    {A : Matrix ι κ D} (hA : F.IsFilteredMatrix d e A) :
    F.op.IsFilteredMatrix (fun j => -e j) (fun i => -d i) (FilteredAlgebra.dualMatrix A) :=
  fun j i => by
    show A i j ∈ F.piece (-e j - -d i)
    rw [show -e j - -d i = d i - e j by ring]
    exact hA i j

theorem symbolMatrix_dualMatrix {ι κ : Type*} (d : ι → ℤ) (e : κ → ℤ) (A : Matrix ι κ D) :
    F.op.symbolMatrix (fun j => -e j) (fun i => -d i) (FilteredAlgebra.dualMatrix A) =
      (F.symbolMatrix d e A)ᵀ := by
  ext j i
  show F.symbol (-e j - -d i) (A i j) = F.symbol (d i - e j) (A i j)
  rw [show -e j - -d i = d i - e j by ring]

/-- Consecutive differentials of the chosen resolution compose to zero. -/
theorem differential_mul_differential [IsNoetherianRing S] (t : Stage D) (k : ℕ) :
    F.differential t (k + 1) * F.differential t k = 0 := by
  classical
  refine funext fun i => ?_
  have h : Pi.single i 1 ᵥ* F.differential t (k + 1) ∈
      LinearMap.ker (F.differential t k).vecMulLinear :=
    (F.range_differential_succ t k).le ⟨Pi.single i 1, rfl⟩
  rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
    Matrix.single_one_vecMul] at h
  exact h

variable [IsNoetherianRing S]

/-- The shifts of the dual of the chosen resolution. -/
noncomputable def dualShift (t : Stage D) (k : ℕ) (j : Fin (F.stage t k).rank) : ℤ :=
  -(F.stage t k).shift j

/-- The differentials of the dual of the chosen resolution, over the opposite ring. -/
noncomputable def dualDifferential (t : Stage D) (k : ℕ) :
    Matrix (Fin (F.stage t k).rank) (Fin (F.stage t (k + 1)).rank) Dᵐᵒᵖ :=
  FilteredAlgebra.dualMatrix (F.differential t k)

theorem isFilteredMatrix_dualDifferential (t : Stage D) (k : ℕ) :
    F.op.IsFilteredMatrix (F.dualShift t k) (F.dualShift t (k + 1)) (F.dualDifferential t k) :=
  (F.isFilteredMatrix_differential t k).dualMatrix

theorem symbolMatrix_dualDifferential (t : Stage D) (k : ℕ) :
    F.op.symbolMatrix (F.dualShift t k) (F.dualShift t (k + 1)) (F.dualDifferential t k) =
      (F.symbolDifferential t k)ᵀ :=
  F.symbolMatrix_dualMatrix _ _ _

theorem dualDifferential_mul (t : Stage D) (k : ℕ) :
    F.dualDifferential t k * F.dualDifferential t (k + 1) = 0 := by
  rw [dualDifferential, dualDifferential, dualMatrix_mul, F.differential_mul_differential t k]
  ext
  simp [FilteredAlgebra.dualMatrix]

omit [IsNoetherianRing S] in
/-- The zero map into the first term of the dual complex is filtered. -/
theorem isFilteredMatrix_zero_fin {κ : Type*} (F : SymbolRing D S) (g : Fin 0 → ℤ) (d : κ → ℤ) :
    F.IsFilteredMatrix g d (0 : Matrix (Fin 0) κ D) :=
  fun j => j.elim0

omit [IsNoetherianRing S] in
theorem symbolMatrix_zero_fin {κ : Type*} (F : SymbolRing D S) (g : Fin 0 → ℤ) (d : κ → ℤ) :
    F.symbolMatrix g d (0 : Matrix (Fin 0) κ D) = 0 :=
  funext fun j => j.elim0

/-- The symbols of the chosen resolution start at the support of the symbols of the module. -/
theorem annihilator_symbolDifferential_zero (t : Stage D) :
    Module.annihilator S ((Fin (F.stage t 0).rank → S) ⧸
        LinearMap.range (F.symbolDifferential t 0).vecMulLinear) =
      Module.annihilator S ((Fin t.rank → S) ⧸ F.symbolSpan t.shift t.sub) := by
  rw [F.range_symbolDifferential_zero t]
  rfl

/-- **Componentwise inequality.** Given the weak inequality on the opposite side, every minimal
prime of the support of the symbols of a module has height at most `n`. The hypotheses on `S` are
those a regular ring satisfies, said for a free resolution `a` of `S^(rk 0) ⧸ range (a 0)` and the
transposed complex. -/
theorem height_le_of_mem_minimalPrimes (n : ℕ) (weak : F.op.HasHeightBound n)
    (exact_above : ∀ (rk : ℕ → ℕ) (a : ∀ k, Matrix (Fin (rk (k + 1))) (Fin (rk k)) S),
      (∀ k, LinearMap.range (a (k + 1)).vecMulLinear = LinearMap.ker (a k).vecMulLinear) →
      ∀ q : Ideal S, q.IsPrime → ∀ i : ℕ, q.height < (i + 1 : ℕ) →
        IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ)
    (exact_minimal : ∀ (rk : ℕ → ℕ) (a : ∀ k, Matrix (Fin (rk (k + 1))) (Fin (rk k)) S),
      (∀ k, LinearMap.range (a (k + 1)).vecMulLinear = LinearMap.ker (a k).vecMulLinear) →
      ∀ q : Ideal S, q ∈ (Module.annihilator S
          ((Fin (rk 0) → S) ⧸ LinearMap.range (a 0).vecMulLinear)).minimalPrimes →
        (0 < q.height → IsExactAtPrime q (0 : Matrix (Fin 0) (Fin (rk 0)) S) (a 0)ᵀ) ∧
        (∀ i : ℕ, ((i + 1 : ℕ) : ℕ∞) < q.height → IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ) ∧
        ∀ i : ℕ, q.height = (i + 1 : ℕ) → ¬ IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ)
    (t : Stage D) {p : Ideal S}
    (hp : p ∈ (Module.annihilator S
      ((Fin t.rank → S) ⧸ F.symbolSpan t.shift t.sub)).minimalPrimes) :
    p.height ≤ n := by
  have hpp : p.IsPrime := hp.1.1
  by_contra! hlt
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (hpp.ne_top) : p.height ≠ ⊤)
  rw [← hc, Nat.cast_lt] at hlt
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have hex := F.range_symbolDifferential_succ t
  obtain ⟨hzero, hbelow, htop⟩ := exact_minimal (fun k => (F.stage t k).rank)
    (F.symbolDifferential t) hex p (by rw [F.annihilator_symbolDifferential_zero t]; exact hp)
  have hsymb := F.symbolMatrix_dualDifferential t
  have hδ := F.isFilteredMatrix_dualDifferential t
  have hexact : LinearMap.ker (F.dualDifferential t (i + 1)).vecMulLinear ≤
      LinearMap.range (F.dualDifferential t i).vecMulLinear :=
    ker_le_range_of_forall_isExactAtPrime weak (hδ i) (hδ (i + 1)) (F.dualDifferential_mul t i)
      fun q hq hqn => by
        rw [hsymb, hsymb]
        exact exact_above (fun k => (F.stage t k).rank) (F.symbolDifferential t) hex q hq i (hqn.trans_lt (Nat.cast_lt.2 hlt))
  refine htop i hc.symm ?_
  have hright : IsExactAtPrime p
      (F.op.symbolMatrix (F.dualShift t (i + 1)) (F.dualShift t (i + 2))
        (F.dualDifferential t (i + 1)))
      (F.op.symbolMatrix (F.dualShift t (i + 2)) (F.dualShift t (i + 3))
        (F.dualDifferential t (i + 2))) := by
    rw [hsymb, hsymb]
    exact exact_above (fun k => (F.stage t k).rank) (F.symbolDifferential t) hex p hpp (i + 1) (hc ▸ Nat.cast_lt.2 (by omega))
  rw [← hsymb, ← hsymb]
  cases i with
  | zero =>
    refine isExactAtPrime_symbolMatrix (F.op.isFilteredMatrix_zero_fin (fun _ => 0) _) (hδ 0)
      (hδ 1) (hδ 2) (Matrix.zero_mul _) (F.dualDifferential_mul t 1) hexact ?_ hright
    rw [hsymb, F.op.symbolMatrix_zero_fin]
    exact hzero (hc ▸ Nat.cast_pos.2 (Nat.succ_pos 0))
  | succ j =>
    refine isExactAtPrime_symbolMatrix (hδ j) (hδ (j + 1)) (hδ (j + 2)) (hδ (j + 3))
      (F.dualDifferential_mul t j) (F.dualDifferential_mul t (j + 2)) hexact ?_ hright
    rw [hsymb, hsymb]
    exact hbelow j (hc ▸ Nat.cast_lt.2 (by omega))

end SymbolRing

end FilteredAlgebra
