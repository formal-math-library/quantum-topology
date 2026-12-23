import Canon.Lemmas.OblomkovRozansky.HyperMap
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.ChartSections
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Operations

/-!
# Weights of the multiples by polynomials in the diagonal entries

The diagonal entries of `X` have the weight `λ²` of the torus, so the projection on one weight of
the multiples of one cochain by polynomials in them sees only finitely many degrees
(`exists_fg_weightProjection_smul`).
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000

variable {n : ℕ} (P : PeriodicComplex n)

variable (n) in
/-- The span of the diagonal entries of `X`. -/
def diagonalSpan : Submodule ℂ (functions n) :=
  Submodule.span ℂ (Set.range fun i : Fin n => entry 0 i i)

/-- The torus acts semilinearly over the functions. -/
theorem cochainTorus_smul (s : StrongGroup Unit n 1) (g : functions n) (x : P.Cochain) :
    P.cochainTorus s (g • x) = functionRep n (strongIncl Unit n 1 s) g • P.cochainTorus s x := by
  funext J T
  rw [cochainTorus_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    cochainTorus_apply,
    show P.localRep J (strongIncl Unit n 1 s) (g • x J T) =
      functionRep n (strongIncl Unit n 1 s) g • P.localRep J (strongIncl Unit n 1 s) (x J T) from
        P.localAct_smul J _ g _,
    smul_comm (monomialWeight Unit T s : ℂ) (functionRep n (strongIncl Unit n 1 s) g),
    smul_comm ((s.2.2.2⁻¹ ^ J.card : ℂˣ) : ℂ) (functionRep n (strongIncl Unit n 1 s) g)]

/-- A polynomial of degree `d` in the diagonal entries has the weight `λ^(2d)`. -/
theorem functionRep_strongIncl_of_mem_pow {d : ℕ} {g : functions n} (hg : g ∈ diagonalSpan n ^ d)
    (s : StrongGroup Unit n 1) :
    functionRep n (strongIncl Unit n 1 s) g = (s.2.2.1 : ℂ) ^ (2 * d) • g := by
  induction hg using Submodule.pow_induction_on_left' with
  | algebraMap c => rw [mul_zero, pow_zero, one_smul]; rfl
  | add x y d _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul m hm d x _ hx =>
    rw [functionRep_mul, hx, show 2 * d.succ = 2 + 2 * d by omega, pow_add, ← smul_mul_smul_comm]
    congr 1
    rw [diagonalSpan] at hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Subtype.ext (funext fun p => ?_)
      show ((strongIncl Unit n 1 s)⁻¹ • p).pair 0 i i = (s.2.2.1 : ℂ) ^ 2 • p.pair 0 i i
      rw [pair_smul]
      show (_ • conj _ p.pair 0) i i = _
      rw [Matrix.smul_apply, conj_apply_self (blockTriangular_matrixPart _) p.blockTriangular_pair]
      simp [pairFactor, strongIncl]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, smul_add]
    | smul c y _ hy => rw [map_smul, hy, smul_comm]

/-- The multiples of a cochain by polynomials of high degree in the diagonal entries miss a given
weight. -/
theorem exists_weightProjection_smul_eq_zero (ψ : StrongGroup Unit n 1 →* ℂ) (x : P.Cochain) :
    ∃ N, ∀ d, N < d → ∀ g ∈ diagonalSpan n ^ d,
      weightProjection P.iSup_weightVectors_cochainTorus ψ (g • x) = 0 := by
  classical
  have hx : x ∈ ⨆ φ, weightVectors P.cochainTorus φ :=
    P.iSup_weightVectors_cochainTorus ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem φ x hx =>
    let l : StrongGroup Unit n 1 →* ℂ :=
      { toFun := fun s => (s.2.2.1 : ℂ), map_one' := rfl, map_mul' := fun _ _ => rfl }
    suffices h : ∃ N, ∀ d, N < d → l ^ (2 * d) * φ ≠ ψ by
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun d hd g hg => ?_⟩
      refine weightProjection_of_mem_ne _ (hN d hd) fun u => ?_
      rw [cochainTorus_smul, functionRep_strongIncl_of_mem_pow hg, hx u, smul_comm, smul_assoc,
        ← mul_smul, mul_comm]
      simp [l]
    by_cases h : ∃ d, l ^ (2 * d) * φ = ψ
    swap
    · exact ⟨0, fun d _ hd => h ⟨d, hd⟩⟩
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun d hd hd' => ?_⟩
    let s : StrongGroup Unit n 1 := ((), 1, Units.mk0 2 two_ne_zero, 1)
    have e := congrFun (congrArg DFunLike.coe (hd'.trans hN.symm)) s
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply] at e
    have e2 := mul_right_cancel₀ (φ.toHomUnits s).ne_zero e
    rw [show l s = 2 from rfl] at e2
    have e3 : (2 : ℕ) ^ (2 * d) = 2 ^ (2 * N) := by exact_mod_cast e2
    have := Nat.pow_right_injective le_rfl e3
    omega
  | zero => exact ⟨0, fun _ _ _ _ => by rw [smul_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨max M N, fun d hd g hg => by
      rw [smul_add, map_add, hM d (lt_of_le_of_lt (le_max_left _ _) hd) g hg,
        hN d (lt_of_le_of_lt (le_max_right _ _) hd) g hg, add_zero]⟩

/-- **Finitely many degrees of the polynomials in the diagonal entries reach a given weight.** -/
theorem exists_fg_weightProjection_smul (ψ : StrongGroup Unit n 1 →* ℂ) (x : P.Cochain) :
    ∃ V : Submodule ℂ P.Cochain, V.FG ∧
      ∀ g ∈ diagonalEntries n,
        weightProjection P.iSup_weightVectors_cochainTorus ψ (g • x) ∈ V := by
  obtain ⟨N, hN⟩ := P.exists_weightProjection_smul_eq_zero ψ x
  let L : functions n →ₗ[ℂ] P.Cochain := weightProjection P.iSup_weightVectors_cochainTorus ψ ∘ₗ
    (LinearMap.toSpanSingleton (functions n) P.Cochain x).restrictScalars ℂ
  let W : Submodule ℂ (functions n) := (Finset.range (N + 1)).sup fun d => diagonalSpan n ^ d
  have hW : W.FG := Submodule.fg_finset_sup _ _ fun d _ =>
    (Submodule.fg_span (Set.finite_range _)).pow d
  refine ⟨W.map L, hW.map L, fun g hg => ?_⟩
  have hmul : (⨆ d, diagonalSpan n ^ d) * (⨆ d, diagonalSpan n ^ d) ≤ ⨆ d, diagonalSpan n ^ d := by
    rw [Submodule.iSup_mul]
    refine iSup_le fun d => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun d' => (pow_add (diagonalSpan n) d d').symm.le.trans
      (le_iSup (fun d => diagonalSpan n ^ d) (d + d'))
  have hg' : g ∈ ⨆ d, diagonalSpan n ^ d := by
    induction hg using Algebra.adjoin_induction with
    | mem y hy =>
      refine Submodule.mem_iSup_of_mem (p := fun d => diagonalSpan n ^ d) 1 ?_
      rw [pow_one]
      exact Submodule.subset_span hy
    | algebraMap c =>
      refine Submodule.mem_iSup_of_mem (p := fun d => diagonalSpan n ^ d) 0 ?_
      rw [pow_zero]
      exact Submodule.algebraMap_mem c
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact hmul (Submodule.mul_mem_mul hy hz)
  suffices (⨆ d, diagonalSpan n ^ d) ≤ (W.map L).comap L from this hg'
  refine iSup_le fun d => ?_
  by_cases hd : d ≤ N
  · exact (Finset.le_sup (f := fun d => diagonalSpan n ^ d) (Finset.mem_range.2 (by omega))).trans
      (Submodule.le_comap_map L W)
  · intro g hg
    show weightProjection P.iSup_weightVectors_cochainTorus ψ (g • x) ∈ W.map L
    rw [hN d (by omega) g hg]
    exact zero_mem _

end OblomkovRozansky.PeriodicComplex
