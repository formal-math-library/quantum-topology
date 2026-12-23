/-
The vector representation of the specialised De Concini–Kac form of type `A₂`.
-/
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.QuantumGroup.Sl3VectorSample

/-!
# The vector representation of `U_ζ(𝔰𝔩₃)`

The vector representation of the generic quantum group of type `A₂` has Laurent polynomials as
entries, so it specialises at every `ζ`.

## Main statement

* `QuantumGroup.Uq.deConciniKacSpecialization.exists_sl3_vector_rep`: the representation with
  matrix units as values of the `E_i` and `F_i` and the expected diagonal values of the `K_i^{±1}`.
-/

noncomputable section

namespace QuantumGroup.Uq.deConciniKacSpecialization

open Finsupp

variable (k : Type*) [Field k] (ζ : kˣ)

/-- The vector representation of the specialisation of the De Concini–Kac form of type `A₂`, at
every value `ζ`, on the generators. -/
theorem exists_sl3_vector_rep :
    ∃ g : deConciniKacSpecialization k (CartanDatum.typeA 2) ζ →ₐ[k] Matrix (Fin 3) (Fin 3) k,
      (∀ i, g (deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ i) = Sl3Vector.E i) ∧
      (∀ i, g (deConciniKacSpecialization.F k (CartanDatum.typeA 2) ζ i) = Sl3Vector.F i) ∧
      (∀ i, g (deConciniKacSpecialization.K k (CartanDatum.typeA 2) ζ (single i 1)) =
        Sl3Vector.K ζ i) ∧
      ∀ i, g (deConciniKacSpecialization.K k (CartanDatum.typeA 2) ζ (single i (-1))) =
        Sl3Vector.Kinv ζ i := by
  set q := genericParameter k with hqdef
  set R := RootDatum.rootLattice (CartanDatum.typeA 2) with hRdef
  have hq : (q : RatFunc k) - ((q⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := by
    simpa [hqdef] using val_sub_val_inv_ne_zero (genericParameter k) ratFuncX_zpow_eq_one
  let ρ := Sl3Vector.rep q hq
  let P : (Fin 2 →₀ ℤ) → Prop := fun μ => ∀ a b,
    ρ (Uq.K (RatFunc k) q R μ) a b ∈ laurentSubalgebra k k
  have hKinv : ∀ i : Fin 2, ρ (Uq.K (RatFunc k) q R (single i (-1))) = Sl3Vector.Kinv q i := by
    intro i
    have h1 := Uq.K_mul_K (k := RatFunc k) (q := q) (R := R) (single i (-1)) (single i 1)
    rw [← single_add, neg_add_cancel, single_zero, Uq.K_zero] at h1
    have h2 := congrArg ρ h1
    rw [map_mul, map_one, Sl3Vector.rep_K] at h2
    calc ρ (Uq.K (RatFunc k) q R (single i (-1)))
        = ρ (Uq.K (RatFunc k) q R (single i (-1))) * (Sl3Vector.K q i * Sl3Vector.Kinv q i) := by
            rw [Sl3Vector.K_mul_Kinv, mul_one]
      _ = Sl3Vector.Kinv q i := by rw [← mul_assoc, h2, one_mul]
  have hadd : ∀ μ ν, P μ → P ν → P (μ + ν) := by
    intro μ ν h h' a b
    rw [← Uq.K_mul_K, map_mul, Matrix.mul_apply]
    exact sum_mem fun c _ => mul_mem (h a c) (h' c b)
  have hone : ∀ i : Fin 2, P (single i 1) ∧ P (single i (-1)) := by
    intro i
    obtain ⟨h1, h2⟩ := genericParameter_and_inv_mem_laurentSubalgebra k k
    constructor <;> intro a b
    · rw [Sl3Vector.rep_K]
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [Sl3Vector.K, one_mem, zero_mem, hqdef] <;>
        first | simpa using h1 | simpa using h2
    · rw [hKinv]
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [Sl3Vector.Kinv, one_mem, zero_mem, hqdef] <;>
        first | simpa using h1 | simpa using h2
  have hzero : P 0 := by
    intro a b
    rw [Uq.K_zero, map_one, Matrix.one_apply]
    split
    exacts [one_mem _, zero_mem _]
  have hsingle : ∀ (i : Fin 2) (n : ℤ), P (single i n) := fun i n => by
    induction n using Int.induction_on with
    | zero => rw [single_zero]; exact hzero
    | succ n hn => rw [single_add]; exact hadd _ _ hn (hone i).1
    | pred n hn => rw [sub_eq_add_neg, single_add]; exact hadd _ _ hn (hone i).2
  have hall : ∀ μ, P μ := fun μ => by
    induction μ using Finsupp.induction with
    | zero => exact hzero
    | single_add i n f _ _ ih => exact hadd _ _ (hsingle i n) ih
  obtain ⟨g, hg⟩ := exists_specialized_rep k (CartanDatum.typeA 2) ζ ρ
    (fun i a b => by
      rw [Sl3Vector.rep_E]
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, one_mem, zero_mem])
    (fun i a b => by
      rw [Sl3Vector.rep_F]
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, one_mem, zero_mem])
    hall
  let u : laurentSubalgebra k k := ⟨_, zpow_mem k 1⟩
  let u' : laurentSubalgebra k k := ⟨_, zpow_mem k (-1)⟩
  have hu : evalAt k ζ u = (ζ : k) := (evalAt_zpow k ζ 1).trans (by simp)
  have hu' : evalAt k ζ u' = ((ζ⁻¹ : kˣ) : k) := (evalAt_zpow k ζ (-1)).trans (by simp)
  refine ⟨g, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · ext a b
    rw [deConciniKacSpecialization.E, hg _ a b
      (![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]] i a b) (by
        rw [Sl3Vector.rep_E]
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E])]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E]
  · ext a b
    rw [deConciniKacSpecialization.F, hg _ a b
      (![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]] i a b) (by
        rw [Sl3Vector.rep_F]
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F])]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F]
  · ext a b
    rw [deConciniKacSpecialization.K, hg _ a b
      (![!![u, 0, 0; 0, u', 0; 0, 0, 1], !![1, 0, 0; 0, u, 0; 0, 0, u']] i a b) (by
        rw [Sl3Vector.rep_K]
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.K, u, u', hqdef])]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [Sl3Vector.K, hu, hu']
  · ext a b
    rw [deConciniKacSpecialization.K, hg _ a b
      (![!![u', 0, 0; 0, u, 0; 0, 0, 1], !![1, 0, 0; 0, u', 0; 0, 0, u]] i a b) (by
        rw [hKinv]
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.Kinv, u, u', hqdef])]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [Sl3Vector.Kinv, hu, hu']

end QuantumGroup.Uq.deConciniKacSpecialization

end
