/-
The Kapustin–Witten equations of fields built from a potential along a straight knot.
-/
import Canon.Lemmas.Gauge.NahmPole.StarFrame

/-!
# The symmetric ansatz along a straight knot

For fields with `A₁ = ∂₂Q`, `A₂ = -∂₁Q`, `Φ₀ = ∂_yQ` and the others in the normal plane, the
Kapustin–Witten equations reduce to the holomorphy relations of `Φ₁ - i Φ₂` and to
`ΔQ = -[Φ₁, Φ₂]`.

## Main results

* `KapustinWitten.jetEquations_knotAnsatz`: the reduction at a point.
-/

open Matrix

noncomputable section

namespace KapustinWitten

variable {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸]

/-- The Euclidean star is skew. -/
theorem starTwo_one_swap (ω : Fin 4 → Fin 4 → 𝔸) (μ ν : Fin 4) :
    starTwo 1 ω ν μ = -starTwo 1 ω μ ν := by
  simp only [starTwo, ← smul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ =>
    Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_)
  rw [smul_neg, ← neg_smul, leviCivita_eq, leviCivita_eq]
  congr 1
  ring

/-- The equations at parameter one are skew in their indices for the Euclidean metric, so six of
their components give all. -/
theorem jetEquations_one_eq_zero (A φ : OneJet 𝔸)
    (h : ∀ μ ν : Fin 4, μ < ν → (jetEquations 1 0 A φ).1 μ ν = 0)
    (hd : (jetEquations 1 0 A φ).2 = 0) : jetEquations 1 0 A φ = 0 := by
  have hk : ∀ μ ν, (jetEquations 1 0 A φ).1 ν μ = -(jetEquations 1 0 A φ).1 μ ν := fun μ ν => by
    simp only [jetEquations]
    rw [starTwo_one_swap _ μ ν]
    abel
  refine Prod.ext (funext₂ fun μ ν => ?_) hd
  rcases lt_trichotomy μ ν with hl | rfl | hl
  · exact h μ ν hl
  · have h2 : (2 : ℝ) • (jetEquations 1 0 A φ).1 μ μ = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hk μ μ)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rw [hk ν μ, h ν μ hl, neg_zero]; rfl

/-- **The ansatz.**  `q` and `qq` are the first and second derivatives of the potential, `a`, `b`
the values of `Φ₁`, `Φ₂` and `da`, `db` their derivatives. -/
theorem jetEquations_knotAnsatz {q : Fin 4 → 𝔸} {qq : Fin 4 → Fin 4 → 𝔸} {a b : 𝔸}
    {da db : Fin 4 → 𝔸} (hq : ∀ μ ν, q μ * q ν = q ν * q μ) (h0 : ∀ μ, qq 0 μ = 0)
    (hs : ∀ μ ν, qq μ ν = qq ν μ) (ha0 : da 0 = 0) (hb0 : db 0 = 0)
    (ha3 : da 3 = q 3 * b - b * q 3) (hb3 : db 3 = -(q 3 * a - a * q 3))
    (hre : da 1 + db 2 = q 1 * b - b * q 1 - (q 2 * a - a * q 2))
    (him : da 2 - db 1 = q 1 * a - a * q 1 + (q 2 * b - b * q 2)) :
    jetEquations 1 0 (![0, q 2, -q 1, 0], fun μ => ![0, qq μ 2, -qq μ 1, 0])
      (![q 3, a, b, 0], fun μ => ![qq μ 3, da μ, db μ, 0]) = 0 ↔
      qq 1 1 + qq 2 2 + qq 3 3 = -(a * b - b * a) := by
  refine ⟨fun h => ?_, fun hlap => jetEquations_one_eq_zero _ _ (fun μ ν hμν => ?_) ?_⟩
  · have h12 := congrFun (congrFun (congrArg Prod.fst h) 1) 2
    simp only [jetEquations, Prod.fst_zero, Pi.zero_apply] at h12
    rw [(starTwo_one_values fun κ l => by abel).2.2.2.1] at h12
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, h0,
      mul_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_mul, hq 2 1] at h12
    linear_combination (norm := abel) -h12
  · simp only [jetEquations]
    set ω : Fin 4 → Fin 4 → 𝔸 := fun κ l =>
      (![qq κ 3, da κ, db κ, 0] : Fin 4 → 𝔸) l - (![qq l 3, da l, db l, 0] : Fin 4 → 𝔸) κ +
        ((![0, q 2, -q 1, 0] : Fin 4 → 𝔸) κ * (![q 3, a, b, 0] : Fin 4 → 𝔸) l -
          (![q 3, a, b, 0] : Fin 4 → 𝔸) l * (![0, q 2, -q 1, 0] : Fin 4 → 𝔸) κ) -
        ((![0, q 2, -q 1, 0] : Fin 4 → 𝔸) l * (![q 3, a, b, 0] : Fin 4 → 𝔸) κ -
          (![q 3, a, b, 0] : Fin 4 → 𝔸) κ * (![0, q 2, -q 1, 0] : Fin 4 → 𝔸) l) with hω
    obtain ⟨s03, s13, s23, s12, s20, s01⟩ :=
      starTwo_one_values (ω := ω) fun κ l => by simp only [hω]; abel
    have s02 : starTwo 1 ω 0 2 = ω 3 1 := by
      have h := starTwo_one_swap ω 2 0
      rw [h, s20, show ω 1 3 = -ω 3 1 by simp only [hω]; abel, neg_neg]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (μ = 0 ∧ ν = 1) ∨ (μ = 0 ∧ ν = 2) ∨ (μ = 0 ∧ ν = 3) ∨ (μ = 1 ∧ ν = 2) ∨
          (μ = 1 ∧ ν = 3) ∨ (μ = 2 ∧ ν = 3) := by
      revert μ ν; decide
    all_goals change _ + starTwo 1 ω _ _ = 0
    all_goals simp only [s03, s13, s23, s12, s01, s02]
    all_goals simp only [hω, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, h0, hs 3 1, hs 3 2, hs 2 1, ha0, hb0, ha3, hb3,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero, mul_neg,
      neg_mul, hq 3 2, hq 3 1, hq 2 1]
    · abel
    · abel
    · linear_combination (norm := abel) -him
    · linear_combination (norm := abel) -hlap
    · abel
    · abel
  · simp only [jetEquations, divergence, inv_one, Fin.sum_univ_four, Matrix.one_apply,
      Matrix.cons_val, Pi.zero_apply, zero_smul, Fin.reduceEq, if_true, if_false, one_smul,
      add_zero, zero_add, h0, ha0, mul_zero, zero_mul, sub_zero, neg_mul, mul_neg]
    linear_combination (norm := abel) hre

end KapustinWitten

end
