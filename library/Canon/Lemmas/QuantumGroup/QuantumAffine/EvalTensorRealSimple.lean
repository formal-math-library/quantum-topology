/-
Real and non-prime simple modules of quantum affine sl(2) at a generic parameter.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorSimple
import Canon.QuantumGroup.HernandezLeclerc.Category

/-!
# Real and non-prime simple modules at `q = 2`

* `EvalTensor.isRealSimple_evalTypeOne`: every evaluation module is real simple.
* `EvalTensor.isPrimeSimple_evalTypeOne`: and prime.
* `EvalTensor.exists_simple_not_isPrimeSimple`: a product of two of them is simple and not prime,
  but prime in a category that contains neither factor.
* `EvalTensor.not_isRealSimple_of_isTensorProduct`: `E(1) ⊗ E(4)` is no real simple object.
-/

noncomputable section

namespace QuantumGroup.QuantumAffine.EvalTensor

/-- An evaluation module is real simple. -/
theorem isRealSimple_evalTypeOne (u : ℂˣ) :
    IsRealSimple CartanDatum.slTwo two (evalTypeOne u) := by
  have hq : ¬ IsOfFinOrder two := fun h => qPow_two_not_isOfFinOrder 0 (by rwa [qPow_two])
  obtain ⟨T, hT⟩ := exists_isTensorProduct slTwo_isFiniteType slTwo_isIndecomposable hq
    (evalTypeOne u) (evalTypeOne u)
  have h : (u : ℂ) ≠ 4 * u := fun h => u.ne_zero (by linear_combination (-1 / 3 : ℂ) * h)
  exact ⟨isSimpleModule_evalTypeOne u, ⟨T, hT⟩, fun _ => isSimpleModule_of_isTensorProduct h h⟩

/-- All the modules are closed under tensor products. -/
theorem isTensorClosed_all :
    IsTensorClosed CartanDatum.slTwo two (fun _ => True) := fun V W _ _ => by
  have hq : ¬ IsOfFinOrder two := fun h => qPow_two_not_isOfFinOrder 0 (by rwa [qPow_two])
  obtain ⟨T, hT⟩ := exists_isTensorProduct slTwo_isFiniteType slTwo_isIndecomposable hq V W
  exact ⟨T, hT, trivial⟩

/-- A module of dimension one is trivial. -/
theorem isTrivialModule_of_finrank_eq_one {V : TypeOneModule CartanDatum.slTwo two}
    (h : Module.finrank ℂ V = 1) : IsTrivialModule CartanDatum.slTwo two V :=
  QuantumAffineExampleModules.isTrivialModule_of_finrank_one _ two (fun i n hn he =>
    qPow_two_not_isOfFinOrder i (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, he⟩))
    V h

/-- An evaluation module has dimension two. -/
theorem finrank_evalTypeOne (u : ℂˣ) : Module.finrank ℂ (evalTypeOne u) = 2 :=
  (Module.finrank_fin_fun ℂ : Module.finrank ℂ (Fin 2 → ℂ) = 2)

/-- An evaluation module is prime in every monoidal category that contains it. -/
theorem isPrimeSimple_evalTypeOne (u : ℂˣ) {p : TypeOneModule CartanDatum.slTwo two → Prop}
    (hp : IsTensorClosed CartanDatum.slTwo two p) (hu : p (evalTypeOne u)) :
    IsPrimeSimple CartanDatum.slTwo two p (evalTypeOne u) := by
  refine ⟨hp, hu, isSimpleModule_evalTypeOne u, not_isTrivialModule_evalTypeOne u, ?_⟩
  rintro ⟨V, W, -, -, hV, hW, h⟩
  have h2 := QuantumAffineExampleModules.finrank_of_isTensorProduct h
  rw [finrank_evalTypeOne] at h2
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ ⟨_, h2⟩ with h1 | h1
  · exact hV (isTrivialModule_of_finrank_eq_one h1)
  · rw [h1] at h2
    exact hW (isTrivialModule_of_finrank_eq_one (by omega))

/-- `E(1) ⊗ E(1)` is simple and not trivial; it is not prime among all modules, and it is prime
in the category of the modules of square dimension, where neither factor lies. -/
theorem exists_simple_not_isPrimeSimple :
    ∃ T : TypeOneModule CartanDatum.slTwo two,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo two) T ∧
        ¬ IsTrivialModule CartanDatum.slTwo two T ∧
        ¬ IsPrimeSimple CartanDatum.slTwo two (fun _ => True) T ∧
        IsPrimeSimple CartanDatum.slTwo two (fun V => IsSquare (Module.finrank ℂ V)) T := by
  obtain ⟨T, hT, hs⟩ := exists_isTensorProduct_simple_square
  have h4 : Module.finrank ℂ T = 4 := by
    rw [QuantumAffineExampleModules.finrank_of_isTensorProduct hT, finrank_evalTypeOne]
  have ht : ¬ IsTrivialModule CartanDatum.slTwo two T := fun h => by
    rw [h.1] at h4
    omega
  refine ⟨T, hs, ht, fun h => h.2.2.2.2 ⟨_, _, trivial, trivial,
    not_isTrivialModule_evalTypeOne 1, not_isTrivialModule_evalTypeOne 1, hT⟩,
    fun V W hV hW => ?_, ⟨2, h4⟩, hs, ht, ?_⟩
  · obtain ⟨U, hU, -⟩ := isTensorClosed_all V W trivial trivial
    exact ⟨U, hU, show IsSquare (Module.finrank ℂ U) by
      rw [QuantumAffineExampleModules.finrank_of_isTensorProduct hU]; exact hV.mul hW⟩
  rintro ⟨V, W, ⟨a, ha⟩, ⟨b, hb⟩, hV, hW, h⟩
  have h2 := QuantumAffineExampleModules.finrank_of_isTensorProduct h
  rw [h4, ha, hb] at h2
  have ha2 : a ≤ 4 := (Nat.le_mul_self a).trans (Nat.le_of_dvd (by norm_num) ⟨_, h2⟩)
  have hb2 : b ≤ 4 := (Nat.le_mul_self b).trans
    (Nat.le_of_dvd (by norm_num) ⟨a * a, h2.trans (mul_comm _ _)⟩)
  interval_cases a <;> interval_cases b <;> simp at h2 <;>
    first
      | exact hV (isTrivialModule_of_finrank_eq_one (by simpa using ha))
      | exact hW (isTrivialModule_of_finrank_eq_one (by simpa using hb))

/-- `E(1) ⊗ E(4)` is not real simple, as it is not simple. -/
theorem not_isRealSimple_of_isTensorProduct {T : TypeOneModule CartanDatum.slTwo two}
    (H : IsTensorProduct CartanDatum.slTwo two (evalTypeOne 1) (evalTypeOne four) T) :
    ¬ IsRealSimple CartanDatum.slTwo two T :=
  fun h => not_isSimpleModule_of_isTensorProduct H h.1

end QuantumGroup.QuantumAffine.EvalTensor

end
