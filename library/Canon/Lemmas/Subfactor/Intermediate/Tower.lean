/-
Intermediate towers of an intermediate factor: existence, and their algebraic properties.
-/
import Canon.Lemmas.Subfactor.Intermediate.Base
import Canon.Lemmas.Subfactor.Intermediate.Representation
import Canon.Lemmas.Subfactor.Intermediate.Sequence
import Canon.Lemmas.Subfactor.IndexMultiplicative

/-!
# The intermediate tower of `N ⊆ P ⊆ M`

For factors of type II₁ with `[P : N] = b²` and `[M : P] = a²`, every Jones tower of `N ⊆ M` has
intermediate algebras and projections (`Subfactor.IsIntermediateTower`), and every intermediate
tower is the algebraic sequence of `Subfactor.Intermediate.IsSequence`, with `tr (e 1) = (a b)⁻²`
and constants `a⁻²`, `b⁻²`, `a⁻²`, …

## Main results

* `Subfactor.Intermediate.jonesIndex_eq_sq`: `[M : N] = (a b)²`.
* `Subfactor.Intermediate.exists_isSequence_of_isIntermediateTower`: the algebraic properties.
* `Subfactor.Intermediate.exists_isIntermediateTower`, `exists_tower`: existence.
-/

open scoped ENNReal

namespace Subfactor

namespace Intermediate

open Tower VonNeumannAlgebra TemperleyLiebB

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N P M : VonNeumannAlgebra H} {a b : ℝ}

/-- The index is multiplicative: `[M : N] = (a b)²`. -/
theorem jonesIndex_eq_sq (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNP : N ≤ P) (hPM : P ≤ M) (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2)) :
    jonesIndex N M = ENNReal.ofReal ((a * b) ^ 2) := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  rw [jonesIndex_mul_of_basis
    (fun _ _ _ _ hM' hle hτ' hne => exists_isQuasiBasis_of_jonesIndex_ne_top hM' hle hτ' hne)
    hN.1 hP.1 hM.1 hNP hPM hτ, hMP, hPN, ← ENNReal.ofReal_mul (sq_nonneg a), mul_pow]

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q : ℕ → StarSubalgebra ℂ B}
  {f : ℕ → B}

/-- The Markov constant of a Jones tower of `N ⊆ M` is `(a b)⁻²`. -/
theorem tr_e_one_eq (hP : P.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M)
    (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2)) (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2))
    (hJ : IsJonesTower N M T e tr) : tr (e 1) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨r, hr, hre⟩ := hJ.isAlgebraic.exists_tau_pos
  have h1 := hJ.jonesIndex_eq
  rw [jonesIndex_eq_sq hJ.isIIOneFactor_fst hP hJ.isIIOneFactor_snd hNP hPM hPN hMP, hre,
    Complex.ofReal_re, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (inv_pos.2 hr).le] at h1
  rw [hre, h1, inv_inv]

/-- The copy of `P` in a Jones tower of `N ⊆ M` is intermediate, with the constant `a⁻²`. -/
theorem isIntermediate_zero (hP : P.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) (ha : 0 < a)
    (hb : 0 < b) (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2)) (hJ : IsJonesTower N M T e tr)
    {Q₀ : StarSubalgebra ℂ B} (hQ : Q₀ ≤ T 1) (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1)
    (hι0 : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N)
    (hιP : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ Q₀ ↔ (x : H →L[ℂ] H) ∈ P)
    (hιtr : ∀ τ : (H →L[ℂ] H) → ℂ, M.IsTrace τ →
      ∀ x : M.toStarSubalgebra, tr (ι x) = τ x) :
    IsIntermediate T e tr 0 Q₀ (((a ^ 2)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨τ, hτ⟩ := hJ.isIIOneFactor_snd.2.2
  have h := isIntermediate_image hJ.isAlgebraic hNP hPM hτ ι hι0 hιP (hιtr τ hτ) hQ
    hJ.isIIOneFactor_fst.1 hP.1 hJ.isIIOneFactor_snd.1 (pow_pos hb 2) hPN
    (by rw [hMP]; exact ENNReal.ofReal_ne_top)
  rw [tr_e_one_eq hP hNP hPM hPN hMP hJ, ← Complex.ofReal_mul] at h
  convert h using 2
  field_simp

/-- A step of an intermediate tower is a step of the algebraic sequence. -/
theorem isProjection_step (hJ : IsJonesTower N M T e tr) {k : ℕ} {Q₀ : StarSubalgebra ℂ B}
    {ρ₀ : ℂ} (hQ : IsIntermediate T e tr k Q₀ ρ₀) (g : B) :
    IsIntermediateProjection (T k) Q₀ (T (k + 1)) (e (k + 1)) g tr ↔
      IsProjection T e tr k Q₀ g := by
  obtain ⟨n, c, d, hc, -⟩ := hQ.exists_basis
  exact isProjection_iff_isIntermediateProjection hJ.isAlgebraic (hJ.isJonesProjection k)
    (hJ.adjoin_level_eq k) hc

/-- **An intermediate tower is the algebraic sequence**, with the constants `a⁻²`, `b⁻²`, … -/
theorem exists_isSequence_of_isIntermediateTower (hP : P.IsIIOneFactor) (ha : 0 < a) (hb : 0 < b)
    (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2)) (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2))
    (hJ : IsJonesTower N M T e tr) (hI : IsIntermediateTower N P M T e tr Q f) :
    ∃ ρ : ℕ → ℂ, IsSequence T e tr Q f ρ ∧
      ∀ k, ρ k = if Even k then (((a ^ 2)⁻¹ : ℝ) : ℂ) else (((b ^ 2)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨-, -, hNP, hPM, -, hQ0, hf, hQ, ι, hι0, hιP, hιtr⟩ := hI
  have hτ := tr_e_one_eq hP hNP hPM hPN hMP hJ
  let ρ : ℕ → ℂ := fun k =>
    if Even k then (((a ^ 2)⁻¹ : ℝ) : ℂ) else (((b ^ 2)⁻¹ : ℝ) : ℂ)
  have hρ : ∀ k, ρ (k + 1) = tr (e 1) / ρ k := fun k => by
    show (if _ then _ else _) = _ / (if _ then _ else _)
    rw [hτ]
    have ha' := ha.ne'
    have hb' := hb.ne'
    by_cases hk : Even k <;> simp only [hk, Nat.even_add_one, not_true_eq_false, not_false_eq_true,
      ↓reduceIte] <;> rw [← Complex.ofReal_div] <;> congr 1 <;> field_simp
  have key : ∀ k, IsIntermediate T e tr k (Q k) (ρ k) := fun k => by
    induction k with
    | zero =>
      simpa [ρ] using isIntermediate_zero hP hNP hPM ha hb hPN hMP hJ hQ0 ι hι0 hιP hιtr
    | succ k ih =>
      have h1 := ih.next hJ.isAlgebraic ((isProjection_step hJ ih _).1 (hf k))
      rwa [← hρ k, nextAlg, hQ k] at h1
  exact ⟨ρ, ⟨key, fun k => (isProjection_step hJ (key k) _).1 (hf k), fun k => (hQ k).symm, hρ⟩,
    fun _ => rfl⟩

/-- Every Jones tower of `N ⊆ M` has intermediate algebras and projections. -/
theorem exists_isIntermediateTower (hP : P.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) (ha : 0 < a)
    (hb : 0 < b) (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2)) (hJ : IsJonesTower N M T e tr) :
    ∃ (Q : ℕ → StarSubalgebra ℂ B) (f : ℕ → B), IsIntermediateTower N P M T e tr Q f := by
  obtain ⟨ι, hι0, hιtr⟩ := hJ.exists_equiv
  obtain ⟨Q₀, hQ₀, hιP⟩ := exists_image (P := P) ι
  obtain ⟨Q, f, ρ, hQ, -, hf, hs⟩ := exists_isSequence hJ.isAlgebraic
    (isIntermediate_zero hP hNP hPM ha hb hPN hMP hJ hQ₀ ι hι0 hιP hιtr)
  subst hQ
  exact ⟨Q, f, hJ, hP, hNP, hPM, hf, hQ₀,
    fun k => (isProjection_step hJ (hs.intermediate k) _).2 (hs.projection k),
    fun k => (hs.alg_succ k).symm, ι, hι0, hιP, hιtr⟩

/-- There is an intermediate tower. -/
theorem exists_tower (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNP : N ≤ P) (hPM : P ≤ M) (ha : 0 < a) (hb : 0 < b)
    (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2)) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (Q : ℕ → StarSubalgebra ℂ B)
      (f : ℕ → B), IsJonesTower N M T e tr ∧ IsIntermediateTower N P M T e tr Q f := by
  obtain ⟨B, i₁, i₂, i₃, i₄, T, e, tr, hJ⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM (hNP.trans hPM)
      (by rw [jonesIndex_eq_sq hN hP hM hNP hPM hPN hMP]; exact ENNReal.ofReal_ne_top)
  obtain ⟨Q, f, hI⟩ := exists_isIntermediateTower hP hNP hPM ha hb hPN hMP hJ
  exact ⟨B, i₁, i₂, i₃, i₄, T, e, tr, Q, f, hJ, hI⟩

/-- The projections `e j` and `f j` of an intermediate tower lie in the relative commutants. -/
theorem e_f_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {ρ : ℕ → ℂ}
    (hs : IsSequence T e tr Q f ρ) {j : ℕ} (hj : 1 ≤ j) :
    e j ∈ relativeCommutant (T 0) (T (j + 1)) ∧ f j ∈ relativeCommutant (T 0) (T (j + 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hgen : ∀ g, g = e (j + 1) ∨ g = f (j + 1) →
      g ∈ FussCatalanWords.wordAlg ℂ (fun i => e (i + 1)) (fun i => f (i + 1)) (j + 1) :=
    fun g hg => Algebra.subset_adjoin ⟨j, j.lt_succ_self, hg⟩
  have key : ∀ g, g = e (j + 1) ∨ g = f (j + 1) → g ∈ T (j + 2) →
      g ∈ relativeCommutant (T 0) (T (j + 1 + 1)) := fun g hg hgT =>
    ⟨(StarSubalgebra.mem_centralizer_iff ℂ).2 fun s hs' =>
      ⟨(hs.commute_level_zero h (hgen g hg) hs').eq.symm,
        (hs.commute_level_zero h (hgen g hg) (star_mem hs')).eq.symm⟩, hgT⟩
  exact ⟨key _ (Or.inl rfl) (h.e_mem j), key _ (Or.inr rfl) (hs.f_mem h le_rfl)⟩

end Intermediate

end Subfactor
