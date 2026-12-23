/-
The presentation of the retracts of the rings of the words.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Algebras
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Reduction
import Canon.Lemmas.QuantumGroup.Positivity.Centred.WordFace

/-!
# The presentation of the classes of the words

A basis of the polynomials over the symmetric ones, at the current coordinates, presents the
product of the retracts of the rings of the words by copies of the line modules, one for every
basis element, with kernel the null space of the coordinates in every copy.

## Main results

* `QuantumGroup.PositivityRoute.lineOperator_polynomial_comm`
* `QuantumGroup.PositivityRoute.sideClass_eq_lineMap`
* `QuantumGroup.PositivityRoute.exists_sideClass_generation`
* `QuantumGroup.PositivityRoute.exists_presentation`
-/

open Finset MvPolynomial

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {N : ℕ}

/-- A map commuting with `h` and the symmetric polynomials commutes with the polynomials in `h`
with symmetric coefficients. -/
theorem lineOperator_polynomial_comm {φ : Module.End ℝ (LineModules C ν)}
    (hφ : φ ∈ commutant (lineOperator C ν)) {S : Polynomial (Pol ν)}
    (hS : ∀ k, S.coeff k ∈ symmetricPart ν) (x : LineModules C ν) :
    φ ((fun w => lineClass C w S) * x) = (fun w => lineClass C w S) * φ x := by
  have hmon : ∀ (k : ℕ) (s : symmetricPart ν) (x : LineModules C ν),
      φ ((fun w => lineClass C w (Polynomial.C (s : Pol ν) * Polynomial.X ^ k)) * x) =
        (fun w => lineClass C w (Polynomial.C (s : Pol ν) * Polynomial.X ^ k)) * φ x := by
    intro k
    induction k with
    | zero =>
      intro s x
      simp only [pow_zero, mul_one]
      exact commutant_apply ⟨φ, hφ⟩ (some s) x
    | succ k ih =>
      intro s x
      have h : ∀ y : LineModules C ν,
          (fun w => lineClass C w (Polynomial.C (s : Pol ν) * Polynomial.X ^ (k + 1))) * y =
            (fun w => lineClass C w (Polynomial.C (s : Pol ν) * Polynomial.X ^ k)) *
              lineOperator C ν none y := fun y => funext fun w => by
        simp only [Pi.mul_apply, lineOperator_none, pow_succ, map_mul, map_pow]
        ring
      rw [h, ih, commutant_apply ⟨φ, hφ⟩ none, ← h]
  have hsum : ∀ y : LineModules C ν, (fun w => lineClass C w S) * y = ∑ k ∈ S.support,
      (fun w => lineClass C w (Polynomial.C (S.coeff k) * Polynomial.X ^ k)) * y := fun y => by
    funext w
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, ← sum_mul, ← map_sum, ← S.as_sum_support_C_mul_X_pow]
  rw [hsum, hsum, map_sum]
  exact sum_congr rfl fun k _ => hmon k ⟨_, hS k⟩ x

/-- A polynomial in `h` with symmetric coefficients has one class at both sets of coordinates. -/
theorem sideClass_eq_lineMap (hN : 0 < N) (w : Word ν) {S : Polynomial (Pol ν)}
    (hS : ∀ k, S.coeff k ∈ symmetricPart ν) :
    sideClass C N w S = lineMap C hN w (lineClass C w S) := by
  rw [lineMap_lineClass, sideClass, AlgHom.comp_apply, S.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, sideLift_C, lineLift_C, wordClass_symmetric C w hN (hS _)]
  refine sum_congr rfl fun k _ => ?_
  simp [sideLift, lineLift]

variable {κ : Type} [Fintype κ] {U : κ → Pol ν} {e : κ → ℕ} {c : κ → Module.End ℝ (Pol ν)}

variable (U) in
/-- The sum of the classes of a family of polynomials times the classes of the elements of a
line module. -/
def wordSum (hN : 0 < N) (w : Word ν) : (κ → LineQuotient C w) →ₗ[ℝ] WordRing C w N :=
  ∑ j, LinearMap.mulLeft ℝ (sideClass C N w (Polynomial.C (U j))) ∘ₗ
    (lineMap C hN w).toLinearMap ∘ₗ LinearMap.proj j

theorem wordSum_apply (hN : 0 < N) (w : Word ν) (m : κ → LineQuotient C w) :
    wordSum C U hN w m = ∑ j, sideClass C N w (Polynomial.C (U j)) * lineMap C hN w (m j) := by
  simp [wordSum]

theorem wordSum_lineClass (hN : 0 < N) (w : Word ν) (g : κ → Polynomial (Pol ν)) :
    wordSum C U hN w (fun j => lineClass C w (g j)) =
      wordClass C w N (∑ j, Polynomial.C (rename Sum.inr (U j)) * lineLift ν (g j)) := by
  simp only [wordSum_apply, map_sum, map_mul, lineMap_lineClass, sideClass, AlgHom.comp_apply,
    sideLift_C]

/-- Every class of a word is such a sum. -/
theorem exists_wordSum_eq (hN : 0 < N) (hexp : ∀ f, ∑ j, U j * c j f = f)
    (hsym : ∀ j f, c j f ∈ symmetricPart ν) (w : Word ν)
    (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    ∃ m, wordSum C U hN w m = wordClass C w N f := by
  obtain ⟨g, hg⟩ := exists_wordClass_eq_sum C w hN hexp hsym f
  exact ⟨fun j => lineClass C w (g j), by rw [wordSum_lineClass, hg]⟩

/-- Such a sum vanishes when all its elements are classes in the null space. -/
theorem wordSum_eq_zero_iff [DecidableEq κ] (hN : 0 < N)
    (hdual : ∀ i j, c i (U j) = if i = j then 1 else 0) (hsym : ∀ j f, c j f ∈ symmetricPart ν)
    (hlin : ∀ j, ∀ s ∈ symmetricPart ν, ∀ f, c j (s * f) = s * c j f) (w : Word ν)
    (m : κ → LineQuotient C w) :
    wordSum C U hN w m = 0 ↔ ∀ j g, lineClass C w g = m j → g ∈ wordNull C w N := by
  choose g hg using fun j => lineClass_surjective C w (m j)
  rw [show m = fun j => lineClass C w (g j) from funext fun j => (hg j).symm, wordSum_lineClass,
    wordClass_sum_eq_zero_iff C w hN hdual hsym hlin]
  refine ⟨fun h j g' hg' => ?_, fun h j => h j _ rfl⟩
  obtain ⟨r, rfl⟩ := exists_eq_add_of_lineClass_eq C hg'
  exact add_mem (h j) (relation_mul_mem_wordNull C w r)

theorem sideClass_C_mem_gr (w : Word ν) {n : ℕ} {f : Pol ν} (hf : f.IsHomogeneous n) :
    sideClass C N w (Polynomial.C f) ∈ (wordLefschetz C w N).gr n :=
  wordClass_mem_gr C w (map_rename_mem_lineDegree Sum.inr (C_mem_lineDegree hf))

theorem lineMap_mem_gr (hN : 0 < N) (w : Word ν) {n : ℕ} {g : Polynomial (Pol ν)}
    (hg : g ∈ lineDegree (Var ν) ℝ n) :
    lineMap C hN w (lineClass C w g) ∈ (wordLefschetz C w N).gr n := by
  rw [lineMap_lineClass]
  exact wordClass_mem_gr C w (map_rename_mem_lineDegree Sum.inl hg)

/-- A sum of homogeneous terms of one degree is homogeneous. -/
theorem wordSum_mem_gr (hN : 0 < N)
    (hU : ∀ j, IsWeightedHomogeneous (1 : Var ν → ℤ) (U j) (e j)) (w : Word ν) {n : ℕ}
    {m : κ → LineQuotient C w}
    (hm : ∀ j, m j = 0 ∨ ∃ l, e j + l = n ∧ ∃ g ∈ lineDegree (Var ν) ℝ l, lineClass C w g = m j) :
    wordSum C U hN w m ∈ (wordLefschetz C w N).gr n := by
  let := (wordLefschetz C w N).graded
  rw [wordSum_apply]
  refine sum_mem fun j _ => ?_
  rcases hm j with h0 | ⟨l, rfl, g, hg, hgx⟩
  · rw [h0, map_zero, mul_zero]; exact zero_mem _
  · rw [← hgx]
    exact SetLike.mul_mem_graded
      (sideClass_C_mem_gr C w (isHomogeneous_of_isWeightedHomogeneous_int (hU j)))
      (lineMap_mem_gr C hN w hg)

/-- A homogeneous sum is a sum of homogeneous terms. -/
theorem exists_homogeneous_wordSum (hN : 0 < N)
    (hU : ∀ j, IsWeightedHomogeneous (1 : Var ν → ℤ) (U j) (e j)) (w : Word ν) {n : ℕ}
    (m : κ → LineQuotient C w) (hm : wordSum C U hN w m ∈ (wordLefschetz C w N).gr n) :
    ∃ m' : κ → LineQuotient C w,
      (∀ j, m' j = 0 ∨ ∃ l, e j + l = n ∧ ∃ g ∈ lineDegree (Var ν) ℝ l, lineClass C w g = m' j) ∧
        wordSum C U hN w m' = wordSum C U hN w m := by
  classical
  let := (wordLefschetz C w N).graded
  let π := GradedRing.proj (wordLefschetz C w N).gr n
  let comp : κ → Polynomial (Pol ν) → LineQuotient C w := fun j g =>
    if e j ≤ n then lineClass C w (lineComponent (n - e j) g) else 0
  have hπ : ∀ j g, π (sideClass C N w (Polynomial.C (U j)) *
      lineMap C hN w (lineClass C w g)) =
      sideClass C N w (Polynomial.C (U j)) * lineMap C hN w (comp j g) := by
    intro j g
    obtain ⟨B, hB⟩ := exists_sum_lineComponent g
    have hcomp : comp j g = ∑ l ∈ range B, comp j (lineComponent l g) := by
      simp only [comp]
      by_cases hj : e j ≤ n
      · simp only [if_pos hj]
        conv_lhs => rw [← hB, map_sum, map_sum]
      · simp [if_neg hj]
    conv_lhs => rw [← hB]
    rw [hcomp, map_sum, map_sum, mul_sum, map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have hin := SetLike.mul_mem_graded
      (sideClass_C_mem_gr C w (isHomogeneous_of_isWeightedHomogeneous_int (hU j)))
      (lineMap_mem_gr C hN w (lineComponent_mem l g))
    simp only [π, GradedRing.proj_apply, comp]
    by_cases hl : e j + l = n
    · subst hl
      rw [DirectSum.decompose_of_mem_same _ hin, if_pos (Nat.le_add_right _ _),
        lineComponent_of_mem (lineComponent_mem l g), if_pos (by omega)]
    · rw [DirectSum.decompose_of_mem_ne _ hin hl]
      split_ifs with hj
      · rw [lineComponent_of_mem (lineComponent_mem l g), if_neg (by omega), map_zero,
          map_zero, mul_zero]
      · rw [map_zero, mul_zero]
  choose g hg using fun j => lineClass_surjective C w (m j)
  refine ⟨fun j => comp j (g j), fun j => ?_, ?_⟩
  · by_cases hj : e j ≤ n
    · exact Or.inr ⟨n - e j, by omega, _, lineComponent_mem _ (g j), (if_pos hj).symm⟩
    · exact Or.inl (if_neg hj)
  · have h1 : π (wordSum C U hN w m) = wordSum C U hN w m := by
      simp only [π, GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same _ hm
    rw [← h1, wordSum_apply, wordSum_apply, map_sum]
    simp only [← hg, hπ]

/-- The classes at the current coordinates act on the sums by matrices of polynomials in `h`
with symmetric coefficients. -/
theorem exists_sideClass_mul_wordSum (hN : 0 < N) (hexp : ∀ f, ∑ j, U j * c j f = f)
    (hsym : ∀ j f, c j f ∈ symmetricPart ν) (t : Polynomial (Pol ν)) :
    ∃ S : κ → κ → Polynomial (Pol ν), (∀ j i k, (S j i).coeff k ∈ symmetricPart ν) ∧
      ∀ (w : Word ν) (m : κ → LineQuotient C w),
        wordSum C U hN w (fun j => ∑ i, lineClass C w (S j i) * m i) =
          sideClass C N w t * wordSum C U hN w m := by
  classical
  let S : κ → κ → Polynomial (Pol ν) := fun j i =>
    ∑ k ∈ (t * Polynomial.C (U i)).support,
      Polynomial.C (c j ((t * Polynomial.C (U i)).coeff k)) * Polynomial.X ^ k
  have hScoef : ∀ j i k, (S j i).coeff k ∈ symmetricPart ν := fun j i k => by
    simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact sum_mem fun l _ => by split_ifs <;> [exact hsym _ _; exact zero_mem _]
  have hexpand : ∀ i, t * Polynomial.C (U i) = ∑ j, Polynomial.C (U j) * S j i := fun i => by
    simp only [S, mul_sum]
    rw [sum_comm]
    conv_lhs => rw [(t * Polynomial.C (U i)).as_sum_support_C_mul_X_pow]
    refine sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← hexp ((t * Polynomial.C (U i)).coeff k), map_sum, sum_mul]
    exact sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
  refine ⟨S, hScoef, fun w m => ?_⟩
  rw [wordSum_apply, wordSum_apply, mul_sum]
  simp only [map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul (sideClass C N w), hexpand i, map_sum, sum_mul]
  exact sum_congr rfl fun j _ => by
    rw [map_mul (sideClass C N w), sideClass_eq_lineMap C hN w (hScoef j i), mul_assoc,
      map_mul (lineMap C hN w)]

/-- The basis at the first coordinates generates the classes of a word over those of `h` and the
current coordinates. -/
theorem exists_sideClass_generation (hN : 0 < N) (hexp : ∀ f, ∑ j, U j * c j f = f)
    (hsym : ∀ j f, c j f ∈ symmetricPart ν) (w : Word ν)
    (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    ∃ t : κ → Polynomial (Pol ν), wordClass C w N f =
      ∑ j, sideClass C N w (t j) * lineMap C hN w (lineClass C w (Polynomial.C (U j))) := by
  induction f using induction_lineLift with
  | hadd a b ha hb =>
    obtain ⟨t, ht⟩ := ha
    obtain ⟨t', ht'⟩ := hb
    exact ⟨t + t', by simp [map_add, ht, ht', add_mul, sum_add_distrib]⟩
  | hmul g v =>
    let S : κ → Polynomial (Pol ν) := fun j =>
      ∑ k ∈ g.support, Polynomial.C (c j (g.coeff k)) * Polynomial.X ^ k
    have hS : ∀ j k, (S j).coeff k ∈ symmetricPart ν := fun j k => by
      simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      exact sum_mem fun l _ => by split_ifs <;> [exact hsym _ _; exact zero_mem _]
    have hg : g = ∑ j, S j * Polynomial.C (U j) := by
      simp only [S, sum_mul]
      rw [sum_comm]
      conv_lhs => rw [g.as_sum_support_C_mul_X_pow]
      refine sum_congr rfl fun k _ => ?_
      conv_lhs => rw [← hexp (g.coeff k), map_sum, sum_mul]
      exact sum_congr rfl fun j _ => by rw [map_mul]; ring
    refine ⟨fun j => Polynomial.C v * S j, ?_⟩
    rw [map_mul, show wordClass C w N (Polynomial.C (rename Sum.inr v)) =
      sideClass C N w (Polynomial.C v) by rw [sideClass, AlgHom.comp_apply, sideLift_C],
      ← lineMap_lineClass C hN]
    conv_lhs => rw [hg, map_sum, map_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul (lineClass C w), map_mul (lineMap C hN w), map_mul (sideClass C N w),
      sideClass_eq_lineMap C hN w (hS j)]
    ring

variable [Fintype (Word ν)] [DecidableEq κ]

/-- The retracts of the rings of the words are presented by copies of the line modules. -/
theorem exists_presentation (hN : 0 < N) {d₀ : ℤ}
    (hd : ∀ w : Word ν, ((wordLefschetz C w N).dim : ℤ) = entryCount C w + d₀)
    (p : ∀ w : Word ν, Module.End ℝ (WordRing C w N))
    (hp : ∀ w x, ∃ f, p w x = wordClass C w N f)
    (hfix : ∀ w f, p w (wordClass C w N f) = wordClass C w N f)
    (hplin : ∀ w f x, p w (wordClass C w N f * x) = wordClass C w N f * p w x)
    (hexp : ∀ f, ∑ j, U j * c j f = f) (hdual : ∀ i j, c i (U j) = if i = j then 1 else 0)
    (hsym : ∀ j f, c j f ∈ symmetricPart ν)
    (hlin : ∀ j, ∀ s ∈ symmetricPart ν, ∀ f, c j (s * f) = s * c j f)
    (hU : ∀ j, IsWeightedHomogeneous (1 : Var ν → ℤ) (U j) (e j))
    (hdeg : ∀ j f m, IsWeightedHomogeneous (1 : Var ν → ℤ) f m →
      IsWeightedHomogeneous (1 : Var ν → ℤ) (c j f) (m - e j))
    {j₀ : κ} (he0 : e j₀ = 0) (hepos : ∀ j, j ≠ j₀ → 0 < e j) {gen top : ℤ}
    (hgen : ∀ i : LineIndex C ν κ,
      2 * ((e i.2.1 + i.2.2 : ℕ) : ℤ) - entryCount C i.1 - d₀ ≤ gen)
    (htop : ∀ (w : Word ν) (n : ℕ), 2 * (n : ℤ) - entryCount C w - d₀ < top →
      n + (levelVandermonde ν).totalDegree < N) :
    ∃ Ψ : (κ → LineModules C ν) →ₗ[ℝ] Retract p,
      Presentation (Q := Retract p) (lineOperator C ν) (lineWeights C ν d₀)
        (retractMul (A := fun w => WordRing C w N) (sideClass C N) p)
        (retractWeights (A := fun w => WordRing C w N) (fun w => wordLefschetz C w N) p) Ψ
        (lineKernel C N)
        (fun j => 2 * (e j : ℤ)) j₀ (Set.range some) (lineGenerator C U) gen top ∧
      ∀ m w, ((Ψ m w : LinearMap.range (p w)) : WordRing C w N) =
        wordSum C U hN w fun j => m j w := by
  classical
  have hp2 : ∀ w x, p w (p w x) = p w x := fun w x => by
    obtain ⟨f, hf⟩ := hp w x
    rw [hf, hfix]
  have hpψ : ∀ w q x, p w (sideClass C N w q * x) = sideClass C N w q * p w x :=
    fun w q x => hplin w (sideLift ν q) x
  let Φ : ∀ w : Word ν, (κ → LineModules C ν) →ₗ[ℝ] WordRing C w N := fun w =>
    wordSum C U hN w ∘ₗ LinearMap.pi fun j => LinearMap.proj w ∘ₗ LinearMap.proj j
  have hmem : ∀ w m, Φ w m ∈ LinearMap.range (p w) := fun w m => by
    choose g hg using fun j => lineClass_surjective C w (m j w)
    refine ⟨Φ w m, ?_⟩
    change p w (wordSum C U hN w fun j => m j w) = wordSum C U hN w fun j => m j w
    simp only [← hg, wordSum_lineClass, hfix]
  let Ψ : (κ → LineModules C ν) →ₗ[ℝ] Retract p :=
    LinearMap.pi fun w => (Φ w).codRestrict _ (hmem w)
  have hΨ : ∀ m w, ((Ψ m w : LinearMap.range (p w)) : WordRing C w N) =
      wordSum C U hN w fun j => m j w := fun _ _ => rfl
  have hext : ∀ q q' : Retract p, (∀ w, (q w : WordRing C w N) = q' w) → q = q' := fun q q' h =>
    funext fun w => Subtype.ext (h w)
  have hT : ∀ t q w, ((retractMul (A := fun w => WordRing C w N) (sideClass C N) p t q w :
        LinearMap.range (p w)) :
      WordRing C w N) = sideClass C N w t * q w := fun t q w =>
    coe_retractMul (sideClass C N) p hp2 hpψ t q w
  have honto : ∀ q, ∃ m, Ψ m = q := fun q => by
    choose f hf using fun w => hp w (q w : WordRing C w N)
    choose m hm using fun w => exists_wordSum_eq C hN hexp hsym w (f w)
    refine ⟨fun j w => m w j, hext _ _ fun w => ?_⟩
    obtain ⟨b, hb⟩ := (q w).2
    rw [hΨ, hm, ← hf, ← hb, hp2]
  obtain ⟨a, ha, ha0⟩ : ∃ a : ℝ, U j₀ = MvPolynomial.C a ∧ a ≠ 0 := by
    have h0 : (U j₀).IsHomogeneous (e j₀) := isHomogeneous_of_isWeightedHomogeneous_int (hU j₀)
    have h := (totalDegree_eq_zero_iff_eq_C (p := U j₀)).1
      (Nat.le_zero.1 (h0.totalDegree_le.trans he0.le))
    refine ⟨_, h, fun hz => ?_⟩
    have := hdual j₀ j₀
    rw [h, hz, MvPolynomial.C_0, map_zero, if_pos rfl] at this
    exact zero_ne_one this
  refine ⟨Ψ, ?_, hΨ⟩
  refine ⟨by simp [he0], fun j hj => by have := hepos j hj; omega, honto, fun m => ?_,
    fun φ hφ x hx => apply_mem_lineKernel C hφ hx,
    fun y hy x hx hxy => eq_zero_of_mem_lineKernel C hx hxy fun w n hn => htop w n (by omega),
    fun y q => ⟨fun hq => ?_, ?_⟩, ⟨-(∑ w : Word ν, (entryCount C w : ℤ)) - d₀, fun y hy => ?_⟩,
    fun t => ?_, fun o => ?_, fun t t' q => hext _ _ fun w => by simp only [hT]; ring,
    fun o o' x => lineOperator_commute C o o' x, fun o => ?_,
    fun i => ⟨_, hgen i, lineGenerator_mem C hU d₀ i⟩,
    fun x => mem_span_lineGenerator C hexp hdual hsym hlin hdeg x, fun δ val hval => ?_,
    fun i y y' hy hy' => ?_, fun j => ?_⟩
  · -- kernel
    have hz : ∀ w, ((Ψ m w : LinearMap.range (p w)) : WordRing C w N) = 0 ↔
        ∀ j g, lineClass C w g = m j w → g ∈ wordNull C w N := fun w => by
      rw [hΨ, wordSum_eq_zero_iff C hN hdual hsym hlin]
    constructor
    · intro h j
      exact (mem_lineKernel_iff C).2 fun w g hg => (hz w).1 (by rw [h]; rfl) j g hg
    · exact fun h => hext _ _ fun w => (hz w).2 fun j g hg => (mem_lineKernel_iff C).1 (h j) w g hg
  · -- homogeneous classes come from homogeneous sums
    obtain ⟨m, rfl⟩ := honto q
    have hq' := (mem_retractWeights_iff (A := fun w => WordRing C w N)
      (fun w => wordLefschetz C w N) p).1 hq
    have hw : ∀ w, ∃ m' : κ → LineQuotient C w,
        (∀ j, m' j = 0 ∨ ∃ l : ℕ, 2 * (l : ℤ) - entryCount C w - d₀ = y - 2 * (e j : ℤ) ∧
          ∃ g ∈ lineDegree (Var ν) ℝ l, lineClass C w g = m' j) ∧
        wordSum C U hN w m' = ((Ψ m w : LinearMap.range (p w)) : WordRing C w N) := by
      intro w
      rcases hq' w with h0 | ⟨n, hn, hgr⟩
      · exact ⟨0, fun j => Or.inl rfl, (map_zero _).trans h0.symm⟩
      obtain ⟨m', hm', hsum⟩ := exists_homogeneous_wordSum C hN hU w (fun j => m j w) (n := n)
        ((congrArg (· ∈ (wordLefschetz C w N).gr n) (hΨ m w)).mp hgr)
      refine ⟨m', fun j => (hm' j).imp_right fun ⟨l, hl, hg⟩ => ⟨l, ?_, hg⟩,
        hsum.trans (hΨ m w).symm⟩
      have := hd w
      omega
    choose m' hm' hsum using hw
    exact ⟨fun j w => m' w j, fun j => (mem_lineWeights_iff C).2 fun w => hm' w j,
      hext _ _ fun w => (hΨ _ w).trans (hsum w)⟩
  · -- sums of homogeneous terms are homogeneous
    rintro ⟨m, hm, rfl⟩
    refine (mem_retractWeights_iff (A := fun w => WordRing C w N)
      (fun w => wordLefschetz C w N) p).2 fun w => ?_
    rw [hΨ]
    by_cases he : ∃ n : ℕ, 2 * (n : ℤ) - (wordLefschetz C w N).dim = y
    · obtain ⟨n, hn⟩ := he
      refine Or.inr ⟨n, hn, wordSum_mem_gr C hN hU w fun j => ?_⟩
      refine ((mem_lineWeights_iff C).1 (hm j) w).imp_right fun ⟨l, hl, hg⟩ => ⟨l, ?_, hg⟩
      have := hd w
      omega
    · refine Or.inl ?_
      rw [show (fun j => m j w) = 0 from funext fun j => ?_, map_zero]
      rcases (mem_lineWeights_iff C).1 (hm j) w with h0 | ⟨l, hl, -⟩
      · exact h0
      · have := hd w
        exact absurd ⟨e j + l, by push_cast; omega⟩ he
  · -- bounded below
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    funext w
    rcases (mem_lineWeights_iff C).1 hx w with h0 | ⟨n, hn, -⟩
    · exact h0
    · have : (entryCount C w : ℤ) ≤ ∑ w, (entryCount C w : ℤ) :=
        single_le_sum (fun v _ => Int.natCast_nonneg (entryCount C v)) (mem_univ w)
      omega
  · -- the classes act on the copies
    obtain ⟨S, hScoef, hS⟩ := exists_sideClass_mul_wordSum C hN hexp hsym t
    refine ⟨LinearMap.pi fun j => ∑ i,
      LinearMap.mulLeft ℝ (fun w => lineClass C w (S j i)) ∘ₗ LinearMap.proj i,
      fun m => hext _ _ fun w => ?_, fun φ hφ m => funext fun j => ?_⟩
    · rw [hT, hΨ, hΨ, ← hS w fun j => m j w]
      refine congrArg _ (funext fun j => ?_)
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.mulLeft_apply, Finset.sum_apply, Pi.mul_apply]
    · simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.mulLeft_apply, map_sum]
      exact sum_congr rfl fun i _ => (lineOperator_polynomial_comm C hφ (hScoef j i) (m i)).symm
  · -- the operators on the copies are classes
    refine ⟨o.elim Polynomial.X fun s => Polynomial.C (s : Pol ν), fun m => hext _ _ fun w => ?_⟩
    have hcoef : ∀ k, (o.elim Polynomial.X fun s : symmetricPart ν =>
        Polynomial.C (s : Pol ν)).coeff k ∈ symmetricPart ν := fun k => by
      cases o with
      | none =>
        simp only [Option.elim_none, Polynomial.coeff_X]
        split_ifs
        exacts [one_mem _, zero_mem _]
      | some s =>
        simp only [Option.elim_some, Polynomial.coeff_C]
        split_ifs
        exacts [s.2, zero_mem _]
    simp only [hT, hΨ, wordSum_apply, mul_sum, sideClass_eq_lineMap C hN w hcoef]
    refine sum_congr rfl fun j _ => ?_
    simp only [lineOperator, LinearMap.mulLeft_apply, Pi.mul_apply, map_mul]
    ring
  · cases o with
    | none => exact ⟨2, le_rfl, Or.inr fun y x hx => lineOperator_none_mem C hx⟩
    | some s => exact ⟨2, le_rfl, Or.inl ⟨s, rfl⟩⟩
  · obtain ⟨φ, hS, hw, hb⟩ := exists_lineExtend C hexp hdual hsym hlin hdeg d₀ δ val
      fun i => hval i _ (lineGenerator_mem C hU d₀ i)
    exact ⟨φ, fun _ ⟨s, hs⟩ x => hs ▸ hS s x, hw, hb⟩
  · -- the weight of a generator
    obtain ⟨w, j, l⟩ := i
    obtain ⟨coord, -, -, -, hcd, -⟩ := exists_lineCoord C hexp hdual hsym hlin hdeg w
    have hne : lineGenerator C U ⟨w, j, l⟩ w ≠ 0 := fun h0 => by
      have := hcd j l j l
      rw [lineGenerator, Pi.single_eq_same] at h0
      rw [h0, map_zero, if_pos ⟨rfl, rfl⟩] at this
      exact zero_ne_one this
    rcases (mem_lineWeights_iff C).1 hy w with h0 | ⟨n, hn, g, hg, hgx⟩
    · exact absurd h0 hne
    rcases (mem_lineWeights_iff C).1 hy' w with h0 | ⟨n', hn', g', hg', hgx'⟩
    · exact absurd h0 hne
    by_contra hyy
    obtain ⟨r, hr⟩ := exists_eq_add_of_lineClass_eq C (hgx.trans hgx'.symm)
    have h := congrArg (lineComponent n) hr
    rw [map_add, lineComponent_of_mem hg, if_pos rfl, lineComponent_of_mem hg',
      if_neg (by omega), zero_add, lineComponent_mul (relation_monic_mem C w).2.1] at h
    refine hne ?_
    rw [← hgx, h]
    split_ifs
    · exact lineClass_relation_mul C w _
    · exact map_zero _
  · -- the copies are the classes of the basis
    refine ⟨Polynomial.C (MvPolynomial.C a⁻¹ * U j), fun y q hq => ?_,
      fun m => hext _ _ fun w => ?_⟩
    · refine (mem_retractWeights_iff (A := fun w => WordRing C w N)
        (fun w => wordLefschetz C w N) p).2 fun w => ?_
      rw [hT]
      rcases (mem_retractWeights_iff (A := fun w => WordRing C w N)
        (fun w => wordLefschetz C w N) p).1 hq w with h0 | ⟨n, hn, hgr⟩
      · exact Or.inl (by rw [h0, mul_zero])
      · refine Or.inr ⟨e j + n, by push_cast; omega, ?_⟩
        let := (wordLefschetz C w N).graded
        refine SetLike.mul_mem_graded (sideClass_C_mem_gr C w ?_) hgr
        simpa using (isHomogeneous_C (Var ν) a⁻¹).mul
          (isHomogeneous_of_isWeightedHomogeneous_int (hU j))
    · rw [hT, hΨ, hΨ, wordSum_apply, wordSum_apply, sum_eq_single j, sum_eq_single j₀]
      · rw [Function.update_self, Function.update_self, ← mul_assoc, ← map_mul, ← map_mul]
        congr 3
        rw [ha, mul_comm (MvPolynomial.C a⁻¹ * U j), ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ ha0, map_one, one_mul]
      · exact fun i _ hi => by simp [Function.update_of_ne hi]
      · exact fun h => absurd (mem_univ _) h
      · exact fun i _ hi => by simp [Function.update_of_ne hi]
      · exact fun h => absurd (mem_univ _) h

end QuantumGroup.PositivityRoute
