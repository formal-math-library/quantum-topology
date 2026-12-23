/-
The modules of the line layers of the words of a weight, with their weights.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.LineDegree
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Weights
import Canon.Lemmas.QuantumGroup.Positivity.Operators.SymmetricFree
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Words
import Mathlib.RingTheory.AdjoinRoot

/-!
# The modules of the line layers

The product over the words of a weight of the modules of their line layers has weights, twice the
degree less the number of entries and a shift, is free over the symmetric polynomials on
homogeneous generators of bounded degree, and a component of a map commuting with `h` and the
symmetric polynomials commutes with them again.

## Main definitions and results

* `QuantumGroup.PositivityRoute.LineModules`, `QuantumGroup.PositivityRoute.lineWeights`
* `QuantumGroup.PositivityRoute.lineOperator`, `QuantumGroup.PositivityRoute.lineGenerator`
* `QuantumGroup.PositivityRoute.exists_lineExtend`,
  `QuantumGroup.PositivityRoute.mem_span_lineGenerator`
* `QuantumGroup.PositivityRoute.exists_componentMap`
-/

open Finset

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

/-- The module of the line layer of a word as a ring with its own instances. -/
abbrev LineQuotient (w : Word ν) : Type := AdjoinRoot (relation C ν w)

/-- The product of the modules of the line layers of the words. -/
abbrev LineModules (ν : I → ℕ) : Type := ∀ w : Word ν, LineQuotient C w

/-- The number of entries of a word. -/
def entryCount (w : Word ν) : ℕ := (entryProduct C ν w Polynomial.X).natDegree

/-- The entry product of a word is monic and homogeneous. -/
theorem entryProduct_monic_mem (w : Word ν) :
    (entryProduct C ν w Polynomial.X).Monic ∧
      entryProduct C ν w Polynomial.X ∈ lineDegree (Var ν) ℝ (entryCount C w) := by
  classical
  have hlin : ∀ z : Var ν × Var ν, (Polynomial.X + Polynomial.C (MvPolynomial.X z.2 -
      MvPolynomial.X z.1) : Polynomial (Pol ν)) ∈ lineDegree (Var ν) ℝ 1 := fun z =>
    add_mem X_mem_lineDegree
      (C_mem_lineDegree
        ((MvPolynomial.isHomogeneous_X ℝ z.2).sub (MvPolynomial.isHomogeneous_X ℝ z.1)))
  have hm : (entryProduct C ν w Polynomial.X).Monic := by
    simp only [entryProduct]
    refine Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_prod_of_monic _ _
      fun k _ => (Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_prod_of_monic _ _
        fun s _ => ?_).pow _
    split_ifs
    exacts [Polynomial.monic_X_add_C _, Polynomial.monic_one]
  refine ⟨hm, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, entryProduct C ν w Polynomial.X ∈ lineDegree (Var ν) ℝ n := by
    simp only [entryProduct]
    refine exists_prod_mem_lineDegree _ _ fun i _ => exists_prod_mem_lineDegree _ _ fun k _ => ?_
    obtain ⟨n, hn⟩ := exists_prod_mem_lineDegree (univ : Finset (Fin (ν i)))
      (fun r => ∏ s : Fin (ν k), if (s : ℕ) < stair w.1 i k r then
        Polynomial.X + Polynomial.C (MvPolynomial.X (⟨k, s⟩ : Var ν) - MvPolynomial.X ⟨i, r⟩)
          else (1 : Polynomial (Pol ν)))
      fun r _ => exists_prod_mem_lineDegree _ _ fun s _ => by
        split_ifs
        exacts [⟨1, hlin (⟨i, r⟩, ⟨k, s⟩)⟩, ⟨0, one_mem_lineDegree⟩]
    exact ⟨_, pow_mem_lineDegree hn _⟩
  rw [entryCount, ← eq_natDegree_of_monic hn hm]
  exact hn

/-- The relation of a word is monic, homogeneous and of degree one more than its entries. -/
theorem relation_monic_mem (w : Word ν) :
    (relation C ν w).Monic ∧ relation C ν w ∈ lineDegree (Var ν) ℝ (entryCount C w + 1) ∧
      (relation C ν w).natDegree = entryCount C w + 1 := by
  obtain ⟨hm, hmem⟩ := entryProduct_monic_mem C w
  refine ⟨Polynomial.monic_X.mul hm, ?_, ?_⟩
  · rw [add_comm]
    exact mul_mem_lineDegree X_mem_lineDegree hmem
  · rw [relation, Polynomial.monic_X.natDegree_mul hm, Polynomial.natDegree_X, add_comm]
    rfl

/-- The class in the module of a word of a polynomial in `h`. -/
abbrev lineClass (w : Word ν) : Polynomial (Pol ν) →ₐ[ℝ] LineQuotient C w :=
  (AdjoinRoot.mkₐ (relation C ν w)).restrictScalars ℝ

theorem lineClass_surjective (w : Word ν) : Function.Surjective (lineClass C w) :=
  AdjoinRoot.mk_surjective

theorem lineClass_relation_mul (w : Word ν) (q : Polynomial (Pol ν)) :
    lineClass C w (relation C ν w * q) = 0 :=
  AdjoinRoot.mk_eq_zero.2 (dvd_mul_right _ q)

theorem exists_eq_add_of_lineClass_eq {w : Word ν} {f g : Polynomial (Pol ν)}
    (h : lineClass C w f = lineClass C w g) : ∃ q, f = g + relation C ν w * q := by
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.1 h
  exact ⟨q, by rw [← hq, add_sub_cancel]⟩

/-- A representative of a class, linearly. -/
theorem exists_representative (w : Word ν) : ∃ σ : LineQuotient C w →ₗ[ℝ] Polynomial (Pol ν),
    ∀ x, lineClass C w (σ x) = x := by
  obtain ⟨σ, hσ⟩ := (lineClass C w).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (lineClass_surjective C w))
  exact ⟨σ, fun x => LinearMap.congr_fun hσ x⟩

/-- The weights: twice the degree less the entries and the shift `d₀`. -/
def lineWeights (ν : I → ℕ) (d₀ y : ℤ) : Submodule ℝ (LineModules C ν) :=
  Submodule.pi Set.univ fun w => ⨆ (n : ℕ) (_ : 2 * (n : ℤ) - entryCount C w - d₀ = y),
    (lineDegree (Var ν) ℝ n).map (lineClass C w).toLinearMap

theorem mem_lineWeights_iff {d₀ y : ℤ} {x : LineModules C ν} :
    x ∈ lineWeights C ν d₀ y ↔ ∀ w, x w = 0 ∨ ∃ n : ℕ, 2 * (n : ℤ) - entryCount C w - d₀ = y ∧
      ∃ g ∈ lineDegree (Var ν) ℝ n, lineClass C w g = x w := by
  constructor
  · intro h w
    have hw := h w trivial
    by_cases he : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C w - d₀ = y
    · obtain ⟨n, hn⟩ := he
      refine Or.inr ⟨n, hn, ?_⟩
      exact (iSup₂_le fun m hm => le_of_eq (by rw [show m = n by omega]) :
        (⨆ (m : ℕ) (_ : 2 * (m : ℤ) - entryCount C w - d₀ = y),
          (lineDegree (Var ν) ℝ m).map (lineClass C w).toLinearMap) ≤
            (lineDegree (Var ν) ℝ n).map (lineClass C w).toLinearMap) hw
    · push Not at he
      refine Or.inl ?_
      simpa using (iSup₂_le fun m hm => absurd hm (he m) :
        (⨆ (m : ℕ) (_ : 2 * (m : ℤ) - entryCount C w - d₀ = y),
          (lineDegree (Var ν) ℝ m).map (lineClass C w).toLinearMap) ≤ ⊥) hw
  · intro h w _
    rcases h w with h0 | ⟨n, hn, g, hg, hgx⟩
    · rw [h0]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ⟨g, hg, hgx⟩)

theorem single_mem_lineWeights {d₀ : ℤ} {w : Word ν} {n : ℕ} {g : Polynomial (Pol ν)}
    (hg : g ∈ lineDegree (Var ν) ℝ n) :
    Pi.single w (lineClass C w g) ∈ lineWeights C ν d₀ (2 * (n : ℤ) - entryCount C w - d₀) :=
  (mem_lineWeights_iff C).2 fun v => by
    by_cases hv : v = w
    · subst hv
      exact Or.inr ⟨n, rfl, g, hg, by rw [Pi.single_eq_same]⟩
    · exact Or.inl (Pi.single_eq_of_ne hv _)

/-- Multiplication by `h`, for `none`, or by a symmetric polynomial. -/
def lineOperator (ν : I → ℕ) : Option (symmetricPart ν) → Module.End ℝ (LineModules C ν) :=
  fun o => LinearMap.mulLeft ℝ fun w => lineClass C w
    (o.elim Polynomial.X fun s => Polynomial.C (s : Pol ν))

theorem lineOperator_none (x : LineModules C ν) (w : Word ν) :
    lineOperator C ν none x w = lineClass C w Polynomial.X * x w := rfl

theorem lineOperator_some (s : symmetricPart ν) (x : LineModules C ν) (w : Word ν) :
    lineOperator C ν (some s) x w = lineClass C w (Polynomial.C (s : Pol ν)) * x w := rfl

theorem lineOperator_commute (o o' : Option (symmetricPart ν)) (x : LineModules C ν) :
    lineOperator C ν o (lineOperator C ν o' x) = lineOperator C ν o' (lineOperator C ν o x) :=
  mul_left_comm _ _ x

theorem lineOperator_none_mem {d₀ y : ℤ} {x : LineModules C ν} (hx : x ∈ lineWeights C ν d₀ y) :
    lineOperator C ν none x ∈ lineWeights C ν d₀ (y + 2) :=
  (mem_lineWeights_iff C).2 fun w => by
    rcases (mem_lineWeights_iff C).1 hx w with h0 | ⟨n, hn, g, hg, hgx⟩
    · exact Or.inl (by rw [lineOperator_none, h0, mul_zero])
    · exact Or.inr ⟨1 + n, by push_cast; omega, Polynomial.X * g,
        mul_mem_lineDegree X_mem_lineDegree hg, by rw [map_mul, hgx]; rfl⟩

/-- The indices of the generators over the symmetric polynomials. -/
abbrev LineIndex (ν : I → ℕ) (κ : Type) : Type := Σ w : Word ν, κ × Fin (entryCount C w + 1)

/-- The generators over the symmetric polynomials: a basis element times a power of `h`. -/
def lineGenerator {κ : Type} (U : κ → Pol ν) (i : LineIndex C ν κ) : LineModules C ν :=
  Pi.single i.1 (lineClass C i.1 (Polynomial.C (U i.2.1) * Polynomial.X ^ (i.2.2 : ℕ)))

variable {κ : Type} [Fintype κ] [DecidableEq κ] {U : κ → Pol ν} {e : κ → ℕ}
  {c : κ → Module.End ℝ (Pol ν)}

omit [Fintype κ] [DecidableEq κ] in
theorem lineGenerator_mem (hU : ∀ j, MvPolynomial.IsWeightedHomogeneous (1 : Var ν → ℤ) (U j) (e j))
    (d₀ : ℤ) (i : LineIndex C ν κ) : lineGenerator C U i ∈ lineWeights C ν d₀
      (2 * ((e i.2.1 + i.2.2 : ℕ) : ℤ) - entryCount C i.1 - d₀) := by
  refine single_mem_lineWeights C ?_
  refine mul_mem_lineDegree
    (C_mem_lineDegree (isHomogeneous_of_isWeightedHomogeneous_int (hU _))) ?_
  simpa using pow_mem_lineDegree X_mem_lineDegree (i.2.2 : ℕ)

/-- The coordinates over the symmetric polynomials are linear, linear over these, expand every
class and keep the degrees. -/
theorem exists_lineCoord (hexp : ∀ f, ∑ j, U j * c j f = f)
    (hdual : ∀ i j, c i (U j) = if i = j then 1 else 0) (hsym : ∀ j f, c j f ∈ symmetricPart ν)
    (hlin : ∀ j, ∀ p ∈ symmetricPart ν, ∀ f, c j (p * f) = p * c j f)
    (hdeg : ∀ j f m, MvPolynomial.IsWeightedHomogeneous (1 : Var ν → ℤ) f m →
      MvPolynomial.IsWeightedHomogeneous (1 : Var ν → ℤ) (c j f) (m - e j)) (w : Word ν) :
    ∃ coord : κ → Fin (entryCount C w + 1) → LineQuotient C w →ₗ[ℝ] Pol ν,
      (∀ j l x, coord j l x ∈ symmetricPart ν) ∧
      (∀ j l, ∀ s ∈ symmetricPart ν, ∀ x,
        coord j l (lineClass C w (Polynomial.C s) * x) = s * coord j l x) ∧
      (∀ x, ∑ j, ∑ l, lineClass C w (Polynomial.C (coord j l x)) *
        lineClass C w (Polynomial.C (U j) * Polynomial.X ^ (l : ℕ)) = x) ∧
      (∀ j l j' (l' : Fin (entryCount C w + 1)),
        coord j l (lineClass C w (Polynomial.C (U j') * Polynomial.X ^ (l' : ℕ))) =
        if j = j' ∧ l = l' then 1 else 0) ∧
      ∀ j l n, ∀ g ∈ lineDegree (Var ν) ℝ n, coord j l (lineClass C w g) = 0 ∨
        ∃ d, d + (e j + l) = n ∧ (coord j l (lineClass C w g)).IsHomogeneous d := by
  classical
  obtain ⟨hm, hmem, hnat⟩ := relation_monic_mem C w
  obtain ⟨σ, hσ⟩ := exists_representative C w
  let coord : κ → Fin (entryCount C w + 1) → LineQuotient C w →ₗ[ℝ] Pol ν := fun j l =>
    c j ∘ₗ (Polynomial.lcoeff (Pol ν) (l : ℕ)).restrictScalars ℝ ∘ₗ
      (Polynomial.modByMonicHom (relation C ν w)).restrictScalars ℝ ∘ₗ σ
  have hcoord : ∀ j l g, coord j l (lineClass C w g) =
      c j ((g %ₘ relation C ν w).coeff (l : ℕ)) := by
    intro j l g
    change c j ((σ (lineClass C w g) %ₘ relation C ν w).coeff (l : ℕ)) = _
    obtain ⟨q, hq⟩ := exists_eq_add_of_lineClass_eq C (hσ (lineClass C w g))
    rw [hq, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hm).2 (dvd_mul_right _ q),
      add_zero]
  refine ⟨coord, fun j l x => hsym _ _, fun j l s hs x => ?_, fun x => ?_, fun j l j' l' => ?_,
    fun j l n g hg => ?_⟩
  · obtain ⟨g, rfl⟩ := lineClass_surjective C _ x
    rw [← map_mul, hcoord, hcoord, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
      Polynomial.coeff_smul, smul_eq_mul, hlin j s hs]
  · obtain ⟨g, rfl⟩ := lineClass_surjective C _ x
    simp only [hcoord]
    have hlt : (g %ₘ relation C ν w).natDegree < entryCount C w + 1 := by
      rw [← hnat]
      exact Polynomial.natDegree_modByMonic_lt g hm fun h1 => by
        rw [h1, Polynomial.natDegree_one] at hnat; omega
    have hrep : g %ₘ relation C ν w = ∑ j, ∑ l : Fin (entryCount C w + 1),
        Polynomial.C (c j ((g %ₘ relation C ν w).coeff (l : ℕ))) *
          (Polynomial.C (U j) * Polynomial.X ^ (l : ℕ)) := by
      rw [sum_comm]
      conv_lhs => rw [(g %ₘ relation C ν w).as_sum_range_C_mul_X_pow' hlt]
      rw [← Fin.sum_univ_eq_sum_range
        (fun l => Polynomial.C ((g %ₘ relation C ν w).coeff l) * Polynomial.X ^ l)]
      refine sum_congr rfl fun l _ => ?_
      conv_lhs => rw [← hexp ((g %ₘ relation C ν w).coeff (l : ℕ)), map_sum, sum_mul]
      exact sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hcl : lineClass C w (g %ₘ relation C ν w) = lineClass C w g := by
      conv_rhs => rw [← Polynomial.modByMonic_add_div g (relation C ν w), map_add,
        lineClass_relation_mul, add_zero]
    conv_rhs => rw [← hcl, hrep]
    simp only [map_sum, map_mul]
  · rw [hcoord, Polynomial.modByMonic_eq_self_iff hm |>.2, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    · by_cases hl : l = l'
      · subst hl
        simp [hdual]
      · rw [if_neg (fun h => hl (Fin.ext h)), mul_zero, map_zero, if_neg fun h => hl h.2]
    · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, hnat]
      exact_mod_cast l'.2
  · rw [hcoord]
    by_cases hln : (l : ℕ) ≤ n
    · have hh := ((modByMonic_mem_lineDegree hmem hm hg) (l : ℕ)).1 hln
      have hw := hdeg j _ _ (isWeightedHomogeneous_int_of_isHomogeneous hh)
      rcases lt_or_ge (n - (l : ℕ)) (e j) with h | h
      · exact Or.inl (eq_zero_of_isWeightedHomogeneous_neg (by omega) hw)
      · refine Or.inr ⟨n - l - e j, by omega, isHomogeneous_of_isWeightedHomogeneous_int ?_⟩
        rwa [Nat.cast_sub h]
    · refine Or.inl ?_
      rw [((modByMonic_mem_lineDegree hmem hm hg) (l : ℕ)).2 (by omega), map_zero]

/-- Values at the generators of shifted weights extend to a map of that degree that commutes with
the symmetric polynomials. -/
theorem exists_lineExtend [Fintype (Word ν)] (hexp : ∀ f, ∑ j, U j * c j f = f)
    (hdual : ∀ i j, c i (U j) = if i = j then 1 else 0) (hsym : ∀ j f, c j f ∈ symmetricPart ν)
    (hlin : ∀ j, ∀ p ∈ symmetricPart ν, ∀ f, c j (p * f) = p * c j f)
    (hdeg : ∀ j f m, MvPolynomial.IsWeightedHomogeneous (1 : Var ν → ℤ) f m →
      MvPolynomial.IsWeightedHomogeneous (1 : Var ν → ℤ) (c j f) (m - e j))
    (d₀ δ : ℤ) (val : LineIndex C ν κ → LineModules C ν)
    (hval : ∀ i, val i ∈ lineWeights C ν d₀
      (2 * ((e i.2.1 + i.2.2 : ℕ) : ℤ) - entryCount C i.1 - d₀ + δ)) :
    ∃ φ : Module.End ℝ (LineModules C ν),
      (∀ s x, φ (lineOperator C ν (some s) x) = lineOperator C ν (some s) (φ x)) ∧
        (∀ y, ∀ x ∈ lineWeights C ν d₀ y, φ x ∈ lineWeights C ν d₀ (y + δ)) ∧
        ∀ i, φ (lineGenerator C U i) = val i := by
  classical
  choose coord hcs hcl hcx hcd hcg using fun w : Word ν =>
    exists_lineCoord C hexp hdual hsym hlin hdeg w
  let act : Pol ν →ₗ[ℝ] LineModules C ν :=
    LinearMap.pi fun v => ((lineClass C v).comp Polynomial.CAlgHom).toLinearMap
  let φ : Module.End ℝ (LineModules C ν) := ∑ i : LineIndex C ν κ,
    LinearMap.mulRight ℝ (val i) ∘ₗ act ∘ₗ coord i.1 i.2.1 i.2.2 ∘ₗ LinearMap.proj i.1
  have hφ : ∀ x v, φ x v = ∑ i : LineIndex C ν κ,
      lineClass C v (Polynomial.C (coord i.1 i.2.1 i.2.2 (x i.1))) * val i v := fun x v => by
    simp [φ, act]
  refine ⟨φ, fun s x => funext fun v => ?_, fun y x hx => ?_, fun i => funext fun v => ?_⟩
  · simp only [hφ, lineOperator_some, hcl _ _ _ _ s.2, map_mul, mul_sum, mul_assoc]
  · refine (mem_lineWeights_iff C).2 fun v => ?_
    rw [hφ]
    by_cases he : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y + δ
    swap
    · refine Or.inl (sum_eq_zero fun i _ => ?_)
      rcases (mem_lineWeights_iff C).1 (hval i) v with h0 | ⟨m, hm, -⟩
      · rw [h0, mul_zero]
      rcases (mem_lineWeights_iff C).1 hx i.1 with h0 | ⟨n, hn, g, hg, hgx⟩
      · rw [h0, map_zero, map_zero, map_zero, zero_mul]
      rcases hcg i.1 i.2.1 i.2.2 n g hg with h0 | ⟨d, hd, -⟩
      · rw [← hgx, h0, map_zero, map_zero, zero_mul]
      · exact absurd ⟨d + m, by push_cast at hm ⊢; omega⟩ he
    obtain ⟨N, hN⟩ := he
    have hmem : ∀ i : LineIndex C ν κ, lineClass C v
        (Polynomial.C (coord i.1 i.2.1 i.2.2 (x i.1))) * val i v ∈
          (lineDegree (Var ν) ℝ N).map (lineClass C v).toLinearMap := fun i => by
      rcases (mem_lineWeights_iff C).1 (hval i) v with h0 | ⟨m, hm, g', hg', hgv⟩
      · rw [h0, mul_zero]; exact zero_mem _
      rcases (mem_lineWeights_iff C).1 hx i.1 with h0 | ⟨n, hn, g, hg, hgx⟩
      · rw [h0, map_zero, map_zero, map_zero, zero_mul]; exact zero_mem _
      rcases hcg i.1 i.2.1 i.2.2 n g hg with h0 | ⟨d, hd, hh⟩
      · rw [← hgx, h0, map_zero, map_zero, zero_mul]; exact zero_mem _
      · refine ⟨Polynomial.C (coord i.1 i.2.1 i.2.2 (x i.1)) * g', ?_, ?_⟩
        · rw [show N = d + m by push_cast at hm; omega, ← hgx]
          exact mul_mem_lineDegree (C_mem_lineDegree hh) hg'
        · change lineClass C v _ = _
          rw [map_mul, hgv]
    obtain ⟨g, hg, hgx⟩ := Submodule.sum_mem _ fun i (_ : i ∈ univ) => hmem i
    exact Or.inr ⟨N, hN, g, hg, hgx⟩
  · rw [hφ, sum_eq_single i (fun a _ ha => ?_) (fun h => absurd (mem_univ i) h), lineGenerator,
      Pi.single_eq_same, hcd, if_pos ⟨rfl, rfl⟩, map_one, map_one, one_mul]
    obtain ⟨w, j, l⟩ := a
    obtain ⟨w', j', l'⟩ := i
    by_cases hw : w = w'
    · subst hw
      rw [lineGenerator, Pi.single_eq_same, hcd,
        if_neg (fun h => ha (by obtain ⟨rfl, rfl⟩ := h; rfl)),
        map_zero, map_zero, zero_mul]
    · rw [lineGenerator, Pi.single_eq_of_ne hw, map_zero, map_zero, map_zero, zero_mul]

/-- The generators span over the symmetric polynomials. -/
theorem mem_span_lineGenerator [Fintype (Word ν)] (hexp : ∀ f, ∑ j, U j * c j f = f)
    (hdual : ∀ i j, c i (U j) = if i = j then 1 else 0) (hsym : ∀ j f, c j f ∈ symmetricPart ν)
    (hlin : ∀ j, ∀ p ∈ symmetricPart ν, ∀ f, c j (p * f) = p * c j f)
    (hdeg : ∀ j f m, MvPolynomial.IsWeightedHomogeneous (1 : Var ν → ℤ) f m →
      MvPolynomial.IsWeightedHomogeneous (1 : Var ν → ℤ) (c j f) (m - e j)) (x : LineModules C ν) :
    x ∈ Submodule.span ℝ {z | ∃ o ∈ Set.range (some : symmetricPart ν → Option (symmetricPart ν)),
      ∃ i, lineOperator C ν o (lineGenerator C U i) = z} := by
  classical
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun w _ => ?_
  obtain ⟨coord, hcs, -, hcx, -, -⟩ := exists_lineCoord C hexp hdual hsym hlin hdeg w
  conv => arg 2; rw [← hcx (x w), ← LinearMap.coe_single ℝ (fun v => LineQuotient C v), map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_sum]
  refine sum_mem fun l _ => Submodule.subset_span
    ⟨some ⟨_, hcs j l (x w)⟩, ⟨_, rfl⟩, ⟨w, j, l⟩, funext fun v => ?_⟩
  rw [lineOperator_some, LinearMap.coe_single, lineGenerator]
  by_cases hv : v = w
  · subst hv
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv, mul_zero]

/-- The projection onto a weight. -/
theorem exists_lineProjection (d₀ y : ℤ) : ∃ P : Module.End ℝ (LineModules C ν),
    (∀ x, P x ∈ lineWeights C ν d₀ y) ∧
      (∀ y', ∀ x ∈ lineWeights C ν d₀ y', P x = if y' = y then x else 0) ∧
      (∀ x v, (∀ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y → ∀ g, lineClass C v g = x v →
          lineComponent n g = 0) → P x v = 0) ∧
      ∀ (x : LineModules C ν) (v : Word ν) (n : ℕ) (g : Polynomial (Pol ν)),
        2 * (n : ℤ) - entryCount C v - d₀ = y → lineClass C v g = x v →
          P x v = lineClass C v (lineComponent n g) := by
  classical
  choose σ hσ using fun v : Word ν => exists_representative C v
  let P : Module.End ℝ (LineModules C ν) := LinearMap.pi fun v =>
    if h : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y then
      (lineClass C v).toLinearMap ∘ₗ lineComponent h.choose ∘ₗ σ v ∘ₗ LinearMap.proj v
    else 0
  have hkey : ∀ v n (g g' : Polynomial (Pol ν)), lineClass C v g = lineClass C v g' →
      lineClass C v (lineComponent n g) = lineClass C v (lineComponent n g') := by
    intro v n g g' hgg
    obtain ⟨q, rfl⟩ := exists_eq_add_of_lineClass_eq C hgg
    rw [map_add, lineComponent_mul (relation_monic_mem C v).2.1, map_add]
    split_ifs
    · rw [lineClass_relation_mul, add_zero]
    · rw [map_zero, add_zero]
  have hP : ∀ (x : LineModules C ν) v (n : ℕ) g, 2 * (n : ℤ) - entryCount C v - d₀ = y →
      lineClass C v g = x v → P x v = lineClass C v (lineComponent n g) := by
    intro x v n g hn hg
    simp only [P, LinearMap.pi_apply]
    rw [dif_pos ⟨n, hn⟩]
    have hc := (⟨n, hn⟩ : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y).choose_spec
    rw [show Exists.choose _ = n from by omega]
    exact hkey v n _ _ ((hσ v _).trans hg.symm)
  have hP0 : ∀ (x : LineModules C ν) v, (¬∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y) →
      P x v = 0 := fun x v hne => by
    simp only [P, LinearMap.pi_apply]
    rw [dif_neg hne]
    rfl
  refine ⟨P, fun x => (mem_lineWeights_iff C).2 fun v => ?_, fun y' x hx => funext fun v => ?_,
    fun x v h => ?_, hP⟩
  · by_cases he : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y
    · obtain ⟨n, hn⟩ := he
      exact Or.inr ⟨n, hn, _, lineComponent_mem n (σ v (x v)), (hP x v n _ hn (hσ v _)).symm⟩
    · exact Or.inl (hP0 x v he)
  · by_cases he : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y
    swap
    · rw [hP0 x v he]
      split_ifs with hy
      · rcases (mem_lineWeights_iff C).1 hx v with h0 | ⟨m, hm, -⟩
        · exact h0.symm
        · exact absurd ⟨m, by omega⟩ he
      · rfl
    obtain ⟨n, hn⟩ := he
    rcases (mem_lineWeights_iff C).1 hx v with h0 | ⟨m, hm, g, hg, hgx⟩
    · rw [hP x v n 0 hn (by rw [map_zero, h0]), map_zero, map_zero]
      split_ifs <;> simp [h0]
    · rw [hP x v n g hn hgx, lineComponent_of_mem hg]
      by_cases hy : y' = y
      · rw [if_pos hy, if_pos (by omega), hgx]
      · rw [if_neg hy, if_neg (by omega), map_zero]; rfl
  · by_cases he : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y
    · obtain ⟨n, hn⟩ := he
      rw [hP x v n _ hn (hσ v _), h n hn _ (hσ v _), map_zero]
    · exact hP0 x v he

/-- A map commuting with `h` and the symmetric polynomials has a component of every degree that
commutes with them. -/
theorem exists_componentMap [Fintype (Word ν)] (d₀ δ : ℤ) (φ : Module.End ℝ (LineModules C ν))
    (hφ : ∀ o x, φ (lineOperator C ν o x) = lineOperator C ν o (φ x)) :
    ∃ φ' ∈ degreeMaps (lineOperator C ν) (lineWeights C ν d₀) δ,
      ∀ y, ∃ P : Module.End ℝ (LineModules C ν),
        (∀ y', ∀ x ∈ lineWeights C ν d₀ y', P x = if y' = y + δ then x else 0) ∧
        (∀ (x : LineModules C ν) (v : Word ν) (n : ℕ) (g : Polynomial (Pol ν)),
          2 * (n : ℤ) - entryCount C v - d₀ = y + δ → lineClass C v g = x v →
            P x v = lineClass C v (lineComponent n g)) ∧
        ∀ x ∈ lineWeights C ν d₀ y, φ' x = P (φ x) := by
  classical
  obtain ⟨κ, hκ, hκ', U, e, c, hexp, hdual, hsym, hlin, hU, hdeg, -⟩ := exists_symmetric_basis ν
  choose P hPmem hPid hPzero hP using fun y : ℤ => exists_lineProjection C (ν := ν) d₀ y
  let wt : LineIndex C ν κ → ℤ := fun i =>
    2 * ((e i.2.1 + i.2.2 : ℕ) : ℤ) - entryCount C i.1 - d₀
  obtain ⟨φ', hS, hdeg', hgen⟩ := exists_lineExtend C hexp hdual hsym hlin hdeg d₀ δ
    (fun i => P (wt i + δ) (φ (lineGenerator C U i))) fun i => hPmem _ _
  have hPmul : ∀ (y : ℤ) {d : ℕ} {r : Polynomial (Pol ν)}, r ∈ lineDegree (Var ν) ℝ d →
      ∀ x : LineModules C ν, P (y + 2 * d) ((fun w => lineClass C w r) * x) =
        (fun w => lineClass C w r) * P y x := by
    intro y d r hr x
    funext v
    obtain ⟨g, hg⟩ := lineClass_surjective C _ (x v)
    have hrx : lineClass C v (r * g) = ((fun w => lineClass C w r) * x : LineModules C ν) v := by
      rw [map_mul, Pi.mul_apply]
      exact congrArg _ hg
    by_cases he : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y
    · obtain ⟨n, hn⟩ := he
      rw [hP (y + 2 * d) _ v (d + n) _ (by push_cast; omega) hrx, lineComponent_mul hr,
        if_pos (Nat.le_add_right d n), Nat.add_sub_cancel_left, map_mul, Pi.mul_apply,
        hP y x v n g hn hg]
    · rw [Pi.mul_apply, hPzero y x v (fun n hn => absurd ⟨n, hn⟩ he), mul_zero]
      by_cases he' : ∃ n : ℕ, 2 * (n : ℤ) - entryCount C v - d₀ = y + 2 * d
      · obtain ⟨n, hn⟩ := he'
        rw [hP (y + 2 * d) _ v n _ hn hrx, lineComponent_mul hr,
          if_neg fun h => he ⟨n - d, by push_cast [h]; omega⟩, map_zero]
      · exact hPzero _ _ v fun n hn => absurd ⟨n, hn⟩ he'
  have hsymd : ∀ s ∈ symmetricPart ν, ∀ d,
      MvPolynomial.homogeneousComponent d s ∈ symmetricPart ν := fun s hs d π => by
    rw [MvPolynomial.rename_homogeneousComponent]
    exact congrArg _ (hs π)
  have hφ'mul : ∀ {d : ℕ} (s : symmetricPart ν), (s : Pol ν).IsHomogeneous d → ∀ i,
      φ' (lineOperator C ν (some s) (lineGenerator C U i)) =
        P (wt i + 2 * d + δ) (φ (lineOperator C ν (some s) (lineGenerator C U i))) := by
    intro d s hs i
    rw [hS, hgen, hφ, show wt i + 2 * (d : ℤ) + δ = wt i + δ + 2 * d by ring]
    exact (hPmul _ (C_mem_lineDegree hs) _).symm
  have hkey : ∀ y, ∀ x ∈ lineWeights C ν d₀ y, φ' x = P (y + δ) (φ x) := by
    intro y x hx
    rw [← show P y x = x from (hPid y y x hx).trans (if_pos rfl)]
    have hall : ∀ z, φ' (P y z) = P (y + δ) (φ (P y z)) := fun z => by
      induction mem_span_lineGenerator C hexp hdual hsym hlin hdeg z
          using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul t a _ ha => simp [ha]
      | mem a ha =>
        obtain ⟨_, ⟨s, rfl⟩, i, rfl⟩ := ha
        have hsum : lineOperator C ν (some s) (lineGenerator C U i) =
            ∑ d ∈ range ((s : Pol ν).totalDegree + 1), lineOperator C ν
              (some ⟨_, hsymd _ s.2 d⟩) (lineGenerator C U i) := by
          funext v
          simp only [Finset.sum_apply, lineOperator_some, ← sum_mul, ← map_sum,
            MvPolynomial.sum_homogeneousComponent]
        rw [hsum]
        simp only [map_sum]
        refine sum_congr rfl fun d _ => ?_
        have hh := MvPolynomial.homogeneousComponent_isHomogeneous d (s : Pol ν)
        have hPd : P y (lineOperator C ν (some ⟨_, hsymd _ s.2 d⟩) (lineGenerator C U i)) =
            if wt i + 2 * d = y then
              lineOperator C ν (some ⟨_, hsymd _ s.2 d⟩) (lineGenerator C U i) else 0 := by
          have h := hPmul (y - 2 * d) (C_mem_lineDegree hh) (lineGenerator C U i)
          rw [sub_add_cancel] at h
          refine h.trans ?_
          rw [hPid (y - 2 * d) (wt i) _ (lineGenerator_mem C hU d₀ i)]
          by_cases hy : wt i + 2 * (d : ℤ) = y
          · rw [if_pos (by omega), if_pos hy]
            rfl
          · rw [if_neg (by omega), if_neg hy, mul_zero]
        rw [hPd]
        split_ifs with hy
        · rw [← hy]
          exact hφ'mul _ hh i
        · simp
    exact hall x
  refine ⟨φ', ⟨fun o x => ?_, hdeg'⟩, fun y => ⟨P (y + δ), hPid _, hP _, hkey y⟩⟩
  cases o with
  | some s => exact hS s x
  | none =>
    induction mem_span_lineGenerator C hexp hdual hsym hlin hdeg x
        using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul t a _ ha => simp [ha]
    | mem a ha =>
      obtain ⟨_, ⟨s, rfl⟩, i, rfl⟩ := ha
      rw [lineOperator_commute C none (some s), hS, hS, lineOperator_commute C none (some s)]
      refine congrArg _ ?_
      have hb := lineGenerator_mem C hU d₀ i
      rw [hkey _ _ (lineOperator_none_mem C hb), hkey _ _ hb, hφ,
        show wt i + 2 + δ = wt i + δ + 2 * ((1 : ℕ) : ℤ) by push_cast; ring]
      exact hPmul _ X_mem_lineDegree _

end QuantumGroup.PositivityRoute
