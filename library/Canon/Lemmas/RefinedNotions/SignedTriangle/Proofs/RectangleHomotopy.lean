/-
Lemmas only: the null homotopy of products of triangles counts rectangles without negative domains.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.RectangleEnds
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity

/-!
# The homotopy of associativity

For four families of circles the two ways of composing triangles with their signs agree up to a null
homotopy that counts rectangles.  So each of its entries comes from a class of rectangles that
avoids the basepoint and is nowhere negative, and it does not raise compatible levels.

## Main results

* `RefinedNotions.SignedNaturality.exists_assoc_rectClass`: associativity with such a homotopy.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality.Associativity (HasRectangleAntichain)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : MultiDiagram 4} (χ : ClassCharacter M.Surface M.d) {Δ : MultiAnalyticData M}

/-- A sum of bounded rectangles of a plumbed family that does not vanish has a rectangle, which is
nowhere negative. -/
theorem exists_rectClass_of_boundedRectangleSum_ne_zero {P : Fin 4 → M.PathOn} {ς : ℝ → ℝ}
    {Jr : RectangleFields M.Surface M.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P ς Jr) {β n : ℤ}
    {r : ∀ (x : M.Generator 0 1) (y : M.Generator 1 2) (z : M.Generator 2 3) (v : M.Generator 0 3),
      Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z v → ℤ}
    {p : M.Surface} {x : M.Generator 0 1} {y : M.Generator 1 2} {z : M.Generator 2 3}
    {v : M.Generator 0 3} (h : boundedRectangleSum Δ β r p x y z v n ≠ 0) :
    ∃ R : M.RectClass x y z v, HasRectangleWinding p R n ∧
      ∀ q ∉ ⋃ a, familySet M.curve a, ∀ k, HasRectangleWinding q R k → 0 ≤ k := by
  by_contra hno
  exact h (finsum_eq_zero_of_forall_eq_zero fun t => (hno ⟨t.1.1.1.1, t.2, fun q hq k hk =>
    Δ.winding_nonneg_of_rectangle_member hJr (by decide) (by decide) (by decide) (by decide)
      t.1.1.2.2 hq hk⟩).elim)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {J : Fin 4 → Fin 4 → M.PathOn}
  (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 3 a b h.ne (J a b)) {K₁ K₂ K₃ K₄ : M.FamilyOn}
  (hK₁ : Δ.IsRegularFamily 3 J 0 1 2 K₁) (hK₂ : Δ.IsRegularFamily 3 J 0 2 3 K₂)
  (hK₃ : Δ.IsRegularFamily 3 J 1 2 3 K₃) (hK₄ : Δ.IsRegularFamily 3 J 0 1 3 K₄) (m : Fin M.k)
include hpath hK₁ hK₂ hK₃ hK₄

/-- **Associativity up to rectangles**: the entries of the null homotopy come from classes of
rectangles that avoid the basepoint and are nowhere negative. -/
theorem exists_assoc_rectClass (hk : M.k = 1) :
    ∃ (μ : ℤˣ) (r : M.Generator 0 1 → M.Generator 1 2 → M.Generator 2 3 → M.Generator 0 3 → ℤ),
      (∀ x y z v, r x y z v ≠ 0 → ∃ R : M.RectClass x y z v, HasRectangleWinding (M.w m) R 0 ∧
        ∀ q ∉ ⋃ a, familySet M.curve a, ∀ k, HasRectangleWinding q R k → 0 ≤ k) ∧
      ∀ x y z v, HasRectangleAntichain x y z v →
        ∑ᶠ p, ((absoluteRule _ _).twist χ).triangles m K₁ x y p *
            ((absoluteRule _ _).twist χ).triangles m K₂ p z v +
          μ * (-1) ^ (M.d * (absoluteRule M.Surface M.d).parity _ _ z).val *
            ∑ᶠ q, ((absoluteRule _ _).twist χ).triangles m K₃ y z q *
              ((absoluteRule _ _).twist χ).triangles m K₄ x q v +
          ∑ᶠ x', ((absoluteRule _ _).twist χ).discs m (J 0 1) x x' * r x' y z v +
          (-1) ^ ((absoluteRule M.Surface M.d).parity _ _ x).val *
            ∑ᶠ y', ((absoluteRule _ _).twist χ).discs m (J 1 2) y y' * r x y' z v +
          (-1) ^ ((absoluteRule M.Surface M.d).parity _ _ x +
              (absoluteRule M.Surface M.d).parity _ _ y + M.d).val *
            ∑ᶠ z', ((absoluteRule _ _).twist χ).discs m (J 2 3) z z' * r x y z' v +
          ∑ᶠ v', r x y z v' * ((absoluteRule _ _).twist χ).discs m (J 0 3) v' v = 0 := by
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hq : (2 : ℝ≥0∞) < 4 := by norm_num
  have hq' : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have := (M.pair 0 1 h01.ne).finite_generator
  have := (M.pair 1 2 h12.ne).finite_generator
  have := (M.pair 2 3 h23.ne).finite_generator
  have := (M.pair 0 3 (by decide)).finite_generator
  let P : Fin 4 → Fin 4 → M.PathOn := fun a b => if a < b then J a b else J 0 1
  have hP (a b : Fin 4) (h : a < b) : P a b = J a b := if_pos h
  have hreg (a b : Fin 4) (h : a < b) : Δ.IsRegularPath 4 a b h.ne (P a b) := by
    rw [hP a b h]
    exact isRegularPath_of_exponent hp hp' hq hq' (hpath a b h)
  have hnear (a b : Fin 4) : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal
      Δ.metric (P a b) := by
    by_cases h : a < b
    · exact (hreg a b h).path
    · rw [show P a b = J 0 1 from if_neg h]
      exact (hpath 0 1 h01).path
  have hfam {i j l : Fin 4} (hij : i < j) (hjl : j < l) {K : M.FamilyOn}
      (hK : Δ.IsRegularFamily 3 J i j l K) : Δ.IsRegularFamily 4 P i j l K := by
    refine isRegularFamily_of_exponent hp hp' hq hq' hij.ne hjl.ne (hij.trans hjl).ne
      (hnear i j) (hnear j l) (hnear i l) ?_
    rw [MultiAnalyticData.IsRegularFamily, hP i j hij, hP j l hjl, hP i l (hij.trans hjl)]
    exact hK
  have h₁ := hfam h01 h12 hK₁
  have h₂ := hfam (h01.trans h12) h23 hK₂
  have h₃ := hfam h12 h23 hK₃
  have h₄ := hfam h01 (h12.trans h23) hK₄
  obtain ⟨μ, hμ⟩ := exists_hasClassSumsOver hnear hreg h₁ h₂ h₃ h₄ m
  choose B hB using fun q : {q : M.Generator 0 1 × M.Generator 1 2 × M.Generator 2 3 ×
      M.Generator 0 3 // HasRectangleAntichain q.1 q.2.1 q.2.2.1 q.2.2.2} =>
    exists_forall_convolve_eq_zero (R := ℤ) hnear h01 h12 h23 hq hq' hk m hreg h₁ h₂ h₃ h₄ q.2 0
  obtain ⟨β, hβ⟩ := (Set.finite_range B).bddAbove
  obtain ⟨ς, T, a, b, Jr, r, hPl, hr⟩ := hμ β
  refine ⟨μ, fun x y z v => boundedRectangleSum Δ β
    (fun x y z v t => χ.rectangle (x := x) (y := y) (z := z) (v := v) t.1.1 * r x y z v t) (M.w m)
    x y z v 0, fun x y z v => exists_rectClass_of_boundedRectangleSum_ne_zero hPl.family,
    fun x y z v hanti => ?_⟩
  have key := hB ⟨(x, y, z, v), hanti⟩ β (hβ ⟨_, rfl⟩) hPl (hasClassSumsOver_twist χ (hr x y z v))
  simp only [FlavourLevels.convolve, Finset.Icc_self, Finset.sum_singleton, sub_self] at key
  exact key

end RefinedNotions.SignedNaturality
