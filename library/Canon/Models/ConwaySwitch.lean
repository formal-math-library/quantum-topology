/-
The polynomial `LieWeightConway.conway` of plane diagrams under crossing changes.
-/
import Canon.Models.LieWeightConway
import Canon.Lemmas.Knot.CrossingSwitch.Smoothing

/-!
# Crossing changes and the Conway polynomial of plane diagrams

The polynomial `LieWeightConway.conway D` of a plane diagram `D` is the skein value of the
oriented code of `D` with Conway's parameters (`conway_eq_value`). The results of
`Canon.Lemmas.Knot.CrossingSwitch` on that value are restated here for `conway`.

* `exists_sum_powerset_conway_eq_X_pow_mul`: the alternating sum of `conway` over the diagrams
  got from a diagram by switching the subsets of a set of `n` crossings is a multiple of `Xⁿ`.
* `coeff_two_conway_sub_sub_add_of_lt`: for two crossings `a`, `b` of a knot diagram whose
  component passes through `a`, `b`, a third crossing, and `a` again, the coefficient of `X²` of
  that alternating sum is the product of the signs of `a` and `b`.
-/

namespace LieWeightConway

open Khovanov Khovanov.Code Khovanov.PlaneDiagram Polynomial

/-- The polynomial `conway D` is the skein value of the code of `D` with Conway's parameters. -/
theorem conway_eq_value (D : PlaneDiagram) :
    conway D = (conwayParams (Polynomial ℤ) X).value (ocode D) := by
  simp [conway, Params.wval]

/-- **Finite differences of the Conway polynomial.** Let `S` be a set of `n` crossings of the
diagram `D`, and for each subset `σ` of `S` let `E σ` be a diagram with the picture of `D` and
with the order of the heights reversed exactly at the crossings in `σ`. Then the alternating sum
`∑_{σ ⊆ S} (-1)^{|σ|} conway (E σ)` is a multiple of `Xⁿ`. -/
theorem exists_sum_powerset_conway_eq_X_pow_mul (D : PlaneDiagram) (S : Finset (ℝ × ℝ))
    (hS : (S : Set (ℝ × ℝ)) ⊆ D.crossings) (E : Finset (ℝ × ℝ) → PlaneDiagram)
    (hE : ∀ σ ∈ S.powerset, ∃ h : D.n = (E σ).n,
      (∀ i t, ((E σ).toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        (((E σ).toFun (Fin.cast h j) q).2 < ((E σ).toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ (σ : Set (ℝ × ℝ))))) :
    ∃ r : Polynomial ℤ,
      ∑ σ ∈ S.powerset, (-1 : ℤ) ^ σ.card • conway (E σ) = X ^ S.card * r := by
  simpa only [conway_eq_value] using exists_sum_powerset_value_eq_X_pow_mul D S hS E hE

/-- **The second difference of the coefficient of `X²` of the Conway polynomial.** Let `D` be a
knot diagram whose component passes, at the parameters `t₁ < t₂ < t₃ < t₄ < t₁ + 1`, through a
crossing `a`, a crossing `b`, a third crossing, and `a` again, and through no crossing in between.
Let `Da`, `Db` and `Dab` be diagrams with the picture of `D` and with the order of the heights
reversed exactly at `a`, at `b`, and at both. Then the coefficient of `X²` of
`conway D - conway Da - conway Db + conway Dab` is the product of the signs of `a` and `b`. -/
theorem coeff_two_conway_sub_sub_add_of_lt {D Da Db Dab : PlaneDiagram} (hn : D.n = 1)
    {i : Fin D.n} {t₁ t₂ t₃ t₄ : ℝ} {a b : D.crossings} (ha₁ : (D.toFun i t₁).1 = a)
    (hb₂ : (D.toFun i t₂).1 = b) (hc₃ : (D.toFun i t₃).1 ∈ D.crossings)
    (ha₄ : (D.toFun i t₄).1 = a) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃) (h₃₄ : t₃ < t₄)
    (h₄₁ : t₄ < t₁ + 1) (hba : b ≠ a) (hca : (D.toFun i t₃).1 ≠ a) (hcb : (D.toFun i t₃).1 ≠ b)
    (hbet : ∀ v, (D.toFun i v).1 ∈ D.crossings →
      ¬ (t₁ < v ∧ v < t₂) ∧ ¬ (t₂ < v ∧ v < t₃) ∧ ¬ (t₃ < v ∧ v < t₄))
    (hDa : ∃ h : D.n = Da.n, (∀ i t, (Da.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Da.toFun (Fin.cast h j) q).2 < (Da.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ ({(a : ℝ × ℝ)} : Set (ℝ × ℝ)))))
    (hDb : ∃ h : D.n = Db.n, (∀ i t, (Db.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Db.toFun (Fin.cast h j) q).2 < (Db.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ ({(b : ℝ × ℝ)} : Set (ℝ × ℝ)))))
    (hDab : ∃ h : D.n = Dab.n, (∀ i t, (Dab.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Dab.toFun (Fin.cast h j) q).2 < (Dab.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔
            (D.toFun i p).1 ∉ ({(a : ℝ × ℝ), (b : ℝ × ℝ)} : Set (ℝ × ℝ))))) :
    (conway D - conway Da - conway Db + conway Dab).coeff 2 = (ε a : ℤ) * (ε b : ℤ) := by
  simpa only [conway_eq_value] using coeff_two_value_sub_sub_add_of_lt hn ha₁ hb₂ hc₃ ha₄ h₁₂ h₂₃
    h₃₄ h₄₁ hba hca hcb hbet hDa hDb hDab

end LieWeightConway
