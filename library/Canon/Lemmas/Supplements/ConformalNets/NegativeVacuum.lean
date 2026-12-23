/-
The vacuum sector axiom of a defect for intervals oriented against their coordinate.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.ConformalNet.HaagDuality
import Canon.Lemmas.Supplements.ConformalNets.OppositeStandardForm

/-!
# The vacuum sector axiom for the other orientation

The vacuum sector axiom of a defect is written for bicoloured intervals that are oriented as their
coordinate is. It holds for the others too: the identity of the coordinate is an antiisomorphism of
the algebras, and a reflection exchanges a white interval with its mirror image.

## Main results

* `Supplements.extendsToDouble_white`: at a white end.
* `Supplements.extendsToDouble_black`: at a black end.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace Supplements

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- **The extension to a double, carried back along an antiisomorphism.** -/
theorem extendsToDouble_of_anti {A : Net} {J D K D' : Interval} {M N : VonNeumannAlgCat.{0}}
    {j : (A.alg J).Elements → N.Elements} {σ τ : Interval.Emb J D}
    (h : A.ExtendsToDouble N j σ τ) {θ : M.Elements →ₗ[ℂ] N.Elements} {p : Prop}
    (hθ : IsOrientedHom p θ) (hp : ¬ p) (hb : Function.Bijective θ) (ρ : Interval.Emb K J)
    (t : Interval.Emb D' D) (ht : t.IsPreserving) {σ' τ' : Interval.Emb K D'}
    (h₁ : t.comp σ' = τ.comp ρ) (h₂ : t.comp τ' = σ.comp ρ) {i : (A.alg K).Elements → M.Elements}
    (hi : ∀ x, θ (i x) = j (A.map ρ x)) : A.ExtendsToDouble M i σ' τ' := by
  obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h
  refine ⟨standardFormOfAnti S θ hθ.map_one hθ.map_star (hθ.map_mul_rev hp) hb hθ.normal,
    Φ.comp (A.mapHom t ht), isNormalMap_comp hΦ (A.map_normal t), fun x ↦ ?_, fun x ↦ ?_⟩
  · change Φ (A.map t (A.map σ' x)) = (S.right (θ (i x))).unop
    rw [← A.map_comp, h₁, A.map_comp, hτ, hi]
  · change Φ (A.map t (A.map τ' x)) = S.rep (θ (i x))
    rw [← A.map_comp, h₂, A.map_comp, hσ, hi]

variable {A B : Net} {D : BicolouredNet A B}

/-- The identity of the coordinate gives a bijection of the algebras. -/
theorem bijective_map_flip (I : BiInterval) : Function.Bijective (D.map I.flip) := by
  let b : BiInterval.Emb I.reverse I := ⟨Interval.Emb.id _, 1, one_pos, fun _ _ ↦ rfl⟩
  refine ⟨D.map_injective _, fun x ↦ ⟨D.map b x, ?_⟩⟩
  rw [← D.map_comp]
  exact D.map_id _ x

/-- The reflected white interval at the left end of an interval. -/
def reflectedWhite (I : BiInterval) {m : ℝ} (h : I.lo < m) (h' : m < 0) :
    BiInterval.WhiteEmb (I.toInterval.initial h).reverse I :=
  (I.initialWhite h h').comp (.reflect 0 (by simp [Interval.reverse]) (by simp [Interval.reverse]))

/-- **The vacuum sector axiom at a white end**, for an interval oriented against its coordinate. -/
theorem extendsToDouble_white (hD : D.IsDefect) (I : BiInterval) (hI : I.positive = false) {m : ℝ}
    (h : I.lo < m) (h' : m < 0) :
    A.ExtendsToDouble (D.alg I) (D.white (reflectedWhite I h h'))
      (Interval.Emb.incl (J := (I.toInterval.initial h).reverse.doubleHi) le_rfl
        (by simp only [Interval.doubleHi, Interval.initial, Interval.reverse]; linarith))
      (I.toInterval.initial h).reverse.reflectHi := by
  refine extendsToDouble_of_anti
    (hD.vacuumSectorLo I.reverse h h' (by simp [BiInterval.reverse, hI]))
    (D.map_oriented I.flip) I.not_isPreserving_flip (bijective_map_flip I)
    (.reflect 0 ?_ ?_) (.shift (2 * I.lo) ?_ ?_) (Interval.Emb.isPreserving_shift _ _ _) ?_ ?_
    fun x ↦ ?_
  · simp [Interval.reverse, Interval.initial, BiInterval.reverse]
  · simp [Interval.reverse, Interval.initial, BiInterval.reverse]
  · simp only [Interval.reverse, Interval.initial, BiInterval.reverse, Interval.doubleHi,
      Interval.doubleLo]
    linarith
  · simp only [Interval.reverse, Interval.initial, BiInterval.reverse, Interval.doubleHi,
      Interval.doubleLo]
    linarith
  · refine Interval.Emb.ext (funext fun x ↦ Subtype.ext ?_)
    change (x : ℝ) + 2 * I.lo = 2 * I.lo - (0 - x)
    ring
  · refine Interval.Emb.ext (funext fun x ↦ Subtype.ext ?_)
    change 2 * -I.lo - x + 2 * I.lo = 0 - x
    ring
  · rw [← D.map_white, ← D.white_comp]
    rfl

/-- The reflected black interval at the right end of an interval. -/
def reflectedBlack (I : BiInterval) {m : ℝ} (h : 0 < m) (h' : m < I.hi) :
    BiInterval.BlackEmb (I.toInterval.final h').reverse I :=
  (I.finalBlack h h').comp (.reflect 0 (by simp [Interval.reverse]) (by simp [Interval.reverse]))

/-- **The vacuum sector axiom at a black end**, for an interval oriented against its coordinate. -/
theorem extendsToDouble_black (hD : D.IsDefect) (I : BiInterval) (hI : I.positive = false) {m : ℝ}
    (h : 0 < m) (h' : m < I.hi) :
    B.ExtendsToDouble (D.alg I) (D.black (reflectedBlack I h h'))
      (Interval.Emb.incl (J := (I.toInterval.final h').reverse.doubleLo)
        (by simp only [Interval.doubleLo, Interval.final, Interval.reverse]; linarith) le_rfl)
      (I.toInterval.final h').reverse.reflectLo := by
  refine extendsToDouble_of_anti
    (hD.vacuumSectorHi I.reverse h h' (by simp [BiInterval.reverse, hI]))
    (D.map_oriented I.flip) I.not_isPreserving_flip (bijective_map_flip I)
    (.reflect 0 ?_ ?_) (.shift (2 * I.hi) ?_ ?_) (Interval.Emb.isPreserving_shift _ _ _) ?_ ?_
    fun x ↦ ?_
  · simp [Interval.reverse, Interval.final, BiInterval.reverse]
  · simp [Interval.reverse, Interval.final, BiInterval.reverse]
  · simp only [Interval.reverse, Interval.final, BiInterval.reverse, Interval.doubleHi,
      Interval.doubleLo]
    linarith
  · simp only [Interval.reverse, Interval.final, BiInterval.reverse, Interval.doubleHi,
      Interval.doubleLo]
    linarith
  · refine Interval.Emb.ext (funext fun x ↦ Subtype.ext ?_)
    change (x : ℝ) + 2 * I.hi = 2 * I.hi - (0 - x)
    ring
  · refine Interval.Emb.ext (funext fun x ↦ Subtype.ext ?_)
    change 2 * -I.hi - x + 2 * I.hi = 0 - x
    ring
  · rw [← D.map_black, ← D.black_comp]
    rfl

end Supplements

end
