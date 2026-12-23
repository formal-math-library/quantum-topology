/-
The invariant of Murakami, Ohtsuki and Yamada with every colour 1 is the HOMFLY polynomial.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow
import Canon.Lemmas.Homfly.ColumnColoured.VectorValue
import Canon.Lemmas.QHolonomic.RatFuncScalars
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.Proofs.ColouredMOY

/-!
# The skein relation of the coloured invariant

With every colour `1` the invariant of a drawn diagram is the HOMFLY polynomial of its link at
`a = q ^ (-N)` and `z = q⁻¹ - q`, times the quantum integer `N`.  So it satisfies the skein relation
of quantum `sl(N)`.

## Main results

* `GlFoam.DrawnDiagram.mul_colouredMOYInvariant`: the comparison.
* `GlFoam.DrawnDiagram.colouredMOYInvariant_skein`: the skein relation.
-/

open QuantumGroup QuantumInvariant LaurentPolynomial
open LMOV.Cable (rankParam)
open scoped Manifold

namespace GlFoam.DrawnDiagram

/-- Evaluation at a negative power of the variable is injective. -/
theorem injective_eval₂_rankParam {N : ℕ} (hN : N ≠ 0) :
    Function.Injective (eval₂ (Int.castRingHom (RatFunc ℚ)) (rankParam ^ (-(N : ℤ)))) := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) := ((eval₂ (Int.castRingHom (RatFunc ℚ))
    (rankParam ^ (-(N : ℤ)))).comp (invert (R := ℤ)).toRingEquiv.toRingHom).toAlgebra
  have h := QHolonomic.algebraMap_injective_of_T hN (by
    rw [RingHom.algebraMap_toAlgebra]
    simp [rankParam])
  exact Function.Injective.of_comp_right h (invert (R := ℤ)).surjective

/-- **With every colour `1` the invariant is the HOMFLY polynomial** at `a = q ^ (-N)` and
`z = q⁻¹ - q`, times the quantum integer `N`. -/
theorem mul_colouredMOYInvariant {N k : ℕ} (hN : 2 ≤ N)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ} {D : DrawnDiagram}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : FoamCat.Draws D L h) (hc : ∀ e, D.colour e = 1)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial ℤ}
    (hP : Homfly.IsHomflyPolynomial ((isUnit_T (1 : ℤ)).unit ^ (-(N : ℤ))) (T (-1) - T 1) P) :
    (T 1 - T (-1)) * D.colouredMOYInvariant N = (T N - T (-N)) * P k L.toSphere := by
  have hinj := injective_eval₂_rankParam (N := N) (by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hN)
  have hs : ¬ IsOfFinOrder rankParam :=
    not_isOfFinOrder_of_transcendental rankParam Homfly.SymColour.transcendental_t.1
  obtain ⟨x, hx⟩ := exists_isLinkValue (CartanDatum.typeA n) rankParam
    (CartanDatum.isFiniteType_typeA _) hs ⟨L.toSphere, 0⟩
    (fun _ i => if (i : ℕ) + 1 = 1 then 1 else 0) (fun _ i => by
      dsimp only
      split_ifs <;> omega)
  have h1 := (isLinkValue_iff_colouredMOYInvariant hN hs hD (a := fun _ => 1) (fun _ => by omega)
    (fun e _ _ _ => hc e) x).1 hx
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  set φ := eval₂ (Int.castRingHom (RatFunc ℚ)) (rankParam ^ (-((n + 1 : ℕ) : ℤ))) with hφ
  have hT : ∀ j : ℤ, φ (T j) = RatFunc.X ^ (-((n + 1 : ℤ) * j)) := fun j => by
    rw [hφ, eval₂_T, ← zpow_mul, Units.val_zpow_eq_zpow_val]
    exact congrArg _ (by push_cast; ring)
  have hz : φ (T (-1) - T 1) = RatFunc.X ^ (n + 1) - (RatFunc.X ^ (n + 1))⁻¹ := by
    rw [map_sub, hT, hT, ← zpow_natCast, ← zpow_neg]
    simp
  have hz0 : φ (T (-1) - T 1) ≠ 0 := (map_ne_zero_iff φ hinj).2 <| by
    rw [← neg_sub]
    exact neg_ne_zero.2 Homfly.T_sub_T_neg_ne_zero
  have hP' := hP.map φ (IsRegular.of_ne_zero hz0).left
  have ha : Units.map (φ : ℤ[T;T⁻¹] →* RatFunc ℚ) ((isUnit_T (1 : ℤ)).unit ^
      (-((n + 1 : ℕ) : ℤ))) = rankParam ^ ((n + 1) * (n + 1)) := Units.ext <| by
    refine (congrArg φ (Homfly.val_unit_T_zpow _)).trans ((hT _).trans ?_)
    rw [Units.val_pow_eq_pow_val, LMOV.Cable.rankParam, Units.val_mk0, ← zpow_natCast]
    exact congrArg _ (by push_cast; ring)
  rw [hz, ha] at hP'
  simp only [if_true] at h1
  have hprod : (∏ i, ∏ j, if i < j then ((rankParam ^ (2 * L.linkingNumber i j *
      (-((1 : ℕ) : ℤ) * ((n + 1 : ℕ) - (1 : ℕ)) * ((n + 1 : ℕ) + 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
        else 1) = (RatFunc.X ^ (((n + 1 : ℤ) * (n + 1) - 1) *
          (2 * ∑ i, ∑ j, if i < j then L.linkingNumber i j else 0)))⁻¹ := by
    rw [← zpow_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← GarsideBaxter.DonaldsonThomas.prod_zpow_eq hX]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← GarsideBaxter.DonaldsonThomas.prod_zpow_eq hX]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [Units.val_zpow_eq_zpow_val, LMOV.Cable.rankParam, Units.val_mk0]
      exact congrArg _ (by push_cast; ring)
    · rw [mul_zero, mul_zero, neg_zero, zpow_zero]
  have h3 : φ (T (n + 1 : ℕ) - T (-(n + 1 : ℕ))) =
      -(RatFunc.X ^ ((n + 1) * (n + 1)) - (RatFunc.X ^ ((n + 1) * (n + 1)))⁻¹) := by
    rw [map_sub, hT, hT, ← zpow_natCast, ← zpow_neg, neg_sub]
    push_cast
    ring_nf
  have h2 := zpow_ne_zero (((n + 1 : ℤ) * (n + 1) - 1) *
    (2 * ∑ i, ∑ j, if i < j then L.linkingNumber i j else 0)) hX
  refine hinj ?_
  rw [map_mul, map_mul, h1, Homfly.eq_of_isLinkValue_vector hx hP', hprod, h3, ← neg_sub (T (-1)),
    map_neg, hz]
  rw [hz] at hz0
  generalize (RatFunc.X : RatFunc ℚ) ^ (n + 1) - (RatFunc.X ^ (n + 1))⁻¹ = B at hz0 ⊢
  field_simp

/-- **The skein relation of quantum `sl(N)`.**  Three links coincide outside a ball, in which they
show a positive crossing, a negative one and no crossing.  The invariants of diagrams of these links
with every colour `1` satisfy `q ^ N P(D₋) - q ^ (-N) P(D₊) = (q - q⁻¹) P(D₀)`. -/
theorem colouredMOYInvariant_skein {N n m : ℕ} (hN : 2 ≤ N)
    {Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m.succ}
    (hL : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Lp.toSphere Lm.toSphere L₀.toSphere)
    {Dp Dm D₀ : DrawnDiagram} {hp hm h₀ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hDp : FoamCat.Draws Dp Lp hp)
    (hDm : FoamCat.Draws Dm Lm hm) (hD₀ : FoamCat.Draws D₀ L₀ h₀) (hcp : ∀ e, Dp.colour e = 1)
    (hcm : ∀ e, Dm.colour e = 1) (hc₀ : ∀ e, D₀.colour e = 1) :
    T N * Dm.colouredMOYInvariant N - T (-N) * Dp.colouredMOYInvariant N =
      (T 1 - T (-1)) * D₀.colouredMOYInvariant N := by
  obtain ⟨Q, hQ⟩ := Homfly.exists_isHomflyPolynomial_T_zpow N
  have hz : (invert (R := ℤ)).toRingEquiv.toRingHom (T 1 - T (-1)) = T (-1) - T 1 := by simp
  have hP := hQ.map (invert (R := ℤ)).toRingEquiv.toRingHom (by
    rw [hz, ← neg_sub]
    exact (IsRegular.of_ne_zero (neg_ne_zero.2 Homfly.T_sub_T_neg_ne_zero)).left)
  have ha : Units.map ((invert (R := ℤ)).toRingEquiv.toRingHom : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
      ((isUnit_T (1 : ℤ)).unit ^ (N : ℤ)) = (isUnit_T (1 : ℤ)).unit ^ (-(N : ℤ)) := Units.ext <| by
    refine (congrArg (invert (R := ℤ)) (Homfly.val_unit_T_zpow _)).trans ?_
    rw [Homfly.val_unit_T_zpow, invert_T]
  rw [hz, ha] at hP
  have h1 := hP.2.2.1 n m _ _ _ hL
  rw [← zpow_neg, neg_neg, Homfly.val_unit_T_zpow, Homfly.val_unit_T_zpow] at h1
  refine mul_left_cancel₀ Homfly.T_sub_T_neg_ne_zero ?_
  linear_combination T N * mul_colouredMOYInvariant hN hDm hcm hP -
    T (-N) * mul_colouredMOYInvariant hN hDp hcp hP -
      (T 1 - T (-1)) * mul_colouredMOYInvariant hN hD₀ hc₀ hP - (T N - T (-N)) * h1

end GlFoam.DrawnDiagram
