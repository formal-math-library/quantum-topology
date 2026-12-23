import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Lemmas.Vassiliev.SkeinExtension
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.SingularKnot

/-!
# Alternating sums over layers and the Vassiliev skein relation

A knot that runs through a box in the pattern of a pure braid can be refilled there with layers,
each of which crosses two neighbouring strands or lets them meet.  The alternating sum of a knot
invariant over the ways to replace the double points by crossings is, up to a sign, the value of its
official extension at the singular knot that carries the layers.  The sign is there because the
layers tell the two crossings apart by the strand in front, whichever way the knot runs through the
box, and not as the positive and the negative one.  So every double point contributes the sign `1`
if the knot runs through the two strands that meet there in the same vertical direction, and `-1` if
one of them runs up and the other one down.

## Main results

* `Published3.Links.resolutionSum_eq_skeinExtension`: alternating sums over the resolutions of a
  singular knot of period one.
* `Published3.Links.altSum_eq_skeinExtension`: alternating sums over layers.
-/

noncomputable section

open scoped Manifold
open Canon.BraidWord Canon.BraidWord.Layer Real

namespace Published3.Links

variable {A : Type*} [AddCommGroup A]

/-- A function of knot types as a function of the isotopy classes of official knots. -/
def onIsotopyClasses (v : Canon.KnotType → A) :
    Quot (Knot.Link.IsotopicB (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A :=
  Quot.lift (fun L => v L.toPeriodOneKnot.type) fun _ _ e =>
    congrArg v (Knot.Link.type_toPeriodOneKnot_eq_iff.2 e)

/-- The alternating sum over the resolutions of a singular knot of period one is the value of the
official extension. -/
theorem resolutionSum_eq_skeinExtension (v : Canon.KnotType → A) {k : ℕ}
    (K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k)
    {κ : (K.toPeriodOneSingularKnot.doublePoints → ℤˣ) → Canon.KnotType}
    (hκ : ∀ ε, K.toPeriodOneSingularKnot.IsResolution ε (κ ε)) :
    K.toPeriodOneSingularKnot.resolutionSum κ v =
      Vassiliev.skeinExtension (onIsotopyClasses v) K := by
  obtain ⟨T, F, hF, hpos, hT⟩ := Vassiliev.exists_isPositiveResolution K
  rw [K.resolutionSum_toPeriodOne, Vassiliev.skeinExtension_eq_sum _ ⟨F, hF, hpos, hT⟩]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [(hκ _).unique (hF.isResolution_link hpos ε)]
  exact congrArg (fun L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
    _ • v L.toPeriodOneKnot.type) (Knot.Link.ext fun i t => (hT ε i t).symm)

section Layers

variable {K : Canon.Knot} {m : ℕ} {w : Canon.BraidWord m}
  (h : SeesBraid id w fun _ : Fin 1 => K.curve) {l : List (Layer m)} (D : Doubles l)
  (hb : bottom l = 1) (hl : IsValid l)

include hb hl in
/-- The volume that tells the two crossings at a double point apart, from the vertical velocities of
the knot on the two strands that meet there. -/
theorem volume_eq_mul (j : Fin (zeros l)) :
    volume h D j = 4 * l.length *
      (deriv K.curve (timeLeft h D j) 2 * deriv K.curve (timeRight h D j) 2) := by
  have hG := isGraphs_of_isValid hb hl
  have hS := deriv_relinked_inside h hG (D.height_mem j) (curve_timeLeft h D j)
  have hT := deriv_relinked_inside h hG (D.height_mem j) (curve_timeRight h D j)
  rw [D.deriv_strands j hb hl _ (Or.inl rfl), if_pos rfl] at hS
  rw [D.deriv_strands j hb hl _ (Or.inr rfl), if_neg (D.right_ne_left j)] at hT
  simp only [volume, hS, hT, Canon.tripleProduct, Matrix.det_fin_three]
  simp
  ring

include hb hl in
/-- The sign of a double point, from the directions in which the knot runs through the two strands
that meet there. -/
theorem sign_volume {s t : Fin (zeros l) → ℝ}
    (hs : ∀ j, K.curve (s j) = strand w (D.left j) (D.height j))
    (ht : ∀ j, K.curve (t j) = strand w (D.right j) (D.height j)) (j : Fin (zeros l)) :
    ((if 0 < volume h D j then 1 else -1 : ℤˣ) : ℤ) =
      SignType.sign (deriv K.curve (s j) 2) * SignType.sign (deriv K.curve (t j) 2) := by
  have hL : (0 : ℝ) < 4 * l.length := by
    linarith [D.length_lt j, (Nat.cast_nonneg (D.pre j).length : (0 : ℝ) ≤ _)]
  have h0 := volume_ne_zero h D hb hl j
  rw [volume_eq_mul h D hb hl j] at h0 ⊢
  rw [(deriv_eq_of_coe_eq K.periodic_curve
      (K.coe_eq_of_curve_eq ((hs j).trans (curve_timeLeft h D j).symm))).2,
    (deriv_eq_of_coe_eq K.periodic_curve
      (K.coe_eq_of_curve_eq ((ht j).trans (curve_timeRight h D j).symm))).2,
    ← SignType.coe_mul, ← sign_mul]
  simp only [mul_pos_iff_of_pos_left hL]
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul h0) with h1 | h1
  · rw [if_neg h1.not_gt, sign_neg h1]
    rfl
  · rw [if_pos h1, sign_pos h1]
    rfl

/-- The alternating sum over the layers is the resolution sum of the singular knot that carries
them, up to the signs of the double points. -/
theorem exists_resolutionSum_eq_prod (v : Canon.KnotType → A) :
    ∃ R : ((singularKnot h D hb hl).doublePoints → ℤˣ) → Canon.KnotType,
      (∀ ε, (singularKnot h D hb hl).IsResolution ε (R ε)) ∧
        (singularKnot h D hb hl).resolutionSum R v =
          ((∏ j, if 0 < volume h D j then 1 else -1 : ℤˣ) : ℤ) •
            altSum (fun u => v (relinkType h (strands u))) l := by
  classical
  obtain ⟨e, he⟩ := exists_doublePoint_equiv h D hb hl
  set τ : Fin (zeros l) → ℤˣ := fun j => if 0 < volume h D j then 1 else -1
  let E : (Fin (zeros l) → ℤˣ) ≃ ((singularKnot h D hb hl).doublePoints → ℤˣ) :=
    { toFun := fun σ p => σ (e.symm p) * τ (e.symm p)
      invFun := fun ε j => ε (e j) * τ j
      left_inv := fun σ => by funext j; simp [mul_assoc, Int.units_mul_self]
      right_inv := fun ε => by funext p; simp [mul_assoc, Int.units_mul_self] }
  refine ⟨fun ε => relinkType h (strands (subst (seq (E.symm ε)) l)),
    fun ε => isResolution_family h D hb hl (E.symm ε) e he ε fun j => ?_, ?_⟩
  · change ε (e j) = ε (e j) * τ j * τ j
    rw [mul_assoc, Int.units_mul_self, mul_one]
  rw [altSum_eq_sum, Canon.SingularKnot.resolutionSum, Finset.smul_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h2 : (∏ p, E σ p : ℤˣ) = (∏ j, τ j) * ∏ j, σ j := by
    rw [← e.prod_comp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by simp [E, mul_comm]
  rw [Equiv.symm_apply_apply, h2, smul_smul, Units.val_mul]

include hb hl in
/-- **Alternating sums over layers.**  For layers in a box of a knot the alternating sum of a knot
invariant over the resolutions of the layers with coefficient zero is the value of the official
extension at the singular knot that carries the layers, times a sign for each double point.  The
sign is `1` if the knot runs through the two strands that meet there in the same vertical direction,
and `-1` otherwise; `s j` and `t j` are times at which the knot is on these strands at the height of
the double point `j`. -/
theorem altSum_eq_skeinExtension (v : Canon.KnotType → A) {s t : Fin (zeros l) → ℝ}
    (hs : ∀ j, K.curve (s j) = strand w (D.left j) (D.height j))
    (ht : ∀ j, K.curve (t j) = strand w (D.right j) (D.height j)) :
    ∃ S : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 (zeros l),
      (∀ r, S 0 (2 * π * r) = relinked K w (strands l) r) ∧
        altSum (fun u => v (relinkType h (strands u))) l =
          (∏ j, (SignType.sign (deriv K.curve (s j) 2) : ℤ) *
            SignType.sign (deriv K.curve (t j) 2)) •
              Vassiliev.skeinExtension (onIsotopyClasses v) S := by
  obtain ⟨e, -⟩ := exists_doublePoint_equiv h D hb hl
  obtain ⟨R, hR, hsum⟩ := exists_resolutionSum_eq_prod h D hb hl v
  obtain ⟨k, S, hS⟩ :=
    Knot.MarkedSingularLink.exists_toPeriodOneSingularKnot_eq (singularKnot h D hb hl)
  have hfun : ∀ r, S 0 (2 * π * r) = relinked K w (strands l) r := fun r =>
    congrFun (congrArg Canon.SingularKnot.toFun hS) r
  have hτ : ((∏ j, if 0 < volume h D j then 1 else -1 : ℤˣ) : ℤ) =
      ∏ j, (SignType.sign (deriv K.curve (s j) 2) : ℤ) *
        SignType.sign (deriv K.curve (t j) 2) := by
    rw [Units.coe_prod]
    exact Finset.prod_congr rfl fun j _ => sign_volume h D hb hl hs ht j
  rw [← hτ]
  generalize (∏ j, if 0 < volume h D j then 1 else -1 : ℤˣ) = τ at *
  generalize hG : singularKnot h D hb hl = G at *
  subst hS
  obtain rfl : zeros l = k := by
    rw [← S.numDoublePoints_toPeriodOne, Canon.SingularKnot.numDoublePoints, ← Fintype.card_coe,
      ← Fintype.card_congr e, Fintype.card_fin]
  refine ⟨S, hfun, ?_⟩
  rw [← resolutionSum_eq_skeinExtension v S hR, hsum, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul]

end Layers

end Published3.Links
