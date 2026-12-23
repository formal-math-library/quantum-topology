/-
Conversions of one collapse of the gap into another.
-/
import Canon.Lemmas.Supplements.ConformalNets.NaturalImplementers
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTwists

/-!
# Conversions of collapses

Two collapses of the gap differ by a diffeomorphism that is supported inside the white part, which
white elements implement. So twists of identity sectors through one collapse, moved by these
elements, are twists through the other.

## Main results

* `Supplements.ConformalNets.exists_conversion`: the diffeomorphism.
* `Supplements.ConformalNets.exists_moved_left`, `Supplements.ConformalNets.exists_moved_right`:
  the twists of the left and of the right identity sectors.
-/

open Set VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open scoped ContDiff

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard WhiteEmb BlackEmb)

/-- The mirror image of a supported diffeomorphism. -/
theorem mirror {a b : ℝ} {w : ℝ → ℝ} (hw : IsSupportedDiffeo a b w) :
    IsSupportedDiffeo (-b) (-a) fun x => -w (-x) where
  contDiff := (hw.contDiff.comp contDiff_neg).neg
  deriv_pos x := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hw.deriv_pos _
  eq_self x hx := (congrArg Neg.neg (hw.eq_self _ fun h => hx
    ⟨neg_le.1 h.2, le_neg.1 h.1⟩)).trans (neg_neg x)

/-- **Two collapses of the gap differ by a diffeomorphism supported inside the white part.** -/
theorem exists_conversion {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hd : IsGapCollapse d) :
    ∃ (K : Interval) (a b : ℝ) (w : ℝ → ℝ), (-1 < K.lo ∧ K.hi < 0) ∧ (K.lo < a ∧ b < K.hi) ∧
      IsSupportedDiffeo a b w ∧ ∀ y, d y = w (c y) := by
  obtain ⟨k, hks, hkd, hkc, -⟩ := hc.1.exists_inverse
  obtain ⟨-, ηc, hηc, hc₁, hc₂⟩ := hc
  obtain ⟨hdp, ηd, hηd, hd₁, hd₂⟩ := hd
  let δ : ℝ := min (min ηc ηd) (1 / 3)
  have hδ : 0 < δ := lt_min (lt_min hηc hηd) (by norm_num)
  have hδc : δ ≤ ηc := (min_le_left _ _).trans (min_le_left _ _)
  have hδd : δ ≤ ηd := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁ : δ ≤ 1 / 3 := min_le_right _ _
  refine ⟨⟨-1 + δ / 2, -(δ / 2), by linarith⟩, -1 + δ * (3 / 4), -(δ * (3 / 4)), fun t => d (k t),
    ⟨show -1 < -1 + δ / 2 by linarith, show -(δ / 2) < 0 by linarith⟩,
    ⟨show -1 + δ / 2 < _ by linarith, show _ < -(δ / 2) by linarith⟩,
    ⟨hdp.contDiff.comp hks, fun x => ?_, fun t ht => ?_⟩, fun y => (congrArg d (hkc y)).symm⟩
  · show 0 < deriv (d ∘ k) x
    rw [deriv_comp x (hdp.contDiff.differentiable (by simp) _) (hks.differentiable (by simp) _)]
    exact mul_pos (hdp.deriv_pos _) (hkd _)
  · show d (k t) = t
    rcases not_and_or.1 ht with ht | ht <;> rw [not_le] at ht
    · have e := hkc (t - 2 / 3)
      rw [hc₁ _ (by linarith), sub_add_cancel] at e
      rw [e, hd₁ _ (by linarith)]
      ring
    · have e := hkc t
      rw [hc₂ _ (by linarith)] at e
      rw [e, hd₂ _ (by linarith)]

variable {O : Operations} {c d : ℝ → ℝ} {hc : IsGapCollapse c}

/-- **Twists of the left identity sectors through one collapse, moved by white elements, are twists
through any other.** The elements are natural in isomorphisms of nets. -/
theorem exists_moved_left (hd : IsGapCollapse d)
    {u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc u) :
    ∃ (K : Interval) (hlo : -1 < K.lo) (hhi : K.hi < 0)
      (a : ∀ A : FiniteNet, (A.net.alg K).Elements) (v : ∀ {A B : FiniteNet} (D : Defect A B),
        (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space),
      (∀ {A B : FiniteNet} (α : NetIso A.net B.net), α.hom K (a A) = a B) ∧ O.IsLeftTwist hd v ∧
      ∀ {A B : FiniteNet} (D : Defect A B) z, v D z = u D ((O.standard D).rep
        (D.net.white (WhiteEmb.incl hlo.le hhi) (a A)) z) := by
  obtain ⟨K, s, t, w, ⟨hlo, hhi⟩, ⟨hs, ht⟩, hw, hcd⟩ := exists_conversion hc hd
  obtain ⟨g, hg, -⟩ := exists_supportedEmb hw hs ht
  obtain ⟨a, ha, hα⟩ := exists_natural_implementer (by linarith) hs ht hw hg
  obtain ⟨v, hv, hvu⟩ := hu.exists_moved hd hlo hhi hw.contDiff hw.deriv_pos
    (fun x hx => hw.eq_self x fun h => hx.elim (fun hx => by linarith [h.1])
      fun hx => by linarith [h.2]) hg hcd a ha
  exact ⟨K, hlo, hhi, fun A => star (a A), v, fun α => (map_star (α.hom K).toStarAlgHom _).trans
    (congrArg star (hα α)), hv, fun D => hvu D _ fun _ => rfl⟩

/-- **Twists of the right identity sectors through one collapse, moved by black elements, are twists
through any other.** The elements are natural in isomorphisms of nets. -/
theorem exists_moved_right (hd : IsGapCollapse d)
    {u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc u) :
    ∃ (K : Interval) (hlo : 0 < K.lo) (hhi : K.hi < 1)
      (a : ∀ B : FiniteNet, (B.net.alg K).Elements) (v : ∀ {A B : FiniteNet} (D : Defect A B),
        (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space),
      (∀ {A B : FiniteNet} (α : NetIso A.net B.net), α.hom K (a A) = a B) ∧ O.IsRightTwist hd v ∧
      ∀ {A B : FiniteNet} (D : Defect A B) z, v D z = u D ((O.standard D).rep
        (D.net.black (BlackEmb.incl hlo hhi.le) (a B)) z) := by
  obtain ⟨L, s, t, w, ⟨hlo, hhi⟩, ⟨hs, ht⟩, hw, hcd⟩ := exists_conversion hc hd
  let K : Interval := ⟨-L.hi, -L.lo, neg_lt_neg L.lt⟩
  have hs' : K.lo < -t := neg_lt_neg ht
  have ht' : -s < K.hi := neg_lt_neg hs
  obtain ⟨g, hg, -⟩ := exists_supportedEmb (mirror hw) hs' ht'
  obtain ⟨a, ha, hα⟩ := exists_natural_implementer (K := K)
    (show -L.lo - -L.hi < 4 by linarith) hs' ht' (mirror hw) hg
  obtain ⟨v, hv, hvu⟩ := hu.exists_moved hd (K := K) (neg_pos.2 hhi) (neg_lt.1 hlo)
    (mirror hw).contDiff (mirror hw).deriv_pos
    (fun x hx => (mirror hw).eq_self x fun h => hx.elim (fun hx => by linarith [h.1])
      fun hx => by linarith [h.2]) hg (fun y => by rw [neg_neg, hcd]) a ha
  exact ⟨K, neg_pos.2 hhi, neg_lt.1 hlo, fun A => star (a A), v,
    fun α => (map_star (α.hom K).toStarAlgHom _).trans (congrArg star (hα α)), hv,
    fun D => hvu D _ fun _ => rfl⟩

end Supplements.ConformalNets

end
