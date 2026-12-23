import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Linking

/-!
# Totals over the components of a drawn code

The visits of all components of a drawing are two for each crossing, and the self-writhes add up
to the writhe less twice the total linking number. For two codes with as many crossings, one
writhe and one total linking number, the differences of the slopes of the push-offs forwards in
one drawing and backwards in the other are natural numbers adding up to twice the crossing number.

## Main results

* `Canon.LinkDiagram.PathDrawing.sum_visitCount`,
  `Canon.LinkDiagram.PathDrawing.sum_selfWrithe`.
* `Canon.LinkDiagram.PathDrawing.exists_slopeGap`.
-/

noncomputable section

open Set Finset Filter
open scoped Topology

namespace Canon.LinkDiagram.PathDrawing

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- All the visits are two for each crossing. -/
theorem sum_visitCount : ∑ i, P.visitCount i = 2 * D.numCrossings := by
  classical
  let f : Fin D.numCrossings × Bool → Fin P.numPolygons := fun w =>
    P.cycle.symm (Quotient.mk _ (P.atVisit w))
  have h : ∀ i, P.visitCount i = (univ.filter fun w => f w = i).card := fun i => by
    rw [visitCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [f, Equiv.symm_apply_eq]
  simp only [h]
  rw [← Finset.card_eq_sum_card_fiberwise fun w _ => Finset.mem_univ (f w)]
  simp [mul_comm]

/-- The self-writhes and the signs of the crossings between components make up the writhe. -/
theorem sum_selfWrithe (hfree : D.numFreeCircles = 0) :
    ∑ i, P.selfWrithe i = D.writhe - ∑ c, D.mixedSign c := by
  classical
  obtain ⟨a, ha, hA⟩ := Polygon.exists_link_rounding P.isEmbedded_polygon
    fun i j hij => P.disjoint_pointSet hij
  obtain ⟨b, hb, hB⟩ := P.exists_isProjectionVia hfree
  obtain ⟨δ, hδa, hδb⟩ := (Eventually.and (Ioo_mem_nhdsGT ha) (Ioo_mem_nhdsGT hb)).exists
  obtain ⟨L, hn, hL⟩ := hA δ hδa
  obtain ⟨hg, strand, hs, hplace⟩ := hB δ hδb L hn hL
  obtain ⟨hinj, hrange, hc, hedge, hcirc⟩ := id hs
  let V : D.Visits L := ⟨hg, strand, hinj, hrange, fun c => (hc c).1, fun c => (hc c).2.1,
    fun c => (hc c).2.2, hedge, hcirc⟩
  have hproj : D.IsProjectionOf L := ⟨hg, strand, hs⟩
  rw [V.writhe_eq, hproj.two_mul_totalLinkingNumber, add_sub_cancel_right]
  refine (Fintype.sum_equiv (finCongr hn) _ _ fun i => ?_).symm
  rw [selfWrithe]
  refine Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  have key : ∀ b, (strand (c, b)).1 = i ↔
      Quotient.mk _ (P.atVisit (c, xor b (D.isPositive c))) = P.cycle (finCongr hn i) := fun b => by
    rw [hplace (c, b), P.cycle.injective.eq_iff]
    exact ⟨fun e => by rw [e]; rfl, fun e => (finCongr hn).injective e⟩
  show (strand (c, true)).1 = i ∧ (strand (c, false)).1 = i ↔ _
  rw [key, key]
  cases D.isPositive c <;> simp [and_comm]

/-- A push-off that turns by quarters shows that each component has an even number of visits. -/
theorem IsQuarterTurning.even_visitCount {P : D.PathDrawing}
    {S : P.Place → EuclideanSpace ℝ (Fin 3)} {e : P.Place → ℤ} {ε : ℤ}
    (h : P.IsQuarterTurning S e ε) (i : Fin P.numPolygons) : Even (P.visitCount i) := by
  obtain ⟨-, K, hK, -⟩ := h.exists_isTurnedSpokes i
  rw [← Int.even_coe_nat]
  rcases h.sense with rfl | rfl
  · exact ⟨K, by linarith⟩
  · exact ⟨-K, by linarith⟩

/-- **The gap of the slopes.** With matched components, as many crossings, one writhe and one
total linking number, the forward slope `selfWrithe + visitCount / 2` of one drawing less the
backward slope `selfWrithe - visitCount / 2` of the other is a natural number on each component,
and these numbers add up to twice the crossing number. -/
theorem exists_slopeGap {D' : LinkDiagram} (P' : D'.PathDrawing) (hfree : D.numFreeCircles = 0)
    (hfree' : D'.numFreeCircles = 0) (σ : Fin P.numPolygons ≃ Fin P'.numPolygons)
    (heven : ∀ i, Even (P.visitCount i)) (heven' : ∀ i, Even (P'.visitCount i))
    (hn : D'.numCrossings = D.numCrossings) (hw : D'.writhe = D.writhe)
    (hlk : D'.totalLinkingNumber = D.totalLinkingNumber) :
    ∃ d : Fin P.numPolygons → ℕ,
      (∀ i, (2 * d i : ℤ) = (2 * P'.selfWrithe (σ i) + P'.visitCount (σ i)) -
        (2 * P.selfWrithe i - P.visitCount i)) ∧
      ∑ i, d i = 2 * D.numCrossings := by
  choose u hu using heven
  choose u' hu' using heven'
  have hpos : ∀ i, 0 ≤ P'.selfWrithe (σ i) + u' (σ i) - (P.selfWrithe i - u i) := fun i => by
    have h₁ := P.two_mul_abs_selfWrithe_le i
    have h₂ := P'.two_mul_abs_selfWrithe_le (σ i)
    rw [hu i, Nat.cast_add] at h₁
    rw [hu' (σ i), Nat.cast_add] at h₂
    linarith [le_abs_self (P.selfWrithe i), neg_abs_le (P'.selfWrithe (σ i))]
  refine ⟨fun i => (P'.selfWrithe (σ i) + u' (σ i) - (P.selfWrithe i - u i)).toNat,
    fun i => ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (hpos i), hu i, hu' (σ i)]
    push_cast
    ring
  · have hmix : ∑ c, D'.mixedSign c = ∑ c, D.mixedSign c := by
      rw [totalLinkingNumber_eq_sum, totalLinkingNumber_eq_sum] at hlk
      exact_mod_cast (div_left_inj' (two_ne_zero (α := ℚ))).1 hlk
    have hv : (∑ i, u' (σ i)) + ∑ i, u i = 2 * D.numCrossings := by
      have e₁ := P.sum_visitCount
      have e₂ := P'.sum_visitCount
      rw [← σ.sum_comp] at e₂
      simp only [hu, hu', Finset.sum_add_distrib] at e₁ e₂
      omega
    zify
    rw [Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hpos i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [σ.sum_comp P'.selfWrithe, P'.sum_selfWrithe hfree', P.sum_selfWrithe hfree, hw, hmix]
    have : ((∑ i, u' (σ i) : ℕ) : ℤ) + (∑ i, u i : ℕ) = (2 * D.numCrossings : ℕ) := by
      exact_mod_cast hv
    push_cast at this
    linarith

end Canon.LinkDiagram.PathDrawing
