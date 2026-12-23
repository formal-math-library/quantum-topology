import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic

/-!
# Split union with the empty link

A framed link is its own split union with a framed link without components.

## Main results

* `Canon.SpatialFramedLink.isSplitUnion_of_numComponents_eq_zero`
-/

noncomputable section

open Set Function

namespace Canon.SpatialFramedLink

/-- A framed link without components adds nothing to the one it is joined to. -/
theorem join_isIsotopic_self {F G : SpatialFramedLink} (h : G.IsApart F)
    (h0 : G.numComponents = 0) : (G.join F h).IsIsotopic F := by
  have hn : G.numComponents + F.numComponents = F.numComponents := by omega
  have hk : ∀ k, finCongr hn (Fin.natAdd G.numComponents k) = k := fun k => Fin.ext (by simp [h0])
  refine ⟨finCongr hn, .refl, fun _ => .id, fun i t => ?_, fun i => ?_⟩ <;>
    induction i using Fin.addCases with
    | left k => exact (finCongr h0 k).elim0
    | right k => ?_
  · simp only [AmbientIsotopy.refl, CircleReparam.id]
    erw [hk, join_curve_right]
  · simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
      ContinuousLinearMap.coe_id', id_eq]
    erw [hk, join_framing_right]
    exact (F.isFraming _).homotopic_refl

/-- A framed link is a split union of itself and one without components. -/
theorem isSplitUnion_of_numComponents_eq_zero {E : SpatialFramedLink}
    (h0 : E.numComponents = 0) (L : SpatialFramedLink) : L.IsSplitUnion E L := by
  obtain ⟨Q, h⟩ := exists_isSplitUnion L E
  obtain ⟨L', E', ha, hL, hE, -, -, hQ⟩ := id h
  obtain ⟨e, -⟩ := id hE
  have h0' : E'.numComponents = 0 := by simpa [h0] using (Fintype.card_congr e).symm
  exact h.congr (isIsotopic_refl L) (isIsotopic_refl E)
    (hL.trans ((hQ.trans ((join_isIsotopic_comm ha).trans
      (join_isIsotopic_self ha.symm h0'))).symm))

end Canon.SpatialFramedLink

end
