import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.IsotopyValue
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedValue

/-!
# Numbered diagrams of one link

Two sliced diagrams numbered by the components of one link, with any framings, differ by plain
isotopies of sliced diagrams.

## Main result

* `Canon.SlicedTangle.plainIsotopic_of_isNumberedDiagram`
-/

noncomputable section

namespace Canon.SlicedTangle

open LinkDiagram

/-- A numbered diagram is the coloured projection of a link carried to the numbered one. -/
theorem IsNumberedDiagram.exists_isColouredProjection {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents))
      ([] : List (Fin F.numComponents × Bool)) ([] : List (Fin F.numComponents × Bool))}
    (hd : d.IsNumberedDiagram) :
    ∃ (L : Link) (e : Fin L.numComponents ≃ Fin F.numComponents)
      (_ : d.linkDiagram.Colouring (Fin F.numComponents)) (ψ : AmbientIsotopy)
      (g : Fin L.numComponents → CircleReparam),
      d.linkDiagram.IsColouredProjection L e ∧
      (∀ i t, ψ.toFun 1 (L.curve i t) = F.curve (e i) ((g i).toFun t)) ∧
      ∃ v, d.linkDiagram.HasValue v ∧ PlainIsotopic [] [] v d.slices := by
  obtain ⟨L, hL, strand, e, hvia, ⟨ψ, g, H, -⟩, hlab, hocc⟩ := hd
  obtain ⟨i, hcr, hcols, hval⟩ := d.exists_colouredValue
  refine ⟨L, e, i, ψ, g, hvia.isColouredProjection hL e.injective (fun c => ?_) (fun j => ?_),
    H, hval⟩
  · simpa [Prod.ext_iff] using Option.some.inj ((hcr c).symm.trans (hlab c))
  · obtain ⟨x, hx, a, ha, hj⟩ := hocc (e j)
    simpa [hj] using hcols x hx a ha

/-- Diagrams numbered by the components of one link are plain isotopic, whatever the framings. -/
theorem plainIsotopic_of_isNumberedDiagram {M : Link}
    {φ φ' : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {hφ' : ∀ i, IsFraming (M.curve i) (φ' i)}
    {d d' : SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] []}
    (hd : IsNumberedDiagram (F := ⟨M, φ, hφ⟩) d)
    (hd' : IsNumberedDiagram (F := ⟨M, φ', hφ'⟩) d') :
    PlainIsotopic [] [] d.slices d'.slices := by
  obtain ⟨L, e, _, ψ, g, hD, H, v, hv, hvd⟩ := hd.exists_isColouredProjection
  obtain ⟨L', e', _, ψ', g', hD', H', v', hv', hvd'⟩ := hd'.exists_isColouredProjection
  refine (hvd.symm.trans (IsColouredProjection.plainIsotopic hD hD' (e.trans e'.symm)
    (ψ.trans ψ'.symm) (fun i => (g i).trans (g' (e'.symm (e i))).symm) (fun i t => ?_)
    (fun i => e'.apply_symm_apply (e i)) hv hv')).trans hvd'
  obtain ⟨j, hj⟩ : ∃ j, e' j = e i := ⟨e'.symm (e i), e'.apply_symm_apply _⟩
  show ψ'.invFun 1 (ψ.toFun 1 (L.curve i t)) =
    L'.curve (e'.symm (e i)) ((g' (e'.symm (e i))).symm.toFun ((g i).toFun t))
  rw [H, ← hj, e'.symm_apply_apply, ← (g' j).toFun_symm ((g i).toFun t)]
  refine (congrArg (ψ'.invFun 1) (H' j _).symm).trans ?_
  rw [ψ'.left_inv]
  simp [CircleReparam.symm, CircleReparam.toFun_symm]

end Canon.SlicedTangle
