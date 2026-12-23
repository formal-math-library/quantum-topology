/-
Every diagram of framed strands without ends draws the mirror image of a framed link in space.
-/
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.RefinedNotions.Satellite.CableDiagrams
import Canon.Lemmas.RefinedNotions.Satellite.CableWrithe
import Canon.Lemmas.RefinedNotions.Satellite.DrawnCables
import Canon.Lemmas.RefinedNotions.Satellite.NumberedCable
import Canon.Lemmas.RefinedNotions.Satellite.TubeOfCode

/-!
# Diagrams of framed links in space

A closed diagram of framed strands draws the mirror image of a framed link in space as soon as its
code is one of the mirror image of the link, with the names of the strands, and its linking numbers
and framings are minus those of the framed link.  Every closed diagram draws some framed link.

## Main results

* `RefinedNotions.drawsMirror_of_isNumberedDiagramOfSphere`: diagrams of framed links.
* `RefinedNotions.exists_tube_drawsMirror`: **every diagram draws a framed link**.
-/

open FoamCat Diagram Diagram.Layered
open scoped Manifold

namespace RefinedNotions

variable {r : ℕ}

/-- The linking numbers of a diagram of a mirror image. -/
theorem linking_eq_neg_linkingNumber {P : PD} {o : P.Orientation} {e : P.Component ≃ Fin r}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (h : P.IsNumberedDiagramOfSphere o K.toSphere.sphereMirror e) {i j : Fin r} (hij : i ≠ j) :
    P.linking o (e.symm i) (e.symm j) = -K.linkingNumber i j := by
  classical
  obtain ⟨L, D, comp, par, hK, ⟨L', hL', hp⟩, hm, he⟩ := h
  rw [← LinkPoly.MortonCromwell.toSphere_mirror] at hK
  rw [← K.linkingNumber_mirror, (Knot.Link.isotopic_of_isotopic_toSphere hK).linkingNumber_eq,
    hL'.linkingNumber_eq, ← hm.sum_sign_over_eq hp hij, PD.linking]
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [← he, ← he, PD.overComponent, PD.underComponent, Equiv.eq_symm_apply, Equiv.eq_symm_apply]

/-- **Diagrams of framed links**: a diagram of framed strands draws the mirror image of a framed
link as soon as its code is one of the mirror image of the link, with the names and the directions
of the strands, and its framings are minus those of the framed link. -/
theorem drawsMirror_of_isNumberedDiagramOfSphere {T : FramedTangle r [] []}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} {Θ : Knot.Tube K} {w : List PlanarPiece}
    (h : T.layers.map PlanarPiece.ofLayer = w) {hf : Fits 0 w} {hw : wordAfter 0 w = 0}
    {o : (wordCode w hf hw).Orientation} {e : (wordCode w hf hw).Component ≃ Fin r}
    (he : IsWordLabelling (lineName [] T.layers) 0 w hf
      fun c d => some (e ((wordCode w hf hw).componentOf (c, d))))
    (hT : ∀ i j, (wordCode w hf hw).linking o (e.symm i) (e.symm j) = T.linkingNumber i j)
    (hK : (wordCode w hf hw).IsNumberedDiagramOfSphere o K.toSphere.sphereMirror e)
    (hΘ : ∀ i, (wordCode w hf hw).linking o (e.symm i) (e.symm i) =
      -(Θ.corePair i).linkingNumber 0 1) : DrawsMirror T Θ := by
  subst h
  refine drawsMirror_of_iso (fun m => ?_) (crossingCount_sub_eq_neg_framingNumber T Θ
    (fun i => ?_) fun i j hij => ?_)
  · obtain ⟨od, hw, hd⟩ := exists_isDiagramOfSphere_cable Θ hK hΘ m
    exact ⟨_, od, iso_cable_numbered T he m (map_ofLayer_cabledDiagram m T.layers), hd, hw⟩
  · rw [← hΘ, hT]
    exact (if_pos rfl).symm
  · rw [← hT, linking_eq_neg_linkingNumber hK hij]

/-- **Every closed diagram of framed strands draws the mirror image of a framed link in space.** -/
theorem exists_tube_drawsMirror (T : FramedTangle r [] []) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r) (Θ : Knot.Tube K), DrawsMirror T Θ := by
  obtain ⟨o, e, he, hT⟩ :=
    exists_numbering T (fits_of_isPath T.isPath).1 (fits_of_isPath T.isPath).2
  obtain ⟨K, Θ, hK, hΘ⟩ := exists_tube_of_code (wordCode _ _ _) o e
  exact ⟨K, Θ, drawsMirror_of_isNumberedDiagramOfSphere rfl he hT hK hΘ⟩

end RefinedNotions
