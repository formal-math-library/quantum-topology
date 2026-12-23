import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Operations
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Rim
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Closing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionComp
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.IsMap

/-!
# Maps of cobordisms of tangle diagrams, isotopies and bigger discs

Isotopies over a disc are carried to every link diagram into which the tangle diagrams are
placed, so cobordisms of tangle diagrams isotopic over the disc have the same maps. A map placed
into a bigger disc is a map of the cobordism there, placing in two steps being placing at once.

## Main results

* `Canon.TangleCobordism.IsMap.of_isIsotopic`, `Canon.TangleCobordism.IsMap.widen`.
-/

noncomputable section

open CategoryTheory Set

namespace Canon.TangleCobordism

open BarNatan LinkHomology

variable {X₀ Y₀ : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}

/-- On a closing filled by both ends a map gives the value of every movie of a transplant of the
cobordism. -/
theorem IsMap.map_insertion {C : TangleCobordism X₀ Y₀ c r W W'} {f : W.MapTo W'}
    (hf : C.IsMap f) {O : DrawnTangle.Closing b} (hc : O.center = c) (hr : O.radius = r)
    {X Y : DrawnDiagram} (P : O.Filled W X) (Q : O.Filled W' Y)
    {S T : LinkCobordism X.link Y.link} (hS : S.IsSupportedOver c r)
    (hag : S.AgreesOver C.toLinkCobordism c r) (hST : S.IsIsotopicRelBoundary T)
    {J : X.MovieBetween Y T} {φ : _}
    (hφ : J.IsFormalMovieMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram φ) :
    (toKobUpToSign ℤ).map ((P.insertion Q C.rim_eq).map f) = (toKobUpToSign ℤ).map φ := by
  subst hc hr
  exact hf X Y S hS hag.mem_iff hag.isPositiveFrame_iff O.bigCenter O.bigRadius
    (P.insertion Q C.rim_eq) P.shadow_mem T hST J φ hφ

/-- Being a map is invariant under isotopy over the disc. -/
theorem IsMap.of_isIsotopic {C C' : TangleCobordism X₀ Y₀ c r W W'} {g : W.MapTo W'}
    (h : C.IsIsotopic C') (hg : C'.IsMap g) : C.IsMap g := by
  intro X Y S hS hmem hframe c' r' I hin T hT J φ hφ
  obtain ⟨S', hS', hag, hiso⟩ :=
    LinkCobordism.IsIsotopicOver.exists_transplant h C'.isSupported hS
      ⟨hmem, hframe⟩
  exact hg X Y S' hS' hag.mem_iff hag.isPositiveFrame_iff c' r' I hin T (hiso.symm.trans hT) J φ hφ

/-- Placed into a bigger disc the map is that of the cobordism there. -/
theorem IsMap.widen {l : ℕ} {c' : ℝ × ℝ} {r' : ℝ} {Z Z' : DrawnTangle l}
    {C : TangleCobordism X₀ Y₀ c r W W'} {f : W.MapTo W'} (hf : C.IsMap f)
    (I : DrawnTangle.Insertion X₀ Y₀ c c' r r' W W' Z Z') : (C.widen I).IsMap (I.map f) := by
  intro X Y S hS hmem hframe c'' r'' J hin T hT M φ hφ
  have hag : S.AgreesOver (C.widen I).toLinkCobordism c' r' := ⟨hmem, hframe⟩
  obtain ⟨hX, hY⟩ := hag.agreesOn (C.widen I).isSupported I.isOver_big.isPiece.isRimList
  have hS' : S.IsSupportedOver c r := C.isSupported.of_agreesOver hS hag
  obtain ⟨a, ha, hout⟩ := hS'.agreesOn
  obtain ⟨K, hK⟩ := I.exists_composite J hX hY (hout.mono fun x hx hmem =>
    hx (lt_of_lt_of_le hmem (pow_le_pow_left₀ ha.1.le ha.2.le 2)))
  have hsub : roundDisc c r ⊆ openRoundDisc c' r' := I.isPiece.proper.subset 0
  refine (hK f).symm.trans (hf X Y S ?_ ?_ ?_ c'' r'' K hin T hT M φ hφ)
  · exact hS'
  · exact (hag.mono hsub).mem_iff
  · exact (hag.mono hsub).isPositiveFrame_iff

end Canon.TangleCobordism

end
