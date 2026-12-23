import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieExistence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosingFill
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Congr
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Invariance
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack

/-!
# Maps of cobordisms of tangle diagrams seen in a faithful closing

A closing of the source is filled by the other tangle diagrams of a cobordism or of a stack, and
the cobordism is carried into the link diagrams so obtained. There the maps are those of movies,
so a closing that sees maps up to homotopy and sign shows that they are unique, that the identity
goes with the product and composites with stacks.

## Main results

* `Canon.TangleCobordism.exists_filledTransplant`;
* `Canon.TangleCobordism.IsMap.homotopic_of_isFaithful`,
  `Canon.TangleCobordism.IsMap.id_of_isFaithful`,
  `Canon.TangleCobordism.IsMap.stack_of_isFaithful`.
-/

noncomputable section

namespace Canon

open CategoryTheory Set BarNatan LinkHomology

variable {X₀ Y₀ : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}

/-- A cobordism between drawn diagrams has, up to isotopy, a movie with a formal map. -/
theorem LinkCobordism.exists_isotopic_formalMovieMap {X Y : DrawnDiagram}
    (S : LinkCobordism X.link Y.link) :
    ∃ (T : LinkCobordism X.link Y.link) (_ : S.IsIsotopicRelBoundary T) (J : X.MovieBetween Y T)
      (φ : _), J.IsFormalMovieMap ℤ X.drawing.isPlanar_ofLinkDiagram
        Y.drawing.isPlanar_ofLinkDiagram φ := by
  obtain ⟨T, hT, ⟨J⟩⟩ := LinkCobordism.exists_isotopic_movie S X.drawing Y.drawing
  obtain ⟨φ, hφ⟩ := J.exists_isFormalMovieMap (k := ℤ) X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram
  exact ⟨T, hT, J, φ, hφ⟩

namespace TangleCobordism

/-- A closing of the source filled also by the target, with a transplant of the cobordism. -/
theorem exists_filledTransplant (C : TangleCobordism X₀ Y₀ c r W W')
    {O : DrawnTangle.Closing b} (hc : O.center = c) (hr : O.radius = r) {X : DrawnDiagram}
    (P : O.Filled W X) (hX : X₀.link.AgreesOn X.link (roundDisc c r)) :
    ∃ (Y : DrawnDiagram) (_ : O.Filled W' Y) (S : CollaredCobordism X.link Y.link),
      Y₀.link.AgreesOn Y.link (roundDisc c r) ∧ S.IsSupportedOver c r ∧
        S.toLinkCobordism.AgreesOver C.toLinkCobordism c r := by
  subst hc hr
  obtain ⟨a, ha, hout⟩ := C.isSupported.agreesOn
  obtain ⟨Y, ⟨Q⟩, hY, hXY⟩ := P.exists_filled C.isOver' C.rim_eq ha
    ((hX.symm.mono fun x hx => hx.1).trans (hout.mono fun x hx => hx.2))
  obtain ⟨S, hS, hag⟩ := C.toCollaredCobordism.exists_transplant C.isSupported hX hY
    (hXY.mono fun x hx hmem => hx (lt_of_lt_of_le hmem (pow_le_pow_left₀ ha.1.le ha.2.le 2)))
  exact ⟨Y, Q, S, hY, hS, hag⟩

/-- Seen by a faithful closing, the map of a cobordism of tangle diagrams is unique up to homotopy
and sign. -/
theorem IsMap.homotopic_of_isFaithful {C : TangleCobordism X₀ Y₀ c r W W'} {f g : W.MapTo W'}
    (hf : C.IsMap f) (hg : C.IsMap g) {O : DrawnTangle.Closing b} (hc : O.center = c)
    (hr : O.radius = r) (hfaith : O.IsFaithful W) {X : DrawnDiagram} (P : O.Filled W X)
    (hX : X₀.link.AgreesOn X.link (roundDisc c r)) :
    Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g)) := by
  obtain ⟨Y, Q, S, -, hS, hag⟩ := C.exists_filledTransplant hc hr P hX
  obtain ⟨T, hT, J, φ, hφ⟩ := S.toLinkCobordism.exists_isotopic_formalMovieMap
  exact hfaith W' C.rim_eq X Y P Q f g ((hf.map_insertion hc hr P Q hS hag hT hφ).trans
    (hg.map_insertion hc hr P Q hS hag hT hφ).symm)

/-- If the product has a map and a faithful closing, the identity is a map of it. -/
theorem IsMap.id_of_isFaithful {hW : W.IsOver X₀.link c r} {f : W.MapTo W}
    (hf : (product X₀ W hW).IsMap f) {O : DrawnTangle.Closing b} (hc : O.center = c)
    (hr : O.radius = r) (hfaith : O.IsFaithful W) {X : DrawnDiagram} (P : O.Filled W X)
    (hX : X₀.link.AgreesOn X.link (roundDisc c r)) :
    (product X₀ W hW).IsMap (𝟙 _) := by
  subst hc hr
  refine hf.congr (hfaith W rfl X X P P f (𝟙 _) ?_)
  obtain ⟨J, hJ⟩ := exists_movie_product (k := ℤ) X.drawing
  obtain ⟨φ, hφ⟩ := J.exists_isFormalMovieMap (k := ℤ) X.drawing.isPlanar_ofLinkDiagram
    X.drawing.isPlanar_ofLinkDiagram
  refine (hf.map_insertion (S := LinkCobordism.product X.link) rfl rfl P P ?_
    (LinkCobordism.agreesOver_product hX.symm) (LinkCobordism.IsIsotopicRelBoundary.refl _)
    hφ).trans ?_
  · exact ⟨O.radius / 2, ⟨half_pos hW.isPiece.proper.radius_pos,
      half_lt_self hW.isPiece.proper.radius_pos⟩, fun _ _ => and_comm⟩
  · rw [P.insertion_map_id, hJ _ φ hφ]
    rfl

/-- If a stack has a map and a faithful closing, the composite is a map of it. -/
theorem IsMap.stack_of_isFaithful {Y' : DrawnDiagram} {W'' : DrawnTangle b}
    {C : TangleCobordism X₀ Y₀ c r W W'} {C' : TangleCobordism Y₀ Y' c r W' W''}
    {f : W.MapTo W'} {g : W'.MapTo W''} {h : W.MapTo W''} (hh : (C.stack C').IsMap h)
    (hf : C.IsMap f) (hg : C'.IsMap g) {O : DrawnTangle.Closing b} (hc : O.center = c)
    (hr : O.radius = r) (hfaith : O.IsFaithful W) {X : DrawnDiagram} (P : O.Filled W X)
    (hX : X₀.link.AgreesOn X.link (roundDisc c r)) :
    (C.stack C').IsMap (f ≫ g) := by
  obtain ⟨Y, Q, S, hY, hS, hag⟩ := C.exists_filledTransplant hc hr P hX
  obtain ⟨Z, R, S', -, hS', hag'⟩ := C'.exists_filledTransplant hc hr Q hY
  refine hh.congr (hfaith W'' (C.stack C').rim_eq X Z P R h (f ≫ g) ?_)
  obtain ⟨T, hTc, hT, ⟨J⟩⟩ :=
    LinkCobordism.exists_isotopic_collared_movie S.isCollared X.drawing Y.drawing
  obtain ⟨T', hTc', hT', ⟨J'⟩⟩ :=
    LinkCobordism.exists_isotopic_collared_movie S'.isCollared Y.drawing Z.drawing
  obtain ⟨φ, hφ⟩ := J.exists_isFormalMovieMap (k := ℤ) X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram
  obtain ⟨φ', hφ'⟩ := J'.exists_isFormalMovieMap (k := ℤ) Y.drawing.isPlanar_ofLinkDiagram
    Z.drawing.isPlanar_ofLinkDiagram
  obtain ⟨M, hM⟩ := exists_movie_stack hTc hTc' J J' hφ hφ'
  have hSS' : (S.stack S').IsSupportedOver c r :=
    LinkCobordism.IsSupportedOver.stack hS hS'
  have hiso := LinkCobordism.IsIsotopicRelCollars.trans
    (LinkCobordism.IsIsotopicRelCollars.stack_left hT S.isCollared hTc S'.isCollared)
    (LinkCobordism.IsIsotopicRelCollars.stack_right hT' hTc S'.isCollared hTc')
  refine (hh.map_insertion (C := C.stack C') (S := (S.stack S').toLinkCobordism) hc hr P R hSS'
    (hag.stack hag') hiso.isIsotopicRelBoundary hM).trans ?_
  rw [← P.insertion_map_comp Q R C.rim_eq C'.rim_eq f g, Functor.map_comp, Functor.map_comp,
    hf.map_insertion hc hr P Q hS hag hT.isIsotopicRelBoundary hφ,
    hg.map_insertion hc hr Q R hS' hag' hT'.isIsotopicRelBoundary hφ']
  rfl

end TangleCobordism

end Canon

end
