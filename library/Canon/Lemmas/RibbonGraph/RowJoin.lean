/-
Diagrams side by side between sequences placed by equal strips: existence, and uniqueness up
to isomorphism, for the tensor product of the category of coloured ribbon graphs between
sequences (Turaev, Quantum invariants of knots and 3-manifolds, Chapter I).
-/
import Canon.Lemmas.RibbonGraph.RowSlide

/-!
# Diagrams side by side between placed sequences

Let two sequences be placed by equal strips, set side by side in the two halves of the square,
and joined by straight ribbons to the concatenated sequence placed by equal strips. For two
diagrams `F` and `G` between such sequences there is a diagram `H` between the concatenated
sequences such that the joining ribbons of the sources followed by `H` are isomorphic to the
juxtaposition of `F` and `G` followed by the joining ribbons of the targets, and any two such
diagrams, for isomorphic `F` and isomorphic `G`, are isomorphic.

## Main results

* `RibbonGraphB.RibbonCat.isomorphic_of_toHom_eq`: two diagrams that give the same morphism with
  integer coefficients are isomorphic.
* `RibbonGraphB.RibbonCat.lineHom_join_eq`: the slide that joins two placed sequences is the
  morphism of every diagram of the joining ribbons.
* `RibbonGraphB.RibbonCat.toHom_eq_of_sideBySide`: the morphism of a diagram that shows two
  diagrams side by side.
* `RibbonGraphB.RibbonCat.exists_sideBySide`, `RibbonGraphB.RibbonCat.isomorphic_of_sideBySide`.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace RibbonCat

/-- Two diagrams that give the same morphism with integer coefficients are isomorphic. -/
theorem isomorphic_of_toHom_eq {A B : Boundary C} {F G : Diagram A B}
    (h : F.toHom ℤ = G.toHom ℤ) : F.Isomorphic G :=
  (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence Diagram.IsotopicB)).1
    (Quot.eqvGen_exact (Finsupp.single_left_injective (one_ne_zero (α := ℤ)) h))

variable {k : Type w} [CommRing k] {L M L' M' : List (C × Bool)} {X Y X' Y' Z W : Boundary C}

/-- The slide that joins two sequences placed by equal strips, set side by side, to the
concatenated sequence is the morphism of every diagram of the joining ribbons. -/
theorem lineHom_join_eq (hX : X.IsPlaced L (Block.strip L.length))
    (hX' : X'.IsPlaced L' (Block.strip L'.length))
    (hZ : Z.IsPlaced (L ++ L') (Block.strip (L ++ L').length)) {S : Diagram (X.tensor X') Z}
    (hS : S.figure = X.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
        X'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (L.length / (L.length + L'.length))
            (L'.length / (L.length + L'.length))))) :
    lineHom k (L ++ L')
        (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
        (Block.isStrip_strip _) (hX.tensor hX') hZ = S.toHom k := by
  unfold lineHom
  exact slideHom_eq k _ _ _ _ (hS.trans (hX.tubeFigure_join hX'))

/-- A diagram that shows two diagrams between placed sequences side by side gives their
juxtaposition between the slide that separates the concatenated source and the slide that joins
the targets. -/
theorem toHom_eq_of_sideBySide (hX : X.IsPlaced L (Block.strip L.length))
    (hX' : X'.IsPlaced L' (Block.strip L'.length))
    (hZ : Z.IsPlaced (L ++ L') (Block.strip (L ++ L').length))
    (hY : Y.IsPlaced M (Block.strip M.length)) (hY' : Y'.IsPlaced M' (Block.strip M'.length))
    (hW : W.IsPlaced (M ++ M') (Block.strip (M ++ M').length)) {F : Diagram X Y}
    {G : Diagram X' Y'} {H : Diagram Z W} {J : Diagram (X.tensor X') (Y.tensor Y')}
    {S : Diagram (X.tensor X') Z} {S' : Diagram (Y.tensor Y') W} {K K' : Diagram (X.tensor X') W}
    (hJ : F.IsTensor G J)
    (hS : S.figure = X.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
        X'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (L.length / (L.length + L'.length))
            (L'.length / (L.length + L'.length)))))
    (hS' : S'.figure = Y.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (M.length / (M.length + M'.length)))) ⊔
        Y'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (M.length / (M.length + M'.length))
            (M'.length / (M.length + M'.length)))))
    (hK : S.IsStack H K) (hK' : J.IsStack S' K') (e : K.Isomorphic K') :
    H.toHom k = stackHom k
      (lineHom k (L ++ L') (Block.isStrip_strip _)
        (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
        hZ (hX.tensor hX'))
      (stackHom k (RibbonCat.tensorHom k (F.toHom k) (G.toHom k))
        (lineHom k (M ++ M')
          (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _)
            List.length_append)
          (Block.isStrip_strip _) (hY.tensor hY') hW)) := by
  have e' : K.toHom k = K'.toHom k := congrArg (fun q => Finsupp.single q (1 : k)) (Quot.sound e)
  rw [tensorHom_toHom k hJ, lineHom_join_eq hY hY' hW hS', stackHom_toHom k hK', ← e',
    ← stackHom_toHom k hK, ← lineHom_join_eq hX hX' hZ hS, ← stackHom_assoc, stackHom_lineHom,
    lineHom_self, stackHom_idHom_left]

/-- Two diagrams between sequences placed by equal strips have a diagram, between the
concatenated sequences placed by equal strips, that shows them side by side: the joining
ribbons of the sources followed by it are isomorphic to the juxtaposition of the two diagrams
followed by the joining ribbons of the targets. -/
theorem exists_sideBySide (hX : X.IsPlaced L (Block.strip L.length))
    (hX' : X'.IsPlaced L' (Block.strip L'.length))
    (hZ : Z.IsPlaced (L ++ L') (Block.strip (L ++ L').length))
    (hY : Y.IsPlaced M (Block.strip M.length)) (hY' : Y'.IsPlaced M' (Block.strip M'.length))
    (hW : W.IsPlaced (M ++ M') (Block.strip (M ++ M').length)) (F : Diagram X Y)
    (G : Diagram X' Y') :
    ∃ (H : Diagram Z W) (J : Diagram (X.tensor X') (Y.tensor Y')) (S : Diagram (X.tensor X') Z)
      (S' : Diagram (Y.tensor Y') W) (K K' : Diagram (X.tensor X') W),
      F.IsTensor G J ∧
        S.figure = X.tubeFigure (Block.slide Block.lHalf
            (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
          X'.tubeFigure (Block.slide Block.rHalf
            (Block.rect 0 1 (L.length / (L.length + L'.length))
              (L'.length / (L.length + L'.length)))) ∧
        S'.figure = Y.tubeFigure (Block.slide Block.lHalf
            (Block.rect 0 1 0 (M.length / (M.length + M'.length)))) ⊔
          Y'.tubeFigure (Block.slide Block.rHalf
            (Block.rect 0 1 (M.length / (M.length + M'.length))
              (M'.length / (M.length + M'.length)))) ∧
        S.IsStack H K ∧ J.IsStack S' K' ∧ K.Isomorphic K' := by
  obtain ⟨J, hJ⟩ := F.exists_isTensor G
  obtain ⟨S, hS⟩ := exists_diagram_slide
    (A := fun j : Fin (L ++ L').length => Boundary.centre ((L ++ L').get j))
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    (Block.isStrip_strip _) (hX.tensor hX') hZ
  obtain ⟨S', hS'⟩ := exists_diagram_slide
    (A := fun j : Fin (M ++ M').length => Boundary.centre ((M ++ M').get j))
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    (Block.isStrip_strip _) (hY.tensor hY') hW
  obtain ⟨R, hR⟩ := exists_diagram_slide
    (A := fun j : Fin (L ++ L').length => Boundary.centre ((L ++ L').get j))
    (Block.isStrip_strip _)
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    hZ (hX.tensor hX')
  obtain ⟨K', hK'⟩ := J.exists_isStack S'
  obtain ⟨H, hH⟩ := R.exists_isStack K'
  obtain ⟨K, hK⟩ := S.exists_isStack H
  have hS := hS.trans (hX.tubeFigure_join hX').symm
  have hS' := hS'.trans (hY.tubeFigure_join hY').symm
  have eR : lineHom ℤ (L ++ L') (Block.isStrip_strip _)
      (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
      hZ (hX.tensor hX') = R.toHom ℤ := by
    unfold lineHom
    exact slideHom_eq ℤ _ _ _ _ hR
  refine ⟨H, J, S, S', K, K', hJ, hS, hS', hK, hK', isomorphic_of_toHom_eq ?_⟩
  rw [← stackHom_toHom ℤ hK, ← stackHom_toHom ℤ hH, ← lineHom_join_eq hX hX' hZ hS, ← eR,
    ← stackHom_assoc, stackHom_lineHom, lineHom_self, stackHom_idHom_left]

/-- Two diagrams that show isomorphic pairs of diagrams between placed sequences side by side
are isomorphic. -/
theorem isomorphic_of_sideBySide (hX : X.IsPlaced L (Block.strip L.length))
    (hX' : X'.IsPlaced L' (Block.strip L'.length))
    (hZ : Z.IsPlaced (L ++ L') (Block.strip (L ++ L').length))
    (hY : Y.IsPlaced M (Block.strip M.length)) (hY' : Y'.IsPlaced M' (Block.strip M'.length))
    (hW : W.IsPlaced (M ++ M') (Block.strip (M ++ M').length)) {F F₂ : Diagram X Y}
    {G G₂ : Diagram X' Y'} {H H₂ : Diagram Z W} (hF : F.Isomorphic F₂) (hG : G.Isomorphic G₂)
    {J J₂ : Diagram (X.tensor X') (Y.tensor Y')} {S S₂ : Diagram (X.tensor X') Z}
    {S' S₂' : Diagram (Y.tensor Y') W} {K K' K₂ K₂' : Diagram (X.tensor X') W}
    (hJ : F.IsTensor G J)
    (hS : S.figure = X.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
        X'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (L.length / (L.length + L'.length))
            (L'.length / (L.length + L'.length)))))
    (hS' : S'.figure = Y.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (M.length / (M.length + M'.length)))) ⊔
        Y'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (M.length / (M.length + M'.length))
            (M'.length / (M.length + M'.length)))))
    (hK : S.IsStack H K) (hK' : J.IsStack S' K') (e : K.Isomorphic K')
    (hJ₂ : F₂.IsTensor G₂ J₂)
    (hS₂ : S₂.figure = X.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
        X'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (L.length / (L.length + L'.length))
            (L'.length / (L.length + L'.length)))))
    (hS₂' : S₂'.figure = Y.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (M.length / (M.length + M'.length)))) ⊔
        Y'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (M.length / (M.length + M'.length))
            (M'.length / (M.length + M'.length)))))
    (hK₂ : S₂.IsStack H₂ K₂) (hK₂' : J₂.IsStack S₂' K₂') (e₂ : K₂.Isomorphic K₂') :
    H.Isomorphic H₂ := by
  have eF : F.toHom ℤ = F₂.toHom ℤ :=
    congrArg (fun q => Finsupp.single q (1 : ℤ)) (Quot.sound hF)
  have eG : G.toHom ℤ = G₂.toHom ℤ :=
    congrArg (fun q => Finsupp.single q (1 : ℤ)) (Quot.sound hG)
  refine isomorphic_of_toHom_eq ?_
  rw [toHom_eq_of_sideBySide hX hX' hZ hY hY' hW hJ hS hS' hK hK' e,
    toHom_eq_of_sideBySide hX hX' hZ hY hY' hW hJ₂ hS₂ hS₂' hK₂ hK₂' e₂, eF, eG]

end RibbonCat

end RibbonGraphB

end
