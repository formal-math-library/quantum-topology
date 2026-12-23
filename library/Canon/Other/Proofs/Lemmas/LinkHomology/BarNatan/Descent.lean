import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack
import Canon.Other.Proofs.LinkHomology.BarNatan.Functoriality

/-!
# The formal complex descends to cobordisms

Once movies have formal maps and movies of isotopic cobordisms have equal maps up to homotopy and
sign, exactly one functor sends the class of a cobordism to the
class of the map of any movie of it: identities come from the movie of the product, composites
from the movies of stacks.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory LinkHomology LinkCobordism

variable {k : Type*} [CommRing k]

/-- The class of the formal map is a functor on isotopy classes of cobordisms, and the only one. -/
theorem existsUnique_formalKh_functor
    (hmap : ∀ (X Y : DrawnDiagram) (hX : (VirtualTangleDiagram.ofLinkDiagram X.diagram).IsPlanar)
      (hY : (VirtualTangleDiagram.ofLinkDiagram Y.diagram).IsPlanar)
      (T : LinkCobordism X.link Y.link) (J : Movie T 0 X.drawing 1 Y.drawing),
      ∃ φ, J.IsFormalMovieMap k hX hY φ)
    (hiso : ∀ (X Y : DrawnDiagram) (hX : (VirtualTangleDiagram.ofLinkDiagram X.diagram).IsPlanar)
      (hY : (VirtualTangleDiagram.ofLinkDiagram Y.diagram).IsPlanar)
      (T T' : LinkCobordism X.link Y.link), T.IsIsotopicRelBoundary T' →
        ∀ (J : Movie T 0 X.drawing 1 Y.drawing) (J' : Movie T' 0 X.drawing 1 Y.drawing) (φ φ' : _),
          J.IsFormalMovieMap k hX hY φ → J'.IsFormalMovieMap k hX hY φ' →
            (toKobUpToSign k).map φ = (toKobUpToSign k).map φ') :
    ∃! Kh : ∀ X Y : DrawnDiagram, (X ⟶ Y) → (X.undottedBracket k ⟶ Y.undottedBracket k),
      (∀ X, Kh X X (𝟙 X) = 𝟙 _) ∧
      (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), Kh X Z (f ≫ g) = Kh X Y f ≫ Kh Y Z g) ∧
      ∀ (X Y : DrawnDiagram) (hX : (VirtualTangleDiagram.ofLinkDiagram X.diagram).IsPlanar)
          (hY : (VirtualTangleDiagram.ofLinkDiagram Y.diagram).IsPlanar)
          (S : CollaredCobordism X.link Y.link) (T : LinkCobordism X.link Y.link),
        S.toLinkCobordism.IsIsotopicRelBoundary T →
        ∀ (J : Movie T 0 X.drawing 1 Y.drawing) (φ : _), J.IsFormalMovieMap k hX hY φ →
          Kh X Y S.toHom = (toKobUpToSign k).map φ := by
  have hp : ∀ X : DrawnDiagram, (VirtualTangleDiagram.ofLinkDiagram X.diagram).IsPlanar :=
    fun X => X.drawing.isPlanar_ofLinkDiagram
  -- the class of a map of some movie of the cobordism
  have hval : ∀ X Y (S : CollaredCobordism X.link Y.link),
      ∃ T : CollaredCobordism X.link Y.link, ∃ (J : Movie T.toLinkCobordism 0 X.drawing 1 Y.drawing)
        (φ : _), S.toLinkCobordism.IsIsotopicRelCollars T.toLinkCobordism ∧
          J.IsFormalMovieMap k (hp X) (hp Y) φ := fun X Y S => by
    obtain ⟨T, hTc, hT, ⟨J⟩⟩ :=
      exists_isotopic_collared_movie S.isCollared X.drawing Y.drawing
    obtain ⟨φ, hφ⟩ := hmap X Y (hp X) (hp Y) T J
    exact ⟨⟨T, hTc⟩, J, φ, hT, hφ⟩
  choose T J φ hT hφ using hval
  let val : ∀ X Y : DrawnDiagram, CollaredCobordism X.link Y.link →
      (X.undottedBracket k ⟶ Y.undottedBracket k) := fun X Y S => (toKobUpToSign k).map (φ X Y S)
  have hrule : ∀ (X Y : DrawnDiagram) (S : CollaredCobordism X.link Y.link)
      (U : LinkCobordism X.link Y.link), S.toLinkCobordism.IsIsotopicRelBoundary U →
      ∀ (K : Movie U 0 X.drawing 1 Y.drawing) ψ, K.IsFormalMovieMap k (hp X) (hp Y) ψ →
        val X Y S = (toKobUpToSign k).map ψ :=
    fun X Y S U hU K ψ hψ => hiso X Y (hp X) (hp Y) _ U
      ((IsIsotopicRelCollars.isIsotopicRelBoundary (hT X Y S)).symm.trans hU) _ K _ _
      (hφ X Y S) hψ
  have hwd : ∀ (X Y : DrawnDiagram) (S S' : CollaredCobordism X.link Y.link), S ≈ S' →
      val X Y S = val X Y S' := fun X Y S S' h =>
    hrule X Y S _ (IsIsotopicRelCollars.isIsotopicRelBoundary (h.trans (hT X Y S'))) _ _
      (hφ X Y S')
  refine ⟨fun X Y f => Quotient.lift (val X Y) (hwd X Y) f, ⟨fun X => ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨K, hK⟩ := exists_movie_product (k := k) X.drawing
    obtain ⟨ψ, hψ⟩ := hmap X X (hp X) (hp X) _ K
    refine (hrule X X (CollaredCobordism.product X.link) _
      (IsIsotopicRelBoundary.refl _) K ψ hψ).trans ?_
    rw [hK _ ψ hψ]
    exact (toKobUpToSign k).map_id _
  · intro X Y Z f g
    induction f using Quotient.inductionOn with | _ S => ?_
    induction g using Quotient.inductionOn with | _ S' => ?_
    obtain ⟨K, hK⟩ := exists_movie_stack (T X Y S).isCollared (T Y Z S').isCollared
      (J X Y S) (J Y Z S') (hφ X Y S) (hφ Y Z S')
    refine (hrule X Z (S.stack S') _ (IsIsotopicRelCollars.isIsotopicRelBoundary ?_) K _ hK).trans
      ((toKobUpToSign k).map_comp _ _)
    exact IsIsotopicRelCollars.trans
      (IsIsotopicRelCollars.stack_left (hT X Y S) S.isCollared (T X Y S).isCollared S'.isCollared)
      (IsIsotopicRelCollars.stack_right (hT Y Z S') (T X Y S).isCollared S'.isCollared
        (T Y Z S').isCollared)
  · exact fun X Y _ _ S U hU K ψ hψ => hrule X Y S U hU K ψ hψ
  · rintro Kh ⟨-, -, hKh⟩
    funext X Y f
    induction f using Quotient.inductionOn with | _ S => ?_
    exact hKh X Y (hp X) (hp Y) S _ (IsIsotopicRelCollars.isIsotopicRelBoundary (hT X Y S)) _ _
      (hφ X Y S)

end Canon.BarNatan
