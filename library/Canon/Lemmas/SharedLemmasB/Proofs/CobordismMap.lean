import Canon.Lemmas.SharedLemmasB.Proofs.MovieMap

/-!
# The map of a cobordism in `sl(n)` link homology: the two definitions agree

`KhovanovRozansky.IsCobordismMap` gives a link cobordism between frames its map in the homology of
codes of diagrams, and `Canon.LinkHomology.KhovanovRozansky.IsCobordismMap` does so for diagrams
drawn on the two ends.  Every map of the second kind, carried over by the isomorphism of the two
homologies, is one of the first kind, and it is the only one when some movie without Reidemeister
moves presents the cobordism.
-/

open CategoryTheory Canon.Bridge.KhovanovRozansky

namespace SharedLemmasB.CobordismMap

open KhovanovRozansky
open Checks.KhovanovRozansky (IsWithoutReidemeister isMovieMap_unique)
open Canon.LinkHomology.KhovanovRozansky (GradedMap cobordismClass_eq exists_isCobordismMap)

variable {n : ℕ} (hn : 0 < n) {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X}
  {G : Knot.Frame Y} {S : Knot.LinkCobordism F.link G.link}

include hn in
/-- A map of a cobordism between drawn diagrams, carried over by the isomorphism of the two
homologies, is the map of the cobordism between the frames. -/
theorem isCobordismMap_conj {φ : GradedMap n (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
    (hφ : Canon.LinkHomology.KhovanovRozansky.IsCobordismMap n S.toSlab F.toDrawing G.toDrawing φ) :
    IsCobordismMap n F G S ((homologyIso n X).inv ≫ φ.toProjHom ≫ (homologyIso n Y).hom) := by
  rw [← cobordismClass_eq hn hφ]
  exact ⟨Knot.Movie.exists_represents F G S, fun z J hz =>
    isMovieMap_conj_frameClass hn (homologyIso n) (isStepMap_of_isShownBy hn
      fun _ _ _ _ hk hs => isDressedClass_frameClass_of_isSaddleStep hn hk hs) hz⟩

include hn in
/-- When a movie without Reidemeister moves presents the cobordism, its maps between the frames are
exactly those between the drawn diagrams, carried over by the isomorphism of the two homologies. -/
theorem isCobordismMap_iff {m : Knot.Movie X Y}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} (hm : m.Represents F J G S)
    (hk : IsWithoutReidemeister m) {ψ : homologyObject n X ⟶ homologyObject n Y} :
    IsCobordismMap n F G S ψ ↔
      ∃ φ : GradedMap n (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2),
        Canon.LinkHomology.KhovanovRozansky.IsCobordismMap n S.toSlab F.toDrawing G.toDrawing φ ∧
          ψ = (homologyIso n X).inv ≫ φ.toProjHom ≫ (homologyIso n Y).hom := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_isCobordismMap hn S.toSlab F.toDrawing G.toDrawing
    exact ⟨φ, hφ, isMovieMap_unique hk (h.2 m J hm) ((isCobordismMap_conj hn hφ).2 m J hm)⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact isCobordismMap_conj hn hφ

end SharedLemmasB.CobordismMap
