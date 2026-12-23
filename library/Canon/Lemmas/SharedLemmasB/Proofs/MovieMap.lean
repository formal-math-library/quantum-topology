import Canon.Bridge.Proofs.KhovanovRozansky.Assembly
import Canon.Bridge.Proofs.KhovanovRozansky.SaddleClass
import Canon.Bridge.Proofs.KhovanovRozansky.ShownSteps
import Canon.Lemmas.Checks.KhovanovRozansky.MovieComposites

/-!
# The maps of a movie in `sl(n)` link homology: the two definitions agree

`KhovanovRozansky.IsMovieMap` gives a movie of codes of diagrams its map, up to units, in the link
homology, and `Canon.LinkHomology.KhovanovRozansky.IsMovieMap` does so for a movie of diagrams drawn
on the slices of a cobordism. When the two movies present one cobordism, the map of the second,
carried over by the isomorphism of the two homologies, is a map of the first, and the only one when
the first has no Reidemeister move.
-/

open CategoryTheory Canon.Bridge.KhovanovRozansky
open scoped Manifold

namespace SharedLemmasB.MovieMap

open KhovanovRozansky
open Checks.KhovanovRozansky (IsWithoutReidemeister isMovieMap_unique)
open Canon.LinkHomology.KhovanovRozansky (GradedMap cobordismClass cobordismClass_eq_of_movie
  exists_isStepMap_relabel)

variable {n : ℕ} {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The morphism of a cobordism is the class of the map of each movie that sweeps it out between the
given drawings. -/
theorem cobordismClass_eq_of_isMovieMap (hn : 0 < n) {L₀ L₁ : Canon.Link}
    {D₀ D₁ : Canon.LinkDiagram} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}
    {S T : Canon.LinkCobordism L₀ L₁} (hT : S.IsIsotopicRelBoundary T)
    {M : Canon.LinkHomology.Movie T 0 V₀ 1 V₁}
    {φ : GradedMap n D₀ D₁}
    (hφ : Canon.LinkHomology.KhovanovRozansky.IsMovieMap n M φ) :
    cobordismClass hn S V₀ V₁ = φ.toProjHom := by
  let I (D : Canon.LinkDiagram) : D.Relabelling D :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  obtain ⟨ρ₀, hρ₀, -⟩ := exists_isStepMap_relabel n (I D₀)
  obtain ⟨ρ₁, hρ₁, -⟩ := exists_isStepMap_relabel n (I D₁)
  obtain ⟨a, ha, rfl⟩ := hρ₀.exists_eq_smul_id rfl rfl
  obtain ⟨b, hb, rfl⟩ := hρ₁.exists_eq_smul_id rfl rfl
  rw [cobordismClass_eq_of_movie hn hT M (e₀ := I D₀)
    (e₁ := I D₁) ⟨fun _ _ => rfl, fun _ => rfl⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩ hφ hρ₀ hρ₁]
  simp only [GradedMap.toProjHom_smul ha, GradedMap.toProjHom_smul hb, GradedMap.toProjHom_id,
    Category.id_comp, Category.comp_id]

variable (hn : 0 < n) {F : Knot.Frame X} {G : Knot.Frame Y} {S : Knot.LinkCobordism F.link G.link}
  {m : Knot.Movie X Y} {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
  {M : Canon.LinkHomology.Movie T 0 F.toDrawing 1 G.toDrawing}
  {φ : GradedMap n (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}

include hn in
/-- If a movie `m` of codes and a movie `M` of drawn diagrams present one cobordism, a map of `M`,
carried over by the isomorphism of the two homologies, is a map of `m`. -/
theorem isMovieMap_conj (hm : m.Represents F J G S) (hT : S.toSlab.IsIsotopicRelBoundary T)
    (hφ : Canon.LinkHomology.KhovanovRozansky.IsMovieMap n M φ) :
    IsMovieMap n m ((homologyIso n X).inv ≫ φ.toProjHom ≫ (homologyIso n Y).hom) := by
  rw [← cobordismClass_eq_of_isMovieMap hn hT hφ]
  exact isMovieMap_conj_frameClass hn (homologyIso n) (isStepMap_of_isShownBy hn
    fun _ _ _ _ hk hs => isDressedClass_frameClass_of_isSaddleStep hn hk hs) hm

include hn in
/-- If a movie `m` of codes without Reidemeister moves and a movie `M` of drawn diagrams present one
cobordism, the only map of `m` is that of `M`, carried over by the isomorphism of the two
homologies. -/
theorem isMovieMap_iff (hm : m.Represents F J G S)
    (hk : IsWithoutReidemeister m) (hT : S.toSlab.IsIsotopicRelBoundary T)
    (hφ : Canon.LinkHomology.KhovanovRozansky.IsMovieMap n M φ)
    {ψ : homologyObject n X ⟶ homologyObject n Y} :
    IsMovieMap n m ψ ↔ ψ = (homologyIso n X).inv ≫ φ.toProjHom ≫ (homologyIso n Y).hom :=
  ⟨fun h => isMovieMap_unique hk h (isMovieMap_conj hn hm hT hφ),
    fun h => h ▸ isMovieMap_conj hn hm hT hφ⟩

end SharedLemmasB.MovieMap
