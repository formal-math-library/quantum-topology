import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieStack
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Functor
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TrackInverse
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler

/-!
# The disoriented complex descends to cobordisms

If every movie has a map, of degree its Euler characteristic, and movies of isotopic cobordisms
have equal classes, then classes of movies form a functor on drawn links. For chosen drawn links
every morphism of links has a presentation, exactly one functor gives the classes of these, and
tracks go to isomorphisms of degree zero.

## Main results

* `ClarkMorrisonWalker.exists_isMovieFunctor`;
* `ClarkMorrisonWalker.IsMovieFunctor.exists_presentation`;
* `ClarkMorrisonWalker.IsMovieFunctor.existsUnique_linkFunctor`.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

open LinkHomology LinkCobordism

variable {R : Type} [CommRing R] {ω : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R ω X.diagram}

/-- The classes of movies form a functor on drawn links. -/
theorem exists_isMovieFunctor
    (hmap : ∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
      (J : Movie T 0 X.drawing 1 Y.drawing),
        ∃ φ, J.IsDisorientedMovieMap R ω (hsq X) (hsq Y) φ)
    (hdeg : ∀ X Y T Φ, IsMovieClass (hX := hsq X) (hY := hsq Y) T Φ →
      IsHomogeneousClass Φ (eulerCharacteristic T.carrier))
    (hiso : ∀ X Y T T' Φ Φ', IsMovieClass (hX := hsq X) (hY := hsq Y) T Φ → IsMovieClass T' Φ' →
      T.IsIsotopicRelBoundary T' → Φ = Φ') :
    ∃ cls, IsMovieFunctor hsq cls := by
  have hval : ∀ X Y (S : CollaredCobordism X.link Y.link),
      ∃ T : CollaredCobordism X.link Y.link, ∃ (J : Movie T.toLinkCobordism 0 X.drawing 1 Y.drawing)
        (φ : _), S.toLinkCobordism.IsIsotopicRelCollars T.toLinkCobordism ∧
          J.IsDisorientedMovieMap R ω (hsq X) (hsq Y) φ := fun X Y S => by
    obtain ⟨T, hTc, hT, ⟨J⟩⟩ :=
      exists_isotopic_collared_movie S.isCollared X.drawing Y.drawing
    obtain ⟨φ, hφ⟩ := hmap X Y T J
    exact ⟨⟨T, hTc⟩, J, φ, hT, hφ⟩
  choose T J φ hT hφ using hval
  let val : ∀ X Y : DrawnDiagram, CollaredCobordism X.link Y.link →
      (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y)) := fun X Y S =>
    (HomotopyCategory.quotient _ _).map (φ X Y S)
  have hrule : ∀ {X Y : DrawnDiagram} (S : CollaredCobordism X.link Y.link)
      {U : LinkCobordism X.link Y.link} {Φ}, S.toLinkCobordism.IsIsotopicRelBoundary U →
        IsMovieClass U Φ → val X Y S = Φ := fun {X Y} S {U Φ} hU hΦ =>
    hiso X Y _ U _ Φ ⟨J X Y S, φ X Y S, hφ X Y S, rfl⟩ hΦ
      ((IsIsotopicRelCollars.isIsotopicRelBoundary (hT X Y S)).symm.trans hU)
  have hwd : ∀ (X Y : DrawnDiagram) (S S' : CollaredCobordism X.link Y.link), S ≈ S' →
      val X Y S = val X Y S' := fun X Y S S' h =>
    hrule S (IsIsotopicRelCollars.isIsotopicRelBoundary (h.trans (hT X Y S')))
      ⟨J X Y S', φ X Y S', hφ X Y S', rfl⟩
  refine ⟨fun X Y f => Quotient.lift (val X Y) (hwd X Y) f, ⟨fun X => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨K, hK⟩ := Movie.exists_movie_product_disoriented (R := R) (ω := ω) X.drawing
    obtain ⟨ψ, hψ⟩ := hmap X X _ K
    refine (hrule (CollaredCobordism.product X.link) (IsIsotopicRelBoundary.refl _)
      ⟨K, ψ, hψ, rfl⟩).trans ?_
    rw [hK _ ψ hψ]
    exact (HomotopyCategory.quotient _ _).map_id _
  · intro X Y Z f g
    induction f using Quotient.inductionOn with | _ S => ?_
    induction g using Quotient.inductionOn with | _ S' => ?_
    obtain ⟨K, hK⟩ := Movie.exists_movie_stack_disoriented (T X Y S).isCollared
      (T Y Z S').isCollared (J X Y S) (J Y Z S') (hφ X Y S) (hφ Y Z S')
    refine (hrule (S.stack S') (IsIsotopicRelCollars.isIsotopicRelBoundary ?_)
      ⟨K, _, hK, rfl⟩).trans ((HomotopyCategory.quotient _ _).map_comp _ _)
    exact IsIsotopicRelCollars.trans
      (IsIsotopicRelCollars.stack_left (hT X Y S) S.isCollared (T X Y S).isCollared S'.isCollared)
      (IsIsotopicRelCollars.stack_right (hT Y Z S') (T X Y S).isCollared S'.isCollared
        (T Y Z S').isCollared)
  · exact fun X Y S U Φ hU hΦ => hrule S hU hΦ
  · intro X Y S hS
    have hST := IsIsotopicRelCollars.isIsotopicRelBoundary (hT X Y S)
    have hχ : eulerCharacteristic (T X Y S).carrier = 0 :=
      ((⟨(T X Y S).toLinkCobordism, IsIsotopicRelBoundary.refl _, X.diagram, Y.diagram, X.drawing,
        Y.drawing, J X Y S⟩ : (T X Y S).toLinkCobordism.Representation)
          ).degree_eq_eulerCharacteristic.symm.trans
        ((⟨(T X Y S).toLinkCobordism, hST, X.diagram, Y.diagram, X.drawing, Y.drawing, J X Y S⟩ :
          S.toLinkCobordism.Representation).degree_eq_eulerCharacteristic.trans
            hS.eulerCharacteristic_eq)
    exact hχ ▸ hdeg X Y _ _ ⟨J X Y S, φ X Y S, hφ X Y S, rfl⟩

namespace IsMovieFunctor

variable {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
  (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

/-- Every morphism of links has a presentation between chosen drawn links isotopic to its ends. -/
theorem exists_presentation {L L' : Link} {X Y : DrawnDiagram}
    {τ : CollaredCobordism L X.link} (hτ : τ.toLinkCobordism.IsTrack)
    {τ' : CollaredCobordism L' Y.link} (hτ' : τ'.toLinkCobordism.IsTrack) (f : L ⟶ L') :
    Nonempty (Presentation τ τ' f) := by
  have := hτ.isIso_toHom
  obtain ⟨T₀, hT₀⟩ := Quotient.exists_rep (inv τ.toHom ≫ f ≫ τ'.toHom)
  obtain ⟨T, hT, hiso, ⟨J⟩⟩ :=
    exists_isotopic_collared_movie T₀.isCollared X.drawing Y.drawing
  refine ⟨⟨hτ, hτ', ⟨T, hT⟩, J, ?_⟩⟩
  rw [show CollaredCobordism.toHom ⟨T, hT⟩ = T₀.toHom from (Quotient.sound hiso).symm]
  show τ.toHom ≫ Quotient.mk _ T₀ = _
  rw [hT₀, IsIso.hom_inv_id_assoc]

/-- With chosen drawn links there is exactly one functor of links that gives the classes of movies
of presentations; it takes tracks to isomorphisms of degree zero. -/
theorem existsUnique_linkFunctor (hF : IsMovieFunctor hsq cls)
    (hmap : ∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
      (J : Movie T 0 X.drawing 1 Y.drawing),
        ∃ φ, J.IsDisorientedMovieMap R ω (hsq X) (hsq Y) φ)
    (X : Link → DrawnDiagram) (τ : ∀ L, CollaredCobordism L (X L).link)
    (hτ : ∀ L, (τ L).toLinkCobordism.IsTrack) :
    ∃! Kh : ∀ L L' : Link, (L ⟶ L') →
        ((X L).disorientedKh (hsq (X L)) ⟶ (X L').disorientedKh (hsq (X L'))),
      (∀ L, Kh L L (𝟙 L) = 𝟙 _) ∧
      (∀ L L' L'' (f : L ⟶ L') (g : L' ⟶ L''), Kh L L'' (f ≫ g) = Kh L L' f ≫ Kh L' L'' g) ∧
      (∀ L L' f (P : Presentation (τ L) (τ L') f) Φ,
        IsMovieClass P.cobordism.toLinkCobordism Φ → Kh L L' f = Φ) ∧
      ∀ (L L' : Link) (S : CollaredCobordism L L'), S.toLinkCobordism.IsTrack →
        IsIso (Kh L L' S.toHom) ∧ IsHomogeneousClass (Kh L L' S.toHom) 0 := by
  have hi : ∀ L, IsIso (τ L).toHom := fun L => (hτ L).isIso_toHom
  let Kh : ∀ L L' : Link, (L ⟶ L') →
      ((X L).disorientedKh (hsq (X L)) ⟶ (X L').disorientedKh (hsq (X L'))) :=
    fun L L' f => cls (X L) (X L') (inv (τ L).toHom ≫ f ≫ (τ L').toHom)
  have hcomp : ∀ L L' L'' (f : L ⟶ L') (g : L' ⟶ L''),
      Kh L L'' (f ≫ g) = Kh L L' f ≫ Kh L' L'' g := fun L L' L'' f g => by
    simp only [Kh, ← hF.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  have hid : ∀ L, Kh L L (𝟙 L) = 𝟙 _ := fun L => by
    simp only [Kh, Category.id_comp, IsIso.inv_hom_id, hF.map_id]
  have hpres : ∀ L L' f (P : Presentation (τ L) (τ L') f) Φ,
      IsMovieClass P.cobordism.toLinkCobordism Φ → Kh L L' f = Φ := fun L L' f P Φ hΦ => by
    simp only [Kh, ← P.comp_eq, IsIso.inv_hom_id_assoc]
    exact hF.eq_of_isMovieClass _ _ P.cobordism _ Φ (IsIsotopicRelBoundary.refl _) hΦ
  refine ⟨Kh, ⟨hid, hcomp, hpres, fun L L' S hS => ?_⟩, fun Kh' hKh' => ?_⟩
  · have := hS.isIso_toHom
    constructor
    · refine ⟨Kh L' L (inv S.toHom), ?_, ?_⟩
      · rw [← hcomp, IsIso.hom_inv_id, hid]
      · rw [← hcomp, IsIso.inv_hom_id, hid]
    · obtain ⟨f, hf⟩ := hτ L
      obtain ⟨f', hf'⟩ := hτ L'
      obtain ⟨g, hg⟩ := hS
      have ha := SphereIsotopy.avoidsPole_of_isTrackOf hf
      have hb := SphereIsotopy.avoidsPole_of_isTrackOf hf'
      have hc := SphereIsotopy.avoidsPole_of_isTrackOf hg
      have har : f.reverse.AvoidsPole := SphereIsotopy.StaysIn.reverse
        (U := {SphereTurn.pole}ᶜ) ha
      obtain ⟨U, hU⟩ := SphereIsotopy.exists_isTrackOf (har.trans (hc.trans hb)).middle
        (SphereIsotopy.restsNearEnds_middle _)
      have e : inv (τ L).toHom ≫ S.toHom ≫ (τ L').toHom = U.toHom := by
        rw [SphereIsotopy.toHom_eq_trackHom hU (SphereIsotopy.restsNearEnds_middle _)
            (har.trans (hc.trans hb)) (SphereIsotopy.isIsotopicIn_middle
              (U := {SphereTurn.pole}ᶜ) (har.trans (hc.trans hb))).symm,
          SphereIsotopy.trackHom_trans har (hc.trans hb), SphereIsotopy.trackHom_trans hc hb,
          SphereIsotopy.toHom_eq_trackHom_of_isTrackOf hg,
          SphereIsotopy.toHom_eq_trackHom_of_isTrackOf hf']
        congr 1
        refine IsIso.inv_eq_of_hom_inv_id ?_
        rw [SphereIsotopy.toHom_eq_trackHom_of_isTrackOf hf, ← SphereIsotopy.trackHom_trans ha har,
          ← SphereIsotopy.trackHom_refl L
            (SphereIsotopy.avoidsPole_refl L.avoidsPole_toSphereLink)]
        exact SphereIsotopy.trackHom_eq_of_isIsotopicOff _ _
          (SphereIsotopy.isIsotopicIn_trans_reverse ha)
      simp only [Kh, e]
      exact hF.isHomogeneous _ _ U ⟨_, hU⟩
  · funext L L' f
    obtain ⟨P⟩ := exists_presentation (hτ L) (hτ L') f
    obtain ⟨φ, hφ⟩ := hmap _ _ _ P.movie
    have hΦ : IsMovieClass (hX := hsq (X L)) (hY := hsq (X L')) P.cobordism.toLinkCobordism
        ((HomotopyCategory.quotient _ _).map φ) := ⟨P.movie, φ, hφ, rfl⟩
    exact (hKh'.2.2.1 L L' f P _ hΦ).trans (hpres L L' f P _ hΦ).symm

end IsMovieFunctor

end Canon.ClarkMorrisonWalker
