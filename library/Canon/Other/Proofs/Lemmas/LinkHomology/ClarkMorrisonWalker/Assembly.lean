import Canon.Other.Proofs.LinkHomology.Khovanov.MovieHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LayeredWindowGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.WindingWindow
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Descent
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.EdgeDegrees
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.HomologyDescent
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieDegrees
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalisedLift
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Functor
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepAround
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepMovies
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SquareZero
import Canon.Other.Proofs.KnotPolynomial.KhovanovBracket

/-!
# Functoriality without sign, from the local statements

Let every step of a movie have a homogeneous map, and let comparisons with the formal brackets
make it the lift of a normalised formal map, the colours being the winding parities. Then the maps
of movies of isotopic cobordisms agree and give the functors of links in space and, as these
forget rotation loops, in the sphere.

## Main results

* `Canon.ClarkMorrisonWalker.disorientedKhovanov_functorial_of_local`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology BarNatan LinkCobordism

/-- Functoriality without sign follows from the maps of steps and their comparison with formal
ones, and the comparison of the homology with Khovanov's. -/
theorem disorientedKhovanov_functorial_of_local
    {G : UndottedCob GaussianInt 0 ⥤ UndottedDisorientedCob GaussianInt gaussianUnitI}
    [G.Additive]
    (hG : ∀ (X Y : UndottedCob GaussianInt 0) (n : ℤ) (x : X ⟶ Y),
      x ∈ UndottedCob.homDegree GaussianInt n X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar GaussianInt gaussianUnitI n _ _)
    (κ : ∀ X : DrawnDiagram, FormalComparison G X.drawing.isPlanar_ofLinkDiagram)
    (hexist : ∀ (X Y : DrawnDiagram) (h : IsSquareZero GaussianInt gaussianUnitI X.diagram)
      (h' : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
      (s : MovieStep X.diagram Y.diagram), s.IsMovieStep →
        ∃ χ, s.IsDisorientedStepMap (h := h) (h' := h') χ ∧ IsHomogeneous χ s.degree)
    (hstep : ∀ (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt gaussianUnitI X.diagram)
      (hY : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
      (step : MovieStep X.diagram Y.diagram), step.IsMovieStep →
        ∀ φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY,
          step.IsDisorientedStepMap φ →
            ∃ n, IsNormalisedStep windingCycle X Y step n ∧
              (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n)
    (hjones : ∀ X : DrawnDiagram,
      ({p : ℤ × ℤ | Nontrivial (KhHomology GaussianInt gaussianUnitI X.diagram p.1 p.2)}).Finite ∧
      khEulerChar GaussianInt gaussianUnitI X.diagram = X.diagram.unnormalizedJones)
    (hcompare : ∀ hsq : ∀ X : DrawnDiagram, IsSquareZero GaussianInt gaussianUnitI X.diagram,
      ∃ e : ∀ (X : DrawnDiagram) r j,
          KhHomology GaussianInt gaussianUnitI X.diagram r j ≃ₗ[GaussianInt]
            khovanovHomology GaussianInt X.diagram r j,
        ∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link), S.IsTrack →
          ∀ (J : S.Representation) θ', J.IsHomologyMap GaussianInt X.drawing Y.drawing θ' →
          ∀ T θ, S.IsIsotopicRelBoundary T →
            IsMovieHomologyMap (hsq X) (hsq Y) T (eulerCharacteristic S.carrier) θ →
              ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r j x,
                θ' r j (e X r j x) =
                  (ε : GaussianInt) • e Y r (j + eulerCharacteristic S.carrier) (θ r j _ x)) :
    (∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
        (J : Movie T 0 X.drawing 1 Y.drawing),
      ∃ φ, J.IsDisorientedMovieMap GaussianInt gaussianUnitI
        (isSquareZero _ _ _) (isSquareZero _ _ _) φ) ∧
    (∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
        (Φ : X.disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶ Y.disorientedKh),
      IsMovieClass T Φ → IsHomogeneousClass Φ (eulerCharacteristic T.carrier) ∧
        ∀ T' Φ', IsMovieClass T' Φ' → T.IsIsotopicRelBoundary T' → Φ = Φ') ∧
    (∀ (X : Link → DrawnDiagram) (τ : ∀ L, CollaredCobordism L (X L).link),
      (∀ L, (τ L).toLinkCobordism.IsTrack) →
      (∀ (L L' : Link) (f : L ⟶ L'), Nonempty (Presentation (τ L) (τ L') f)) ∧
      (∃! Kh : ∀ L L' : Link, (L ⟶ L') →
          ((X L).disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶ (X L').disorientedKh),
        (∀ L, Kh L L (𝟙 L) = 𝟙 _) ∧
        (∀ L L' L'' (f : L ⟶ L') (g : L' ⟶ L''), Kh L L'' (f ≫ g) = Kh L L' f ≫ Kh L' L'' g) ∧
        (∀ L L' f (P : Presentation (τ L) (τ L') f) Φ,
          IsMovieClass P.cobordism.toLinkCobordism Φ → Kh L L' f = Φ) ∧
        ∀ (L L' : Link) (S : CollaredCobordism L L'),
          IsHomogeneousClass (Kh L L' S.toHom) (eulerCharacteristic S.carrier) ∧
            (S.toLinkCobordism.IsTrack →
              IsIso (Kh L L' S.toHom) ∧ IsHomogeneousClass (Kh L L' S.toHom) 0)) ∧
      ∃! θ : ∀ L L' : Link, (L ⟶ L') → ∀ r j j',
          KhHomology GaussianInt gaussianUnitI (X L).diagram r j →ₗ[GaussianInt]
            KhHomology GaussianInt gaussianUnitI (X L').diagram r j',
        (∀ L r j, θ L L (𝟙 L) r j j = LinearMap.id) ∧
        (∀ L L' L'' (f : L ⟶ L') (g : L' ⟶ L'') r j j'',
          θ L L'' (f ≫ g) r j j'' = ∑ᶠ j', θ L' L'' g r j' j'' ∘ₗ θ L L' f r j j') ∧
        ∀ (L L' : Link) (S : CollaredCobordism L L') (P : Presentation (τ L) (τ L') S.toHom),
          IsMovieHomologyMap (isSquareZero _ _ _) (isSquareZero _ _ _) P.cobordism.toLinkCobordism
            (eulerCharacteristic S.carrier) (θ L L' S.toHom)) ∧
    (∀ (X : SphereLink → DrawnDiagram) (σ : ∀ L, SphereIsotopy L (X L).link.toSphereLink),
      (∀ (L L' : SphereLink) (f : SphereIsotopy L L'),
        ∃ T', IsSpherePresentation (σ L) (σ L') f T') ∧
      ∃! Kh : ∀ L L' : SphereLink, SphereIsotopy L L' →
          ((X L).disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶ (X L').disorientedKh),
        (∀ L L' (f f' : SphereIsotopy L L'), f.IsIsotopic f' → Kh L L' f = Kh L L' f') ∧
        (∀ L, Kh L L (.refl L) = 𝟙 _) ∧
        (∀ L L' L'' (f : SphereIsotopy L L') (g : SphereIsotopy L' L''),
          Kh L L'' (f.trans g) = Kh L L' f ≫ Kh L' L'' g) ∧
        (∀ L L' (f : SphereIsotopy L L'), IsIso (Kh L L' f) ∧
          IsHomogeneousClass (Kh L L' f) 0) ∧
        ∀ L L' f T' Φ, IsSpherePresentation (σ L) (σ L') f T' → IsMovieClass T' Φ →
          Kh L L' f = Φ) ∧
    (∀ X : DrawnDiagram,
      ({p : ℤ × ℤ | Nontrivial (KhHomology GaussianInt gaussianUnitI X.diagram p.1 p.2)}).Finite ∧
      khEulerChar GaussianInt gaussianUnitI X.diagram = X.diagram.unnormalizedJones) ∧
    ∃ e : ∀ (X : DrawnDiagram) r j,
        KhHomology GaussianInt gaussianUnitI X.diagram r j ≃ₗ[GaussianInt]
          khovanovHomology GaussianInt X.diagram r j,
      ∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link), S.IsTrack →
        ∀ (J : S.Representation) θ', J.IsHomologyMap GaussianInt X.drawing Y.drawing θ' →
        ∀ T θ, S.IsIsotopicRelBoundary T →
          IsMovieHomologyMap (isSquareZero _ _ _) (isSquareZero _ _ _) T
              (eulerCharacteristic S.carrier) θ →
            ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r j x,
              θ' r j (e X r j x) =
                (ε : GaussianInt) • e Y r (j + eulerCharacteristic S.carrier) (θ r j _ x) := by
  let hsq : ∀ X : DrawnDiagram, IsSquareZero GaussianInt gaussianUnitI X.diagram :=
    fun X => isSquareZero GaussianInt gaussianUnitI X.diagram
  have hmap := exists_isDisorientedMovieMap_eulerCharacteristic hsq hexist
  have hmap' := fun X Y T J => (hmap X Y T J).imp fun _ h => h.1
  have hiso : ∀ X Y T T' Φ Φ', IsMovieClass (hX := hsq X) (hY := hsq Y) T Φ → IsMovieClass T' Φ' →
      T.IsIsotopicRelBoundary T' → Φ = Φ' := fun X Y T T' Φ Φ' hΦ hΦ' hT =>
    eq_of_isIsotopicRelBoundary_of_normalised _ κ hstep multipliesAtColumns_windingCycle
      (normalised_eq_windingCycle fun _ _ W _ => W.hasMorseGenerators) hΦ hΦ' hT
  have hdeg : ∀ X Y T Φ, IsMovieClass (hX := hsq X) (hY := hsq Y) T Φ →
      IsHomogeneousClass Φ (eulerCharacteristic T.carrier) := fun X Y T Φ hΦ => by
    obtain ⟨J, -, -, -⟩ := id hΦ
    obtain ⟨ψ, hψ, hd⟩ := hmap X Y T J
    exact ⟨ψ, hd, hiso X Y T T Φ _ hΦ ⟨J, ψ, hψ, rfl⟩ (IsIsotopicRelBoundary.refl T)⟩
  obtain ⟨cls, hF⟩ := exists_isMovieFunctor hmap' hdeg hiso
  exact ⟨hmap', fun X Y T Φ hΦ => ⟨hdeg X Y T Φ hΦ, fun T' Φ' => hiso X Y T T' Φ Φ' hΦ⟩,
    fun X τ hτ => ⟨fun L L' f => IsMovieFunctor.exists_presentation (hτ L) (hτ L') f,
      (hF.existsUnique_linkFunctor hmap' X τ hτ).elim fun Kh ⟨h₁, h₂, h₃, h₄⟩ huniq =>
        ⟨Kh, ⟨h₁, h₂, h₃, fun L L' S => ⟨by
          obtain ⟨P⟩ := IsMovieFunctor.exists_presentation (hτ L) (hτ L') S.toHom
          obtain ⟨φ, hφ⟩ := hmap' _ _ _ P.movie
          rw [eulerCharacteristic_eq_of_presentation P,
            h₃ L L' _ P _ ⟨P.movie, φ, hφ, rfl⟩]
          exact hdeg _ _ _ _ ⟨P.movie, φ, hφ, rfl⟩, h₄ L L' S⟩⟩,
        fun Kh' h => huniq Kh' ⟨h.1, h.2.1, h.2.2.1, fun L L' S => (h.2.2.2 L L' S).2⟩⟩,
      existsUnique_linkHomologyFunctor
        (fun X => hasHomogeneousEdges_of_formalComparison (κ X) hG) hmap hiso X τ hτ⟩,
    fun X σ => hF.existsUnique_sphereFunctor
      ((hF.swingsAgree multipliesAtColumns_windingCycle hstep hmap').forgetsRotationLoops hF)
      hmap' X σ, hjones, hcompare hsq⟩

end Canon.ClarkMorrisonWalker
