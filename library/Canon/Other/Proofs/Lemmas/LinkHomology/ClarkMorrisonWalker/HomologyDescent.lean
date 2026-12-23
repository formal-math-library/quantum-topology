import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Descent
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.InducedMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.StackEuler

/-!
# The homology functor of links

With drawn links chosen for all links by tracks, a presentation of a cobordism has its Euler
characteristic. If movies have homogeneous maps of that degree and isotopic movies equal classes,
exactly one functor of links gives on homology the induced maps of the movies of presentations.

## Main results

* `ClarkMorrisonWalker.eulerCharacteristic_eq_of_presentation`;
* `ClarkMorrisonWalker.existsUnique_linkHomologyFunctor`.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

open LinkHomology LinkCobordism

/-- A cobordism with a movie has the Euler characteristic of that movie's degree. -/
theorem hasEulerChar_of_movie {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {D D' : LinkDiagram}
    {V : D.Drawing L₀} {V' : D'.Drawing L₁} (J : Movie T 0 V 1 V') :
    HasEulerChar T.carrier J.degree := by
  have h := (J.hasEulerChar_below le_rfl T.hasEulerChar_below_zero).2 le_rfl
  rwa [below_one, zero_add] at h

variable {L L' : Link} {X Y : DrawnDiagram} {τ : CollaredCobordism L X.link}
  {τ' : CollaredCobordism L' Y.link}

/-- A presentation has the Euler characteristic of the cobordism that it presents. -/
theorem eulerCharacteristic_eq_of_presentation {S : CollaredCobordism L L'}
    (P : Presentation τ τ' S.toHom) :
    eulerCharacteristic S.carrier = eulerCharacteristic P.cobordism.carrier := by
  obtain ⟨U, hU, hinv, -⟩ := P.isTrack_target.exists_inverse
  have e : S.toHom = ((τ.stack P.cobordism).stack U).toHom := by
    show S.toHom = (τ.toHom ≫ P.cobordism.toHom) ≫ U.toHom
    rw [P.comp_eq, Category.assoc, hinv, Category.comp_id]
  obtain ⟨γ⟩ := hU.nonempty_sweep
  have h := IsIsotopicRelCollars.hasEulerChar (IsIsotopicRelCollars.symm (Quotient.exact e))
    (hasEulerChar_stack_of_sweep (τ.stack P.cobordism).isCollared U.isCollared γ
      (hasEulerChar_stack_of_movie τ.isCollared P.cobordism.isCollared P.movie
        P.isTrack_source.hasEulerChar))
  rw [h.eulerCharacteristic_eq, zero_add, (hasEulerChar_of_movie P.movie).eulerCharacteristic_eq]

variable {R : Type} [CommRing R] {ω : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R ω X.diagram}

/-- With chosen drawn links there is exactly one functor of links on homology that gives the maps
of movies of presentations, each of the Euler characteristic as degree. -/
theorem existsUnique_linkHomologyFunctor
    (hedge : ∀ X : DrawnDiagram, HasHomogeneousEdges R ω X.diagram)
    (hmap : ∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
      (J : Movie T 0 X.drawing 1 Y.drawing), ∃ φ,
        J.IsDisorientedMovieMap R ω (hsq X) (hsq Y) φ ∧
          IsHomogeneous φ (eulerCharacteristic T.carrier))
    (hiso : ∀ X Y T T' Φ Φ', IsMovieClass (hX := hsq X) (hY := hsq Y) T Φ → IsMovieClass T' Φ' →
      T.IsIsotopicRelBoundary T' → Φ = Φ')
    (X : Link → DrawnDiagram) (τ : ∀ L, CollaredCobordism L (X L).link)
    (hτ : ∀ L, (τ L).toLinkCobordism.IsTrack) :
    ∃! θ : ∀ L L' : Link, (L ⟶ L') → ∀ r j j',
        KhHomology R ω (X L).diagram r j →ₗ[R] KhHomology R ω (X L').diagram r j',
      (∀ L r j, θ L L (𝟙 L) r j j = LinearMap.id) ∧
      (∀ L L' L'' (f : L ⟶ L') (g : L' ⟶ L'') r j j'',
        θ L L'' (f ≫ g) r j j'' = ∑ᶠ j', θ L' L'' g r j' j'' ∘ₗ θ L L' f r j j') ∧
      ∀ (L L' : Link) (S : CollaredCobordism L L') (P : Presentation (τ L) (τ L') S.toHom),
        IsMovieHomologyMap (hsq (X L)) (hsq (X L')) P.cobordism.toLinkCobordism
          (eulerCharacteristic S.carrier) (θ L L' S.toHom) := by
  have hval : ∀ L L' (f : L ⟶ L'), ∃ (T : CollaredCobordism (X L).link (X L').link)
      (J : Movie T.toLinkCobordism 0 (X L).drawing 1 (X L').drawing) (φ : _) (θ : _),
      (τ L).toHom ≫ T.toHom = f ≫ (τ L').toHom ∧
        J.IsDisorientedMovieMap R ω (hsq (X L)) (hsq (X L')) φ ∧
          IsInducedMap φ (eulerCharacteristic T.carrier) θ := fun L L' f => by
    have := (hτ L).isIso_toHom
    obtain ⟨T₀, hT₀⟩ := Quotient.exists_rep (inv (τ L).toHom ≫ f ≫ (τ L').toHom)
    obtain ⟨T, hc, hT, ⟨J⟩⟩ :=
      exists_isotopic_collared_movie T₀.isCollared (X L).drawing (X L').drawing
    obtain ⟨φ, hφ, hd⟩ := hmap _ _ T J
    obtain ⟨θ, hθ⟩ := exists_isInducedMap hd
    refine ⟨⟨T, hc⟩, J, φ, θ, ?_, hφ, hθ⟩
    rw [show CollaredCobordism.toHom ⟨T, hc⟩ = T₀.toHom from (Quotient.sound hT).symm]
    show (τ L).toHom ≫ Quotient.mk _ T₀ = _
    rw [hT₀, IsIso.hom_inv_id_assoc]
  choose T J φ θ hT hφ hθ using hval
  have hrule : ∀ {L L'} (f : L ⟶ L') (P : Presentation (τ L) (τ L') f)
      {J' : Movie P.cobordism.toLinkCobordism 0 (X L).drawing 1 (X L').drawing} {φ' θ'},
      J'.IsDisorientedMovieMap R ω (hsq (X L)) (hsq (X L')) φ' →
      IsInducedMap φ' (eulerCharacteristic P.cobordism.carrier) θ' → θ L L' f = θ' := by
    intro L L' f P J' φ' θ' hφ' hθ'
    have := (hτ L).isIso_toHom
    have e : (T L L' f).toHom = P.cobordism.toHom :=
      (cancel_epi (τ L).toHom).1 ((hT L L' f).trans P.comp_eq.symm)
    have h : (T L L' f).toLinkCobordism.IsIsotopicRelBoundary P.cobordism.toLinkCobordism :=
      IsIsotopicRelCollars.isIsotopicRelBoundary (Quotient.exact e)
    have hd : eulerCharacteristic P.cobordism.carrier =
        eulerCharacteristic (T L L' f).carrier := by
      rw [(hasEulerChar_of_movie (J L L' f)).eulerCharacteristic_eq,
        (hasEulerChar_of_movie J').eulerCharacteristic_eq]
      exact DrawnDiagram.degree_eq_of_isIsotopicRelBoundary h (J L L' f) J'
    exact IsInducedMap.eq_of_homotopy (hedge _) (HomotopyCategory.homotopyOfEq _ _
      (hiso _ _ _ _ _ _ ⟨J L L' f, φ L L' f, hφ L L' f, rfl⟩ ⟨J', φ', hφ', rfl⟩ h))
        (hθ L L' f) (hd ▸ hθ')
  refine ⟨θ, ⟨fun L r j => ?_, fun L L' L'' f g r j j'' => ?_, fun L L' S P => ?_⟩,
    fun θ' hθ' => ?_⟩
  · obtain ⟨K, hK⟩ := Movie.exists_movie_product_disoriented (R := R) (ω := ω) (X L).drawing
    obtain ⟨ψ, hψ, hd⟩ := hmap _ _ _ K
    obtain ⟨θ₀, hθ₀⟩ := exists_isInducedMap hd
    rw [hrule (𝟙 L) ⟨hτ L, hτ L, CollaredCobordism.product (X L).link, K,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩ hψ hθ₀]
    rw [hK _ ψ hψ] at hθ₀
    have h0 : eulerCharacteristic (LinkCobordism.product (X L).link).carrier = 0 :=
      LinkCobordism.IsTrack.eulerCharacteristic_eq ⟨SphereIsotopy.refl _, fun _ hτ =>
        ⟨(X L).link, Equiv.refl _, LinkCobordism.isSliceAt_product _ hτ, fun _ _ => rfl⟩⟩
    exact IsInducedMap.apply_self_eq_id (h0 ▸ hθ₀) r j
  · obtain ⟨K, hK⟩ := Movie.exists_movie_stack_disoriented (T L L' f).isCollared
      (T L' L'' g).isCollared (J L L' f) (J L' L'' g) (hφ L L' f) (hφ L' L'' g)
    have hd : eulerCharacteristic ((T L L' f).stack (T L' L'' g)).carrier =
        eulerCharacteristic (T L L' f).carrier + eulerCharacteristic (T L' L'' g).carrier := by
      rw [(hasEulerChar_of_movie (J L L' f)).eulerCharacteristic_eq,
        (hasEulerChar_of_movie (J L' L'' g)).eulerCharacteristic_eq]
      exact (hasEulerChar_stack_of_movie (T L L' f).isCollared (T L' L'' g).isCollared (J L' L'' g)
        (hasEulerChar_of_movie (J L L' f))).eulerCharacteristic_eq
    refine congrFun (congrFun (congrFun (hrule (f ≫ g) ⟨hτ L, hτ L'', (T L L' f).stack (T L' L'' g),
      K, ?_⟩ hK (hd.symm ▸ (hθ L L' f).comp (hθ L' L'' g))) r) j) j''
    show (τ L).toHom ≫ (T L L' f).toHom ≫ (T L' L'' g).toHom = _
    rw [← Category.assoc, hT, Category.assoc, hT, Category.assoc]
  · obtain ⟨ψ, hψ, hd⟩ := hmap _ _ _ P.movie
    obtain ⟨θ₀, hθ₀⟩ := exists_isInducedMap hd
    rw [eulerCharacteristic_eq_of_presentation P, hrule S.toHom P hψ hθ₀]
    exact ⟨P.movie, ψ, hψ, hθ₀⟩
  · funext L L' f
    obtain ⟨S, rfl⟩ := Quotient.exists_rep f
    let P : Presentation (τ L) (τ L') S.toHom :=
      ⟨hτ L, hτ L', T L L' S.toHom, J L L' S.toHom, hT L L' S.toHom⟩
    obtain ⟨J', ψ, hψ, hi⟩ := hθ'.2.2 L L' S P
    rw [eulerCharacteristic_eq_of_presentation P] at hi
    exact (hrule S.toHom P hψ hi).symm

end Canon.ClarkMorrisonWalker
