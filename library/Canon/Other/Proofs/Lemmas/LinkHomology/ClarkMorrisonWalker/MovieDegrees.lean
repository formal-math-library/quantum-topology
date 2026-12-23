import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieComparison

/-!
# Homogeneous maps of movies

Homogeneous maps of disoriented complexes compose, with degrees added. So a movie whose steps have
homogeneous maps, each of the degree of the step, has a homogeneous map of the degree of the movie,
which is the Euler characteristic of its cobordism.

## Main results

* `Canon.ClarkMorrisonWalker.IsHomogeneous.comp`;
* `Canon.LinkHomology.Movie.exists_isDisorientedMovieMap_isHomogeneous`;
* `Canon.ClarkMorrisonWalker.exists_isDisorientedMovieMap_eulerCharacteristic`.
-/

noncomputable section

namespace Canon

open CategoryTheory LinkHomology ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}

namespace ClarkMorrisonWalker

variable {D D' D'' : LinkDiagram} {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
  {h'' : IsSquareZero R ω D''}

/-- The identity is homogeneous of degree zero. -/
theorem IsHomogeneous.id : IsHomogeneous (𝟙 (disorientedComplex D h)) 0 := by
  classical
  intro r B B'
  by_cases e : B = B'
  · subst e
    rw [show HomologicalComplex.Hom.f (𝟙 (disorientedComplex D h)) r B B =
        𝟙 (⟨disorientedSmoothing D B.1, stateShift D B.1⟩ : UndottedDisorientedCob R ω) from
      Mat_.id_apply_self (bracketObj R ω D r) B]
    refine Submodule.subset_span ⟨DisorientedSurface.refl _, DisorientedSurface.isUndotted_refl _,
      ?_, Subtype.ext ((CategoryTheory.Quotient.functor _).map_id
        (Free.of R (disorientedSmoothing D B.1))).symm⟩
    rw [DisorientedSurface.eulerChar_refl]
    simp
  · rw [show HomologicalComplex.Hom.f (𝟙 (disorientedComplex D h)) r B B' = 0 from
      Mat_.id_apply_of_ne (bracketObj R ω D r) B B' e]
    exact Submodule.zero_mem _

/-- Homogeneous maps compose, with degrees added. -/
theorem IsHomogeneous.comp {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    {ψ : disorientedComplex D' h' ⟶ disorientedComplex D'' h''} {d e : ℤ}
    (hφ : IsHomogeneous φ d) (hψ : IsHomogeneous ψ e) : IsHomogeneous (φ ≫ ψ) (d + e) := by
  classical
  intro r B B''
  rw [HomologicalComplex.comp_f]
  erw [Mat_.comp_apply]
  refine Submodule.sum_mem _ fun (B' : StateLayer D' r) _ => ?_
  show _ ∈ UndottedDisorientedCob.ofEulerChar R ω
    (d + e + stateShift D B.1 - stateShift D'' B''.1) _ _
  rw [show d + e + stateShift D B.1 - stateShift D'' B''.1 =
    d + stateShift D B.1 - stateShift D' B'.1 + (e + stateShift D' B'.1 - stateShift D'' B''.1) by
      ring]
  exact comp_mem_ofEulerChar (hφ r B B') (hψ r B' B'')

end ClarkMorrisonWalker

namespace LinkHomology.Movie

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A movie has a homogeneous map of its degree, if every step of a movie has one of the degree of
the step. -/
theorem exists_isDisorientedMovieMap_isHomogeneous
    (hsq : ∀ X : DrawnDiagram, IsSquareZero R ω X.diagram)
    (hexist : ∀ (X Y : DrawnDiagram) (h : IsSquareZero R ω X.diagram)
      (h' : IsSquareZero R ω Y.diagram) (s : MovieStep X.diagram Y.diagram), s.IsMovieStep →
        ∃ χ, s.IsDisorientedStepMap (h := h) (h' := h') χ ∧ IsHomogeneous χ s.degree)
    {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    (J : Movie T a V b V') (hsub : Set.Icc a b ⊆ Set.Icc 0 1) (h : IsSquareZero R ω D)
    (h' : IsSquareZero R ω D') :
    ∃ φ, J.IsDisorientedMovieMap R ω h h' φ ∧ IsHomogeneous φ J.degree := by
  induction J with
  | nil => exact ⟨𝟙 _, by simp only [IsDisorientedMovieMap], by simpa only [degree] using
      IsHomogeneous.id⟩
  | @cons _ _ _ _ _ _ _ _ _ W V' init step lt hs hsw ih =>
    have hle := init.le
    obtain ⟨ψ, hψ, hψd⟩ :=
      ih (fun t ht => hsub ⟨ht.1, ht.2.trans lt.le⟩) (hsq ⟨_, _, W⟩)
    obtain ⟨χ, hχ, hχd⟩ := hexist ⟨_, _, W⟩ ⟨_, _, V'⟩ _ h' step
      ⟨_, _, T, _, _, lt, fun t ht => hsub ⟨hle.trans ht.1, ht.2⟩, hsw.isSliceAt_left, hs, hsw⟩
    refine ⟨ψ ≫ χ, ?_, ?_⟩
    · simp only [IsDisorientedMovieMap]
      exact ⟨_, ψ, χ, hψ, hχ, rfl⟩
    · simp only [degree]
      exact hψd.comp hχd

end LinkHomology.Movie

namespace ClarkMorrisonWalker

/-- Homogeneous maps of the steps give every movie of a cobordism a homogeneous map of degree the
Euler characteristic. -/
theorem exists_isDisorientedMovieMap_eulerCharacteristic
    (hsq : ∀ X : DrawnDiagram, IsSquareZero R ω X.diagram)
    (hexist : ∀ (X Y : DrawnDiagram) (h : IsSquareZero R ω X.diagram)
      (h' : IsSquareZero R ω Y.diagram) (s : MovieStep X.diagram Y.diagram), s.IsMovieStep →
        ∃ χ, s.IsDisorientedStepMap (h := h) (h' := h') χ ∧ IsHomogeneous χ s.degree)
    (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
    (J : Movie T 0 X.drawing 1 Y.drawing) :
    ∃ φ, J.IsDisorientedMovieMap R ω (hsq X) (hsq Y) φ ∧
      IsHomogeneous φ (eulerCharacteristic T.carrier) := by
  obtain ⟨φ, hφ, hd⟩ :=
    J.exists_isDisorientedMovieMap_isHomogeneous hsq hexist subset_rfl (hsq X) (hsq Y)
  have hχ : J.degree = eulerCharacteristic T.carrier :=
    (⟨T, LinkCobordism.IsIsotopicRelBoundary.refl T, X.diagram, Y.diagram, X.drawing, Y.drawing,
      J⟩ : T.Representation).degree_eq_eulerCharacteristic
  exact ⟨φ, hφ, hχ ▸ hd⟩

end ClarkMorrisonWalker

end Canon
