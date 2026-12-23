import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.StableValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Assembly
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieComparison

/-!
# Disoriented maps as lifts of normalised classes

Let comparisons of disoriented complexes with formal brackets make the disoriented map of every
step of a movie, up to homotopy, the lift of the normalised class of a formal one. Then the same
holds of movies; so movies of isotopic cobordisms have one class, where normalised values multiply
at columns and window neighbours have equal ones. A
lift up to a unit is such a lift where that unit times the value is one.

## Main definitions

* `Canon.ClarkMorrisonWalker.FormalComparison.liftClass`: the disoriented class of a class of
  formal maps.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.quotient_map_eq_liftClass_normalised`;
* `Canon.ClarkMorrisonWalker.eq_of_isIsotopicRelBoundary_of_normalised`.
-/

noncomputable section

namespace Canon

open CategoryTheory LinkHomology BarNatan
open VirtualTangleDiagram (ofLinkDiagram gaussianBracket normalised)

attribute [local instance] Mat_.linear

namespace ClarkMorrisonWalker

variable {ω : GaussianIntˣ}
  {G : UndottedCob GaussianInt 0 ⥤ UndottedDisorientedCob GaussianInt ω} [G.Additive]

namespace FormalComparison

variable {D D' D'' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hD'' : (ofLinkDiagram D'').IsPlanar}
  {h : IsSquareZero GaussianInt ω D} {h' : IsSquareZero GaussianInt ω D'}
  {h'' : IsSquareZero GaussianInt ω D''}
  (κ : FormalComparison G hD) (κ' : FormalComparison G hD') (κ'' : FormalComparison G hD'')

/-- The comparison up to homotopy. -/
def classIso (h : IsSquareZero GaussianInt ω D) :
    ((mapMatrices G).mapHomotopyCategory _).obj ((ofLinkDiagram D).gaussianBracket hD) ≅
      (HomotopyCategory.quotient _ _).obj (disorientedComplex D h) :=
  (HomotopyCategory.quotient _ _).mapIso (κ.complexIso h)

/-- The disoriented class of a class of formal maps. -/
def liftClass (n : (ofLinkDiagram D).gaussianBracket hD ⟶ (ofLinkDiagram D').gaussianBracket hD') :
    (HomotopyCategory.quotient _ _).obj (disorientedComplex D h) ⟶
      (HomotopyCategory.quotient _ _).obj (disorientedComplex D' h') :=
  (κ.classIso h).inv ≫ ((mapMatrices G).mapHomotopyCategory _).map n ≫ (κ'.classIso h').hom

/-- The class of a lift is the lift of the class. -/
theorem liftClass_quotient_map
    (φ : (ofLinkDiagram D).bracket GaussianInt hD ⟶ (ofLinkDiagram D').bracket GaussianInt hD') :
    κ.liftClass κ' (h := h) (h' := h') ((HomotopyCategory.quotient _ _).map φ) =
      (HomotopyCategory.quotient _ _).map (κ.lift κ' φ) := by
  rw [lift, Functor.map_comp, Functor.map_comp]
  rfl

theorem liftClass_id :
    κ.liftClass κ (h := h) (h' := h) (𝟙 ((ofLinkDiagram D).gaussianBracket hD)) = 𝟙 _ := by
  simp [liftClass]

theorem liftClass_comp
    (m : (ofLinkDiagram D).gaussianBracket hD ⟶ (ofLinkDiagram D').gaussianBracket hD')
    (n : (ofLinkDiagram D').gaussianBracket hD' ⟶ (ofLinkDiagram D'').gaussianBracket hD'') :
    κ.liftClass κ' (h := h) (h' := h') m ≫ κ'.liftClass κ'' (h' := h'') n =
      κ.liftClass κ'' (m ≫ n) := by
  simp [liftClass]

/-- A multiple of a formal map lifts to the lift with that scalar after it. -/
theorem lift_smul [G.Linear GaussianInt] (c : GaussianInt)
    (φ : (ofLinkDiagram D).bracket GaussianInt hD ⟶ (ofLinkDiagram D').bracket GaussianInt hD') :
    κ.lift κ' (h := h) (h' := h') (c • φ) = κ.lift κ' φ ≫ scalarMap h' c :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B B' =>
    (κ.lift_f_apply κ' (c • φ) r B B').trans ((κ.entry_smul κ' c _).trans
      ((congrArg (c • ·) (κ.lift_f_apply κ' φ r B B').symm).trans
        (f_comp_scalarMap _ c r B B').symm))

/-- **A lift up to a unit is the lift of the normalised class** where the unit times the value is
one. -/
theorem quotient_map_eq_liftClass_normalised [G.Linear GaussianInt] {e : Fin 0 → Bool}
    {a : ColourCycle ((ofLinkDiagram D).bracket ℤ hD) e}
    {a' : ColourCycle ((ofLinkDiagram D').bracket ℤ hD') e}
    {ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} {u : GaussianIntˣ}
    (hu : (u : GaussianInt) * colourPairing a a' ψ = 1)
    (H : Homotopy φ (κ.lift κ' (VirtualTangleDiagram.changeRingHom (Int.castRingHom GaussianInt) ψ)
      ≫ scalarMap h' (u : GaussianInt))) :
    (HomotopyCategory.quotient _ _).map φ = κ.liftClass κ' (normalised a a' ψ) := by
  have hv : colourPairing a a' ψ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) := by
    rw [← one_mul (colourPairing a a' ψ), ← Units.inv_mul u, mul_assoc, hu, mul_one]
  rw [normalised, hv, Ring.inverse_unit, inv_inv, VirtualTangleDiagram.gaussianClass,
    ← Functor.map_smul, liftClass_quotient_map, lift_smul]
  exact HomotopyCategory.eq_of_homotopy _ _ H

end FormalComparison

end ClarkMorrisonWalker

open ClarkMorrisonWalker LinkCobordism

variable {ω : GaussianIntˣ}
  {G : UndottedCob GaussianInt 0 ⥤ UndottedDisorientedCob GaussianInt ω} [G.Additive]
  (col : DrawnColouring)
  (κ : ∀ X : DrawnDiagram, FormalComparison G X.drawing.isPlanar_ofLinkDiagram)
  (hstep : ∀ (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt ω X.diagram)
    (hY : IsSquareZero GaussianInt ω Y.diagram) (step : MovieStep X.diagram Y.diagram),
    step.IsMovieStep → ∀ φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY,
      step.IsDisorientedStepMap φ → ∃ n, IsNormalisedStep col X Y step n ∧
        (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n)

include hstep in
/-- A disoriented movie map is the lift of the composite of normalised classes of its steps. -/
theorem LinkHomology.Movie.exists_isMovieValue_liftClass {L₀ L₁ : Link}
    {T : LinkCobordism L₀ L₁} {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L}
    {V' : D'.Drawing L'} (J : Movie T a V b V') (hsub : Set.Icc a b ⊆ Set.Icc 0 1)
    {h : IsSquareZero GaussianInt ω D}
    {h' : IsSquareZero GaussianInt ω D'} {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : J.IsDisorientedMovieMap GaussianInt ω h h' φ) :
    ∃ n, (normalisedTheory col).IsMovieValue T (IsNormalisedStep col) J n ∧
      (HomotopyCategory.quotient _ _).map φ = (κ ⟨L, D, V⟩).liftClass (κ ⟨L', D', V'⟩) n := by
  induction J with
  | nil =>
    simp only [IsDisorientedMovieMap] at hφ
    subst hφ
    exact ⟨𝟙 _, by simp only [ColumnTheory.IsMovieValue],
      (CategoryTheory.Functor.map_id _ _).trans (FormalComparison.liftClass_id _).symm⟩
  | @cons _ _ _ _ _ _ _ _ _ W W' init step lt hs hsw ih =>
    have hle := init.le
    simp only [IsDisorientedMovieMap] at hφ
    obtain ⟨hE, ψ, χ, hψ, hχ, rfl⟩ := hφ
    obtain ⟨m, hm, hmψ⟩ := ih (fun t ht => hsub ⟨ht.1, ht.2.trans lt.le⟩) hψ
    obtain ⟨n, hn, hnχ⟩ := hstep ⟨_, _, W⟩ ⟨_, _, W'⟩ hE h' step
      ⟨_, _, T, _, _, lt, fun t ht => hsub ⟨hle.trans ht.1, ht.2⟩, hsw.isSliceAt_left, hs, hsw⟩
      χ hχ
    refine ⟨m ≫ n, ?_, ?_⟩
    · simp only [ColumnTheory.IsMovieValue]
      exact ⟨m, n, hm, hn, rfl⟩
    · rw [Functor.map_comp, hmψ, hnχ]
      exact FormalComparison.liftClass_comp _ _ _ m n

namespace ClarkMorrisonWalker

include hstep in
/-- **Movies of isotopic cobordisms have one class**, where values multiply at columns and window
neighbours have equal normalised values. -/
theorem eq_of_isIsotopicRelBoundary_of_normalised (hcol : MultipliesAtColumns col)
    (hwindow : ∀ ⦃X Y : DrawnDiagram⦄ (W W' : LinkCobordism X.link Y.link), W.IsFine → W'.IsFine →
      WindowStep W W' → ∀ n n', (normalisedTheory col).HasValue W 0 X 1 Y n →
        (normalisedTheory col).HasValue W' 0 X 1 Y n' → n = n')
    {X Y : DrawnDiagram} {hX : IsSquareZero GaussianInt ω X.diagram}
    {hY : IsSquareZero GaussianInt ω Y.diagram} {T T' : LinkCobordism X.link Y.link}
    {Φ Φ' : X.disorientedKh hX ⟶ Y.disorientedKh hY} (hΦ : IsMovieClass T Φ)
    (hΦ' : IsMovieClass T' Φ') (hT : T.IsIsotopicRelBoundary T') : Φ = Φ' := by
  obtain ⟨J, φ, hφ, rfl⟩ := hΦ
  obtain ⟨J', φ', hφ', rfl⟩ := hΦ'
  obtain ⟨n, hn, e⟩ := J.exists_isMovieValue_liftClass col κ hstep subset_rfl hφ
  obtain ⟨n', hn', e'⟩ := J'.exists_isMovieValue_liftClass col κ hstep subset_rfl hφ'
  obtain rfl := isMovieValue_normalisedTheory_eq hcol hwindow hT hn hn'
  exact e.trans e'.symm

end ClarkMorrisonWalker

end Canon

end
