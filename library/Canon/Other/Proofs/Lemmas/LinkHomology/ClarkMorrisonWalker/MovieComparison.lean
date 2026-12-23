import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepHomotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ScalarMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Presentation

/-!
# Movies under the comparison with formal brackets

A comparison of disoriented complexes with formal brackets lifts formal maps to disoriented ones,
compatibly with composition, homotopy, scalars and degrees. The maps of the steps that occur in
movies are, up to homotopy, units times such lifts.

The comparisons belong to drawn diagrams, not to codes: they turn the circles of one colour of the
drawing, and only steps that keep these colours correspond to formal ones.

## Main definitions

* `Canon.LinkHomology.MovieStep.IsMovieStep`: the step is swept out in some movie;
* `Canon.ClarkMorrisonWalker.FormalComparison.IsLiftUpToUnit`.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.lift_comp`;
* `Canon.ClarkMorrisonWalker.FormalComparison.isHomogeneous_lift_of_isHomogeneousMap`.
-/

noncomputable section

namespace Canon

open CategoryTheory LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive]

namespace FormalComparison

variable {D D' D'' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hD'' : (ofLinkDiagram D'').IsPlanar}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'} {h'' : IsSquareZero R ω D''}
  (κ : FormalComparison G hD) (κ' : FormalComparison G hD') (κ'' : FormalComparison G hD'')

/-- Lifts compose. -/
theorem lift_comp (φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD')
    (ψ : (ofLinkDiagram D').bracket R hD' ⟶ (ofLinkDiagram D'').bracket R hD'') :
    κ.lift κ' (h := h) (h' := h') φ ≫ κ'.lift κ'' (h' := h'') ψ = κ.lift κ'' (φ ≫ ψ) := by
  simp [lift]

/-- The identity lifts to the identity. -/
theorem lift_id : κ.lift κ (h := h) (h' := h) (𝟙 _) = 𝟙 _ := by
  simp [lift]

/-- Lifts of homotopic maps are homotopic. -/
def liftHomotopy {φ ψ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
    (H : Homotopy φ ψ) : Homotopy (κ.lift κ' (h := h) (h' := h') φ) (κ.lift κ' ψ) :=
  (((mapMatrices G).mapHomotopy H).compRight _).compLeft _

/-- Rescaling the target multiplies a lift. -/
theorem lift_scale (φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD')
    (v : Rˣ) :
    κ.lift (κ'.scale v) (h := h) (h' := h') φ = κ.lift κ' φ ≫ scalarMap h' (v : R) :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B B' =>
    (κ.lift_f_apply (κ'.scale v) φ r B B').trans ((κ.entry_scale κ' v _).trans
      ((congrArg ((v : R) • ·) (κ.lift_f_apply κ' φ r B B').symm).trans
        (f_comp_scalarMap _ (v : R) r B B').symm))

/-- A formal map of degree `d`, the shifts counted, lifts to a homogeneous map of degree `d`. -/
theorem isHomogeneous_lift_of_isHomogeneousMap
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (n : ℤ) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R n X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω n _ _)
    {φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'} {d : ℤ}
    (hφ : BarNatan.IsHomogeneousMap
      ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum + d) φ) :
    IsHomogeneous (κ.lift κ' (h := h) (h' := h') φ) d := by
  intro r B B'
  show _ ∈ UndottedDisorientedCob.ofEulerChar R ω (d + stateShift D B.1 - stateShift D' B'.1) _ _
  have key : ∀ E : LinkDiagram,
      (ofLinkDiagram E).signSum = (E.numCrossings : ℤ) - 2 * E.numNegative := fun E => by
    have hE : (ofLinkDiagram E).numPositive + (ofLinkDiagram E).numNegative =
        (ofLinkDiagram E).numCrossings := by
      simpa [VirtualTangleDiagram.numPositive, VirtualTangleDiagram.numNegative,
        Bool.not_eq_true] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (ofLinkDiagram E).numCrossings)))
          fun c => (ofLinkDiagram E).isPositive c = true
    have hn : (ofLinkDiagram E).numNegative = E.numNegative := rfl
    have hc : (ofLinkDiagram E).numCrossings = E.numCrossings := rfl
    rw [VirtualTangleDiagram.signSum]
    omega
  have hd : d + stateShift D B.1 - stateShift D' B'.1 =
      0 + ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum + d + 0) := by
    rw [key, key, stateShift_eq_card, stateShift_eq_card]
    linarith [B.2, B'.2]
  rw [lift_f_apply, hd]
  exact comp_mem_ofEulerChar (κ.inv_mem B.1)
    (comp_mem_ofEulerChar (hG _ _ _ _ (hφ r B B')) (κ'.hom_mem B'.1))

/-- `φ` is, up to homotopy, a unit times the lift of the formal map `φ₀`. -/
def IsLiftUpToUnit (φ₀ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD')
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') : Prop :=
  ∃ u : Rˣ, Nonempty (Homotopy φ (κ.lift κ' φ₀ ≫ scalarMap h' (u : R)))

variable {κ κ' κ''}

/-- The formal map may be replaced by a homotopic one. -/
theorem IsLiftUpToUnit.congr {φ₀ φ₁ : _}
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : κ.IsLiftUpToUnit κ' φ₀ φ) (H₀ : Homotopy φ₀ φ₁) : κ.IsLiftUpToUnit κ' φ₁ φ :=
  let ⟨u, ⟨H⟩⟩ := hφ
  ⟨u, ⟨H.trans ((κ.liftHomotopy κ' H₀).compRight _)⟩⟩

end FormalComparison

end ClarkMorrisonWalker

open ClarkMorrisonWalker

namespace LinkHomology

/-- The step is swept out by a cobordism between slices on the two drawings. -/
def MovieStep.IsMovieStep {X Y : DrawnDiagram} (s : MovieStep X.diagram Y.diagram) : Prop :=
  ∃ (L₀ L₁ : Link) (T : LinkCobordism L₀ L₁) (a b : ℝ), a < b ∧ Set.Icc a b ⊆ Set.Icc 0 1 ∧
    T.IsSliceAt a X.link ∧ T.IsSliceAt b Y.link ∧ s.IsSweptOut T a b X.drawing Y.drawing

namespace Movie

variable {R : Type} [CommRing R] {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- Two formal maps of one movie are homotopic. -/
theorem IsFormalMovieMap.nonempty_homotopy {D D' : LinkDiagram} {L L' : Link} {a b : ℝ}
    {V : D.Drawing L} {V' : D'.Drawing L'} {J : Movie T a V b V'}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar} {φ φ' : _}
    (hφ : J.IsFormalMovieMap R hD hD' φ) (hφ' : J.IsFormalMovieMap R hD hD' φ') :
    Nonempty (Homotopy φ φ') := by
  induction J with
  | nil =>
    simp only [IsFormalMovieMap] at hφ hφ'
    subst hφ hφ'
    exact ⟨Homotopy.refl _⟩
  | cons init step _ _ _ ih =>
    simp only [IsFormalMovieMap] at hφ hφ'
    obtain ⟨hE, ψ, χ, hψ, hχ, rfl⟩ := hφ
    obtain ⟨_, ψ', χ', hψ', hχ', rfl⟩ := hφ'
    obtain ⟨H⟩ := ih hψ hψ'
    obtain ⟨K⟩ := MovieStep.IsFormalStepMap.nonempty_homotopy hχ hχ'
    exact ⟨(H.compRight χ).trans (K.compLeft ψ')⟩

end Movie

end LinkHomology

end Canon
