/-
The Khovanov spectra made with the left pair, from covers of the cube flow category.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.TurnOver
import Canon.Lemmas.StatementNotions.ResolutionFlow.Spectrum

/-!
# The Khovanov spectra made with the left pair

The Khovanov flow category of Lipshitz and Sarkar depends on the ladybug matching, for which there
are two choices. The framed realisations of the flow category that is made with the left pair are
the Khovanov spectra made with the left pair.

* `StatementNotions.exists_isFlowSpectrumLeft_iff_cover`: this statement, with all conditions on the
  flow category written out.
-/

open CategoryTheory Topology KhovanovB Finset

namespace StatementNotions

variable {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ} {C : Type} [Category.{0} C]
  [∀ x y : C, TopologicalSpace (x ⟶ y)]

/-- A Khovanov generator of a diagram, as one of the diagram turned over. -/
def turnOverState (D : Diagram.PD) : EnhancedState D ≃ EnhancedState D.turnOver where
  toFun := EnhancedState.turnOver
  invFun x := ⟨x.state, (turnOverLabel D x.state).symm x.label⟩
  left_inv x := congrArg (EnhancedState.mk x.state) ((turnOverLabel D _).symm_apply_apply _)
  right_inv x := congrArg (EnhancedState.mk (D := D.turnOver) x.state)
    ((turnOverLabel D _).apply_symm_apply _)

/-- The Khovanov generators of an oriented diagram, as those of the diagram turned over. -/
def turnOverGenerator (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ) :
    KhovanovGenerator D o J ≃ KhovanovGenerator D.turnOver o.turnOver J :=
  (turnOverState D).subtypeEquiv fun x => by
    have h := x.qDegree_turnOver
    simp only [Diagram.PD.turnOver_sign]
    rw [← h]
    rfl

/-- A category that covers the cube flow category is a Khovanov flow category of the diagram turned
over if the Khovanov differential gives its morphisms over the edges of the cube, and the ladybug
matching made with the left pair the intervals over the faces. -/
theorem IsCubicalFlowCategory.isKhovanovFlowCategory_turnOver
    {P : C ⥤ CubeFlowCategory.{0} D.numCrossings} {e : C ≃ KhovanovGenerator D o J}
    (h : IsCubicalFlowCategory P) (hvertex : ∀ x, (P.obj x).vertex = ⟨(e x).1.state⟩)
    (hedges : ∀ (x y : C) c, (e y).1.state c = false →
      (e x).1.state = Function.update (e y).1.state c true →
        Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ differentialCoeff D (e x).1 (e y).1 ≠ 0))
    (hsquares : ∀ s a b, IsLadybug D s a b → ∀ (x z z' y : C) l l' (f : x ⟶ z) (g : z ⟶ y)
      (f' : x ⟶ z') (g' : z' ⟶ y),
      (e x).1.state = Function.update (Function.update s a true) b true →
        (e z).1 = ⟨Function.update s a true, l⟩ → (e z').1 = ⟨Function.update s b true, l'⟩ →
          (e y).1.state = s → connectedComponent (f ≫ g) = connectedComponent (f' ≫ g') →
            ∀ Z Z', LadybugMatchedLeft D s a b Z Z' → l Z = l' Z') :
    IsKhovanovFlowCategory D.turnOver o.turnOver J P (e.trans (turnOverGenerator D o J)) := by
  refine IsCubicalFlowCategory.isKhovanovFlowCategory h hvertex (fun x y c hc hx => ?_)
    fun s a b hab x z z' y l l' f g f' g' hx hz hz' hy h Z Z' hZ => ?_
  · obtain ⟨h₁, h₂⟩ := hedges x y c hc hx
    refine ⟨h₁, h₂.trans ?_⟩
    rw [← differentialCoeff_turnOver]
    rfl
  · obtain ⟨W, rfl⟩ := (D.turnOverCircle _).surjective Z
    obtain ⟨W', rfl⟩ := (D.turnOverCircle _).surjective Z'
    have key := hsquares s a b ((isLadybug_turnOver_iff D s a b).1 hab) x z z' y _ _ f g f' g' hx
      ((turnOverState D).eq_symm_apply.2 hz) ((turnOverState D).eq_symm_apply.2 hz') hy h W W'
      ((ladybugMatched_turnOver_iff D s a b W W').1 hZ)
    rwa [turnOverLabel_symm_apply, turnOverLabel_symm_apply] at key

/-- **The Khovanov spectra made with the left pair from a cover of the cube flow category.** Let `C`
be a topological category over the cube flow category as in
`StatementNotions.exists_isFlowSpectrum_iff_cover`, but with the left pair in the ladybug matching:
over a two-dimensional face, the composites through `z` and through `z'` are the two ends of an
interval only if `z` and `z'` have equal labels on every two circles that the left pair matches.

Then the framed realisations of `C`, desuspended once for every negative crossing, are the Khovanov
spectra made with the left pair, up to stable equivalence. -/
theorem exists_isFlowSpectrumLeft_iff_cover [∀ x y : C, CompactSpace (x ⟶ y)]
    (P : C ⥤ CubeFlowCategory.{0} D.numCrossings)
    (e : C ≃ {x : EnhancedState D // x.qDegree + (univ.filter fun c => D.sign o c = 1).card -
      2 * (univ.filter fun c => D.sign o c = -1).card ∈ J})
    (hvertex : ∀ x, (P.obj x).vertex = ⟨(e x).1.state⟩)
    (hid : ∀ (x y : C) (f : x ⟶ y), P.obj x = P.obj y →
      (⟨y, f⟩ : Σ y : C, x ⟶ y) = ⟨x, 𝟙 x⟩)
    (hcomp : ∀ x y z : C, Continuous fun f : (x ⟶ y) × (y ⟶ z) => f.1 ≫ f.2)
    (hcover : ∀ x y : C, IsCoveringMap fun f : x ⟶ y => P.map f)
    (hfaces : ∀ (x y : C) (f : x ⟶ y) w (g : P.obj x ⟶ w) (h : w ⟶ P.obj y), g ≫ h = P.map f →
      ∃! p : Σ z : C, (x ⟶ z) × (z ⟶ y), P.obj p.1 = w ∧ p.2.1 ≫ p.2.2 = f)
    (hedges : ∀ (x y : C) c, (e y).1.state c = false →
      (e x).1.state = Function.update (e y).1.state c true →
        Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ differentialCoeff D (e x).1 (e y).1 ≠ 0))
    (hsquares : ∀ s a b, IsLadybug D s a b → ∀ (x z z' y : C) l l' (f : x ⟶ z) (g : z ⟶ y)
      (f' : x ⟶ z') (g' : z' ⟶ y),
      (e x).1.state = Function.update (Function.update s a true) b true →
        (e z).1 = ⟨Function.update s a true, l⟩ → (e z').1 = ⟨Function.update s b true, l'⟩ →
          (e y).1.state = s → connectedComponent (f ≫ g) = connectedComponent (f' ≫ g') →
            ∀ Z Z', LadybugMatchedLeft D s a b Z Z' → l Z = l' Z')
    (X : FormalSuspension.{0}) : (∃ Y, IsFlowSpectrumLeft D o J Y ∧ X.StablyEquivalent Y) ↔
      ∃ Y, IsCoverRealization P Y ∧
        X.StablyEquivalent (Y.suspend (-(univ.filter fun c => D.sign o c = -1).card)) := by
  have h : IsCubicalFlowCategory P :=
    ⟨.of_equiv _ e.symm, inferInstance, hcomp, hid _ _, hcover, fun f => hfaces _ _ f _⟩
  simpa only [isFlowSpectrumLeft_iff_turnOver, Diagram.PD.turnOver_sign] using
    (h.isKhovanovFlowCategory_turnOver hvertex hedges hsquares).exists_isFlowSpectrum_iff X

end StatementNotions
