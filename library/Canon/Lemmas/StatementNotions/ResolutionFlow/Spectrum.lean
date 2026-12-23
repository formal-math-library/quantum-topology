/-
The Khovanov spectra are made from resolution moduli spaces.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.CoverFraming.Equivalence
import Canon.Lemmas.StatementNotions.KhovanovFlow.CoverFraming.Exists
import Canon.Lemmas.StatementNotions.KhovanovFlow.OfFunctor
import Canon.Lemmas.StatementNotions.KhovanovFlow.Spectrum
import Canon.Lemmas.StatementNotions.ResolutionFlow.Khovanov
import Canon.Lemmas.StatementNotions.ResolutionFlow.ModuliCategory

/-!
# The Khovanov spectra are made from resolution moduli spaces

Lipshitz and Sarkar build the Khovanov flow category of a link diagram from resolution moduli
spaces, frame it as a cover of the cube flow category, and make the Khovanov spectrum from it. The
library takes the flow category of a Khovanov functor to the Burnside category. The two categories
are isomorphic over the cube flow category, and they have the same spectra.

## Main results

* `StatementNotions.exists_isFlowSpectrum_iff_moduli`: this comparison.
* `StatementNotions.exists_isFlowSpectrum_iff_cover`: the spectra from any Khovanov flow category,
  with the conditions on it written out.
-/

open CategoryTheory Topology KhovanovB Finset

namespace StatementNotions

variable {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ} {C C' : Type} [Category.{0} C]
  [∀ x y : C, TopologicalSpace (x ⟶ y)] [Category.{0} C'] [∀ x y : C', TopologicalSpace (x ⟶ y)]
  {P : C ⥤ CubeFlowCategory.{0} D.numCrossings} {P' : C' ⥤ CubeFlowCategory.{0} D.numCrossings}
  {e : C ≃ KhovanovGenerator D o J} {e' : C' ≃ KhovanovGenerator D o J}

/-- Two Khovanov flow categories of one diagram are isomorphic over the cube flow category. -/
theorem IsKhovanovFlowCategory.exists_bijective (h : IsKhovanovFlowCategory D o J P e)
    (h' : IsKhovanovFlowCategory D o J P' e') : ∃ G : C ⥤ C', Function.Bijective G.obj ∧
      (∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f) ∧ G ⋙ P' = P := by
  obtain ⟨G, hG, hG', hP⟩ := exists_khovanovFlow_iso D.isPlanar h h'
  exact ⟨G, (e'.comp_bijective _).1 ((funext hG : e' ∘ G.obj = e) ▸ e.bijective), hG', hP⟩

/-- The framed realisations of two Khovanov flow categories of one diagram are stably equivalent. -/
theorem IsKhovanovFlowCategory.exists_isCoverRealization (h : IsKhovanovFlowCategory D o J P e)
    (h' : IsKhovanovFlowCategory D o J P' e') {X : FormalSuspension.{0}}
    (hX : IsCoverRealization P' X) : ∃ Y, IsCoverRealization P Y ∧ Y.StablyEquivalent X := by
  obtain ⟨G, hG, hG', rfl⟩ := h.exists_bijective h'
  exact hX.comp G hG hG'

/-- The Khovanov spectra are the framed realisations of any Khovanov flow category, up to stable
equivalence. -/
theorem IsKhovanovFlowCategory.exists_isFlowSpectrum_iff (h : IsKhovanovFlowCategory D o J P e)
    (X : FormalSuspension.{0}) : (∃ Y, IsFlowSpectrum D o J Y ∧ X.StablyEquivalent Y) ↔
      ∃ Y, IsCoverRealization P Y ∧
        X.StablyEquivalent (Y.suspend (-(univ.filter fun c => D.sign o c = -1).card)) := by
  constructor
  · rintro ⟨_, ⟨F, Y, hF, hY, rfl⟩, hX⟩
    obtain ⟨e, h'⟩ := exists_isKhovanovFlowCategory_toCube hF
    obtain ⟨Z, hZ⟩ := exists_isCoverRealization_toCube F
    obtain ⟨Z', hZ', hZZ'⟩ := h.exists_isCoverRealization h' hZ
    exact ⟨Z', hZ', hX.trans
      (((hY.stablyEquivalent_of_isCoverRealization hZ).trans hZZ'.symm).suspend _)⟩
  · rintro ⟨Y, hY, hX⟩
    obtain ⟨F, hF⟩ := exists_isBurnsideFunctor D o J
    obtain ⟨e, h'⟩ := exists_isKhovanovFlowCategory_toCube hF
    obtain ⟨Z, hZ, hYZ⟩ := h'.exists_isCoverRealization h hY
    obtain ⟨X', hX'⟩ := KhovanovFlow.exists_isFlowRealization F
    exact ⟨_, ⟨F, X', hF, hX', rfl⟩, hX.trans
      ((hYZ.symm.trans (hX'.stablyEquivalent_of_isCoverRealization hZ).symm).suspend _)⟩

/-- A category that covers the cube flow category is a Khovanov flow category if the Khovanov
differential gives its morphisms over the edges of the cube, and the ladybug matching the intervals
over the faces. -/
theorem IsCubicalFlowCategory.isKhovanovFlowCategory (h : IsCubicalFlowCategory P)
    (hvertex : ∀ x, (P.obj x).vertex = ⟨(e x).1.state⟩)
    (hedges : ∀ (x y : C) c, (e y).1.state c = false →
      (e x).1.state = Function.update (e y).1.state c true →
        Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ differentialCoeff D (e x).1 (e y).1 ≠ 0))
    (hsquares : ∀ s a b, IsLadybug D s a b → ∀ (x z z' y : C) l l' (f : x ⟶ z) (g : z ⟶ y)
      (f' : x ⟶ z') (g' : z' ⟶ y),
      (e x).1.state = Function.update (Function.update s a true) b true →
        (e z).1 = ⟨Function.update s a true, l⟩ → (e z').1 = ⟨Function.update s b true, l'⟩ →
          (e y).1.state = s → connectedComponent (f ≫ g) = connectedComponent (f' ≫ g') →
            ∀ Z Z', LadybugMatched D s a b Z Z' → l Z = l' Z') :
    IsKhovanovFlowCategory D o J P e := by
  refine ⟨h, hvertex, hedges _ _ _,
    fun {s a b} hab ha hb {w l l' x z z' y} hx hz hz' hy f g f' g' h => ?_⟩
  have edge {x y : C} {c : D.Crossing} (hc : (e y).1.state c = false)
      (hx : (e x).1.state = Function.update (e y).1.state c true) (f : x ⟶ y) :=
    (hedges x y c hc hx).2.1 ⟨f⟩
  have h₁ := edge (c := a) (by rw [hy]; exact ha) (by rw [hz, hy]) g
  have h₂ := edge (c := b) (by rw [hy]; exact hb) (by rw [hz', hy]) g'
  have h₃ := edge (c := b) (by rw [hz]; exact (Function.update_of_ne hab.symm _ _).trans hb)
    (by rw [hx, hz]) f
  have h₄ := edge (c := a) (by rw [hz']; exact (Function.update_of_ne hab _ _).trans ha)
    (by rw [hx, hz', Function.update_comm hab]) f'
  rw [hz, hy] at h₁
  rw [hz', hy] at h₂
  rw [hz] at h₃
  rw [hz'] at h₄
  exact ⟨hab, ⟨h₁, h₃⟩, ⟨h₂, h₄⟩, fun hl =>
    hsquares s a b hl x z z' y l l' f g f' g' hx hz hz' (by rw [hy]) h⟩

/-- **The Khovanov spectra are those that Lipshitz and Sarkar make from resolution moduli spaces.**
Let `M` be resolution moduli spaces for the diagram, and let `C_K` be the flow category that is made
of them. The flow category of every Khovanov functor is isomorphic to `C_K` over the cube flow
category. A formal suspension is stably equivalent to a Khovanov spectrum if and only if it is
stably equivalent to a framed realisation of `C_K`, desuspended once for every negative crossing. -/
theorem exists_isFlowSpectrum_iff_moduli {M : ResolutionSpaces D} (hM : M.IsModuli) :
    (∀ F, IsBurnsideFunctor D o J F → ∃ G : FlowCategory F ⥤ M.FlowCategory o J,
      Function.Bijective G.obj ∧ (∀ x y, IsHomeomorph fun f : x ⟶ y => G.map f) ∧
        G ⋙ M.toCubeFunctor o J = FlowCategory.toCube F) ∧
      ∀ X : FormalSuspension.{0}, (∃ Y, IsFlowSpectrum D o J Y ∧ X.StablyEquivalent Y) ↔
        ∃ Y, IsCoverRealization (M.toCubeFunctor o J) Y ∧
          X.StablyEquivalent (Y.suspend (-(univ.filter fun c => D.sign o c = -1).card)) := by
  have h := hM.isKhovanovFlowCategory (o := o) (J := J)
  refine ⟨fun F hF => ?_, h.exists_isFlowSpectrum_iff⟩
  obtain ⟨e, h'⟩ := exists_isKhovanovFlowCategory_toCube hF
  exact h'.exists_bijective h

/-- **The Khovanov spectra from a cover of the cube flow category**, with all conditions of Lipshitz
and Sarkar written out. Let `C` be a topological category over the cube flow category, whose objects
are the Khovanov generators, each over its vertex. Its spaces of morphisms cover permutohedra, and
their faces consist of composites. Over an edge of the cube there is one morphism from `x` to `y` if
`x` occurs in the Khovanov differential of `y`, and none otherwise. Over a two-dimensional face, the
composites through `z` and through `z'` are the two ends of an interval only if `z` and `z'` have
equal labels on every two circles that the ladybug matching matches.

Then the framed realisations of `C`, desuspended once for every negative crossing, are the Khovanov
spectra, up to stable equivalence. -/
theorem exists_isFlowSpectrum_iff_cover [∀ x y : C, CompactSpace (x ⟶ y)]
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
            ∀ Z Z', LadybugMatched D s a b Z Z' → l Z = l' Z')
    (X : FormalSuspension.{0}) : (∃ Y, IsFlowSpectrum D o J Y ∧ X.StablyEquivalent Y) ↔
      ∃ Y, IsCoverRealization P Y ∧
        X.StablyEquivalent (Y.suspend (-(univ.filter fun c => D.sign o c = -1).card)) := by
  have h : IsCubicalFlowCategory P :=
    ⟨.of_equiv _ e.symm, inferInstance, hcomp, hid _ _, hcover, fun f => hfaces _ _ f _⟩
  exact (h.isKhovanovFlowCategory hvertex hedges hsquares).exists_isFlowSpectrum_iff X

end StatementNotions
