/-
Realisations of the flow category of a diagram and of its spatial refinements.
-/
import Canon.Lemmas.Burnside.RealizationIndependent
import Canon.Lemmas.StatementNotions.KhovanovFlow.Cubical
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.BasePoint
import Canon.Lemmas.StatementNotions.KhovanovFlow.Neat
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Equivalence

/-!
# Realisations of the flow category of a diagram and of its spatial refinements

A diagram on the cube in the Burnside category has two realisations: the space of its flow category,
with a framing that is isotopic to a cubical one, and the homotopy colimit of a spatial refinement.
They are stably equivalent.  A family of framings leads from the given one back to the framing
pulled back from the cube, after its coordinates have been added as new ones; the new coordinates
give the little boxes of a spatial refinement.

## Main results

* `StatementNotions.KhovanovFlow.stablyEquivalent_of_family`: the equivalence for a family of
  framings.
* `StatementNotions.IsFlowRealization.stablyEquivalent_realization`: the two realisations are stably
  equivalent.
* `StatementNotions.IsFlowRealization.cofibred_pt`: the base point of the first one is cofibred.
-/

universe v u

open CategoryTheory Burnside Topology
open Topology.FormalSuspension

namespace StatementNotions

namespace KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- The dimension of the little boxes is the sum of the numbers of coordinates. -/
theorem sphereDimension_eq (hb : b ≤ N) :
    sphereDimension b d e = b + ∑ i, d i + ∑ i, e i := by
  have h : Fintype.card {i : Fin N // (i : ℕ) < b} = b := by
    rw [Fintype.card_subtype]
    simp [Fin.card_filter_val_lt, hb]
  rw [sphereDimension, Fintype.card_sum, Fintype.card_sum, h, Fintype.card_sigma,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (add_assoc _ _ _).symm

/-- Any two spatial refinements have stably equivalent realisations. -/
theorem realization_stablyEquivalent {k k' : ℕ} (R : SpatialRefinement F k)
    (R' : SpatialRefinement F k') : R.realization.StablyEquivalent R'.realization := by
  obtain ⟨S, hS⟩ := R.exists_realization_stablyEquivalent_of_le
    (le_max_left k (max k' (n + 1)))
  obtain ⟨S', hS'⟩ := R'.exists_realization_stablyEquivalent_of_le
    ((le_max_left k' (n + 1)).trans (le_max_right k (max k' (n + 1))))
  exact hS.symm.trans ((S.realization_stablyEquivalent S'
    ((le_max_right k' (n + 1)).trans (le_max_right k (max k' (n + 1))))).trans hS')

/-- Different morphisms between objects of the same two levels have different points if the tubes
around them are embedded. -/
theorem immersion_injective {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    {g : C → ℕ} {I : FlowFraming C g d} (T : I.Thickening) (x y x' y' : C) (f : x ⟶ y)
    (f' : x' ⟶ y') (hx : g x = g x') (hy : g y = g y') (hxy : g y < g x)
    (h : I.immersion f = I.immersion f') : (⟨x, y, f⟩ : Σ x y : C, x ⟶ y) = ⟨x', y', f'⟩ :=
  (T.tube_injective f f' 0 0 hx hy hxy (fun k => by simpa using T.radius_pos.le)
    (fun k => by simpa using T.radius_pos.le) (by simpa [FlowFraming.tube] using h)).1

/-- **The space of a perturbed framing** is stably equivalent to the realisations of the spatial
refinements. -/
theorem stablyEquivalent_of_family {J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d}
    (hb : b ≤ N) (hJ : IsTransverseFamily fun _ => J) (T₀ : J.Thickening)
    {H : unitInterval → FlowFraming (FlowCategory F) (FlowCategory.level b) d} (hH : IsTubular H)
    (h0 : H 0 = J.pullback F) {I : FlowFraming (FlowCategory F) (FlowCategory.level b) d}
    (h1 : H 1 = I) (T : I.Thickening) {k : ℕ} (R : SpatialRefinement F k) :
    StablyEquivalent ⟨T.realization, -(b + ∑ i, d i : ℤ)⟩ R.realization := by
  subst h1
  have h₀ := exists_thickening_extend hH (fun _ _ f => FlowCategory.level_eq_add_card f)
    (immersion_injective T) T
  have h₁ := (hJ.isTubular fun _ _ f =>
    FlowCategory.level_eq_add_card f).eventually_exists_thickening
      (fun _ _ f => FlowCategory.level_eq_add_card f) fun _ => immersion_injective T₀
  obtain ⟨s, h₀, h₁⟩ := (h₀.and h₁).exists
  obtain ⟨r, ⟨T₁, hr, hb', h₀⟩, h₁⟩ := (h₀.and h₁).exists
  obtain ⟨T', hr', hb''⟩ := h₁ 0
  have key : ∀ (I : FlowFraming (FlowCategory F) (FlowCategory.level b) d), I = J.pullback F →
      ∀ T₁ : (I.extend (coordinateShift (H 1))).Thickening, T₁.radius = s → T₁.bound = r →
        ∃ R : SpatialRefinement F (sphereDimension b d fun i => d i + 1), ∀ m : ℤ,
          StablyEquivalent ⟨T₁.realization, m⟩
            ⟨HomotopyCoherentDiagram.Hocolim (CubePlus.extend R.diagram), m⟩ := by
    rintro _ rfl T₁ h h'
    exact exists_stablyEquivalent_hocolim T₁ T' (hr'.trans h.symm) (hb''.trans h'.symm) hJ
  obtain ⟨R₁, hR₁⟩ := key _ h0 T₁ hr hb'
  have h₃ := h₀ (-(sphereDimension b d fun i => d i + 1 : ℕ) : ℤ)
  have h₄ : (-(sphereDimension b d fun i => d i + 1 : ℕ) : ℤ) + ∑ i, ((d i + 1 : ℕ) : ℤ) =
      -(b + ∑ i, d i : ℤ) := by
    rw [sphereDimension_eq hb]
    push_cast
    ring
  rw [h₄] at h₃
  exact h₃.symm.trans ((hR₁ _).trans (realization_stablyEquivalent R₁ R))

end KhovanovFlow

namespace IsFlowRealization

open KhovanovFlow

variable {n : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {X : Topology.FormalSuspension.{u}}

/-- **A realisation of the flow category of a diagram** is stably equivalent to the realisations of
the spatial refinements of the diagram. -/
theorem stablyEquivalent_realization (h : IsFlowRealization F X) {k : ℕ}
    (R : SpatialRefinement F k) : X.StablyEquivalent R.realization := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, r₀, ι, φ, s, r, hN, h₀, hT₀, ⟨h, -⟩, h0, hT, rfl⟩ := h
  obtain ⟨T₀, rfl, rfl⟩ := (h₀.isThickening_iff hN 0).1 hT₀
  obtain ⟨T, rfl, rfl⟩ := (h.isThickening_iff hN 1).1 hT
  -- the framings from the pull-back to the cubical one, and on to the end of the isotopy
  obtain ⟨H, hH, hH0, hH1⟩ := exists_isTubular_pullback T₀ (I := h.framing hN 0) h0.2
  obtain ⟨H', hH', hH0', hH1'⟩ := hH.exists_trans
    ((h.isTransverseFamily hN).isTubular fun _ _ f => FlowCategory.level_eq_add_card f) hH1
  exact stablyEquivalent_of_family ((Nat.le_add_right b n).trans hN) (h₀.isTransverseFamily hN) T₀
    hH' (hH0'.trans hH0) hH1' T R

/-- The base point of a realisation of the flow category of a diagram is cofibred. -/
theorem cofibred_pt (h : IsFlowRealization F X) : Cofibred ({X.space.pt} : Set X.space.right) := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, r₀, ι, φ, s, r, hN, h₀, hT₀, h, h0, hT, rfl⟩ := h
  obtain ⟨T, rfl, rfl⟩ := (h.isThickening_iff hN 1).1 hT
  exact cofibred_pt_realization T

end IsFlowRealization

end StatementNotions
