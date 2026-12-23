/-
Framed realisations of covers of the cube flow category, up to equivalence.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Congr
import Canon.Lemmas.StatementNotions.KhovanovFlow.CoverFraming.Smooth
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Refinement

/-!
# Framed realisations of covers of the cube flow category, up to equivalence

Isomorphic covers of the cube flow category have homeomorphic framed realisations.  The framed
realisations of the flow category of a diagram on the cube are stably equivalent to the realisations
of `StatementNotions.IsFlowRealization`.

## Main results

* `StatementNotions.IsCoverRealization.comp`: the framed realisations of isomorphic covers.
* `StatementNotions.IsFlowRealization.stablyEquivalent_of_isCoverRealization`: the two notions of a
  realisation of the flow category of a diagram agree up to stable equivalence.
-/

universe w v v' u

open CategoryTheory Burnside

namespace StatementNotions

open FlowCategory KhovanovFlow

section Comap

variable {n N b : ℕ} {d : Fin N → ℕ} {C C' : Type u} [Category.{v} C] [Category.{v'} C']
  [∀ x y : C, TopologicalSpace (x ⟶ y)] [∀ x y : C', TopologicalSpace (x ⟶ y)]
  {P : C' ⥤ CubeFlowCategory.{w} n} {G : C ⥤ C'}

/-- An isomorphism of covers carries over smooth families of framed neat immersions. -/
theorem IsSmoothFraming.comap {H : unitInterval → FlowFraming C' (fun x => (P.obj x).level b) d}
    (h : IsSmoothFraming P b H) (hG : Function.Bijective G.obj)
    (hG' : ∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f) :
    IsSmoothFraming (G ⋙ P) b fun t => (H t).comap hG hG' := by
  intro t x y f
  obtain ⟨U, v, w, hU, hf, hv, hw, he, hn⟩ := h t (G.map f)
  have hc : Continuous fun q : unitInterval × (x ⟶ y) => (q.1, G.map q.2) :=
    continuous_fst.prodMk ((hG' x y).continuous.comp continuous_snd)
  have he' := (hc.continuousAt (x := (t, f))).eventually he
  exact ⟨U, v, w, hU, hf, hv, hw, he', hn⟩

/-- **Isomorphic covers of the cube flow category have the same framed realisations**, up to stable
equivalence: the spaces are homeomorphic. -/
theorem IsCoverRealization.comp {X : Topology.FormalSuspension.{u}} (h : IsCoverRealization P X)
    (G : C ⥤ C') (hG : Function.Bijective G.obj)
    (hG' : ∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f) :
    ∃ Y, IsCoverRealization (G ⋙ P) Y ∧ Y.StablyEquivalent X := by
  obtain ⟨N, b, d, J, H, T, hJ, hJ', hH, h0, rfl⟩ := h
  obtain ⟨φ⟩ := T.nonempty_comap_iso hG hG'
  exact ⟨_, ⟨N, b, d, J, _, T.comap hG hG', hJ, hJ', hH.comap hG hG', fun _ _ f => h0 (G.map f),
    rfl⟩, Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
        (TopCat.homeoOfIso ((Under.forget _).mapIso φ))
        (ConcreteCategory.congr_hom (Under.w φ.hom) PUnit.unit))⟩

end Comap

variable {n : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {X Y : Topology.FormalSuspension.{u}}

/-- **A framed realisation of the flow category of a diagram**, as a cover of the cube flow
category, is stably equivalent to the realisations of the spatial refinements of the diagram. -/
theorem IsCoverRealization.stablyEquivalent_realization (h : IsCoverRealization (toCube F) X)
    {k : ℕ} (R : SpatialRefinement F k) : X.StablyEquivalent R.realization := by
  obtain ⟨N, b, d, J, H, T, ⟨T₀⟩, hJ, hH, h0, rfl⟩ := h
  have hN : b + n ≤ N := by
    simpa [FlowCategory.level, Cube.weight] using J.level_le (mk ⟨fun _ => true⟩ PUnit.unit)
  exact stablyEquivalent_of_family ((Nat.le_add_right b n).trans hN)
    (hJ.isFramedFamily_id.isTransverseFamily hN) T₀
    ((hH.isFramedFamily.isTransverseFamily hN).isTubular fun _ _ f => level_eq_add_card f)
    (FlowFraming.eq_of_forall (fun _ _ f => (h0 f).1) fun _ _ f => (h0 f).2) rfl T R

/-- **The framed realisations in the sense of Lipshitz and Sarkar are the realisations of the flow
category of a diagram**, up to stable equivalence. -/
theorem IsFlowRealization.stablyEquivalent_of_isCoverRealization (h : IsFlowRealization F X)
    (h' : IsCoverRealization (toCube F) Y) : X.StablyEquivalent Y := by
  obtain ⟨R⟩ := nonempty_spatialRefinement (chainLengthLE_cube n) F _ le_rfl
  exact (h.stablyEquivalent_realization R).trans (h'.stablyEquivalent_realization R).symm

end StatementNotions
