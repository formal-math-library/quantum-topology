/-
Products of covariantly constant sections on spheres without marked points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Spheres.Sections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Dimension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Rank
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Injective

/-!
# Products of sections on spheres without marked points

On spheres without marked points the product of two sections is read at the curves with further
points alone: no curve is without them, and the sections form a line.

## Main results

* `FarTopology.ConformalBlocks.finrank_sectionSpace_sphere_empty`: a line on the unmarked sphere.
* `FarTopology.ConformalBlocks.exists_not_isSectionProduct_zero`: two unmarked spheres.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT Function Module
open scoped TensorProduct Manifold

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- **On the sphere without marked points the sections form a line.** -/
theorem finrank_sectionSpace_sphere_empty
    {P : Finset (ClosedOrientedManifold.sphere 2).carrier} (hP : P = ∅)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → LevelLabel hN K) :
    finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 1 := by
  subst hP
  obtain ⟨m, ⟨c⟩⟩ := exists_pointedCurve (markedSphere ∅ r)
  have := connectedSpace_markedSphere c
  obtain ⟨n, x, hx, hcov⟩ := exists_embedding_meeting_components (markedSphere ∅ r).surface
    (Set.finite_range c.point)
  obtain ⟨y⟩ : Nonempty (markedSphere ∅ r).surface.carrier :=
    inferInstanceAs (Nonempty c.complexStructure.Curve)
  obtain ⟨k, -⟩ := hcov y
  let x₁ : Fin 1 ↪ (markedSphere ∅ r).surface.carrier :=
    ⟨fun _ => x k, Function.injective_of_subsingleton _⟩
  obtain ⟨d, hd, -, hdim⟩ := exists_pointedCurve_finrank_vacua_eq hN c x₁ (fun _ => hx k)
    (fun z => ⟨0, (PreconnectedSpace.connectedComponent_eq_univ
      (X := c.complexStructure.Curve) z).symm ▸ Set.mem_univ _⟩)
    (labelWeight (Labeled.mk (markedSphere ∅ r) l))
  have := connectedSpace_markedSphere d
  let : Unique (PointIndex (markedSphere ∅ r) 1) :=
    { default := Sum.inr 0
      uniq := fun
        | Sum.inl z => absurd z.2 (Finset.notMem_empty _)
        | Sum.inr i => congrArg Sum.inr (Subsingleton.elim i 0) }
  refine ((finrank_flatSections hN _ c).trans hdim.symm).trans ?_
  suffices key : ∀ w, finrank ℂ (vacua (K := K) hN d w) = 1 from key _
  intro w
  rw [vacua_eq_slVacua hN d w]
  let := Classical.decEq (PointIndex (markedSphere ∅ r) 1)
  obtain ⟨e, -⟩ := exists_slVacua_equiv_of_unique hN
    (d.complexStructure.holomorphicOneForms_eq_bot_of_isOfType (isOfType_markedSphere d))
    d.insertion (pointWeight hN w) rfl
  rw [e.finrank_eq, finrank_self]

/-- **Without marked points a product is read at curves with further points**: two unmarked
spheres have no pointed curve without further points, and sections whose product is not the zero
section of their union. -/
theorem exists_not_isSectionProduct_zero (N : ℕ) (hN : 2 ≤ N) (K : ℕ) :
    ∃ (X : Labeled (LevelLabel hN K)) (Φ Φ' : sectionSpace X),
      IsEmpty (PointedCurve X.toMarkedSurface 0) ∧ ¬ IsSectionProduct Φ Φ' 0 := by
  let r : ∀ x : (∅ : Finset (ClosedOrientedManifold.sphere 2).carrier), Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)) :=
    fun x => absurd x.2 (Finset.notMem_empty _)
  let X : Labeled (LevelLabel hN K) :=
    Labeled.mk (markedSphere ∅ r) fun x => absurd x.2 (Finset.notMem_empty _)
  have h1 : finrank ℂ (sectionSpace X) = 1 := finrank_sectionSpace_sphere_empty rfl r _
  have : Nontrivial (sectionSpace X) := Module.nontrivial_of_finrank_eq_succ h1
  obtain ⟨Φ, hΦ⟩ := exists_ne (0 : sectionSpace X)
  refine ⟨X, Φ, Φ, ⟨fun c => ?_⟩, fun h => ?_⟩
  · have := connectedSpace_markedSphere c
    obtain ⟨y⟩ : Nonempty (markedSphere ∅ r).surface.carrier :=
      ⟨sphereNorth⟩
    obtain ⟨i, -⟩ := c.exists_point_mem y
    rcases i with p | k
    · exact absurd p.2 (Finset.notMem_empty _)
    · exact k.elim0
  · have h0 : Φ ⊗ₜ[ℂ] Φ = 0 := labeledProduct_injective X X
      ((isSectionProduct_iff.1 h).trans (map_zero _).symm)
    obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ Φ).1 hΦ)
    have e := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f f) h0
    simp [hf] at e

end FarTopology.ConformalBlocks

end
