import Canon.Lemmas.Port.Manifold.Hierarchy.Induction
import Canon.Lemmas.Port.Manifold.Hierarchy.SurfaceCut
import Canon.Lemmas.Port.Manifold.Hierarchy.SurfaceStep
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible

/-!
# The surface cut of a stage

A stage with a map to the circle that has no lift on its edge is cut along the bounded surface of
the map: discs retreat into the cut side and covers exhausted by balls pass back from it.

## Main results

* `Port.Chartwise.IsStage.hasSurfaceCut_of_circleMap`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Port.Chartwise

/-- Discs retreat from a set into a π₁-injective subset of it. -/
theorem discsRetreat_of_isPi1Injective {N : Type*} [TopologicalSpace N] {X Y : Set N}
    {G : Set X} (hY : Y = Subtype.val '' G) (hinj : IsPi1Injective G) : DiscsRetreat X Y := by
  subst hY
  let e : G ≃ₜ ↥(Subtype.val '' G) := IsEmbedding.subtypeVal.homeomorphImage G
  let k : C(↥(Subtype.val '' G), G) := e.symm
  let i : C(G, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine DiscsRetreat.of_injective (i.comp k) (fun y => congrArg Subtype.val (e.apply_symm_apply y))
    fun y => ?_
  have hk : Injective (FundamentalGroup.map k y) :=
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.symm.toHomotopyEquiv
      ).fullyFaithfulFunctor.map_bijective _ _).1
  intro a b hab
  refine hk (hinj (k y) ?_)
  induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction b using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact hab

/-- A set is π₁-injective when in each of its components a loop that dies in the space dies. -/
theorem isPi1Injective_of_homotopic_refl {M : Type*} [TopologicalSpace M] {G : Set M}
    (h : ∀ (y : M) (a : connectedComponentIn G y) (γ : Path a a),
      (γ.map continuous_subtype_val).Homotopic (Path.refl (a : M)) → γ.Homotopic (Path.refl a)) :
    IsPi1Injective G := fun x => by
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  let a : connectedComponentIn G (x : M) := ⟨x, mem_connectedComponentIn x.2⟩
  have hmem : ∀ t, (p t : M) ∈ connectedComponentIn G (x : M) := fun t =>
    (isPreconnected_range (continuous_subtype_val.comp p.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val p.source⟩ (range_subset_iff.2 fun s => (p s).2) (mem_range_self t)
  let q : Path a a :=
    { toFun := fun t => ⟨p t, hmem t⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val p.source :)
      target' := Subtype.ext (congrArg Subtype.val p.target :) }
  exact Path.Homotopic.Quotient.eq.2 (((h _ a q (Path.Homotopic.Quotient.exact hγ)).map
    ⟨inclusion (connectedComponentIn_subset G (x : M)), continuous_inclusion _⟩).pathCast rfl rfl)

end Port.Chartwise
