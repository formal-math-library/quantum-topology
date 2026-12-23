/-
Reversed orientations and the product with the half line.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations

/-!
# Reversing orientations before or after a product

* `OrientedStratified.Stratification.isOrientedIsoAt_rev_prodHalf`: the product of a stratified
  manifold with the half line `[0, ∞)` has its orientations reversed exactly when the manifold has.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Manifold

noncomputable section

universe u

namespace MaximalAtlas

variable {j : ℕ} {K : Set ℝ} {X : Type*} [TopologicalSpace X]
  {G : StructureGroupoid (SignedModel (univ : Set (Fin j → ℝ)))} [ClosedUnderRestriction G]
  {G' : StructureGroupoid (SignedModel (lastIn j K))} [ClosedUnderRestriction G']

/-- The signs of the charts may be changed before or after taking the product with `K`. -/
theorem isIsoAt_push_prod (a : MaximalAtlas G X) (σ : ℤˣ)
    (hG : ∀ τ ∈ G, (mulSign σ).toOpenPartialHomeomorph.symm ≫ₕ
      (τ ≫ₕ (mulSign σ).toOpenPartialHomeomorph) ∈ G)
    (hG' : ∀ τ ∈ G', (mulSign σ).toOpenPartialHomeomorph.symm ≫ₕ
      (τ ≫ₕ (mulSign σ).toOpenPartialHomeomorph) ∈ G')
    (h : ∀ τ ∈ G, liftPartial K τ ∈ G') (p : X × K) :
    ((a.push _ rfl hG).prod K h).IsIsoAt ((a.prod K h).push _ rfl hG') id p := by
  obtain ⟨e, he, hx⟩ := a.exists_mem_source p.1
  exact ⟨_, prodChart_mem_prod _ h (trans_mem_push _ _ rfl hG he), _,
    trans_mem_push _ _ rfl hG' (prodChart_mem_prod _ h he), ⟨⟨⟨hx, trivial⟩, trivial⟩, trivial⟩,
    fun y hy => ⟨⟨⟨hy.1.1.1, trivial⟩, trivial⟩, trivial⟩, fun y _ => rfl⟩

end MaximalAtlas

namespace OrientedStratified.Stratification

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-- All orientations may be reversed before or after taking the product with the half line. -/
theorem isOrientedIsoAt_rev_prodHalf (S : Stratification fullSpace n X)
    (p : X × (Ici 0 : Set ℝ)) : S.rev.prodHalf.IsOrientedIsoAt S.prodHalf.rev id p := by
  refine ⟨MaximalAtlas.isIsoAt_push_prod (K := Ici 0) (G := degreeGroupoid univ)
    (G' := degreeGroupoid (lastIn n (Ici 0))) S.orientation (-1) rev_mem_degreeGroupoid
    rev_mem_degreeGroupoid (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) p,
    Eventually.of_forall fun _ _ => Iff.rfl,
    fun j hx => ⟨id, Eventually.of_forall fun _ => rfl, ?_⟩⟩
  cases j with
  | zero => exact absurd hx.1 id
  | succ j =>
    have h := (prodStratumHomeomorph S.skeleton (Ici 0) j).isLocalHomeomorph
    exact ((MaximalAtlas.isIsoAt_comap _ _ h _).push _ rfl rev_mem_smoothGroupoid).of_comp_left
      ((MaximalAtlas.isIsoAt_comap _ _ h _).comp (MaximalAtlas.isIsoAt_push_prod (K := Ici 0)
        (G := smoothGroupoid univ) (G' := smoothGroupoid (lastIn j (Ici 0))) (S.strataAtlas j) (-1)
        rev_mem_smoothGroupoid rev_mem_smoothGroupoid
        (fun _ => liftPartial_mem_smoothGroupoid (Ici 0)) _)) continuousAt_id

end OrientedStratified.Stratification

end
