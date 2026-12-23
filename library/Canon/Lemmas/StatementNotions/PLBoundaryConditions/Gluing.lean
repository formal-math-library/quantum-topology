/-
Boundary conditions of glued fields.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.Lemmas.StatementNotions.PLFields.Pieces
import Canon.StatementNotions.PLBoundaryConditions

/-!
# Boundary conditions of glued fields

Let a field on the union of two pieces be given, whose restrictions to the pieces have product
fields on the sides.  Then it has a product field on its side.

## Main results

* `PLBlob.SystemOfFields.bd_mem_boundaryConditions`.
-/

open Set CategoryTheory

namespace PLBlob.SystemOfFields

variable {n k l : ℕ} {S : SystemOfFields n} {X X' W : Manifold (k + 1)}

theorem RestrictsBd.restricts {Z : Manifold l} {f : Z → X} {x : S.Field X} {z : S.Field Z} :
    S.RestrictsBd f (S.bd x) z → S.Restricts f x z := by
  rintro ⟨g, rfl, hg⟩
  exact S.restricts_comp (S.restricts_bd x) hg

theorem restrictsBd_bd_iff {Z : Manifold l} {f : Z → X} (hf : IsPL f) {x : S.Field X}
    {z : S.Field Z} :
    S.RestrictsBd f (S.bd x) z ↔ (∀ y, f y ∈ range X.incl) ∧ S.Restricts f x z := by
  refine ⟨fun h => ⟨fun y => ?_, h.restricts⟩, fun ⟨h, hz⟩ => ?_⟩
  · obtain ⟨g, rfl, -⟩ := h
    exact ⟨g y, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := exists_incl_comp_eq hf h
    exact ⟨g, rfl, S.restricts_of_comp hg (S.restricts_bd x) hz⟩

/-- Fields with product boundary conditions on adjacent pieces form a field with such a boundary
condition. -/
theorem bd_mem_boundaryConditions {B B' Y : Manifold k} {J J' L : OneBall} (f : J ⟶ L)
    {h : J.carrier ⊆ L.carrier} {h' : J'.carrier ⊆ L.carrier} {N : Manifold (k - 1)} {s s'}
    (hL : PLTopology.IsCover (N := N) (Y.bdry.cylinderIncl h) (Y.bdry.cylinderIncl h') s s')
    (e : X.Homeo W) {i : X → W} {i' : X' → W}
    {β : B → X} {τ : Y → X} {σ : Y.bdry.cylinder J → X} {β' : B' → X'} {τ' : Y → X'}
    {σ' : Y.bdry.cylinder J' → X'} {ρ : Y.bdry.cylinder L → W}
    (hi : ρ ∘ Y.bdry.cylinderIncl h = i ∘ σ) (hi' : ρ ∘ Y.bdry.cylinderIncl h' = i' ∘ σ')
    (he : ρ ∘ Y.bdry.cylinderHomeo f = e ∘ σ) (hβ' : IsPL (i ∘ β)) (hτ' : IsPL (i' ∘ τ'))
    (hρ : IsPL ρ) (hβ : ∀ y, i (β y) ∈ range W.incl) (hτ : ∀ y, i' (τ' y) ∈ range W.incl)
    {b : S.Field B} {b' : S.Field B'} {a a' : S.Field Y}
    {d : S.Field Y.bdry} {x : S.Field X} {x' : S.Field X'} {w : S.Field W}
    (hx : S.Restricts i w x) (hx' : S.Restricts i' w x')
    (hc : S.bd x ∈ S.boundaryConditions J β τ σ b a d)
    (hc' : S.bd x' ∈ S.boundaryConditions J' β' τ' σ' b' a' d) :
    S.bd w ∈ S.boundaryConditions L (i ∘ β) (i' ∘ τ') ρ b a' d := by
  obtain ⟨-, -, z, hz, hvz⟩ := map_mem_boundaryConditions f e he hc
  rw [← S.bd_map, restrictsBd_bd_iff hρ] at hvz
  obtain ⟨hβx, -, z₁, hz₁, hz₁x⟩ := hc
  obtain ⟨-, hτx, z₂, hz₂, hz₂x⟩ := hc'
  refine ⟨(restrictsBd_bd_iff hβ').2 ⟨hβ, S.restricts_comp hx hβx.restricts⟩,
    (restrictsBd_bd_iff hτ').2 ⟨hτ, S.restricts_comp hx' hτx.restricts⟩, z, hz,
      (restrictsBd_bd_iff hρ).2 ⟨hvz.1, restricts_of_isCover hL
        (S.restricts_of_comp (Y.bdry.isPL_cylinderIncl h) hz hz₁)
        (S.restricts_of_comp (Y.bdry.isPL_cylinderIncl h') hz hz₂)
        (hi ▸ S.restricts_comp hx hz₁x.restricts) (hi' ▸ S.restricts_comp hx' hz₂x.restricts)⟩⟩

end PLBlob.SystemOfFields
