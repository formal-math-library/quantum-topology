import Canon.AlgebraicTopology.Spectrum.SModule.Basic

/-!
# The symmetry of `S ∧ S` and the unit map

For a smash product structure whose sphere is an S-module, the unit map `λ : S ∧ S → S` absorbs
the symmetry of `S ∧ S`.

* `CoordinateFree.LSmashStructure.assoc_comp_map_unitMap`: the triangle
  `(1 ∧ λ_P) ∘ α = (λ_M ∘ τ) ∧ 1` on `(M ∧ S) ∧ P`.
* `CoordinateFree.LSmashStructure.braid_comp_unitMap_sphere`: `λ_S ∘ τ = λ_S` on `S ∧ S`.
-/

universe u v

open CategoryTheory

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} (L : LSmashStructure 𝕃)

namespace LSmashStructure

/-- The triangle: on `(M ∧ S) ∧ P` the map `(1 ∧ λ_P) ∘ α` is `(λ_M ∘ τ) ∧ 1`. -/
theorem assoc_comp_map_unitMap (M P : 𝕃.Algebra) :
    (L.assoc M L.sphere P).hom ≫ (L.smash.obj M).map (L.unitMap.app P) =
      (L.smash.map ((L.braid M L.sphere).hom ≫ L.unitMap.app M)).app P := by
  have h1 := L.braid_naturality_right M (L.unitMap.app P)
  have h2 := L.unitMap_assoc P M
  have h3 := L.hexagon M L.sphere P
  have h4 := L.unitMap.naturality (L.braid M P).hom
  have h5 := L.unitMap_assoc M P
  simp only [Functor.id_obj, Functor.id_map] at h1 h4
  rw [← cancel_mono (L.braid M P).hom, Category.assoc, h1, ← h2, ← Category.assoc,
    ← Category.assoc, Category.assoc _ _ (L.assoc L.sphere P M).hom, h3, Category.assoc,
    Category.assoc, h4, ← Category.assoc (L.assoc L.sphere M P).hom, h5, ← Category.assoc,
    ← NatTrans.comp_app, ← Functor.map_comp]

/-- The unit map of `S ∧ S` is `1 ∧ λ_S`, when the sphere is an S-module. -/
theorem unitMap_smash_sphere (hS : L.IsSModule L.sphere) :
    L.unitMap.app ((L.smash.obj L.sphere).obj L.sphere) =
      (L.smash.obj L.sphere).map (L.unitMap.app L.sphere) := by
  have : IsIso (L.unitMap.app L.sphere) := hS
  have h := L.unitMap.naturality (L.unitMap.app L.sphere)
  simp only [Functor.id_obj, Functor.id_map] at h
  exact ((cancel_mono (L.unitMap.app L.sphere)).1 h).symm

/-- When the sphere is an S-module, the unit map `λ : S ∧ S → S` absorbs the symmetry of
`S ∧ S`. -/
theorem braid_comp_unitMap_sphere (hS : L.IsSModule L.sphere) :
    (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere := by
  have : IsIso (L.unitMap.app L.sphere) := hS
  have hSS : IsIso (L.unitMap.app ((L.smash.obj L.sphere).obj L.sphere)) := by
    rw [L.unitMap_smash_sphere hS]
    infer_instance
  -- `(λ_S ∘ τ) ∧ 1 = λ_S ∧ 1` on `(S ∧ S) ∧ S`
  have key : (L.smash.map ((L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere)).app
      L.sphere = (L.smash.map (L.unitMap.app L.sphere)).app L.sphere := by
    rw [← L.assoc_comp_map_unitMap, ← L.unitMap_assoc, L.unitMap_smash_sphere hS]
  -- `λ ∘ τ : M ∧ S → M` is natural in `M`
  have nat : ∀ f : (L.smash.obj L.sphere).obj L.sphere ⟶ L.sphere,
      (L.smash.map f).app L.sphere ≫ (L.braid L.sphere L.sphere).hom ≫
          L.unitMap.app L.sphere =
        ((L.braid ((L.smash.obj L.sphere).obj L.sphere) L.sphere).hom ≫
          L.unitMap.app ((L.smash.obj L.sphere).obj L.sphere)) ≫ f := by
    intro f
    have h1 := L.braid_naturality_left f L.sphere
    have h2 := L.unitMap.naturality f
    simp only [Functor.id_obj, Functor.id_map] at h2
    rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  have e := nat ((L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere)
  rw [key, nat] at e
  exact ((cancel_epi _).1 e).symm

end LSmashStructure

end CoordinateFree
