import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.WebsterWilliamson.Resolution.Charts
import Canon.Lemmas.WebsterWilliamson.Resolution.ProductFibres

/-!
# Maps of quotient stacks whose fibres are schemes of unimodular families

Let a map of quotient stacks be smooth and affine. Then the fibre product of the source with a
scheme over the target is a scheme over the source. If the fibres of the map are the schemes of
unimodular families, then the functor of the lisse-étale sites has product fibres.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsUniversal.scheme`: the fibre product with a scheme.
* `WebsterWilliamson.QuotientStack.Map.IsUniversal.toScheme`: its projection.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsUniversal.bijective_toScheme`: the universal property.
* `WebsterWilliamson.Resolution.hasProductFibres_lisseMap`
-/

open CategoryTheory FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale

variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]
  {P S : QuotientStack k} {φ : Map P S}

namespace QuotientStack.Map.IsUniversal

variable {q : LisseEtale S F} {B : Type} [CommRing B] [Algebra k B] [Algebra q.ring B]
  [IsScalarTower k q.ring B] [Algebra.FiniteType q.ring B] {x : P.Points B} {h : S.Group B}
  (hx : φ.IsUniversal q.point x h)

/-- The universal point over a scheme over the target is a scheme over the source. -/
def scheme : LisseEtale P F :=
  ⟨⟨.of k B, (IsScalarTower.toAlgHom k q.ring B).comp q.structureMap, x⟩,
    .comp (g := (IsScalarTower.toAlgHom k q.ring B).toRingHom)
      (RingHom.finiteType_algebraMap.2 inferInstance) q.finiteType, hx.isSmooth q.isSmooth⟩

variable (hφ : φ.IsSmooth)

/-- The projection from the fibre product with a scheme over the target. -/
def toScheme : (lisseMap F hφ).obj hx.scheme ⟶ q :=
  .mk (IsScalarTower.toAlgHom k q.ring B) rfl h hx.smul_onPoints

/-- The universal property of the fibre product with a scheme over the target. -/
theorem bijective_toScheme (p : LisseEtale P F) :
    Function.Bijective fun f : p ⟶ hx.scheme ↦ (lisseMap F hφ).map f ≫ hx.toScheme hφ := by
  refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
  · have := (hx.existsUnique _ p.point _
      ((lisseMap F hφ).map f ≫ hx.toScheme hφ).translation_smul).unique
      (y₁ := (f.algHom, f.translation)) (y₂ := (g.algHom, g.translation))
      ⟨rfl, f.translation_smul, rfl⟩
      ⟨congr(($h).algHom).symm, g.translation_smul, congr(($h).translation).symm⟩
    exact Hom.ext congr($this.1) congr($this.2)
  · obtain ⟨⟨s, c⟩, ⟨h₁, h₂, h₃⟩, -⟩ := hx.existsUnique g.algHom p.point g.translation
      g.translation_smul
    exact ⟨.mk (q := hx.scheme) s ((AlgHom.comp_assoc ..).symm.trans
      ((congrArg (·.comp q.structureMap) h₁).trans g.comp_structureMap)) c h₂, Hom.ext h₁ h₃⟩

end QuotientStack.Map.IsUniversal

namespace Resolution

/-- If the fibres of a smooth map are the schemes of unimodular families, then the functor of the
lisse-étale sites has product fibres. -/
theorem hasProductFibres_lisseMap (hφ : φ.IsSmooth) {n : Type} [Fintype n] [DecidableEq n] {M : ℕ}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (y : S.Points A),
      ∃ x : P.Points (UnimodularRing n M A), φ.IsUniversal y x 1) :
    HasProductFibres (lisseMap F hφ) (functions S F ⋙ unimodular n M) := by
  intro q
  obtain ⟨x, hx⟩ := h q.ring q.point
  let B := UnimodularRing n M q.ring
  let j : (lisseMap F hφ).obj hx.scheme ⟶ q.ofSmooth B :=
    .mk (q := q.ofSmooth B) (.id k B) rfl 1 (hx.smul_onPoints.trans (mapPoint_id _).symm)
  have : IsIso j := isIso_of_bijective j Function.bijective_id
  have hj : j ≫ q.ofSmoothMap B = hx.toScheme hφ :=
    Hom.ext rfl ((mul_one (mapGroup (AlgHom.id k B) (1 : S.Group B))).trans (map_one _))
  obtain ⟨i, hi⟩ := exists_yoneda_iso_prod (.refl (yoneda.obj q)) (G := unimodular n M)
    (universalFamily n M q.ring) existsUnique_map_universalFamily
  refine ⟨hx.scheme, hx.toScheme hφ, yoneda.mapIso (asIso j) ≪≫ i, hx.bijective_toScheme hφ, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (yoneda.map j ≫ ·) hi).trans ?_)
  rw [← hj, yoneda.map_comp]
  exact congrArg (yoneda.map j ≫ ·) (Category.comp_id _)

end Resolution

end WebsterWilliamson
