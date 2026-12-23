/-
The value of a disjoint union of triangulated cobordisms with corners.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Proofs.SumBordism

/-!
# The value of a disjoint union of cobordisms with corners

The state sum of a disjoint union of triangulated cobordisms with corners is the tensor product
of their state sums.

## Main results

* `ShortProofs.TuraevViro.value_union`: the value of the union.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory TensorCat BordismB
open _root_.TuraevViro
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {N N₁ N₂ : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (ClosedOrientedManifold.empty 1) N₁}
  {S₂ S₂' : BordismB (ClosedOrientedManifold.empty 1) N₂}
  {W : TwoBordism S S'} {W₁ : TwoBordism S₁ S₁'} {W₂ : TwoBordism S₂ S₂'}
  {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] {p : ι → N.carrier}
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} {T₁ : SurfaceTriangulation reversed S₁ p₁}
  {T₁' : SurfaceTriangulation reversed S₁' p₁} {T₂ : SurfaceTriangulation reversed S₂ p₂}
  {T₂' : SurfaceTriangulation reversed S₂' p₂} {K : CobordismTriangulation W T T'}
  {K₁ : CobordismTriangulation W₁ T₁ T₁'} {K₂ : CobordismTriangulation W₂ T₂ T₂'}
  {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₁' : Fin T₁'.triangulation.numVertices → Fin T'.triangulation.numVertices}
  {i₂' : Fin T₂'.triangulation.numVertices → Fin T'.triangulation.numVertices}
  {f₁ : Fin K₁.triangulation.numVertices → Fin K.triangulation.numVertices}
  {f₂ : Fin K₂.triangulation.numVertices → Fin K.triangulation.numVertices}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- **The value of a disjoint union is the tensor product of the values.** -/
theorem value_union (hS : IsDisjointUnion T.closure T₁.closure T₂.closure i₁ i₂ j₁ j₂)
    (hS' : IsDisjointUnion T'.closure T₁'.closure T₂'.closure i₁' i₂' j₁ j₂)
    (h : IsDisjointUnionComplex K.relative K₁.relative K₂.relative i₁ i₂ i₁' i₂' f₁ f₂)
    (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    K.value k Y r D ∘ₗ hS.spaceUnion k Y =
      hS'.spaceUnion k Y ∘ₗ
        TensorProduct.map (K₁.value k (Y ∘ j₁) r D) (K₂.value k (Y ∘ j₂) r D) :=
  (LinearMap.comp_assoc _ _ _).trans
    ((congrArg (fun z => T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ z)
      (h.map_union hS hS' k Y r D)).trans
      ((LinearMap.comp_assoc _ _ _).symm.trans
        ((congrArg (fun z => z ∘ₗ TensorProduct.map _ _) (hS'.projector_union k Y _)).trans
          ((LinearMap.comp_assoc _ _ _).trans
            (congrArg (fun z => hS'.spaceUnion k Y ∘ₗ z)
              (TensorProduct.map_comp _ _ _ _).symm)))))

end ShortProofs.TuraevViro
