/-
The values of a bent disjoint union of cobordisms with corners on the images of the projectors.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.CircleKey
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Proofs.BendSumBordism
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Proofs.SumValue
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.RangeUnion
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Proofs.RangeValue

/-!
# The values of a bent disjoint union

On the images of the projectors of the ends, the value of a bent disjoint union of cobordisms
with corners is the tensor product of the values of the bent cobordisms.

## Main results

* `ShortProofs.TuraevViro.rangeValue_union`: the value of a union on the images.
* `ShortProofs.TuraevViro.exists_bendTwo_rangeValue_union`: the value of a bent union.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory TensorCat BordismB Function
open _root_.TuraevViro
open scoped TensorProduct Manifold ContDiff

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

section Union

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

/-- **The value of a disjoint union on the images is the tensor product of the values.** -/
theorem rangeValue_union (hS : IsDisjointUnion T.closure T₁.closure T₂.closure i₁ i₂ j₁ j₂)
    (hS' : IsDisjointUnion T'.closure T₁'.closure T₂'.closure i₁' i₂' j₁ j₂)
    (h : IsDisjointUnionComplex K.relative K₁.relative K₂.relative i₁ i₂ i₁' i₂' f₁ f₂)
    (Y : ι → Center C) :
    rangeValue k r D K Y ∘ₗ (hS.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap =
      (hS'.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
        TensorProduct.map (rangeValue k r D K₁ (Y ∘ j₁)) (rangeValue k r D K₂ (Y ∘ j₂)) := by
  obtain ⟨_, h⟩ := hS.exists_rangeUnion_comm k Y ⟨r.1, r.2.1⟩ hS' Y
    (value_union k hS hS' h Y r D)
    (fun a _ => ⟨K₁.relative.map k (Y ∘ j₁) r D a, rfl⟩)
    (fun a _ => ⟨K₂.relative.map k (Y ∘ j₂) r D a, rfl⟩)
  exact h

/-- **Triangulated cobordisms make one of their union whose value is the tensor product**, when
the unions of both ends merge the vertices by the keys of the same labels of the circles. -/
theorem exists_sum_rangeValue {qS : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
    {qS' : (S₁'.carrier ⊕ S₂'.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier}
    {q : (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W.carrier}
    {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}
    (h : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂) (hT : IsSumSurface T T₁ T₂ qS i₁ i₂ j₁ j₂)
    (hT' : IsSumSurface T' T₁' T₂' qS' i₁' i₂' j₁ j₂) (π₁ : N₁.carrier → ℕ)
    (π₂ : N₂.carrier → ℕ)
    (hord : ∀ x y, i₁ x < i₂ y ↔ circleKey T₁ π₁ x ≤ circleKey T₂ π₂ y)
    (hord' : ∀ x y, i₁' x < i₂' y ↔ circleKey T₁' π₁ x ≤ circleKey T₂' π₂ y)
    (K₁ : CobordismTriangulation W₁ T₁ T₁') (K₂ : CobordismTriangulation W₂ T₂ T₂') :
    ∃ K : CobordismTriangulation W T T', ∀ Y : ι → Center C,
      rangeValue k r D K Y ∘ₗ (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap =
        (hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
          TensorProduct.map (rangeValue k r D K₁ (Y ∘ j₁)) (rangeValue k r D K₂ (Y ∘ j₂)) := by
  obtain ⟨μ₁, hμ₁, hs₁, ht₁⟩ := exists_cobordismKey π₁ K₁
  obtain ⟨μ₂, hμ₂, hs₂, ht₂⟩ := exists_cobordismKey π₂ K₂
  obtain ⟨K, f₁, f₂, -, hK⟩ := exists_sum_bordism h hT hT' K₁ K₂ hμ₁ hμ₂
    (fun x y => (hord x y).trans (iff_of_eq (congrArg₂ (· ≤ ·) (hs₁ x).symm (hs₂ y).symm)))
    fun x y => (hord' x y).trans (iff_of_eq (congrArg₂ (· ≤ ·) (ht₁ x).symm (ht₂ y).symm))
  exact ⟨K, rangeValue_union k r D hT.closure hT'.closure hK⟩

end Union

variable {M N M' N' : ClosedOrientedManifold 1} {S₁ S₁' : BordismB M N}
  {S₂ S₂' : BordismB M' N'} {W₁ : TwoBordism S₁ S₁'} {W₂ : TwoBordism S₂ S₂'} {reversed : Bool}
  {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
  {p : ι → ((N.sum N').sum (M.sum M').reverse).carrier} {p₁ : ι₁ → (N.sum M.reverse).carrier}
  {p₂ : ι₂ → (N'.sum M'.reverse).carrier}
  {T : SurfaceTriangulation reversed (S₁.sum S₂).bendIn p}
  {T' : SurfaceTriangulation reversed (S₁'.sum S₂').bendIn p}
  {T₁ : SurfaceTriangulation reversed S₁.bendIn p₁}
  {T₁' : SurfaceTriangulation reversed S₁'.bendIn p₁}
  {T₂ : SurfaceTriangulation reversed S₂.bendIn p₂}
  {T₂' : SurfaceTriangulation reversed S₂'.bendIn p₂}
  {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₁' : Fin T₁'.triangulation.numVertices → Fin T'.triangulation.numVertices}
  {i₂' : Fin T₂'.triangulation.numVertices → Fin T'.triangulation.numVertices}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- **The value of a bent union on the images is the tensor product of the values**, when the
unions of both ends merge the vertices by the keys of the same labels of the circles. -/
theorem exists_bendTwo_rangeValue_union
    (hT : IsSumSurface T T₁ T₂
      (Diffeomorph.refl (𝓡∂ 2) (S₁.carrier ⊕ S₂.carrier) ∞) i₁ i₂ j₁ j₂)
    (hT' : IsSumSurface T' T₁' T₂'
      (Diffeomorph.refl (𝓡∂ 2) (S₁'.carrier ⊕ S₂'.carrier) ∞) i₁' i₂' j₁ j₂)
    (K₁ : CobordismTriangulation (bendTwo W₁) T₁ T₁')
    (K₂ : CobordismTriangulation (bendTwo W₂) T₂ T₂')
    (π₁ : (N.sum M.reverse).carrier → ℕ) (π₂ : (N'.sum M'.reverse).carrier → ℕ)
    (hord : ∀ x y, i₁ x < i₂ y ↔ circleKey T₁ π₁ x ≤ circleKey T₂ π₂ y)
    (hord' : ∀ x y, i₁' x < i₂' y ↔ circleKey T₁' π₁ x ≤ circleKey T₂' π₂ y) :
    ∃ K : CobordismTriangulation (bendTwo (W₁.sum W₂)) T T', ∀ Y : ι → Center C,
      rangeValue k r D K Y ∘ₗ (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap =
        (hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
          TensorProduct.map (rangeValue k r D K₁ (Y ∘ j₁)) (rangeValue k r D K₂ (Y ∘ j₂)) := by
  exact exists_sum_rangeValue k r D (isSumBordism_bendTwo W₁ W₂) hT hT' π₁ π₂ hord hord' K₁ K₂

end ShortProofs.TuraevViro
