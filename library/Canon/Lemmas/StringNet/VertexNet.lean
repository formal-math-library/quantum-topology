import Canon.StringNet.VertexNet
import Canon.Lemmas.StringNet.ReorientRebase
import Canon.Lemmas.StringNet.PointedSkelVertexMove

/-!
# Values of the map that fills in an erased vertex

The map `StringNet.eraseVertexNet` for compatible orientations and first sides, the map
`StringNet.eraseVertexNetOfCompatible` on the class of a coloured graph, and its values in the
pointed category of a group, where every morphism is a scalar: there the map sends the class of
a labelling of the edges to the class of the labelling in which the merged edge carries the
product of the two labels, with the same scalars at the vertices.

## Main results

* `StringNet.eraseVertexNet_eq_ofCompatible`: for compatible orientations and first sides the map
  that fills in the erased vertex is the formula on compatible graphs.
* `StringNet.eraseVertexNetOfCompatible_mk`: the image of the class of a coloured graph.
* `StringNet.pointedCoeff_eraseVertexNetOfCompatible_mk`: the coefficients of the image of a class
  of the
  pointed category.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The map that fills in the erased vertex sends the class of a coloured graph to the class of
the graph with the erased colours, whose vertex in a face is the old vertex in that face followed
by the bundling of its legs. -/
theorem eraseVertexNetOfCompatible_mk (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    eraseVertexNetOfCompatible k h ho hbase hbase' (mk k M o base X ψ) =
      mk k M' o' base' (eraseVertexColour M ι d o' X)
        (fun f => ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom) :=
  lift_mk ..

end General

section Compatible

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Reading a graph with equal data first does not change the map that fills in the erased
vertex. -/
theorem eraseVertexNetOfCompatible_comp_reorientRebase_self (h : M.IsVertexErasure M' ι d)
    {o₁ : Orientation M} {base₁ : F → D} (e₁ : o₁ = o) (e₂ : base₁ = base)
    (ho₁ : ∀ x, o'.1 x = o₁.1 (ι x))
    (hbase₁ : ∀ f, base₁ (M.face (ι (base' f))) = ι (base' f))
    (hF : ∀ f, M.face (base f) = M.face (base₁ f))
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    eraseVertexNetOfCompatible k (C := C) h ho₁ hbase₁ hbase' ∘ₗ
        (reorientRebase k o o₁ hF).toLinearMap =
      eraseVertexNetOfCompatible k h ho hbase hbase' := by
  subst e₁ e₂
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, reorientRebase_self]

/-- When the orientation and the first sides of the old map agree with those of the new map, the
map that fills in the erased vertex is the formula on compatible graphs. -/
theorem eraseVertexNet_eq_ofCompatible (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hM : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) :
    eraseVertexNet k (C := C) h hM hbase' = eraseVertexNetOfCompatible k h ho hbase hbase' :=
  eraseVertexNetOfCompatible_comp_reorientRebase_self k h (liftOrientation_eq h ho)
    (liftBase_eq h hbase' hbase) _ _ _ ho hbase hbase'

end Compatible

section PointedMove

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The coefficients, in the pointed category, of the image of the class of a coloured graph
under the map that fills in the erased vertex: the product of the scalars at the vertices, at the
labelling by the labels of the erased colours. -/
theorem pointedCoeff_eraseVertexNetOfCompatible_mk [Fintype F] [Fintype D'] [Fintype F']
    (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M' o' base' hbase' (eraseVertexNetOfCompatible k h ho hbase hbase' (mk k M o
        base X ψ)) =
      Finsupp.single (fun e => (eraseVertexColour M ι d o' X e).as) (∏ f, (ψ f).1) := by
  rw [eraseVertexNetOfCompatible_mk, pointedCoeff_mk]
  congr 1
  rw [← Equiv.prod_comp (firstSideFace h hbase')]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [PointedSkel.comp_val, wordIso_hom_val, mul_one]
  rfl

end PointedMove

end StringNet
