import Canon.Lemmas.StringNet.VertexMoveCells
import Canon.Lemmas.StringNet.PointedSkelBlock

/-!
# The bundling of legs in the pointed category of a group

When a vertex of valency two is erased from a cell decomposition, the legs of the vertices of a
coloured graph across the two edges at the erased vertex are made one leg by the isomorphism
`StringNet.wordIso`. In the pointed category of a group, where every morphism is a scalar, this
isomorphism has scalar `1`.

## Main results

* `StringNet.wordIso_hom_val`: the isomorphism that bundles the legs has scalar `1`.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {k : Type w} [Field k] {A : Type u} [Group A]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- In the pointed category the isomorphism that makes one leg out of the legs across the sides
of the old map has scalar `1`, for each kind of side. -/
theorem legIsoAux_hom_val (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → PointedSkel k A) (x : D') (a b : Bool) (ha : isMerged M ι d x = a)
    (hb : o'.1 x = b) : (legIsoAux h ho X x a b ha hb).hom.1 = 1 := by
  cases a with
  | false =>
    refine (trans_hom_val (ρ_ (leg M o X (ι x))) (eqToIso _)).trans ?_
    rw [eqToIso_hom_val, mul_one]
    rfl
  | true =>
    cases b with
    | true =>
      refine (trans_hom_val (whiskerLeftIso (leg M o X (ι x))
        (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x))))) (eqToIso _)).trans ?_
      rw [eqToIso_hom_val, mul_one]
      simp
    | false =>
      refine (trans_hom_val (whiskerLeftIso (leg M o X (ι x))
        (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x))))) (eqToIso _ ≪≫
        (rightDualTensorIso (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))) (X (M.edge (ι x)))).symm ≪≫
        eqToIso _)).trans ?_
      rw [trans_hom_val, trans_hom_val, eqToIso_hom_val, eqToIso_hom_val, mul_one, one_mul,
        Iso.symm_hom, PointedSkel.rightDualTensorIso_inv_val, mul_one]
      simp

/-- In the pointed category the isomorphism that makes one leg out of the legs across the sides
of the old map has scalar `1`. -/
theorem legIso_hom_val (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → PointedSkel k A) (x : D') : (legIso h ho X x).hom.1 = 1 :=
  legIsoAux_hom_val h ho X x _ _ rfl rfl

/-- In the pointed category the isomorphism that bundles the legs of a vertex has scalar `1`. -/
theorem wordIso_hom_val (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (X : E → PointedSkel k A)
    (f : F') : (wordIso h ho hbase X f).hom.1 = 1 := by
  rw [wordIso, Iso.trans_hom, PointedSkel.comp_val, castIso_hom_val, blockIso_hom, blockMap_val,
    one_mul]
  refine List.prod_eq_one fun a ha => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact legIso_hom_val h ho X x

end StringNet
