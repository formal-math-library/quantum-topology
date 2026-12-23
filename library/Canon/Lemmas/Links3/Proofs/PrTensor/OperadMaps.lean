import Canon.Lemmas.PrOperad.CellMap.Cells

/-!
# Simplices of the operad of locally presentable categories and maps to it

The proofs describe a 2-simplex of `PrTensor.PrOp k` by three morphisms of families and an
isomorphism, and a map of simplicial sets to `PrTensor.PrOp k` by its values on vertices, edges and
triangles.  Both descriptions are complete.

## Main results

* `Published3.Links.OperadMaps.bijective_triangle`: 2-simplices.
* `Published3.Links.OperadMaps.bijective_toHom`, `eq_toHom_iff`: maps of simplicial sets.
-/

universe w

open CategoryTheory Simplicial Opposite PrTensor FactorizationHomology.Bridge

namespace Published3.Links.OperadMaps

variable {k : Type w} [CommRing k]

/-- **2-simplices.**  Every 2-simplex is the triangle of three morphisms of families and an
isomorphism from the long side to the composite of the short ones, which it determines. -/
theorem bijective_triangle : Function.Bijective fun T : Tri k =>
    (PrOp.triangle T.hom₀₁ T.hom₁₂ T.cell : (PrOp.{w} k) _⦋2⦌) := by
  constructor
  · intro T T' h
    refine (OrderData.tri_ofFunctor_triangle T.hom₀₁ T.hom₁₂ T.cell).symm.trans ?_
    rw [show PrOp.triangle T.hom₀₁ T.hom₁₂ T.cell = _ from h]
    exact OrderData.tri_ofFunctor_triangle T'.hom₀₁ T'.hom₁₂ T'.cell
  · intro S
    exact ⟨⟨_, _, _, _, _, _, _⟩, (OrderData.eq_triangle_of_tri S rfl).symm⟩

variable {K : SSet.{w + 2}}

/-- **Maps.**  The maps of simplicial sets to `PrTensor.PrOp k` are those of the data of the
proofs, which they determine. -/
theorem bijective_toHom :
    Function.Bijective (CellMap.toHom : CellMap k K → (K ⟶ PrOp.{w} k)) :=
  ⟨Function.LeftInverse.injective CellMap.ofHom_toHom,
    Function.RightInverse.surjective CellMap.toHom_ofHom⟩

/-- A map is that of given data exactly when it takes every triangle to the triangle of the three
morphisms and the isomorphism in the data. -/
theorem eq_toHom_iff (D : CellMap k K) (F : K ⟶ PrOp.{w} k) :
    F = D.toHom ↔ ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
      {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂),
      F.app (op ⦋2⦌) t.simplex = PrOp.triangle (D.map e₀₁) (D.map e₁₂) (D.cell t) := by
  refine ⟨fun h _ _ _ _ _ _ t => h ▸ D.toHom_app_triangle t, fun h => ?_⟩
  rw [← CellMap.toHom_ofHom F]
  exact congrArg CellMap.toHom (CellMap.ext_of_tri fun t =>
    CellMap.tri_eq_of_app_triangle F t _ _ _ (h t))

end Published3.Links.OperadMaps
