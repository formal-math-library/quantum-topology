import Canon.Lemmas.StringNet.ExtendedLoopThread
import Canon.Lemmas.StringNet.ExtendedLoops
import Canon.Lemmas.StringNet.LoopCompose

/-!
# Loops added twice on an extended surface

On an extended surface the loop added around the marked point of an embedded disc crosses the
strand from the marked point by the half-braiding of the boundary value. Adding loops coloured
`b v` around the vertices and then loops coloured `a v` gives the same vertices as adding loops
coloured `b v ⊗ a v`, up to the regrouping of the colours of the strands: the half-braiding with
a tensor product is the composite of the half-braidings, and it is natural.

## Main results

* `StringNet.crossClose_thread_stack`: threading two families of strands around a vertex with
  an incoming strand, one after the other, is threading the family of their pairs.
* `StringNet.crossClose_thread_tensor`: a vertex dressed by pairs of loops is the vertex dressed
  by the loops coloured by the tensor products.
* `StringNet.extendedCornerVertex_extendedCornerVertex`: the vertex of a 2-cell of an extended
  surface after loops have been added twice.
* `StringNet.extendedLoops_comp`:
  `extendedLoops a ∘ₗ extendedLoops b = extendedLoops (fun v => b v ⊗ a v)`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Stack

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- Two threadings one after the other, regrouped by a composite, are the threadings regrouped
by the first morphism, followed by the second. -/
theorem stack_comp {P₂ P₁ W W₁ P₁' W₂ P₂' W₁₂ W₁₂' : C} (t₁ : P₁ ⊗ W ⟶ W₁ ⊗ P₁')
    (t₂ : P₂ ⊗ W₁ ⟶ W₂ ⊗ P₂') (w : W₂ ⟶ W₁₂) (w' : W₁₂ ⟶ W₁₂') :
    stack t₁ t₂ (w ≫ w') = stack t₁ t₂ w ≫ w' ▷ (P₂' ⊗ P₁') := by
  dsimp only [stack]
  rw [comp_whiskerRight]
  simp only [Category.assoc]

/-- Threading a family of strands around a vertex with an incoming strand and then a second
family, outside the first, is threading the family of the pairs of strands, which cross the
incoming strand by the composite of the two crossings, up to the regrouping of the legs. -/
theorem crossClose_thread_stack {A P₁ S₁ P₂ S₂ : ι → C} (s : ι → ι)
    (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s i)) (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s i)) (n : ℕ) (i : ι)
    {H Q₁ Q₂ : C} (c₁ : H ⊗ P₁ i ⟶ P₁ i ⊗ H) (cl₁ : 𝟙_ C ⟶ P₁ i ⊗ Q₁)
    (ev₁ : P₁ (s^[n] i) ⊗ Q₁ ⟶ 𝟙_ C) (c₂ : H ⊗ P₂ i ⟶ P₂ i ⊗ H) (cl₂ : 𝟙_ C ⟶ P₂ i ⊗ Q₂)
    (ev₂ : P₂ (s^[n] i) ⊗ Q₂ ⟶ 𝟙_ C) (ψ : H ⟶ listObj A (List.iterate s i n)) :
    crossClose c₂ cl₂ ev₂ (thread (A := fun j => (P₁ j ⊗ A j) ⊗ S₁ j) s κ₂ n i)
        (crossClose c₁ cl₁ ev₁ (thread s κ₁ n i) ψ) =
      crossClose (nestCross c₂ c₁) (nestCorner cl₂ cl₁) (nestEval ev₂ ev₁)
          (thread (A := A) (P := fun j => P₂ j ⊗ P₁ j) (S := fun j => S₁ j ⊗ S₂ j) s
            (fun j => nestCorner (κ₁ j) (κ₂ j)) n i) ψ ≫
        listMap (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).inv)
          (List.iterate s i n) := by
  have h : (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).hom ≫
      (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).inv) =
      fun j => 𝟙 ((P₂ j ⊗ ((P₁ j ⊗ A j) ⊗ S₁ j)) ⊗ S₂ j) :=
    funext fun j => Iso.hom_inv_id _
  have hid : 𝟙 (listObj (fun j => (P₂ j ⊗ ((P₁ j ⊗ A j) ⊗ S₁ j)) ⊗ S₂ j) (List.iterate s i n)) =
      listMap (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).hom) (List.iterate s i n) ≫
        listMap (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).inv)
          (List.iterate s i n) := by
    rw [← listMap_comp, h, listMap_id]
  rw [crossClose_crossClose, hid, stack_comp, thread_stack, crossClose_comp_whiskerRight]

end Stack

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A vertex with an incoming strand dressed by pairs of loops is the vertex dressed by the
loops coloured by the tensor products, up to the identification of the dual of a tensor
product with the product of the duals on every leg. The strand from the marked point of the
2-cell crosses the pair of loops by its crossings with the two loops. -/
theorem crossClose_thread_tensor {ι : Type t} {A : ι → C} (s : ι → ι) (u w : ι → C) (n : ℕ)
    (i : ι) (h : s^[n] i = i) (y : Option (Center C))
    (ψ : discSource y ⟶ listObj A (List.iterate s i n)) :
    crossClose (nestCross (discCross y ((w i)ᘁ)) (discCross y ((u i)ᘁ)))
        (nestCorner (pivotalCoevaluation (w i)) (pivotalCoevaluation (u i)))
        (nestEval (eqToHom (congrArg (fun x => (w x)ᘁ ⊗ w i) h) ≫ ε_ (w i) ((w i)ᘁ))
          (eqToHom (congrArg (fun x => (u x)ᘁ ⊗ u i) h) ≫ ε_ (u i) ((u i)ᘁ)))
        (thread (A := A) (P := fun j => (w j)ᘁ ⊗ (u j)ᘁ) (S := fun j => u (s j) ⊗ w (s j)) s
          (fun j => nestCorner (η_ (u (s j)) ((u (s j))ᘁ)) (η_ (w (s j)) ((w (s j))ᘁ))) n i) ψ =
      crossClose (discCross y ((u i ⊗ w i)ᘁ)) (pivotalCoevaluation (u i ⊗ w i))
          (eqToHom (congrArg (fun x => ((u x ⊗ w x)ᘁ : C) ⊗ (u i ⊗ w i)) h) ≫
            ε_ (u i ⊗ w i) ((u i ⊗ w i)ᘁ))
          (thread (A := A) (P := fun j => ((u j ⊗ w j)ᘁ : C)) (S := fun j => u (s j) ⊗ w (s j)) s
            (fun j => η_ (u (s j) ⊗ w (s j)) ((u (s j) ⊗ w (s j))ᘁ)) n i) ψ ≫
        listMap (fun j => ((rightDualTensorIso (u j) (w j)).hom ▷ A j) ⊗ₘ 𝟙 (u (s j) ⊗ w (s j)))
          (List.iterate s i n) := by
  have hκ : (fun j => η_ (u (s j) ⊗ w (s j)) ((u (s j) ⊗ w (s j))ᘁ) ≫
      (𝟙 (u (s j) ⊗ w (s j)) ⊗ₘ (rightDualTensorIso (u (s j)) (w (s j))).hom)) =
      fun j => nestCorner (η_ (u (s j)) ((u (s j))ᘁ)) (η_ (w (s j)) ((w (s j))ᘁ)) :=
    funext fun j => by rw [id_tensorHom, coevaluation_comp_rightDualTensorIso]
  rw [← hκ]
  refine (crossClose_natural_strand (rightDualTensorIso (u i) (w i)).hom
    (rightDualTensorIso (u (s^[n] i)) (w (s^[n] i))).hom (𝟙 (u i ⊗ w i)) _ ?_ ?_ ?_ ?_ ψ).symm
  · rw [discCross_natural, discCross_tensor]
  · rw [tensorHom_id, pivotalCoevaluation_comp_rightDualTensorIso]
  · exact nestEval_cast u w i h
  · exact thread_natural_strand (A := A) (P := fun j => ((u j ⊗ w j)ᘁ : C))
      (P₂ := fun j => (w j)ᘁ ⊗ (u j)ᘁ) (S := fun j => u (s j) ⊗ w (s j))
      (S₂ := fun j => u (s j) ⊗ w (s j)) s
      (fun j => η_ (u (s j) ⊗ w (s j)) ((u (s j) ⊗ w (s j))ᘁ))
      (fun j => (rightDualTensorIso (u j) (w j)).hom) (fun j => 𝟙 (u (s j) ⊗ w (s j))) n i

end Tensor

section Conv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex of a 2-cell of an extended surface after loops coloured `b v` and then loops
coloured `a v` have been added is the vertex after loops coloured `b v ⊗ a v` have been added,
up to the regrouping of the colours of the strands. For an embedded disc the two loops around
the marked point cross the strand from the marked point one after the other, and the loop
coloured by the tensor product crosses it by the half-braiding with the tensor product. -/
theorem extendedCornerVertex_extendedCornerVertex (a b : V → C) (X : E → C) (f : F)
    (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
        (loopColour o b X) f y
        (extendedCornerVertex o base b (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _)
          X f y ψ) =
      extendedCornerVertex o base (fun v => b v ⊗ a v)
          (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
            a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f y ψ ≫
        listMap (fun d => signedHom (o.1 d) (loopColourNest o a b X (M.edge d)))
          (walk M (base f)) := by
  dsimp only [extendedCornerVertex]
  have hleg : ∀ d : D,
      (((rightDualTensorIso (b (M.vert d)) (a (M.vert d))).hom ▷ leg M o X d) ⊗ₘ
            𝟙 (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))) ≫
          (flatten ((a (M.vert d))ᘁ) ((b (M.vert d))ᘁ) (leg M o X d)
            (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d)))).inv ≫
          ((a (M.vert d))ᘁ ◁ loopConv o b X d) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
          loopConv o a (loopColour o b X) d =
        loopConv o (fun v => b v ⊗ a v) X d ≫
          signedHom (o.1 d) (loopColourNest o a b X (M.edge d)) :=
    fun d => loopConvAux_nest o a b X d (o.1 d) rfl
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose,
    discCornerDress_eq_crossClose]
  rw [crossClose_natural_leg _ _ _
    (thread_natural_leg (A := fun d => ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗
        b (M.vert ((M.rot⁻¹ * M.flip) d))) (B := leg M o (loopColour o b X))
      (P := fun d => (a (M.vert d))ᘁ) (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d)))
      (⇑(M.rot⁻¹ * M.flip)) (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
      (loopConv o b X) _ (base f)),
    crossClose_thread_stack (A := leg M o X) (P₁ := fun d => (b (M.vert d))ᘁ)
      (S₁ := fun d => b (M.vert ((M.rot⁻¹ * M.flip) d))) (P₂ := fun d => (a (M.vert d))ᘁ)
      (S₂ := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
      (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _)
      (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) _ (base f)]
  have key := crossClose_thread_tensor (A := leg M o X) (⇑(M.rot⁻¹ * M.flip))
    (fun d => b (M.vert d)) (fun d => a (M.vert d))
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
    (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f)) y ψ
  rw [key]
  simp only [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  exact hleg d

end Conv

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- On an extended surface, adding loops coloured `b v` around the vertices and then loops
coloured `a v` is adding loops coloured `b v ⊗ a v`. -/
theorem extendedLoops_comp (a b : V → C) :
    extendedLoops k M o base Y a ∘ₗ extendedLoops k M o base Y b =
      extendedLoops k M o base Y (fun v => b v ⊗ a v) := by
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, extendedLoops_mk, extendedLoops_mk, extendedLoops_mk,
    extendedMk_comp_signedHom k o base Y (loopColourNest o a b X)]
  congr 1
  funext f
  exact extendedCornerVertex_extendedCornerVertex o base a b X f (Y f) (ψ f)

end Space

end StringNet
