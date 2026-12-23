import Canon.Lemmas.StringNet.ExtendedReorient
import Canon.Lemmas.StringNet.LoopSlide
import Canon.StringNet.Plaquette

/-!
# Loops around the vertices of an extended surface

On the string-net space of a cell decomposition of an extended surface, adding a loop around
every vertex of the decomposition is compatible with the local relations between coloured
graphs, as on a closed surface (`StringNet.loops`): the loop around the marked point of an
embedded disc crosses the strand that starts there by the half-braiding, and this crossing is
natural in the legs of the vertex. This file defines the resulting linear operators on
`StringNet.extendedSpace` and the operator `B_p` of a vertex `p`.

## Main definitions

* `StringNet.discLegDress`: the vertex of a 2-cell with loops added around the vertices of the
  map, for arbitrary colours of the legs; for the legs of a coloured graph it is
  `StringNet.discCornerDress`.
* `StringNet.extendedCornerVertex`: the vertex in a 2-cell of the graph with loops.
* `StringNet.extendedCornerLoops`, `StringNet.extendedLoops`: the operators on the string-net
  space of the extended surface without the vertices of the map that add a loop around every
  vertex, with given morphisms in the corners and with the coevaluations.
* `StringNet.extendedPlaquette`: the operator `B_p` on this space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- A strand laid around a vertex is additive in the vertex. -/
theorem crossClose_add_vertex {P H W L P' Q : C} (c : H ⊗ P ⟶ P ⊗ H) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (ψ₁ ψ₂ : H ⟶ W) :
    crossClose c cl ev t (ψ₁ + ψ₂) = crossClose c cl ev t ψ₁ + crossClose c cl ev t ψ₂ := by
  unfold crossClose
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add]

/-- A strand laid around a vertex is homogeneous in the vertex. -/
theorem crossClose_smul_vertex (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    {P H W L P' Q : C} (c : H ⊗ P ⟶ P ⊗ H) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (r : k) (ψ : H ⟶ W) :
    crossClose c cl ev t (r • ψ) = r • crossClose c cl ev t ψ := by
  unfold crossClose
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]

end Cross

section Dress

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex of the 2-cell `f`, with legs of arbitrary colours `A d` across the sides `d` of
`f`, after loops coloured `a v` have been added around the vertices `v`, with the morphism
`κ d` in the corner of the face after the side `d`. For an embedded disc the loop around the
marked point crosses the strand from the marked point by the half-braiding, for an ordinary
2-cell by the unitors. For the legs of a coloured graph this is `StringNet.discCornerDress`. -/
noncomputable def discLegDress (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (A : D → C) (f : F) (y : Option (Center C))
    (ψ : discSource y ⟶ listObj A (walk M (base f))) :
    discSource y ⟶ listObj (fun d => ((a (M.vert d))ᘁ ⊗ A d) ⊗
      a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M (base f)) :=
  crossClose (discCross y ((a (M.vert (base f)))ᘁ))
    (pivotalCoevaluation (a (M.vert (base f))))
    (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
        (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
      ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ))
    (thread (A := A) (P := fun d => (a (M.vert d))ᘁ)
      (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
      (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)) ψ

/-- The vertex with loops of a coloured graph is the vertex with loops for the legs of the
graph. -/
theorem discCornerDress_eq_discLegDress (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base X f) :
    discCornerDress o base a κ X f y ψ = discLegDress base a κ (leg M o X) f y ψ :=
  discCornerDress_eq_crossClose o base a κ X f y ψ

/-- The vertex with loops is natural in the legs of the vertex. -/
theorem discLegDress_natural_leg (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    {A B : D → C} (u : ∀ d : D, A d ⟶ B d) (f : F) (y : Option (Center C))
    (ψ : discSource y ⟶ listObj A (walk M (base f))) :
    discLegDress base a κ B f y (ψ ≫ listMap u (walk M (base f))) =
      discLegDress base a κ A f y ψ ≫
        listMap (fun d => ((a (M.vert d))ᘁ ◁ u d) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (walk M (base f)) :=
  crossClose_natural_leg _ _ _
    (thread_natural_leg (A := A) (B := B) (P := fun d => (a (M.vert d))ᘁ)
      (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ u _ (base f)) ψ

/-- The vertex in the 2-cell `f` of a coloured graph on an extended surface after loops
coloured `a v` have been added around the vertices `v`, with the morphism `κ d` in the corner
of the face after the side `d`. -/
noncomputable def extendedCornerVertex (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base X f) :
    discSource y ⟶ boundaryWord M o base (loopColour o a X) f :=
  discCornerDress o base a κ X f y ψ ≫ listMap (loopConv o a X) (walk M (base f))

/-- In an ordinary 2-cell the vertex of the graph with loops is `StringNet.cornerVertex`. -/
theorem extendedCornerVertex_none (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base a κ X f none ψ = cornerVertex o base a κ X f ψ :=
  rfl

/-- The vertex in a 2-cell of the graph with loops, for the legs that occur in the slide
relation. -/
noncomputable def extendedMixedVertex (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X X' : E → C) (f : F) (y : Option (Center C))
    (ψ : discSource y ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)))
      (walk M (base f))) :
    discSource y ⟶ listObj
      (fun d => mixed (o.1 d) (loopColour o a X (M.edge d)) (loopColour o a X' (M.edge d)))
      (walk M (base f)) :=
  discLegDress base a κ (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d))) f y ψ ≫
    listMap (fun d => mixedConvAux o a X X' d (o.1 d) rfl) (walk M (base f))

/-- A vertex of the graph with loops, when a family of morphisms on the strands has been
absorbed in the vertex at the source end. -/
theorem extendedCornerVertex_toSource (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    {X X' : E → C} (g : ∀ e, X e ⟶ X' e) (f : F) (y : Option (Center C))
    (ψ : discSource y ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)))
      (walk M (base f))) :
    extendedCornerVertex o base a κ X f y
        (ψ ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base f))) =
      extendedMixedVertex o base a κ X X' f y ψ ≫
        listMap (fun d => toSource (o.1 d) (loopColourMap o a g (M.edge d)))
          (walk M (base f)) := by
  dsimp only [extendedCornerVertex, extendedMixedVertex]
  rw [discCornerDress_eq_discLegDress, discLegDress_natural_leg, Category.assoc, Category.assoc,
    ← listMap_comp, ← listMap_comp]
  congr 2
  funext d
  exact (mixedConvAux_toSource o a g d (o.1 d) rfl).symm

/-- A vertex of the graph with loops, when a family of morphisms on the strands has been
absorbed in the vertex at the target end. -/
theorem extendedCornerVertex_toTarget (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    {X X' : E → C} (g : ∀ e, X e ⟶ X' e) (f : F) (y : Option (Center C))
    (ψ : discSource y ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)))
      (walk M (base f))) :
    extendedCornerVertex o base a κ X' f y
        (ψ ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base f))) =
      extendedMixedVertex o base a κ X X' f y ψ ≫
        listMap (fun d => toTarget (o.1 d) (loopColourMap o a g (M.edge d)))
          (walk M (base f)) := by
  dsimp only [extendedCornerVertex, extendedMixedVertex]
  rw [discCornerDress_eq_discLegDress, discLegDress_natural_leg, Category.assoc, Category.assoc,
    ← listMap_comp, ← listMap_comp]
  congr 2
  funext d
  exact (mixedConvAux_toTarget o a g d (o.1 d) rfl).symm

end Dress

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- A vertex of the graph with loops is additive in the vertex of the given graph. -/
theorem extendedCornerVertex_add (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (y : Option (Center C))
    (ψ₁ ψ₂ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base a κ X f y (ψ₁ + ψ₂) =
      extendedCornerVertex o base a κ X f y ψ₁ + extendedCornerVertex o base a κ X f y ψ₂ := by
  dsimp only [extendedCornerVertex]
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose,
    discCornerDress_eq_crossClose, crossClose_add_vertex, Preadditive.add_comp]

/-- A vertex of the graph with loops is homogeneous in the vertex of the given graph. -/
theorem extendedCornerVertex_smul (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (y : Option (Center C)) (c : k)
    (ψ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base a κ X f y (c • ψ) =
      c • extendedCornerVertex o base a κ X f y ψ := by
  dsimp only [extendedCornerVertex]
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose, crossClose_smul_vertex,
    Linear.smul_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Adding loops with given corner morphisms respects the slide relation of the string-net
space of an extended surface. -/
theorem extendedMk_extendedCornerVertex_slide (Y : F → Option (Center C)) (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    {X X' : E → C} (g : ∀ e, X e ⟶ X' e)
    (ψ : ∀ f : F, discSource (Y f) ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d))) (walk M (base f))) :
    extendedMk k M o base Y (loopColour o a X) (fun f => extendedCornerVertex o base a κ X f
        (Y f) (ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base f)))) =
      extendedMk k M o base Y (loopColour o a X') (fun f => extendedCornerVertex o base a κ X' f
        (Y f) (ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base f)))) := by
  simp only [extendedCornerVertex_toSource, extendedCornerVertex_toTarget]
  exact extendedMk_slide (loopColourMap o a g)
    (fun f => extendedMixedVertex o base a κ X X' f (Y f) (ψ f))

end Space

section Operators

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The operator on the string-net space of an extended surface without the vertices of the
cell decomposition that adds a loop coloured `a v` around every vertex `v`, with the morphism
`κ d` in the corner of a face after its side `d`. The loop around the marked point of an
embedded disc crosses the strand from the marked point by the half-braiding. -/
noncomputable def extendedCornerLoops (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ) :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M o base Y :=
  extendedLift
    (fun X ψ => extendedMk k M o base Y (loopColour o a X) fun f =>
      extendedCornerVertex o base a κ X f (Y f) (ψ f))
    (fun X ψ ψ₁ ψ₂ f h hf => extendedMk_add f
      (fun f' hf' => ⟨by rw [(h f' hf').1], by rw [(h f' hf').2]⟩)
      (by rw [hf, extendedCornerVertex_add]))
    (fun X ψ ψ₁ f c h hf => extendedMk_smul f c (fun f' hf' => by rw [h f' hf'])
      (by rw [hf, extendedCornerVertex_smul]))
    (fun _ _ g ψ => extendedMk_extendedCornerVertex_slide o base Y a κ g ψ)

/-- The operator that adds loops with given corner morphisms, on the class of a coloured
graph. -/
@[simp]
theorem extendedCornerLoops_mk (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedCornerLoops k M o base Y a κ (extendedMk k M o base Y X ψ) =
      extendedMk k M o base Y (loopColour o a X) fun f =>
        extendedCornerVertex o base a κ X f (Y f) (ψ f) :=
  extendedLift_mk _ _ _ _ X ψ

/-- The operator on the string-net space of an extended surface without the vertices of the
cell decomposition that adds to a coloured graph, for every vertex `v`, a small loop around
`v` coloured by `a v`. -/
noncomputable def extendedLoops (a : V → C) :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M o base Y :=
  extendedCornerLoops k M o base Y a fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _

/-- The operator that adds a loop around every vertex, on the class of a coloured graph. -/
@[simp]
theorem extendedLoops_mk (a : V → C) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedLoops k M o base Y a (extendedMk k M o base Y X ψ) =
      extendedMk k M o base Y (loopColour o a X) fun f =>
        extendedCornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f
          (Y f) (ψ f) :=
  extendedCornerLoops_mk k M o base Y a _ X ψ

/-- The operator `B_p` of the vertex `p` on the string-net space of an extended surface
without the vertices of the cell decomposition: it adds to a coloured graph a small loop
around `p` coloured by the sum of the simple objects `i`, each weighted by its dimension
`d_i`, divided by the sum of the squares of the dimensions, as `StringNet.plaquette` does on a
closed surface. -/
noncomputable def extendedPlaquette (p : V) :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M o base Y :=
  (∑ᶠ i : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
    ∑ᶠ i : TensorCat.SimpleClass C,
      PivotalCategoryB.scalarDim k i.out • extendedLoops k M o base Y (loopAt p i.out)

end Operators

end StringNet
