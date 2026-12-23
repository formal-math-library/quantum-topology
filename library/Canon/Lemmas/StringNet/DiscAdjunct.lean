import Canon.Lemmas.DrinfeldCenter.Pivotal
import Canon.Lemmas.StringNet.EdgeSlide
import Canon.Lemmas.StringNet.ExtendedCylinderCells
import Canon.Lemmas.StringNet.ExtendedLoops
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The vertex colours of an extended surface and the vertices of its string nets

Let `C` be a pivotal monoidal category with duals. In the Turaev–Viro model the vertex colour
of an embedded disc coloured by an object `Z'` of the Drinfeld centre is a morphism from the
unit object to the product of the object under `Z'` with the labels of the sides of the disc;
in a string net the vertex in a disc with the boundary value `Z` is a morphism from the object
under `Z` to the product of the colours of the strands across the sides. For `Z'` the dual of
`Z` the two are identified by joining a strand coloured by `Z` to the first leg of the vertex
colour with the evaluation `Z ⊗ Zᘁ ⟶ 𝟙` of the pivotal structure. This evaluation is a morphism
of the centre, so the identification carries the tube over the disc, where the loop around the
marked point crosses the leg of the disc by the inverse half-braiding of the dual of `Z`, to
the loop around the marked point of the string net, which crosses the strand from the marked
point by the half-braiding of `Z`.

## Main definitions

* `StringNet.discAdjunct`, `StringNet.discAdjunctEquiv`: the identification of the vertex
  colours of a 2-cell, for the dual boundary value, with the vertices of string nets.
* `StringNet.discGraphClass`: the class of the string net of a tensor product of vertex
  colours.

## Main statements

* `StringNet.pivotalEvaluation_comm`: the evaluation of the pivotal structure commutes with the
  half-braidings of an object of the centre and of its dual.
* `StringNet.contractLeg_dress`: a strand laid around a vertex and the mate of the vertex.
* `StringNet.discAdjunct_discCornerVertex`: the tube over an embedded disc is the loop around
  the marked point.
* `StringNet.discGraphClass_discLoopsTensor`: the prisms and the tubes of the cylinder add a
  loop around every vertex of the string net.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If a pairing `e : X ⊗ X' ⟶ 𝟙` commutes with the crossings `b` of `X` and `b'` of `X'` with
a strand `U`, it carries the inverse of `b'` to `b`. -/
theorem whiskerLeft_inv_comp_pairing_of_comm {X X' U : C} (e : X ⊗ X' ⟶ 𝟙_ C)
    (b : X ⊗ U ⟶ U ⊗ X) (b' : X' ⊗ U ≅ U ⊗ X')
    (h : e ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      (α_ X X' U).hom ≫ X ◁ b'.hom ≫ (α_ X U X').inv ≫ b ▷ X' ≫ (α_ U X X').hom ≫ U ◁ e) :
    X ◁ b'.inv ≫ (α_ X X' U).inv ≫ e ▷ U ≫ (λ_ U).hom =
      (α_ X U X').inv ≫ b ▷ X' ≫ (α_ U X X').hom ≫ U ◁ e ≫ (ρ_ U).hom := by
  have h' : e ▷ U ≫ (λ_ U).hom =
      ((α_ X X' U).hom ≫ X ◁ b'.hom ≫ (α_ X U X').inv ≫ b ▷ X' ≫ (α_ U X X').hom ≫ U ◁ e) ≫
        (ρ_ U).hom := by
    rw [← h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **A strand laid around a vertex and the mate of the vertex.** Let a vertex
`ψ : 𝟙 ⟶ H' ⊗ W` have a strand `P` laid around it that crosses its first leg `H'` by `c'` and
is threaded through the other legs by `t`. If the pairing `e : H ⊗ H' ⟶ 𝟙` carries the crossing
`c'` of `P` with `H'` to the crossing `c` of `H` with `P`, the mate of this vertex is the mate
of `ψ` with the strand `P` laid around it, crossing the strand `H` by `c`. -/
theorem contractLeg_dress {H H' P Q W L P' : C} (e : H ⊗ H' ⟶ 𝟙_ C) (c : H ⊗ P ⟶ P ⊗ H)
    (c' : P ⊗ H' ⟶ H' ⊗ P)
    (hc : H ◁ c' ≫ (α_ H H' P).inv ≫ e ▷ P ≫ (λ_ P).hom =
      (α_ H P H').inv ≫ c ▷ H' ≫ (α_ P H H').hom ≫ P ◁ e ≫ (ρ_ P).hom)
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (ψ : 𝟙_ C ⟶ H' ⊗ W) :
    contractLeg e (cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P H' W).inv ≫ c' ▷ W ≫ (α_ H' P W).hom ≫
        H' ◁ t ≫ (α_ H' L P').inv) ▷ Q ≫ (α_ (H' ⊗ L) P' Q).hom ≫ (H' ⊗ L) ◁ ev ≫
        (ρ_ (H' ⊗ L)).hom) =
      crossClose c cl ev t (contractLeg e ψ) := by
  unfold contractLeg crossClose
  calc
    _ = 𝟙 _ ⊗≫ H ◁ cl ⊗≫ H ◁ ((P ◁ ψ) ▷ Q) ⊗≫ H ◁ ((c' ▷ W) ▷ Q) ⊗≫
          ((H ⊗ H') ◁ (t ▷ Q ≫ (α_ L P' Q).hom ≫ L ◁ ev ≫ (ρ_ L).hom) ≫ e ▷ L) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ H ◁ cl ⊗≫ H ◁ ((P ◁ ψ) ▷ Q) ⊗≫
          (((H ◁ c' ≫ (α_ H H' P).inv ≫ e ▷ P ≫ (λ_ P).hom) ▷ W) ▷ Q) ⊗≫
          (t ▷ Q ≫ (α_ L P' Q).hom ≫ L ◁ ev ≫ (ρ_ L).hom) := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ H ◁ cl ⊗≫ (((H ⊗ P) ◁ ψ ≫ c ▷ (H' ⊗ W)) ▷ Q) ⊗≫ (((P ◁ e) ▷ W) ▷ Q) ⊗≫
          (t ▷ Q ≫ (α_ L P' Q).hom ≫ L ◁ ev ≫ (ρ_ L).hom) := by
      rw [hc]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

end Mate

section Evaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- If the evaluation of the dual of `X` with the double dual and the pivotal isomorphism of
`X` commute with crossings of `X`, its dual and its double dual with a strand `U`, then so does
the evaluation `X ⊗ Xᘁ ⟶ 𝟙` of the pivotal structure. -/
theorem pivotalEvaluation_comm_of_comm {X U : C} (b : X ⊗ U ⟶ U ⊗ X)
    (b' : (Xᘁ : C) ⊗ U ⟶ U ⊗ (Xᘁ : C)) (b'' : ((Xᘁ : C)ᘁ : C) ⊗ U ⟶ U ⊗ ((Xᘁ : C)ᘁ : C))
    (h1 : ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) U).hom ≫ ((Xᘁ : C)ᘁ : C) ◁ b' ≫
        (α_ ((Xᘁ : C)ᘁ : C) U (Xᘁ : C)).inv ≫ b'' ▷ (Xᘁ : C) ≫
        (α_ U ((Xᘁ : C)ᘁ : C) (Xᘁ : C)).hom) ≫ U ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))
    (h2 : (PivotalCategoryB.pivotalIso X).hom ▷ U ≫ b'' =
      b ≫ U ◁ (PivotalCategoryB.pivotalIso X).hom) :
    pivotalEvaluation X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      (α_ X (Xᘁ : C) U).hom ≫ X ◁ b' ≫ (α_ X U (Xᘁ : C)).inv ≫ b ▷ (Xᘁ : C) ≫
        (α_ U X (Xᘁ : C)).hom ≫ U ◁ pivotalEvaluation X := by
  dsimp only [pivotalEvaluation]
  rw [comp_whiskerRight, Category.assoc, h1]
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h2,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp]

end Evaluation

section Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

open DrinfeldCenter in
/-- **The evaluation of the pivotal structure is a morphism of the centre.** The evaluation
`Z ⊗ Zᘁ ⟶ 𝟙` of the pivotal structure, on the object under an object `Z` of the Drinfeld
centre, commutes with the half-braidings of `Z` and of its dual. -/
theorem pivotalEvaluation_comm (Z : DrinfeldCenter C) (U : C) :
    pivotalEvaluation ((forget C).obj Z) ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      (α_ ((forget C).obj Z) (((forget C).obj Z)ᘁ : C) U).hom ≫
        (forget C).obj Z ◁ (halfBraiding (Zᘁ : DrinfeldCenter C) U).hom ≫
        (α_ ((forget C).obj Z) U (((forget C).obj Z)ᘁ : C)).inv ≫
        (halfBraiding Z U).hom ▷ (((forget C).obj Z)ᘁ : C) ≫
        (α_ U ((forget C).obj Z) (((forget C).obj Z)ᘁ : C)).hom ≫
        U ◁ pivotalEvaluation ((forget C).obj Z) :=
  pivotalEvaluation_comm_of_comm (halfBraiding Z U).hom
    (halfBraiding (Zᘁ : DrinfeldCenter C) U).hom
    (halfBraiding ((Zᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) U).hom
    (HalfBraiding.evaluation_comm (X := (((forget C).obj Z)ᘁ : C))
      (Sigma.snd (Zᘁ : DrinfeldCenter C)) ((((forget C).obj Z)ᘁ : C)ᘁ : C) U)
    (pivotalIso_hom_comm Z U)

open DrinfeldCenter in
/-- The pairing of an object of the centre with its dual by the evaluation of the pivotal
structure carries the inverse of the half-braiding of the dual to the half-braiding of the
object. -/
theorem whiskerLeft_halfBraiding_rightDual_inv_comp_pivotalEvaluation (Z : DrinfeldCenter C)
    (P : C) :
    (forget C).obj Z ◁ (halfBraiding (Zᘁ : DrinfeldCenter C) P).inv ≫
        (α_ ((forget C).obj Z) (((forget C).obj Z)ᘁ : C) P).inv ≫
        pivotalEvaluation ((forget C).obj Z) ▷ P ≫ (λ_ P).hom =
      (α_ ((forget C).obj Z) P (((forget C).obj Z)ᘁ : C)).inv ≫
        (halfBraiding Z P).hom ▷ (((forget C).obj Z)ᘁ : C) ≫
        (α_ P ((forget C).obj Z) (((forget C).obj Z)ᘁ : C)).hom ≫
        P ◁ pivotalEvaluation ((forget C).obj Z) ≫ (ρ_ P).hom :=
  whiskerLeft_inv_comp_pairing_of_comm (pivotalEvaluation ((forget C).obj Z))
    (halfBraiding Z P).hom (halfBraiding (Zᘁ : DrinfeldCenter C) P) (pivotalEvaluation_comm Z P)

end Center

section Adjunct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The vertex of a string net that a vertex colour of the Turaev–Viro model gives, for a
2-cell of an extended surface whose disc is coloured by the dual of the boundary value: for an
ordinary 2-cell the vertex colour itself, and for an embedded disc with the boundary value `Z`,
whose vertex colour is a morphism from the unit object to the product of the object under the
dual of `Z` with the word `W` of the sides, the morphism from the object under `Z` to `W`
obtained by joining a strand coloured by `Z` to the first leg with the evaluation `Z ⊗ Zᘁ ⟶ 𝟙`
of the pivotal structure. -/
noncomputable def discAdjunct : ∀ (y : Option (DrinfeldCenter C)) {W : C}
    (_ : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W), discSource y ⟶ W
  | none, _, ψ => ψ
  | some Z, _, ψ => contractLeg (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z)) ψ

/-- The vertex of the string net of a vertex colour is natural in the word of the sides of the
2-cell. -/
theorem discAdjunct_comp_discMap : ∀ (y : Option (DrinfeldCenter C)) {W W' : C}
    (ψ : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W) (g : W ⟶ W'),
    discAdjunct y (ψ ≫ discMap (y.map fun Z => (Zᘁ : DrinfeldCenter C)) g) =
      discAdjunct y ψ ≫ g
  | none, _, _, _, _ => rfl
  | some Z, _, _, ψ, g =>
    contractLeg_comp_whiskerLeft (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z)) ψ g

/-- Every vertex of a string net comes from exactly one vertex colour. -/
theorem discAdjunct_bijective : ∀ (y : Option (DrinfeldCenter C)) (W : C),
    Function.Bijective (discAdjunct y (W := W))
  | none, _ => Function.bijective_id
  | some Z, _ =>
    ⟨contractLeg_signedPairing_injective false ((DrinfeldCenter.forget C).obj Z),
      fun φ => ⟨pivotalCoevaluation ((DrinfeldCenter.forget C).obj Z) ≫
          (((DrinfeldCenter.forget C).obj Z)ᘁ : C) ◁ φ,
        (contractLeg_comp_whiskerLeft (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z))
          (pivotalCoevaluation ((DrinfeldCenter.forget C).obj Z)) φ).trans
          ((congrArg (· ≫ φ) (contractLeg_pivotalEvaluation_pivotalCoevaluation
            ((DrinfeldCenter.forget C).obj Z))).trans (Category.id_comp φ))⟩⟩

variable [Preadditive C] [MonoidalPreadditive C]

/-- The vertex of the string net of a vertex colour is additive in the vertex colour. -/
theorem discAdjunct_add : ∀ (y : Option (DrinfeldCenter C)) {W : C}
    (ψ ψ' : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W),
    discAdjunct y (ψ + ψ') = discAdjunct y ψ + discAdjunct y ψ'
  | none, _, _, _ => rfl
  | some Z, _, ψ, ψ' =>
    contractLeg_add (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z)) ψ ψ'

/-- The vertex of the string net of a vertex colour is homogeneous in the vertex colour. -/
theorem discAdjunct_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] :
    ∀ (y : Option (DrinfeldCenter C)) {W : C} (c : k)
      (ψ : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W),
      discAdjunct y (c • ψ) = c • discAdjunct y ψ
  | none, _, _, _ => rfl
  | some Z, _, c, ψ =>
    contractLeg_smul (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z)) c ψ

/-- The linear equivalence between the vertex colours of a 2-cell of an extended surface whose
disc is coloured by the dual of the boundary value `y` and the vertices of string nets with
the boundary value `y`: `StringNet.discAdjunct`. -/
noncomputable def discAdjunctEquiv (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    (y : Option (DrinfeldCenter C)) (W : C) :
    (𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W) ≃ₗ[k] (discSource y ⟶ W) :=
  LinearEquiv.ofBijective
    { toFun := discAdjunct y
      map_add' := discAdjunct_add y
      map_smul' := discAdjunct_smul y }
    (discAdjunct_bijective y W)

/-- The linear equivalence of vertex colours and vertices is `StringNet.discAdjunct`. -/
@[simp]
theorem discAdjunctEquiv_apply (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    (y : Option (DrinfeldCenter C)) (W : C)
    (ψ : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W) :
    discAdjunctEquiv k y W ψ = discAdjunct y ψ :=
  rfl

end Adjunct

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- **The tube over an embedded disc is the loop around the marked point.** The vertex colour
of a 2-cell with a loop around every vertex, for the discs coloured by the duals of the
boundary values (`StringNet.discCornerVertex`, where the loop around the marked point crosses
the leg of the disc by the inverse half-braiding of the dual), gives the vertex of the string
net with the loops (`StringNet.extendedCornerVertex`, where the loop crosses the strand from
the marked point by the half-braiding of the boundary value) of the vertex that the vertex
colour gives. -/
theorem discAdjunct_discCornerVertex (a : V → C) (X : E → C) (f : F) :
    ∀ (y : Option (DrinfeldCenter C))
      (ψ : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C))
        (boundaryWord M o base X f)),
      discAdjunct y
          (discCornerVertex o base a X f (y.map fun Z => (Zᘁ : DrinfeldCenter C)) ψ) =
        extendedCornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f y
          (discAdjunct y ψ)
  | none, _ => rfl
  | some Z, ψ =>
    (contractLeg_comp_whiskerLeft (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z)) _
      (listMap (loopConv o a X) (walk M (base f)))).trans
      (congrArg (· ≫ listMap (loopConv o a X) (walk M (base f)))
        (contractLeg_dress (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z))
          (DrinfeldCenter.halfBraiding Z ((a (M.vert (base f)))ᘁ)).hom
          (DrinfeldCenter.halfBraiding (Zᘁ : DrinfeldCenter C) ((a (M.vert (base f)))ᘁ)).inv
          (whiskerLeft_halfBraiding_rightDual_inv_comp_pivotalEvaluation Z _)
          (pivotalCoevaluation (a (M.vert (base f))))
          (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
              (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
            ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ))
          (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
            (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
            (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
            (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)) ψ))

end Corner

section Class

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (DrinfeldCenter C))

/-- The class of the string net of a tensor product of vertex colours: for the boundary values
`Y` of the embedded discs, the linear map from the tensor product over the 2-cells of the
spaces of vertex colours, for the discs coloured by the duals of the boundary values and the
labels `X` of the edges, to the string-net space of the extended surface with the boundary
values `Y`, that takes a pure tensor to the class of the graph dual to the decomposition with
the colours `X` on its strands and the vertices that the vertex colours give
(`StringNet.discAdjunct`). -/
noncomputable def discGraphClass (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
      (boundaryWord M o base X f))) →ₗ[k] extendedSpace k C M o base Y :=
  PiTensorProduct.lift (extendedMkMultilinear k M o base Y X) ∘ₗ
    PiTensorProduct.map fun f => (discAdjunctEquiv k (Y f) (boundaryWord M o base X f) :
      (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        (boundaryWord M o base X f)) →ₗ[k] (discSource (Y f) ⟶ boundaryWord M o base X f))

/-- The class of the string net of a pure tensor of vertex colours. -/
theorem discGraphClass_tprod (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
      (boundaryWord M o base X f)) :
    discGraphClass k M o base Y X (PiTensorProduct.tprod k ψ) =
      extendedMk k M o base Y X fun f => discAdjunct (Y f) (ψ f) := by
  rw [discGraphClass, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.lift.tprod]
  rfl

/-- **The prisms and the tubes of the cylinder add a loop around every vertex of the string
net.** The class of the string net of the vertex colours with a loop coloured `a v` around
every vertex `v`, for the discs coloured by the duals of the boundary values, is the image of
the class of the string net of the vertex colours under the operator that adds the loops. -/
theorem discGraphClass_discLoopsTensor (a : V → C) (X : E → C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
      (boundaryWord M o base X f))) :
    discGraphClass k M o base Y (loopColour o a X)
        (discLoopsTensor k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) a X
          x) =
      extendedLoops k M o base Y a (discGraphClass k M o base Y X x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul]
    congr 1
    have h : discLoopsTensor k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        a X (PiTensorProduct.tprod k ψ) =
        PiTensorProduct.tprod k fun f => discCornerVertex o base a X f
          ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) (ψ f) :=
      PiTensorProduct.map_tprod _ _
    rw [h, discGraphClass_tprod, discGraphClass_tprod]
    refine Eq.trans ?_
      (extendedLoops_mk k M o base Y a X fun f => discAdjunct (Y f) (ψ f)).symm
    congr 1
    funext f
    exact discAdjunct_discCornerVertex o base a X f (Y f) (ψ f)
  | add x y hx hy => simp only [map_add, hx, hy]

end Class

end StringNet
