import Canon.Lemmas.StringNet.DiscAdjunct
import Canon.Lemmas.StringNet.ExtendedCylinder
import Canon.Lemmas.StringNet.ExtendedCylinderDualPair
import Canon.Lemmas.StringNet.Project

/-!
# The cylinder operator of an extended surface adds a loop around every vertex

Let `Y` be boundary values in the Drinfeld centre for the embedded discs of an extended
surface. A vector of the state space of the surface whose discs are coloured by the duals of
the boundary values gives a string net with the boundary values `Y`: the graph dual to the
decomposition, with the vertices that its vertex colours give (`StringNet.discGraphClass`).
This file shows that a map of this kind from the state space to the string-net space of the
surface without the vertices carries the cylinder operator `TuraevViro.cylinderOperator`
to the operator that adds a loop around every vertex, coloured by the sum of the simple objects
weighted by their dimensions and divided by the sum of the squares of the dimensions. As on a
surface without discs, the sum over the labellings of the top edges and over the dual bases of
the vertical 2-cells is the completeness relation on every strand of the graph with the loops,
and the prisms and the tubes add the loops.

## Main statements

* `StringNet.extendedMk_comp_signedMap`: a family of pairs of morphisms on the strands of a
  string net is moved to one end of the strands.
* `StringNet.sum_prod_smul_discGraphClass_discProject`: completeness in the string-net space of
  an extended surface.
* `StringNet.comp_cylinderOperator_eq_finsum_smul_extendedLoops_comp`: the image of
  the cylinder operator in the string-net space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Function Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

section Slide

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- A family of pairs of morphisms `β e : X e ⟶ X' e`, `γ e : X' e ⟶ X e` absorbed in the
vertices of a coloured graph on an extended surface, `β e` at the end of the strand across `e`
where it leaves a 2-cell with the colour `X e` and the dual of `γ e` at the other end, gives
the class of the graph in whose vertices the composites `β e ≫ γ e` are absorbed at the first
end. -/
theorem extendedMk_comp_signedMap {X X' : E → C} (β : ∀ e, X e ⟶ X' e) (γ : ∀ e, X' e ⟶ X e)
    (φ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedMk k M o base Y X' (fun f => φ f ≫
        listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d))) (walk M (base f))) =
      extendedMk k M o base Y X (fun f => φ f ≫
        listMap (fun d => signedMap (o.1 d) (β (M.edge d) ≫ γ (M.edge d)) (𝟙 (X (M.edge d))))
          (walk M (base f))) := by
  have hS : ∀ (s : Bool) {A B : C} (b : A ⟶ B) (c : B ⟶ A),
      (signedToMixed s A ≫ mixedMap s b (𝟙 A)) ≫ toSource s c = signedMap s b c := by
    intro s A B b c
    cases s
    · exact (congrArg (· ≫ cᘁ) ((Category.id_comp _).trans rightAdjointMate_id)).trans
        (Category.id_comp _)
    · exact (Category.comp_id _).trans (Category.id_comp _)
  have hT : ∀ (s : Bool) {A B : C} (b : A ⟶ B) (c : B ⟶ A),
      (signedToMixed s A ≫ mixedMap s b (𝟙 A)) ≫ toTarget s c = signedMap s (b ≫ c) (𝟙 A) := by
    intro s A B b c
    cases s
    · exact (Category.comp_id _).trans (Category.id_comp _)
    · exact congrArg (· ≫ c) (Category.id_comp b)
  have h := extendedMk_slide (k := k) (M := M) (o := o) (base := base) (Y := Y) γ
    (fun f => φ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d)) ≫
      mixedMap (o.1 d) (β (M.edge d)) (𝟙 (X (M.edge d)))) (walk M (base f)))
  simp only [Category.assoc, ← listMap_comp, hS, hT] at h
  exact h

end Slide

section Signed

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] in
/-- The identity acts behind the leg of an embedded disc as the identity. -/
theorem discMap_id : ∀ (y : Option (Center C)) (W : C), discMap y (𝟙 W) = 𝟙 (discWord y W)
  | none, _ => rfl
  | some y, W => MonoidalCategory.whiskerLeft_id y.1 W

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The family of pairs of identities acts on the vertex colours as the identity. -/
theorem discSignedMap_id (X : E → C) :
    discSignedMap k M o base Y (fun e => 𝟙 (X e)) (fun e => 𝟙 (X e)) = LinearMap.id := by
  unfold discSignedMap
  rw [← PiTensorProduct.map_id]
  congr 1
  funext f
  refine LinearMap.ext fun x => ?_
  have h : (fun d => signedMap (o.1 d) (𝟙 (X (M.edge d))) (𝟙 (X (M.edge d)))) =
      fun d => 𝟙 (leg M o X d) :=
    funext fun d => signedMap_id _ _
  rw [Linear.rightComp_apply, h, listMap_id, discMap_id, Category.comp_id, LinearMap.id_apply]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The action of a family of pairs of morphisms on a pure tensor of vertex colours. -/
theorem discSignedMap_tprod {X X' : E → C} (β : ∀ e, X e ⟶ X' e) (γ : ∀ e, X' e ⟶ X e)
    (ψ : ∀ f : F, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) :
    discSignedMap k M o base Y β γ (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k fun f => ψ f ≫ discMap (Y f)
        (listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d)))
          (walk M (base f))) :=
  PiTensorProduct.map_tprod _ _

end Signed

section Complete

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)

include hbase in
/-- The completeness relation on every strand, on the vertex colours of an extended surface:
the sum, over the labellings `l` of the edges by classes of simple objects and over the choices
of a member of the chosen dual pair of families for the trace pairing of the morphisms
`X e ⟶ (l e).out` with the morphisms `(l e).out ⟶ X e`, of the action of the composites of the
pairs at the ends of the strands where they leave a 2-cell with the colour `X e`, weighted by
the product of the dimensions of the labels, is the identity. -/
theorem sum_prod_smul_sum_discSignedMap [Fintype E] [DecidableEq E] [Fintype (SimpleClass C)]
    (Y : F → Option (Center C)) (X : E → C) :
    ∑ l : E → SimpleClass C, (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
        ∑ α : ∀ e, Fin (Module.finrank k (X e ⟶ (l e).out)),
          discSignedMap k M o base Y
            (fun e => traceBasis k (X e) (l e).out (α e) ≫
              traceDualBasis k (X e) (l e).out (α e)) (fun e => 𝟙 (X e)) =
      LinearMap.id := by
  have hc : ∀ e, (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
      ∑ i, traceBasis k (X e) a.out i ≫ traceDualBasis k (X e) a.out i) = 𝟙 (X e) := fun e =>
    sum_scalarDim_smul_sum_comp k ‹_› (X e) (fun a => traceDualBasis k (X e) a.out)
      (fun a => traceBasis k (X e) a.out)
      (fun a => isDualPair_tracePairing_symm k (isDualPair_traceBasis k (X e) a.out))
  have h1 := (discSignedMultilinear k M o base Y hbase X X).map_sum
    (fun e (a : SimpleClass C) => PivotalCategoryB.scalarDim k a.out •
      ∑ i, traceBasis k (X e) a.out i ≫ traceDualBasis k (X e) a.out i)
  have h0 : discSignedMultilinear k M o base Y hbase X X (fun e =>
      ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
        ∑ i, traceBasis k (X e) a.out i ≫ traceDualBasis k (X e) a.out i)
      (fun e => 𝟙 (X e)) = LinearMap.id := by
    rw [funext hc]
    exact discSignedMap_id k M o base Y X
  rw [← h0, h1, _root_.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum, _root_.smul_apply,
    _root_.sum_apply]
  rfl

variable (Y : F → Option (DrinfeldCenter C))

omit [IsAlgClosed k] [IsFusion k C] in
/-- The class of the string net of vertex colours on whose strands a family of pairs of
morphisms `β e : X e ⟶ X' e`, `γ e : X' e ⟶ X e` has acted is the class of the string net of
the vertex colours with the colours `X` on which the composites `β e ≫ γ e` have acted. -/
theorem discGraphClass_discSignedMap {X X' : E → C} (β : ∀ e, X e ⟶ X' e)
    (γ : ∀ e, X' e ⟶ X e)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
      (boundaryWord M o base X f))) :
    discGraphClass k M o base Y X'
        (discSignedMap k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) β γ
          x) =
      discGraphClass k M o base Y X
        (discSignedMap k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
          (fun e => β e ≫ γ e) (fun e => 𝟙 (X e)) x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul]
    congr 1
    rw [discSignedMap_tprod, discSignedMap_tprod, discGraphClass_tprod, discGraphClass_tprod]
    have h := extendedMk_comp_signedMap k o base Y β γ fun f => discAdjunct (Y f) (ψ f)
    simp only [discAdjunct_comp_discMap]
    exact h
  | add x y hx hy => simp only [map_add, hx, hy]

include hbase in
/-- **Completeness in the string-net space of an extended surface.** The class of the string
net of vertex colours is the sum, over the labellings `l` of the edges by classes of simple
objects, of the classes of the string nets of the vertex colours obtained from them by the
vertical 2-cells that change the colours to `l`, weighted by the product of the dimensions of
the labels. -/
theorem sum_prod_smul_discGraphClass_discProject [Fintype E] [DecidableEq E]
    [Fintype (SimpleClass C)] (X : E → C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
      (boundaryWord M o base X f))) :
    ∑ l : E → SimpleClass C, (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
        discGraphClass k M o base Y (fun e => (l e).out)
          (discProject k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) X
            (fun e => (l e).out) x) =
      discGraphClass k M o base Y X x := by
  have h := congrArg
    (fun T : (⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        (boundaryWord M o base X f))) →ₗ[k]
        ⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
          (boundaryWord M o base X f)) => discGraphClass k M o base Y X (T x))
    (sum_prod_smul_sum_discSignedMap k M o base hbase
      (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) X)
  simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hp : discProject k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) X
      (fun e => (l e).out) =
      ∑ α : ∀ e, Fin (Module.finrank k (X e ⟶ (l e).out)),
        discSignedMap k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
          (fun e => traceBasis k (X e) (l e).out (α e))
          (fun e => traceDualBasis k (X e) (l e).out (α e)) := by
    unfold discProject
    rw [finsum_eq_sum_of_fintype]
    rfl
  rw [hp, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ => discGraphClass_discSignedMap k M o base Y _ _ x

end Complete

section Cylinder

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (DrinfeldCenter C))

/-- **The cylinder operator of an extended surface adds loops around the vertices.** Let `Y`
be boundary values for the embedded discs and `r i` a square root of the dimension of the
simple object `i`. Let `π` be a linear map from the state space of the extended surface whose
discs are coloured by the duals of the boundary values to the string-net space of the surface
without the vertices that sends a vector with the labelling `l` to the class of its string net,
times the product over the edges `e` of `r (l e)`. Then `π` after the cylinder operator is the
sum, over the colourings `κ` of the vertices by classes of simple objects, of the operators
that add a loop coloured `κ v` around every vertex `v`, weighted by the product of the
dimensions of the `κ v` and by the inverse of the sum of the squares of the dimensions for
every vertex, after `π`. -/
theorem comp_cylinderOperator_eq_finsum_smul_extendedLoops_comp
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (π : extendedStateSpace k C M o base
        (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) →ₗ[k]
      extendedSpace k C M o base.1 Y)
    (hπ : ∀ (l : E → SimpleClass C)
      (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        (boundaryWord M o base.1 (fun e => (l e).out) f))),
      π (discLabelIncl k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) l x) =
        (∏ᶠ e, r.1 (l e)) • discGraphClass k M o base.1 Y (fun e => (l e).out) x) :
    π ∘ₗ TuraevViro.cylinderOperator k M o base
        (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          (extendedLoops k M o base.1 Y (fun v => (κ v).out) ∘ₗ π) := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  have hr2 : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  refine discLabelIncl_hom_ext k M o base _ fun l x => ?_
  rw [LinearMap.comp_apply, cylinderOperator_discLabelIncl, map_smul,
    LinearMap.smul_apply]
  congr 1
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul, hπ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← discGraphClass_discLoopsTensor,
    ← sum_prod_smul_discGraphClass_discProject k M o base.1 base.2 Y
      (loopColour o (fun v => (κ v).out) fun e => (l e).out)
      (discLoopsTensor k M o base.1 (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        (fun v => (κ v).out) (fun e => (l e).out) x),
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  rw [Finset.prod_mul_distrib]
  simp only [← hr2, Finset.prod_pow]
  ring

end Cylinder

end StringNet
