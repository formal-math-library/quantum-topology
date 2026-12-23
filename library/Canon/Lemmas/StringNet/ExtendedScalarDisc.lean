import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedSpace
import Canon.Lemmas.StringNet.ExtendedUnitDisc
import Canon.Lemmas.StringNet.PointedSkel

/-!
# Discs coloured by the unit object with a scalar half-braiding

A half-braiding of the unit object of `C` may be a scalar multiple of the unitors on some
objects: this is so for the objects of the Drinfeld centre of graded vector spaces that
correspond to the characters of the group. A disc of a combinatorial map coloured by such an
object of the centre has the vertices of an ordinary 2-cell, and a loop around its marked
point whose colour is crossed by a scalar is that scalar times the loop around an ordinary
vertex. This file shows that on the sphere with one vertex whose two faces are such discs the
relations that fill the vertex in are everything as soon as the two scalars of one loop of
nonzero dimension do not cancel.

## Main results

* `StringNet.discCornerDress_some_of_smul`: the vertex with loops of a disc whose strand is
  crossed by a scalar.
* `StringNet.extendedCrossRelations_loopSphere_eq_top_of_smul`: on the sphere with one vertex
  every class is a relation when the scalars of one loop do not cancel.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

section Cross

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A strand laid around a vertex is linear in the crossing with the incoming strand. -/
theorem crossClose_smul {P H W L P' Q : C} (r : k) (c : H ⊗ P ⟶ P ⊗ H) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (ψ : H ⟶ W) :
    crossClose (r • c) cl ev t ψ = r • crossClose c cl ev t ψ := by
  unfold crossClose
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight]

end Cross

section Dress

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- In a disc coloured by the unit object with a half-braiding that is `r` times the unitors
on the colour of the loop around the marked point, the vertex with loops is `r` times that of
an ordinary 2-cell. -/
theorem discCornerDress_some_of_smul (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (β : HalfBraiding (𝟙_ C)) (r : k)
    (hβ : (β.β ((a (M.vert (base f)))ᘁ)).hom =
      r • ((λ_ ((a (M.vert (base f)))ᘁ : C)).hom ≫ (ρ_ ((a (M.vert (base f)))ᘁ : C)).inv))
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    discCornerDress o base a κ X f (some ⟨𝟙_ C, β⟩) ψ = r • cornerDress o base a κ X f ψ := by
  change crossClose (β.β ((a (M.vert (base f)))ᘁ)).hom _ _ _ ψ = _
  rw [hβ, crossClose_smul, crossClose_unit]
  rfl

end Dress

section Sphere

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- On the sphere with one vertex whose two faces are discs coloured by the unit object, with
half-braidings that are `r 0` and `r 1` times the unitors on the dual of an object `A`, the
class of a graph with a closed loop coloured `A` around the vertex is, in the complement of
the vertex, `r 0 * r 1` times the dimension of `A` times the class of the graph, and across
the vertex it is the dimension of `A` times that class: the difference is a relation. -/
theorem smul_extendedMk_mem_extendedCrossRelations_loopSphere (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f)
    (β : Fin 2 → HalfBraiding (𝟙_ C)) (A : C) (r : Fin 2 → k)
    (hβ : ∀ f, ((β f).β (Aᘁ : C)).hom = r f • ((λ_ (Aᘁ : C)).hom ≫ (ρ_ (Aᘁ : C)).inv))
    (X : Fin 1 → C) (ψ : ∀ f : Fin 2, 𝟙_ C ⟶ boundaryWord loopSphere o base X f) :
    ((r 0 * r 1 - 1) * PivotalCategoryB.scalarDim k A) •
        extendedMk k loopSphere o base (fun f => some ⟨𝟙_ C, β f⟩) X ψ ∈
      extendedCrossRelations k C loopSphere o base fun f => some ⟨𝟙_ C, β f⟩ := by
  obtain rfl := orientation_loopSphere_eq o ho
  obtain rfl := base_loopSphere_eq base hbase
  have hmem := loopContraction_mem_extendedCrossRelations k C loopSphere loopSphereOrientation id
    (fun f => some ⟨𝟙_ C, β f⟩) A ⟨X, ψ⟩ 0 (𝟙 _) ((mem_walk_base_iff loopSphere hbase _ _).2 rfl)
  have hla : ∀ v : Fin 1, loopAt (loopSphere.vert 0) A v = A := fun v =>
    loopAt_of_eq (Subsingleton.elim _ _) A
  have h1 : mk k loopSphere loopSphereOrientation id
        (loopColour loopSphereOrientation (loopAt (loopSphere.vert 0) A) X) (fun f =>
          discCornerDress loopSphereOrientation id (loopAt (loopSphere.vert 0) A)
              (fun d => η_ (loopAt (loopSphere.vert 0) A
                (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _)
              X f (some ⟨𝟙_ C, β f⟩) (ψ f) ≫
            listMap (couponAt loopSphereOrientation (loopAt (loopSphere.vert 0) A) X 0 (𝟙 _))
              (walk loopSphere (id f)) ≫
            listMap (loopConv loopSphereOrientation (loopAt (loopSphere.vert 0) A) X)
              (walk loopSphere (id f))) =
      (∏ f, r f) • couponMk k loopSphereOrientation id (loopAt (loopSphere.vert 0) A)
        (fun d => η_ (loopAt (loopSphere.vert 0) A
          (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _) X ψ
        (couponAt loopSphereOrientation (loopAt (loopSphere.vert 0) A) X 0 (𝟙 _)) := by
    refine mk_eq_prod_smul _ _ r fun f => ?_
    have hf : ((β f).β ((loopAt (loopSphere.vert 0) A (loopSphere.vert (id f)))ᘁ : C)).hom =
        r f • ((λ_ _).hom ≫ (ρ_ _).inv) := by
      rw [hla]
      exact hβ f
    exact (congrArg (· ≫ _) (discCornerDress_some_of_smul loopSphereOrientation id _ _ _ f
      (β f) (r f) hf (ψ f))).trans (Linear.smul_comp ..)
  have h2 : couponMk k loopSphereOrientation id (loopAt (loopSphere.vert 0) A)
        (fun d => η_ (loopAt (loopSphere.vert 0) A
          (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _) X ψ
        (couponAt loopSphereOrientation (loopAt (loopSphere.vert 0) A) X 0 (𝟙 _)) =
      PivotalCategoryB.scalarDim k A • mk k loopSphere loopSphereOrientation id X ψ := by
    rw [couponMk_couponAt_id, loops_loopSphere k (IsFusion.unit_end (k := k) (C := C)),
      LinearMap.smul_apply, LinearMap.id_apply, hla]
  have h3 : mk k loopSphere loopSphereOrientation id X
        (fun f => ψ f ≫ listMap (legAt loopSphereOrientation X 0
          (traceLeft (loopAt (loopSphere.vert 0) A (loopSphere.vert 0))
            (leg loopSphere loopSphereOrientation X 0) (𝟙 _))) (walk loopSphere (id f))) =
      PivotalCategoryB.scalarDim k A • mk k loopSphere loopSphereOrientation id X ψ := by
    rw [traceLeft_id_eq_smul k (IsFusion.unit_end (k := k) (C := C)),
      mk_comp_listMap_legAt_smul loopSphereOrientation id hbase, legAt_id, hla]
    simp only [listMap_id, Category.comp_id]
  have h4 : (∏ f, r f) • couponMk k loopSphereOrientation id (loopAt (loopSphere.vert 0) A)
        (fun d => η_ (loopAt (loopSphere.vert 0) A
          (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _) X ψ
        (couponAt loopSphereOrientation (loopAt (loopSphere.vert 0) A) X 0 (𝟙 _)) -
        PivotalCategoryB.scalarDim k A • mk k loopSphere loopSphereOrientation id X ψ =
      ((r 0 * r 1 - 1) * PivotalCategoryB.scalarDim k A) •
        mk k loopSphere loopSphereOrientation id X ψ := by
    rw [h2, Fin.prod_univ_two, smul_smul, ← sub_smul]
    congr 1
    ring
  exact (congrArg (· ∈ _) ((congrArg₂ (· - ·) h1 h3).trans h4)).mp hmem

/-- On the sphere with one vertex whose two faces are discs coloured by the unit object, with
half-braidings that are `r 0` and `r 1` times the unitors on the dual of an object `A` of
nonzero dimension, every class is a relation that fills the vertex in when `r 0 * r 1 ≠ 1`. -/
theorem extendedCrossRelations_loopSphere_eq_top_of_smul (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f)
    (β : Fin 2 → HalfBraiding (𝟙_ C)) (A : C) (r : Fin 2 → k)
    (hβ : ∀ f, ((β f).β (Aᘁ : C)).hom = r f • ((λ_ (Aᘁ : C)).hom ≫ (ρ_ (Aᘁ : C)).inv))
    (hA : PivotalCategoryB.scalarDim k A ≠ 0) (hr : r 0 * r 1 ≠ 1) :
    extendedCrossRelations k C loopSphere o base (fun f => some ⟨𝟙_ C, β f⟩) = ⊤ := by
  rw [eq_top_iff, ← span_range_extendedMk]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨G, rfl⟩
  exact (Submodule.smul_mem_iff _ (mul_ne_zero (sub_ne_zero.2 hr) hA)).1
    (smul_extendedMk_mem_extendedCrossRelations_loopSphere k o ho base hbase β A r hβ G.1 G.2)

/-- On the sphere with one vertex whose two faces are discs coloured by the unit object, with
half-braidings that are `r 0` and `r 1` times the unitors on the dual of an object `A` of
nonzero dimension, the quotient by the relations that fill the vertex in is zero when
`r 0 * r 1 ≠ 1`. -/
theorem finrank_extendedSpace_quotient_loopSphere_of_smul (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f)
    (β : Fin 2 → HalfBraiding (𝟙_ C)) (A : C) (r : Fin 2 → k)
    (hβ : ∀ f, ((β f).β (Aᘁ : C)).hom = r f • ((λ_ (Aᘁ : C)).hom ≫ (ρ_ (Aᘁ : C)).inv))
    (hA : PivotalCategoryB.scalarDim k A ≠ 0) (hr : r 0 * r 1 ≠ 1) :
    Module.finrank k (extendedSpace k C loopSphere o base (fun f => some ⟨𝟙_ C, β f⟩) ⧸
      extendedCrossRelations k C loopSphere o base fun f => some ⟨𝟙_ C, β f⟩) = 0 := by
  have htop := extendedCrossRelations_loopSphere_eq_top_of_smul k o ho base hbase β A r hβ hA hr
  have hsub : Subsingleton (extendedSpace k C loopSphere o base (fun f => some ⟨𝟙_ C, β f⟩) ⧸
      extendedCrossRelations k C loopSphere o base fun f => some ⟨𝟙_ C, β f⟩) :=
    Submodule.Quotient.subsingleton_iff.2 htop
  exact Module.finrank_zero_of_subsingleton

end Sphere

end StringNet
