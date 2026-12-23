import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.PointedSkelClass
import Canon.Lemmas.StringNet.PointedSkelEdgeMove
import Canon.Lemmas.StringNet.Walk

/-!
# The string-net space of an annulus in the pointed category of a group

In the pointed category `TensorCat.PointedSkel k A` of a group `A` a coloured graph dual to a
cell decomposition is a labelling of the edges by elements of `A` with a scalar at every face,
and the scalar at a face vanishes unless the product of the labels around the face is `1`. When
the labellings with this property are the constant ones, the string-net space has one basis
vector for every element of `A`. This is the case for the sphere without two points, an annulus,
cut by three or by two edges between the two points: the basis vectors are the loops around the
annulus.

## Main definitions

* `StringNet.loopEquiv`: the string-net space of a map whose flat labellings are the constant
  ones, as the space of finitely supported functions on the group.
* `StringNet.bigonSphereOrientation`, `StringNet.thetaCutBase`, `StringNet.bigonCutBase`: the
  orientation and the first sides of the faces of the sphere with two vertices and two edges,
  and of the theta graph, for which the first map is the second one with the edge of the dart
  `2` erased.
* `StringNet.thetaLoopEquiv`, `StringNet.bigonLoopEquiv`: the string-net spaces of the two maps.

## Main results

* `StringNet.labelIncl_labelTprod_ne_zero`: a tensor product of vertex colours with scalars
  that do not vanish is not zero in the state space.
* `StringNet.bigonLoopEquiv_mk_eraseEdgeVertex`: the coordinates of the class of a coloured graph
  dual to the theta graph after the edge of the dart `2` is erased.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat TensorCat.PointedSkel CombinatorialMapB

section General

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Fintype D] [Fintype F] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : F → D}

/-- The class of a coloured graph whose labels are all equal to the label of the edge `e₀`
whenever no scalar vanishes is the product of its scalars times the class of the constant
labelling with unit scalars. -/
theorem mk_pointed_eq_smul_const (hbase : ∀ f, M.face (base f) = f) (e₀ : E)
    (hflat : ∀ X : E → PointedSkel k A, (∀ f, (boundaryWord M o base X f).as = 1) →
      ∀ e, (X e).as = (X e₀).as)
    (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    mk k M o base X ψ =
      (∏ f, (ψ f).1) • mk k M o base (fun _ => (⟨(X e₀).as⟩ : PointedSkel k A))
        (unitVertex M o base _) := by
  rw [mk_pointed_eq_smul X ψ]
  by_cases h0 : ∏ f, (ψ f).1 = 0
  · rw [h0, zero_smul, zero_smul]
  · have hfl : ∀ f, (boundaryWord M o base X f).as = 1 := fun f => by
      by_contra hf
      exact h0 (Finset.prod_eq_zero (Finset.mem_univ f)
        (PointedSkel.val_eq_zero (ψ f) fun h => hf h.symm))
    have hX := hflat X hfl
    have hfl' : ∀ f, (boundaryWord M o base (fun _ => (⟨(X e₀).as⟩ : PointedSkel k A)) f).as =
        1 := fun f => by
      rw [← hfl f, boundaryWord_as, boundaryWord_as]
      simp only [hX]
    congr 1
    refine mk_pointed_eq_mk hbase hX ?_
    rw [Finset.prod_congr rfl fun f _ => unitVertex_val (hfl f),
      Finset.prod_congr rfl fun f _ => unitVertex_val (hfl' f)]

/-- The string-net space of a cell decomposition in which a labelling of the edges by elements
of the group has trivial product around every face exactly when it is constant: the classes of
the constant labellings with unit scalars form a basis, and the class of a coloured graph has
the product of its scalars as its coordinate at the label of the edge `e₀`. -/
noncomputable def loopEquiv (hbase : ∀ f, M.face (base f) = f) (e₀ : E)
    (hflat : ∀ X : E → PointedSkel k A, (∀ f, (boundaryWord M o base X f).as = 1) →
      ∀ e, (X e).as = (X e₀).as)
    (hconst : ∀ (g : A) (f : F),
      (boundaryWord M o base (fun _ => (⟨g⟩ : PointedSkel k A)) f).as = 1) :
    space k (PointedSkel k A) M o base ≃ₗ[k] (A →₀ k) :=
  LinearEquiv.ofLinearMap
    (Finsupp.lmapDomain k k (fun l : E → A => l e₀) ∘ₗ pointedCoeff k M o base hbase)
    (Finsupp.lift _ k A fun g =>
      mk k M o base (fun _ => (⟨g⟩ : PointedSkel k A)) (unitVertex M o base _))
    (by
      refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
        Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, pointedCoeff_mk,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [Finset.prod_congr rfl fun f _ => unitVertex_val (hconst g f), Finset.prod_const_one])
    (by
      refine hom_ext fun X ψ => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pointedCoeff_mk, LinearMap.id_apply,
        mk_pointed_eq_smul_const hbase e₀ hflat X ψ]
      simp)

/-- The coordinates of the class of a coloured graph: the product of its scalars, at the label
of the edge `e₀`. -/
@[simp]
theorem loopEquiv_mk (hbase : ∀ f, M.face (base f) = f) (e₀ : E)
    (hflat : ∀ X : E → PointedSkel k A, (∀ f, (boundaryWord M o base X f).as = 1) →
      ∀ e, (X e).as = (X e₀).as)
    (hconst : ∀ (g : A) (f : F),
      (boundaryWord M o base (fun _ => (⟨g⟩ : PointedSkel k A)) f).as = 1)
    (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    loopEquiv hbase e₀ hflat hconst (mk k M o base X ψ) =
      Finsupp.single (X e₀).as (∏ f, (ψ f).1) := by
  simp [loopEquiv]

end General

/-! ### The theta graph and the two edges between two vertices -/

section Annulus

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- The orientation of the two edges between two vertices of the sphere with positive darts
`0` and `1`, the darts at the vertex `0`. -/
def bigonSphereOrientation : Orientation bigonSphere :=
  ⟨![true, true, false, false], by decide⟩

/-- First sides of the three faces of the theta graph on the sphere: the darts `2` and `5` of
the edge `2` for the two faces at that edge, and the dart `0` for the third face. -/
def thetaCutBase : Fin 3 → Fin 6 :=
  ![0, 5, 2]

/-- First sides of the two faces of the sphere with two vertices and two edges: the dart `0`,
and the dart `2` that comes after the erased dart `2` of the theta graph on the face made of
two faces of the theta graph. -/
def bigonCutBase : Fin 2 → Fin 4 :=
  ![0, 2]

/-- The first sides `thetaCutBase` are sides of their faces. -/
theorem thetaCutBase_face : ∀ f, thetaSphere.face (thetaCutBase f) = f := by decide

/-- The first sides `bigonCutBase` are sides of their faces. -/
theorem bigonCutBase_face : ∀ f, bigonSphere.face (bigonCutBase f) = f := by decide

/-- The faces of the theta graph on the sphere, walked from the sides `thetaCutBase`. -/
theorem walk_thetaCutBase (f : Fin 3) :
    walk thetaSphere (thetaCutBase f) = ![[0, 4], [5, 1], [2, 3]] f := by
  fin_cases f
  · rw [walk_eq_iterate (n := 2) thetaSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 2) thetaSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 2) thetaSphere (by norm_num) (by decide) (by decide)]
    decide

/-- The faces of the sphere with two vertices and two edges, walked from the sides
`bigonCutBase`. -/
theorem walk_bigonCutBase (f : Fin 2) :
    walk bigonSphere (bigonCutBase f) = ![[0, 3], [2, 1]] f := by
  fin_cases f
  · rw [walk_eq_iterate (n := 2) bigonSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 2) bigonSphere (by norm_num) (by decide) (by decide)]
    decide

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The products of the labels around the three faces of the theta graph. -/
theorem boundaryWord_thetaCut_as (X : Fin 3 → PointedSkel k A) (f : Fin 3) :
    (boundaryWord thetaSphere thetaSphereOrientation thetaCutBase X f).as =
      ![(X 0).as * (X 1).as⁻¹, (X 2).as⁻¹ * (X 1).as, (X 2).as * (X 0).as⁻¹] f := by
  rw [boundaryWord_as, walk_thetaCutBase]
  fin_cases f <;> simp [thetaSphereOrientation, thetaSphere, ofTables]

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The products of the labels around the two faces of the sphere with two vertices and two
edges. -/
theorem boundaryWord_bigonCut_as (X : Fin 2 → PointedSkel k A) (f : Fin 2) :
    (boundaryWord bigonSphere bigonSphereOrientation bigonCutBase X f).as =
      ![(X 0).as * (X 1).as⁻¹, (X 0).as⁻¹ * (X 1).as] f := by
  rw [boundaryWord_as, walk_bigonCutBase]
  fin_cases f <;> simp [bigonSphereOrientation, bigonSphere, ofTables]

variable (k A) in
/-- The string-net space of the sphere without the two vertices of the theta graph, an annulus:
the loops around the annulus labelled by the elements of the group form a basis, and the class
of a coloured graph has the product of its scalars as its coordinate at the label of the edge
`0`. -/
noncomputable def thetaLoopEquiv :
    space k (PointedSkel k A) thetaSphere thetaSphereOrientation thetaCutBase ≃ₗ[k] (A →₀ k) :=
  loopEquiv thetaCutBase_face 0
    (fun X hX e => by
      have h0 := hX 0
      have h2 := hX 2
      rw [boundaryWord_thetaCut_as] at h0 h2
      have h01 : (X 0).as = (X 1).as := mul_inv_eq_one.1 h0
      have h20 : (X 2).as = (X 0).as := mul_inv_eq_one.1 h2
      fin_cases e
      · rfl
      · exact h01.symm
      · exact h20)
    (fun g f => by
      rw [boundaryWord_thetaCut_as]
      fin_cases f <;> simp)

variable (k A) in
/-- The string-net space of the sphere without the two vertices of the map with two edges, an
annulus: the loops around the annulus labelled by the elements of the group form a basis, and
the class of a coloured graph has the product of its scalars as its coordinate at the label of
the edge `0`. -/
noncomputable def bigonLoopEquiv :
    space k (PointedSkel k A) bigonSphere bigonSphereOrientation bigonCutBase ≃ₗ[k] (A →₀ k) :=
  loopEquiv bigonCutBase_face 0
    (fun X hX e => by
      have h0 := hX 0
      rw [boundaryWord_bigonCut_as] at h0
      have h01 : (X 0).as = (X 1).as := mul_inv_eq_one.1 h0
      fin_cases e
      · rfl
      · exact h01.symm)
    (fun g f => by
      rw [boundaryWord_bigonCut_as]
      fin_cases f <;> simp)

/-- The coordinates of the class of a coloured graph dual to the theta graph. -/
@[simp]
theorem thetaLoopEquiv_mk (X : Fin 3 → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord thetaSphere thetaSphereOrientation thetaCutBase X f) :
    thetaLoopEquiv k A (mk k thetaSphere thetaSphereOrientation thetaCutBase X ψ) =
      Finsupp.single (X 0).as (∏ f, (ψ f).1) :=
  loopEquiv_mk _ _ _ _ X ψ

/-- The coordinates of the class of a coloured graph dual to the map with two edges. -/
@[simp]
theorem bigonLoopEquiv_mk (X : Fin 2 → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord bigonSphere bigonSphereOrientation bigonCutBase X f) :
    bigonLoopEquiv k A (mk k bigonSphere bigonSphereOrientation bigonCutBase X ψ) =
      Finsupp.single (X 0).as (∏ f, (ψ f).1) :=
  loopEquiv_mk _ _ _ _ X ψ

/-- The signs of the darts of the map with two edges are the signs of the same darts of the
theta graph. -/
theorem bigonSphereOrientation_apply (x : Fin 4) :
    bigonSphereOrientation.1 x = thetaSphereOrientation.1 ((![0, 1, 3, 4] : Fin 4 → Fin 6) x) := by
  revert x
  decide

/-- The dart `2` of the theta graph is the first side of its face. -/
theorem thetaCutBase_face_two : thetaCutBase (thetaSphere.face 2) = 2 := by decide

/-- The other dart of the edge of the dart `2` of the theta graph is the first side of its
face. -/
theorem thetaCutBase_face_flip_two :
    thetaCutBase (thetaSphere.face (thetaSphere.flip 2)) = thetaSphere.flip 2 := by decide

/-- The first side of the new face of the map with two edges is the side after the erased dart
of the theta graph, and the other face has the first side that it has in the theta graph. -/
theorem bigonCutBase_spec (f : Fin 2) :
    (![0, 1, 3, 4] : Fin 4 → Fin 6) (bigonCutBase f) =
        (thetaSphere.rot⁻¹ * thetaSphere.flip) 2 ∨
      thetaCutBase (thetaSphere.face ((![0, 1, 3, 4] : Fin 4 → Fin 6) (bigonCutBase f))) =
        (![0, 1, 3, 4] : Fin 4 → Fin 6) (bigonCutBase f) := by
  revert f
  decide

/-- The edges `0` and `1` of the map with two edges are the edges `0` and `1` of the theta
graph. -/
theorem thetaSphere_edgeMap_bigonSphere (e : Fin 2) :
    thetaSphere_isEdgeErasure_bigonSphere.edgeMap e = Fin.castSucc e := by
  have h := thetaSphere_isEdgeErasure_bigonSphere.edgeMap_edge
  fin_cases e
  · exact h 0
  · exact h 1

end Annulus

/-! ### Erasing an edge of the theta graph -/

section Cut

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- In the state space of the pointed category, the tensor product of vertex colours whose
scalars do not vanish is not zero. -/
theorem labelIncl_labelTprod_ne_zero {D V E F : Type t} [Finite D]
    {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
    (hbase : ∀ f, M.face (base f) = f) (l : E → SimpleClass (PointedSkel k A))
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base (fun e => (l e).out) f)
    (hψ : ∀ f, (ψ f).1 ≠ 0) :
    labelIncl k (PointedSkel k A) M o base l (labelTprod k M o base l ψ) ≠ 0 := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite F
  intro h0
  have h1 := congrArg (weightedDualGraphMap k M o base fun _ => 1) h0
  rw [weightedDualGraphMap_labelIncl_labelTprod, map_zero, finprod_one, one_smul] at h1
  exact mk_pointed_ne_zero hbase hψ h1


/-- The coordinates of the class of the coloured graph dual to the map with two edges obtained
from a coloured graph dual to the theta graph by erasing the edge of the dart `2`: the product
of the three scalars, at the label of the edge `0`. -/
theorem bigonLoopEquiv_mk_eraseEdgeVertex (X : Fin 3 → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord thetaSphere thetaSphereOrientation thetaCutBase X f) :
    bigonLoopEquiv k A (mk k bigonSphere bigonSphereOrientation bigonCutBase
        (fun e => X (thetaSphere_isEdgeErasure_bigonSphere.edgeMap e))
        (eraseEdgeVertex thetaSphere_isEdgeErasure_bigonSphere bigonSphereOrientation_apply
          thetaCutBase_face_two thetaCutBase_face_flip_two bigonCutBase_spec X ψ)) =
      Finsupp.single (X 0).as ((ψ 0).1 * (ψ 1).1 * (ψ 2).1) := by
  rw [bigonLoopEquiv_mk, prod_eraseEdgeVertex_val _ _ _ _ _ bigonCutBase_face, legPairing_val,
    if_pos (by decide), mul_one, Fin.prod_univ_three, thetaSphere_edgeMap_bigonSphere]
  rfl

/-- The coordinates, in the string-net space of the map with two edges, of the tensor product of
the vertex colours of a coloured graph dual to the theta graph after the edge of the dart `2`
is erased, in the summand of the labels of the two other edges: the product of the three
scalars and of the numbers `r (l 0)` and `r (l 1)` of the two edges that are left. -/
theorem bigonLoopEquiv_weightedDualGraphMap_eraseEdgeTensor (r : SimpleClass (PointedSkel k A) → k)
    (l : Fin 3 → SimpleClass (PointedSkel k A))
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord thetaSphere thetaSphereOrientation thetaCutBase (fun e => (l e).out) f) :
    bigonLoopEquiv k A (weightedDualGraphMap k bigonSphere bigonSphereOrientation bigonCutBase r
        (labelIncl k (PointedSkel k A) bigonSphere bigonSphereOrientation bigonCutBase
          (fun e => l (thetaSphere_isEdgeErasure_bigonSphere.edgeMap e))
          (eraseEdgeTensor k thetaSphere_isEdgeErasure_bigonSphere bigonSphereOrientation_apply
            thetaCutBase_face_two thetaCutBase_face_flip_two bigonCutBase_spec
            bigonCutBase_face (fun e => (l e).out) (PiTensorProduct.tprod k ψ)))) =
      Finsupp.single (classDeg (l 0)) (r (l 0) * r (l 1) * ((ψ 0).1 * (ψ 1).1 * (ψ 2).1)) := by
  rw [eraseEdgeTensor_tprod]
  refine (congrArg (bigonLoopEquiv k A) (weightedDualGraphMap_labelIncl_labelTprod r
    (fun e => l (thetaSphere_isEdgeErasure_bigonSphere.edgeMap e))
    (eraseEdgeVertex thetaSphere_isEdgeErasure_bigonSphere bigonSphereOrientation_apply
      thetaCutBase_face_two thetaCutBase_face_flip_two bigonCutBase_spec
      (fun e => (l e).out) ψ))).trans ?_
  rw [map_smul, bigonLoopEquiv_mk_eraseEdgeVertex (fun e => (l e).out) ψ, Finsupp.smul_single,
    smul_eq_mul,
    finprod_eq_prod_of_fintype, Fin.prod_univ_two, thetaSphere_edgeMap_bigonSphere,
    thetaSphere_edgeMap_bigonSphere]
  rfl

end Cut

end StringNet
