import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# String nets for the pointed category of a group

In the skeletal pointed category `TensorCat.PointedSkel k A` of a group `A` every morphism is a
scalar, so a coloured graph dual to a cell decomposition is a labelling of the edges by elements
of `A` together with one scalar for every face, which vanishes unless the product of the labels
around the face is `1`. The class of the graph in the string-net space only depends on the
labelling and on the product of the scalars, and the classes of different labellings are
linearly independent. This file proves this, as a tool for computing examples.

## Main results

* `StringNet.prod_prod_map_walk`: the walks around the faces list every dart once.
* `StringNet.mk_eq_prod_smul`: the class of a coloured graph is multilinear in the colours of the
  vertices.
* `StringNet.exists_smul_eq_of_forall_mk`: a vector of which the class of every coloured graph is
  a multiple spans the string-net space.
* `StringNet.pointedCoeff`: the linear map from the string-net space of the pointed category to
  the formal combinations of labellings, with `StringNet.pointedCoeff_injective`.
* `StringNet.mk_pointed_eq_mk`, `StringNet.mk_pointed_ne_zero`: classes of coloured graphs with the
  same labels and scalars agree, and are not zero when no scalar is.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat Function Autonomous

section Walk

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- The walks around the faces list every dart once: a product over all darts is the product
over the faces of the products along their walks. -/
theorem prod_prod_map_walk {G : Type*} [CommMonoid G] [Fintype D] [Fintype F] {base : F → D}
    (hbase : ∀ f, M.face (base f) = f) (h : D → G) :
    ∏ f, ((walk M (base f)).map h).prod = ∏ d, h d := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ M.face h]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [← List.prod_toFinset h (nodup_walk M (base f))]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext d
  rw [List.mem_toFinset, mem_walk_base_iff M hbase, Finset.mem_filter]
  simp

end Walk

section Multilinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}

/-- The class of a coloured graph is multilinear in the colours of the vertices: scalars may be
taken out of all vertices at once. -/
theorem mk_eq_prod_smul [Fintype F] {X : E → C}
    (ψ u : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (c : F → k) (h : ∀ f, ψ f = c f • u f) :
    mk k M o base X ψ = (∏ f, c f) • mk k M o base X u := by
  classical
  have key : ∀ S : Finset F, mk k M o base X ψ =
      (∏ f ∈ S, c f) • mk k M o base X (fun f => if f ∈ S then u f else ψ f) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert f₀ S hf₀ ih =>
      rw [ih, Finset.prod_insert hf₀, mul_comm, mul_smul]
      congr 1
      refine mk_smul f₀ (c f₀) (fun f' hf' => ?_) ?_
      · simp [Finset.mem_insert, hf']
      · simp [hf₀, h f₀]
  simpa using key Finset.univ

/-- If the class of every coloured graph is a multiple of a vector, then every vector of the
string-net space is a multiple of it. -/
theorem exists_smul_eq_of_forall_mk {v : space k C M o base}
    (h : ∀ G : Graph C M o base, ∃ c : k, c • v = mk k M o base G.1 G.2)
    (w : space k C M o base) : ∃ c : k, c • v = w := by
  have hw : w ∈ Submodule.span k (Set.range fun G : Graph C M o base =>
      mk k M o base G.1 G.2) := by
    rw [span_range_mk]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, rfl⟩ := hx
    exact h G
  | zero => exact ⟨0, zero_smul _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', add_smul _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨c', rfl⟩ := hx
    exact ⟨c * c', mul_smul _ _ _⟩

end Multilinear

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] {ι : Type t}

/-- The label of a signed object of the pointed category: the label itself for the sign
`true`, its inverse for the sign `false`. -/
theorem signed_as (b : Bool) (X : PointedSkel k A) :
    (signed b X).as = if b = true then X.as else X.as⁻¹ := by
  cases b <;> rfl

/-- The label of a tensor product along a list is the product of the labels. -/
theorem listObj_as (B : ι → PointedSkel k A) (L : List ι) :
    (listObj B L).as = (L.map fun i => (B i).as).prod := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [listObj, ih]

/-- The scalar of a tensor product of morphisms along a list is the product of the scalars. -/
theorem listMap_val {B B' : ι → PointedSkel k A} (g : ∀ i, B i ⟶ B' i) (L : List ι) :
    (listMap g L).1 = (L.map fun i => (g i).1).prod := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [listMap, ih]

/-- The scalar of a morphism acting on a signed strand towards its source. -/
theorem toSource_val (b : Bool) {X Y : PointedSkel k A} (g : X ⟶ Y) :
    (toSource b g).1 = if b = true then 1 else g.1 := by
  cases b
  · simp [toSource]
  · rfl

/-- The scalar of a morphism acting on a signed strand towards its target. -/
theorem toTarget_val (b : Bool) {X Y : PointedSkel k A} (g : X ⟶ Y) :
    (toTarget b g).1 = if b = true then g.1 else 1 := by
  cases b <;> rfl

end Pointed

section PointedSpace

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}

omit [PivotalCategoryB (PointedSkel k A)] in
/-- For a family of morphisms on the strands of a graph in the pointed category, the product
of the scalars with which it is absorbed at the sources of the strands equals the product of the
scalars with which it is absorbed at their targets: both are the product of the scalars of the
morphisms. -/
theorem prod_toSource_val_eq_prod_toTarget_val [Fintype D] {X Y : E → PointedSkel k A}
    (g : ∀ e, X e ⟶ Y e) :
    ∏ d, (toSource (o.1 d) (g (M.edge d))).1 = ∏ d, (toTarget (o.1 d) (g (M.edge d))).1 := by
  rw [← Equiv.prod_comp M.flip]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [toSource_val, toTarget_val, o.2, M.edge_flip_eq]
  cases o.1 d <;> simp

variable (k M o base) in
/-- The coefficients of a class of the string-net space of the pointed category of a group: the
linear map that sends the class of a coloured graph to the product of the scalars at its
vertices, placed at the labelling of the edges by the labels of their colours. -/
noncomputable def pointedCoeff [Fintype D] [Fintype F] (hbase : ∀ f, M.face (base f) = f) :
    space k (PointedSkel k A) M o base →ₗ[k] ((E → A) →₀ k) :=
  lift (fun X ψ => Finsupp.single (fun e => (X e).as) (∏ f, (ψ f).1))
    (fun X ψ ψ₁ ψ₂ f h hf => by
      rw [← Finsupp.single_add]
      congr 1
      refine (Finset.prod_add_prod_eq (Finset.mem_univ f) ?_ (fun j _ hj => ?_)
        (fun j _ hj => ?_)).symm
      · rw [hf]; rfl
      · rw [(h j hj).1]
      · rw [(h j hj).2])
    (fun X ψ ψ₁ f c h hf => by
      classical
      rw [Finsupp.smul_single, smul_eq_mul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f),
        ← Finset.mul_prod_erase Finset.univ (fun f' => (ψ₁ f').1) (Finset.mem_univ f), hf,
        PointedSkel.smul_val, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)])
    (fun X Y g ψ => by
      have h1 : ∀ (Z : E → PointedSkel k A)
          (t : ∀ d, mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)) ⟶ leg M o Z d),
          ∏ f, (ψ f ≫ listMap t (walk M (base f))).1 = (∏ f, (ψ f).1) * ∏ d, (t d).1 := by
        intro Z t
        rw [← prod_prod_map_walk M hbase, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun f _ => by rw [PointedSkel.comp_val, listMap_val]
      rw [h1 X, h1 Y, prod_toSource_val_eq_prod_toTarget_val]
      by_cases hXY : ∀ e, (X e).as = (Y e).as
      · rw [funext hXY]
      · obtain ⟨e, he⟩ := not_forall.1 hXY
        obtain ⟨d, rfl⟩ := M.edge_surjective e
        have h0 : ∏ d, (toTarget (o.1 d) (g (M.edge d))).1 = 0 := by
          have hg : (g (M.edge d)).1 = 0 := PointedSkel.val_eq_zero _ he
          cases hd : o.1 d
          · refine Finset.prod_eq_zero (Finset.mem_univ (M.flip d)) ?_
            rw [toTarget_val, o.2, hd, M.edge_flip_eq]
            simpa using hg
          · refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
            rw [toTarget_val, hd]
            simpa using hg
        rw [h0, mul_zero, Finsupp.single_zero, Finsupp.single_zero])

/-- The coefficients of the class of a coloured graph. -/
@[simp]
theorem pointedCoeff_mk [Fintype D] [Fintype F] (hbase : ∀ f, M.face (base f) = f)
    (X : E → PointedSkel k A) (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M o base hbase (mk k M o base X ψ) =
      Finsupp.single (fun e => (X e).as) (∏ f, (ψ f).1) :=
  lift_mk _ _ _ _ X ψ

variable (M o base) in
/-- The vertex colour with scalar `1` in the face `f`, for a colouring of the edges by objects of
the pointed category; it is zero when the product of the labels around the face is not `1`. -/
noncomputable def unitVertex (X : E → PointedSkel k A) (f : F) :
    𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f :=
  open Classical in
  if h : (𝟙_ (PointedSkel k A)).as = (boundaryWord M o base X f).as then PointedSkel.ofScalar h 1
  else 0

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The scalar of the unit vertex colour is `1` when the product of the labels around the face
is `1`. -/
theorem unitVertex_val {X : E → PointedSkel k A} {f : F}
    (h : (boundaryWord M o base X f).as = 1) : (unitVertex M o base X f).1 = 1 := by
  have h' : (𝟙_ (PointedSkel k A)).as = (boundaryWord M o base X f).as := h.symm
  rw [unitVertex, dif_pos h']
  rfl

omit [PivotalCategoryB (PointedSkel k A)] in
/-- Every vertex colour is its scalar times the unit vertex colour. -/
theorem eq_val_smul_unitVertex {X : E → PointedSkel k A} {f : F}
    (ψ : 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    ψ = ψ.1 • unitVertex M o base X f := by
  refine PointedSkel.hom_ext ?_
  rw [PointedSkel.smul_val]
  by_cases h : (𝟙_ (PointedSkel k A)).as = (boundaryWord M o base X f).as
  · rw [unitVertex, dif_pos h]
    simp
  · rw [PointedSkel.val_eq_zero ψ h, zero_mul]

/-- The class of a coloured graph of the pointed category is the product of the scalars at its
vertices times the class of the graph with the same colours of the edges and unit vertex
colours. -/
theorem mk_pointed_eq_smul [Fintype F] (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    mk k M o base X ψ = (∏ f, (ψ f).1) • mk k M o base X (unitVertex M o base X) :=
  mk_eq_prod_smul ψ _ _ fun f => eq_val_smul_unitVertex (ψ f)

/-- The coefficient map of the string-net space of the pointed category is injective: a class
is determined by its coefficients at the labellings of the edges. -/
theorem pointedCoeff_injective [Fintype D] [Fintype F] (hbase : ∀ f, M.face (base f) = f) :
    Function.Injective (pointedCoeff k M o base (A := A) hbase) := by
  classical
  let s : ((E → A) →₀ k) →ₗ[k] space k (PointedSkel k A) M o base :=
    Finsupp.lift _ k (E → A) fun x =>
      mk k M o base (fun e => (⟨x e⟩ : PointedSkel k A)) (unitVertex M o base _)
  have hs : s ∘ₗ pointedCoeff k M o base hbase = LinearMap.id := by
    refine hom_ext fun X ψ => ?_
    rw [LinearMap.comp_apply, pointedCoeff_mk, LinearMap.id_apply, mk_pointed_eq_smul X ψ]
    simp [s]
  exact Function.LeftInverse.injective (g := s) fun x => LinearMap.congr_fun hs x

/-- Two coloured graphs of the pointed category with the same labels on the edges and the same
product of the scalars at the vertices have the same class. -/
theorem mk_pointed_eq_mk [Fintype D] [Fintype F] (hbase : ∀ f, M.face (base f) = f)
    {X Y : E → PointedSkel k A} {ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f}
    {φ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base Y f}
    (hXY : ∀ e, (X e).as = (Y e).as) (h : ∏ f, (ψ f).1 = ∏ f, (φ f).1) :
    mk k M o base X ψ = mk k M o base Y φ := by
  apply pointedCoeff_injective hbase
  rw [pointedCoeff_mk, pointedCoeff_mk, funext hXY, h]

/-- The class of a coloured graph of the pointed category is not zero when no scalar at a
vertex is zero. -/
theorem mk_pointed_ne_zero [Fintype D] [Fintype F] (hbase : ∀ f, M.face (base f) = f)
    {X : E → PointedSkel k A} {ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f}
    (h : ∀ f, (ψ f).1 ≠ 0) : mk k M o base X ψ ≠ 0 := by
  intro h0
  have h1 := congrArg (pointedCoeff k M o base hbase) h0
  rw [pointedCoeff_mk, map_zero, Finsupp.single_eq_zero] at h1
  exact Finset.prod_ne_zero_iff.2 (fun f _ => h f) h1

end PointedSpace

end StringNet
