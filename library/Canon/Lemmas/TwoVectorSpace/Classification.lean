/-
Every 1-morphism of the 2-category of 2-vector spaces is the 1-morphism of its matrix.
-/
import Canon.Lemmas.TwoVectorSpace.MatrixCalculus

/-!
# Every 1-morphism of `Vect₂` is the 1-morphism of its matrix

A 1-morphism `F : m → n` of the 2-category `KV2Vect k` of Kapranov and Voevodsky is an additive
`k`-linear functor `Mod_fd(kᵐ) ⥤ Mod_fd(kⁿ)`; its matrix `KV2Vect.Hom.matrix` has the entries
`eⱼ F(Sᵢ)`, and a matrix `M` of finite-dimensional vector spaces has the 1-morphism
`KV2Vect.ofMatrix M`, `V ↦ (⊕ᵢ eᵢV ⊗ Mᵢⱼ)ⱼ`.  This file proves that the two constructions are
inverse to each other up to isomorphism on the side of 1-morphisms, for all ranks:

* `KV2Vect.nonempty_iso_ofMatrix`: every 1-morphism `F` is isomorphic to `ofMatrix F.matrix`.

The isomorphism `KV2Vect.ofMatrixIso` is the sum over the entries of the maps
`eᵢV ⊗ eⱼF(Sᵢ) → F(V)`, `v ⊗ y ↦ F(c ↦ c • v)(y)` (`KV2Vect.entryMap`).  It is bijective because a
module `V` over `kᵐ` is a finite sum of copies of the simple modules `Sᵢ`
(`KV2Vect.sum_toSimple_comp_ofSimple`), a decomposition that the additive functor `F` keeps,
and because there is no non-zero map between different simple modules.
-/

open CategoryTheory

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

open ModuleCat

section Coord


variable {X : KV2Vect k}

/-- The product of an element of `kⁿ` with the `i`-th coordinate idempotent. -/
theorem mul_single_one (a : Fin X.rank → k) (i : Fin X.rank) :
    a * (Pi.single i (1 : k) : Fin X.rank → k) =
      a i • (Pi.single i (1 : k) : Fin X.rank → k) := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [Pi.single_eq_of_ne hl]

/-- On the `i`-th component of a module over `kⁿ` an element of `kⁿ` acts through its `i`-th
coordinate. -/
theorem smul_coe_range (V : X.Carrier) (i : Fin X.rank) (a : Fin X.rank → k)
    (v : LinearMap.range (coordIdem X i V)) : a • (v.1 : V) = a i • (v.1 : V) := by
  obtain ⟨_, ⟨w, rfl⟩⟩ := v
  change a • ((Pi.single i (1 : k) : Fin X.rank → k) • w) =
    a i • ((Pi.single i (1 : k) : Fin X.rank → k) • w)
  rw [smul_smul, mul_single_one, smul_assoc]

/-- The `l`-th coordinate idempotent acts on the `i`-th component as the identity if `l = i` and
as zero otherwise. -/
theorem single_smul_coe_range (V : X.Carrier) (i l : Fin X.rank)
    (v : LinearMap.range (coordIdem X i V)) :
    (Pi.single l (1 : k) : Fin X.rank → k) • (v.1 : V) = if l = i then (v.1 : V) else 0 := by
  rw [smul_coe_range]
  by_cases h : l = i
  · subst h
    rw [Pi.single_eq_same, one_smul, if_pos rfl]
  · rw [Pi.single_eq_of_ne (Ne.symm h), zero_smul, if_neg h]

/-- The map `Sᵢ ⟶ V` of modules over `kⁿ` given by an element `v` of the `i`-th component of
`V`: it sends `c` to `c • v`. -/
def ofSimple (V : X.Carrier) (i : Fin X.rank) (v : LinearMap.range (coordIdem X i V)) :
    simple X i ⟶ V :=
  FGModuleCat.ofHom
    { toFun := fun c => (show k from c) • (v.1 : V)
      map_add' := fun c d => add_smul (show k from c) (show k from d) (v.1 : V)
      map_smul' := fun a c => by
        change (a i * (show k from c)) • (v.1 : V) = a • ((show k from c) • (v.1 : V))
        rw [smul_comm a, smul_coe_range, smul_smul, mul_comm] }

/-- The map `Sᵢ ⟶ V` given by an element of the `i`-th component is additive in the element. -/
theorem ofSimple_add (V : X.Carrier) (i : Fin X.rank)
    (v w : LinearMap.range (coordIdem X i V)) :
    ofSimple V i (v + w) = ofSimple V i v + ofSimple V i w := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact smul_add (show k from c) (v.1 : V) (w.1 : V)

/-- The map `Sᵢ ⟶ V` given by an element of the `i`-th component is `k`-linear in the
element. -/
theorem ofSimple_smul (V : X.Carrier) (i : Fin X.rank) (r : k)
    (v : LinearMap.range (coordIdem X i V)) :
    ofSimple V i (r • v) = r • ofSimple V i v := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact smul_comm (show k from c) r (v.1 : V)

/-- The projection of a module over `kⁿ` to its `i`-th component, `w ↦ eᵢ w`, turns the action
of `kⁿ` into the action of the `i`-th coordinate. -/
theorem rangeRestrict_coordIdem_smul (V : X.Carrier) (i : Fin X.rank) (a : Fin X.rank → k)
    (w : V) : (coordIdem X i V).rangeRestrict (a • w) =
      a i • (coordIdem X i V).rangeRestrict w := by
  apply Subtype.ext
  change (Pi.single i (1 : k) : Fin X.rank → k) • a • w =
    a i • (Pi.single i (1 : k) : Fin X.rank → k) • w
  rw [smul_smul, mul_comm, mul_single_one, smul_assoc]

/-- The map `V ⟶ Sᵢ` of modules over `kⁿ` given by a linear form `φ` on the `i`-th component
of `V`: it sends `w` to `φ (eᵢ w)`. -/
def toSimple (V : X.Carrier) (i : Fin X.rank)
    (φ : LinearMap.range (coordIdem X i V) →ₗ[k] k) :
    V ⟶ simple X i :=
  FGModuleCat.ofHom
    { toFun := fun w => φ ((coordIdem X i V).rangeRestrict w)
      map_add' := fun w w' => by
        rw [map_add]
        exact map_add φ _ _
      map_smul' := fun a w => by
        rw [rangeRestrict_coordIdem_smul, map_smul]
        rfl }

/-- A map `Sᵢ ⟶ V ⟶ Sₗ` through an element of the `i`-th component and a linear form on the
`l`-th component is zero for `l ≠ i`. -/
theorem ofSimple_comp_toSimple_of_ne (V : X.Carrier) {i l : Fin X.rank} (h : l ≠ i)
    (v : LinearMap.range (coordIdem X i V)) (φ : LinearMap.range (coordIdem X l V) →ₗ[k] k) :
    ofSimple V i v ≫ toSimple V l φ = 0 := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change φ ((coordIdem X l V).rangeRestrict ((show k from c) • (v.1 : V))) = 0
  have h0 : (coordIdem X l V).rangeRestrict ((show k from c) • (v.1 : V)) = 0 := by
    apply Subtype.ext
    change (Pi.single l (1 : k) : Fin X.rank → k) • (show k from c) • (v.1 : V) = 0
    rw [smul_comm, single_smul_coe_range, if_neg h, smul_zero]
  rw [h0, map_zero]

/-- The map `Sᵢ ⟶ V ⟶ Sᵢ` through an element `v` of the `i`-th component and a linear form `φ`
on it is the multiplication by `φ v`. -/
theorem ofSimple_comp_toSimple (V : X.Carrier) (i : Fin X.rank)
    (v : LinearMap.range (coordIdem X i V)) (φ : LinearMap.range (coordIdem X i V) →ₗ[k] k) :
    ofSimple V i v ≫ toSimple V i φ = φ v • 𝟙 (simple X i) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change φ ((coordIdem X i V).rangeRestrict ((show k from c) • (v.1 : V))) =
    φ v * (show k from c)
  have h0 : (coordIdem X i V).rangeRestrict ((show k from c) • (v.1 : V)) =
      (show k from c) • v := by
    apply Subtype.ext
    change (Pi.single i (1 : k) : Fin X.rank → k) • (show k from c) • (v.1 : V) =
      (show k from c) • (v.1 : V)
    rw [smul_comm, single_smul_coe_range, if_pos rfl]
  rw [h0, map_smul, smul_eq_mul, mul_comm]

/-- A module over `kⁿ` is a finite sum of copies of the simple modules `Sᵢ`: for bases of its
components, its identity is the sum of the maps `V ⟶ Sᵢ ⟶ V` through the coordinate forms and
the basis vectors. -/
theorem sum_toSimple_comp_ofSimple (V : X.Carrier) {ι : Fin X.rank → Type*}
    [∀ i, Fintype (ι i)] (b : ∀ i, Module.Basis (ι i) k (LinearMap.range (coordIdem X i V))) :
    ∑ i, ∑ a, toSimple V i ((b i).coord a) ≫ ofSimple V i (b i a) = 𝟙 V := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let ev : (V ⟶ V) →+ V := AddMonoidHom.mk' (fun g => g.hom.hom w) fun _ _ => rfl
  change ev (∑ i, ∑ a, toSimple V i ((b i).coord a) ≫ ofSimple V i (b i a)) = w
  have hone : (∑ i : Fin X.rank, (Pi.single i (1 : k) : Fin X.rank → k)) = 1 :=
    Finset.univ_sum_single (1 : Fin X.rank → k)
  have hw : w = ∑ i : Fin X.rank, (Pi.single i (1 : k) : Fin X.rank → k) • w := by
    rw [← Finset.sum_smul, hone, one_smul]
  rw [map_sum]
  conv_rhs => rw [hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  have hb := congrArg Subtype.val ((b i).sum_repr ((coordIdem X i V).rangeRestrict w))
  rw [AddSubmonoidClass.coe_finsetSum] at hb
  exact hb

end Coord

section Classify

variable {X Y : KV2Vect k} (F : X ⟶ Y)

/-- The map `eᵢV ⊗ eⱼF(Sᵢ) → F(V)`, `v ⊗ y ↦ F(c ↦ c • v)(y)`, for a 1-morphism `F`. -/
noncomputable def entryMap (V : X.Carrier) (i : Fin X.rank) (j : Fin Y.rank) :
    TensorProduct k (LinearMap.range (coordIdem X i V))
        (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i)))) →ₗ[k]
      F.functor.obj V :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun v y => (F.functor.map (ofSimple V i v)).hom.hom (y.1 : F.functor.obj (simple X i)))
      (fun v v' y => by
        rw [ofSimple_add, Functor.map_add]
        rfl)
      (fun r v y => by
        rw [ofSimple_smul, Functor.map_smul]
        rfl)
      (fun v y y' => map_add (F.functor.map (ofSimple V i v)).hom.hom _ _)
      (fun r v y => LinearMap.map_smul_of_tower
        (F.functor.map (ofSimple V i v)).hom.hom r (y.1 : F.functor.obj (simple X i))))

/-- The value of `entryMap` on a pure tensor. -/
theorem entryMap_tmul (V : X.Carrier) (i : Fin X.rank) (j : Fin Y.rank)
    (v : LinearMap.range (coordIdem X i V))
    (y : LinearMap.range (coordIdem Y j (F.functor.obj (simple X i)))) :
    entryMap F V i j (v ⊗ₜ[k] y) =
      (F.functor.map (ofSimple V i v)).hom.hom (y.1 : F.functor.obj (simple X i)) := rfl

/-- A map of modules over `kⁿ` sends the `j`-th component to elements on which `kⁿ` acts
through its `j`-th coordinate. -/
theorem smul_hom_coe_range {W W' : Y.Carrier} (f : W ⟶ W') (j : Fin Y.rank)
    (a : Fin Y.rank → k) (y : LinearMap.range (coordIdem Y j W)) :
    a • f.hom.hom (y.1 : W) = a j • f.hom.hom (y.1 : W) := by
  rw [← map_smul, smul_coe_range, LinearMap.map_smul_of_tower]

/-- On the image of `entryMap F V i j` the ring `kⁿ` acts through its `j`-th coordinate. -/
theorem smul_entryMap (V : X.Carrier) (i : Fin X.rank) (j : Fin Y.rank) (a : Fin Y.rank → k)
    (t : TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) :
    a • entryMap F V i j t = a j • entryMap F V i j t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero, smul_zero]
  | tmul v y => exact smul_hom_coe_range (F.functor.map (ofSimple V i v)) j a y
  | add t t' ht ht' => rw [map_add, smul_add, smul_add, ht, ht']

/-- The map of components induced by a map of modules over `kⁿ`. -/
def componentMap {V W : X.Carrier} (f : V ⟶ W) (i : Fin X.rank) :
    LinearMap.range (coordIdem X i V) →ₗ[k] LinearMap.range (coordIdem X i W) :=
  ((component X i).map f).hom.hom

/-- A map `f : V ⟶ W` of modules carries the map `Sᵢ ⟶ V` of an element `v` of the `i`-th
component to the map `Sᵢ ⟶ W` of the image of `v`. -/
theorem ofSimple_comp {V W : X.Carrier} (f : V ⟶ W) (i : Fin X.rank)
    (v : LinearMap.range (coordIdem X i V)) :
    ofSimple V i v ≫ f = ofSimple W i (componentMap f i v) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact LinearMap.map_smul_of_tower f.hom.hom (show k from c) (v.1 : V)

/-- `entryMap` is natural in the module. -/
theorem map_entryMap {V W : X.Carrier} (f : V ⟶ W) (i : Fin X.rank) (j : Fin Y.rank)
    (t : TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) :
    (F.functor.map f).hom.hom (entryMap F V i j t) =
      entryMap F W i j (LinearMap.rTensor _ (componentMap f i) t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul v y =>
    rw [LinearMap.rTensor_tmul, entryMap_tmul, entryMap_tmul, ← ofSimple_comp,
      Functor.map_comp]
    rfl
  | add t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']

/-- The map `F(V) → eᵢV ⊗ eⱼF(Sᵢ)`, `z ↦ ∑ₐ bₐ ⊗ eⱼ F(bₐ* ∘ eᵢ)(z)`, for a basis `b` of the
`i`-th component of `V`. -/
noncomputable def entryInv (V : X.Carrier) (i : Fin X.rank) (j : Fin Y.rank) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k (LinearMap.range (coordIdem X i V))) :
    F.functor.obj V →ₗ[k] TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i)))) :=
  ∑ a, (TensorProduct.mk k _ _ (b a)).comp
    ((coordIdem Y j (F.functor.obj (simple X i))).rangeRestrict.comp
      ((F.functor.map (toSimple V i (b.coord a))).hom.hom.restrictScalars k))

/-- The value of `entryInv` on an element. -/
theorem entryInv_apply (V : X.Carrier) (i : Fin X.rank) (j : Fin Y.rank) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k (LinearMap.range (coordIdem X i V)))
    (z : F.functor.obj V) :
    entryInv F V i j b z = ∑ a, b a ⊗ₜ[k] (coordIdem Y j (F.functor.obj (simple X i))).rangeRestrict
      ((F.functor.map (toSimple V i (b.coord a))).hom.hom z) := by
  rw [entryInv, LinearMap.sum_apply]
  rfl

/-- `entryMap` after `entryInv` is the `j`-th coordinate idempotent applied to the part of the
identity of `V` that runs through the copies of `Sᵢ`. -/
theorem entryMap_entryInv (V : X.Carrier) (i : Fin X.rank) (j : Fin Y.rank) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k (LinearMap.range (coordIdem X i V)))
    (z : F.functor.obj V) :
    entryMap F V i j (entryInv F V i j b z) =
      (Pi.single j (1 : k) : Fin Y.rank → k) •
        ∑ a, (F.functor.map (toSimple V i (b.coord a) ≫ ofSimple V i (b a))).hom.hom z := by
  rw [entryInv_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [entryMap_tmul, Functor.map_comp]
  exact map_smul (F.functor.map (ofSimple V i (b a))).hom.hom _ _

/-- The maps `entryMap` for all `i`, `j` are jointly onto, with the section `entryInv`. -/
theorem sum_entryMap_entryInv (V : X.Carrier) {ι : Fin X.rank → Type*} [∀ i, Fintype (ι i)]
    (b : ∀ i, Module.Basis (ι i) k (LinearMap.range (coordIdem X i V))) (z : F.functor.obj V) :
    ∑ j, ∑ i, entryMap F V i j (entryInv F V i j (b i) z) = z := by
  have hone : (∑ j : Fin Y.rank, (Pi.single j (1 : k) : Fin Y.rank → k)) = 1 :=
    Finset.univ_sum_single (1 : Fin Y.rank → k)
  have hz : ∑ i, ∑ a, (F.functor.map
      (toSimple V i ((b i).coord a) ≫ ofSimple V i (b i a))).hom.hom z = z := by
    let ev : (V ⟶ V) →+ F.functor.obj V :=
      AddMonoidHom.mk' (fun g => (F.functor.map g).hom.hom z) fun g g' => by
        rw [Functor.map_add]
        rfl
    have h1 := congrArg ev (sum_toSimple_comp_ofSimple V b)
    simp only [map_sum] at h1
    refine h1.trans ?_
    change (F.functor.map (𝟙 V)).hom.hom z = z
    rw [F.functor.map_id]
    rfl
  calc ∑ j, ∑ i, entryMap F V i j (entryInv F V i j (b i) z)
      = ∑ j : Fin Y.rank, (Pi.single j (1 : k) : Fin Y.rank → k) • z := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [entryMap_entryInv]
        rw [← Finset.smul_sum, hz]
    _ = z := by rw [← Finset.sum_smul, hone, one_smul]

/-- The projection to the `l`-th component is zero on the `j`-th component for `l ≠ j`. -/
theorem rangeRestrict_coe_range (W : Y.Carrier) (j l : Fin Y.rank)
    (y : LinearMap.range (coordIdem Y j W)) (h : l ≠ j) :
    (coordIdem Y l W).rangeRestrict (y.1 : W) = 0 := by
  apply Subtype.ext
  change (Pi.single l (1 : k) : Fin Y.rank → k) • (y.1 : W) = 0
  rw [single_smul_coe_range, if_neg h]

/-- The projection to the `j`-th component is the identity on the `j`-th component. -/
theorem rangeRestrict_coe_range_self (W : Y.Carrier) (j : Fin Y.rank)
    (y : LinearMap.range (coordIdem Y j W)) :
    (coordIdem Y j W).rangeRestrict (y.1 : W) = y := by
  apply Subtype.ext
  change (Pi.single j (1 : k) : Fin Y.rank → k) • (y.1 : W) = (y.1 : W)
  rw [single_smul_coe_range, if_pos rfl]

/-- `entryInv` at the index `l` kills the image of `entryMap` at an index `i ≠ l`. -/
theorem entryInv_entryMap_of_ne (V : X.Carrier) {i l : Fin X.rank} (h : l ≠ i)
    (j j' : Fin Y.rank) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (LinearMap.range (coordIdem X l V)))
    (t : TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) :
    entryInv F V l j' b (entryMap F V i j t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul v y =>
    rw [entryInv_apply, entryMap_tmul]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : (F.functor.map (toSimple V l (b.coord a))).hom.hom
        ((F.functor.map (ofSimple V i v)).hom.hom (y.1 : F.functor.obj (simple X i))) =
        (F.functor.map (ofSimple V i v ≫ toSimple V l (b.coord a))).hom.hom
          (y.1 : F.functor.obj (simple X i)) := by
      rw [Functor.map_comp]
      rfl
    rw [h1, ofSimple_comp_toSimple_of_ne V h, Functor.map_zero]
    have h2 : (0 : F.functor.obj (simple X i) ⟶ F.functor.obj (simple X l)).hom.hom
        (y.1 : F.functor.obj (simple X i)) = 0 := rfl
    rw [h2, map_zero, TensorProduct.tmul_zero]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]

/-- `entryInv` at the index `(i, l)` after `entryMap` at the index `(i, j)` is the identity for
`l = j` and zero otherwise. -/
theorem entryInv_entryMap (V : X.Carrier) (i : Fin X.rank) (j : Fin Y.rank) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k (LinearMap.range (coordIdem X i V)))
    (t : TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) :
    entryInv F V i j b (entryMap F V i j t) = t ∧
      ∀ l, l ≠ j → entryInv F V i l b (entryMap F V i j t) = 0 := by
  have key : ∀ (l : Fin Y.rank) (v : LinearMap.range (coordIdem X i V))
      (y : LinearMap.range (coordIdem Y j (F.functor.obj (simple X i)))),
      entryInv F V i l b (entryMap F V i j (v ⊗ₜ[k] y)) =
        v ⊗ₜ[k] (coordIdem Y l (F.functor.obj (simple X i))).rangeRestrict
          (y.1 : F.functor.obj (simple X i)) := by
    intro l v y
    rw [entryInv_apply, entryMap_tmul]
    have h1 : ∀ a, (F.functor.map (toSimple V i (b.coord a))).hom.hom
        ((F.functor.map (ofSimple V i v)).hom.hom (y.1 : F.functor.obj (simple X i))) =
        b.repr v a • (y.1 : F.functor.obj (simple X i)) := by
      intro a
      have h2 : (F.functor.map (toSimple V i (b.coord a))).hom.hom
          ((F.functor.map (ofSimple V i v)).hom.hom (y.1 : F.functor.obj (simple X i))) =
          (F.functor.map (ofSimple V i v ≫ toSimple V i (b.coord a))).hom.hom
            (y.1 : F.functor.obj (simple X i)) := by
        rw [Functor.map_comp]
        rfl
      rw [h2, ofSimple_comp_toSimple, Functor.map_smul, F.functor.map_id]
      rfl
    simp only [h1, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  constructor
  · induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul v y => rw [key, rangeRestrict_coe_range_self]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht']
  · intro l hl
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul v y => rw [key, rangeRestrict_coe_range _ _ _ _ hl, TensorProduct.tmul_zero]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]

/-- The sum of the maps `entryMap` over all entries, on families of tensors. -/
noncomputable def entrySum (V : X.Carrier) :
    (∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) →ₗ[k] F.functor.obj V :=
  { toFun := fun x => ∑ j, ∑ i, entryMap F V i j (x j i)
    map_add' := fun x y => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }

/-- The value of `entrySum` on a family of tensors. -/
theorem entrySum_apply (V : X.Carrier)
    (x : ∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) :
    entrySum F V x = ∑ j, ∑ i, entryMap F V i j (x j i) := rfl

/-- `entrySum` turns the coordinatewise action of `kⁿ` into the action of `kⁿ` on `F(V)`. -/
theorem entrySum_smul (V : X.Carrier) (a : Fin Y.rank → k)
    (x : ∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) :
    entrySum F V (fun j => a j • x j) = a • entrySum F V x := by
  simp only [entrySum_apply, Pi.smul_apply, map_smul, Finset.smul_sum, smul_entryMap]

/-- `entrySum` is natural in the module. -/
theorem map_entrySum {V W : X.Carrier} (f : V ⟶ W)
    (x : ∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i))))) :
    (F.functor.map f).hom.hom (entrySum F V x) =
      entrySum F W (fun j i => LinearMap.rTensor _ (componentMap f i) (x j i)) := by
  simp only [entrySum_apply, map_sum, map_entryMap]

/-- The maps `entryInv` recover the entries of a family from its image under `entrySum`. -/
theorem entryInv_entrySum (V : X.Carrier) {ι : Fin X.rank → Type*} [∀ i, Fintype (ι i)]
    (b : ∀ i, Module.Basis (ι i) k (LinearMap.range (coordIdem X i V)))
    (x : ∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k (LinearMap.range (coordIdem X i V))
      (LinearMap.range (coordIdem Y j (F.functor.obj (simple X i)))))
    (j : Fin Y.rank) (i : Fin X.rank) :
    entryInv F V i j (b i) (entrySum F V x) = x j i := by
  rw [entrySum_apply, map_sum, Finset.sum_eq_single j]
  · rw [map_sum, Finset.sum_eq_single i]
    · exact (entryInv_entryMap F V i j (b i) (x j i)).1
    · intro l _ hl
      exact entryInv_entryMap_of_ne F V (Ne.symm hl) j j (b i) (x j l)
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro l _ hl
    rw [map_sum]
    refine Finset.sum_eq_zero fun i' _ => ?_
    by_cases hi : i' = i
    · subst hi
      exact (entryInv_entryMap F V i' l (b i') (x l i')).2 j (Ne.symm hl)
    · exact entryInv_entryMap_of_ne F V (Ne.symm hi) l j (b i) (x l i')
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The comparison map from the value at `V` of the 1-morphism of the matrix of `F` to `F(V)`:
the sum of the maps `entryMap` over all entries. -/
noncomputable def ofMatrixHom (V : X.Carrier) :
    OfMatrixObj F.matrix V →ₗ[Fin Y.rank → k] F.functor.obj V where
  toFun x := entrySum F V x
  map_add' x y := map_add (entrySum F V) x y
  map_smul' a x := entrySum_smul F V a x

/-- The comparison map is bijective. -/
theorem bijective_ofMatrixHom (V : X.Carrier) : Function.Bijective (ofMatrixHom F V) := by
  have := finite_carrier X V
  let b : ∀ i, Module.Basis (Fin (Module.finrank k (LinearMap.range (coordIdem X i V)))) k
      (LinearMap.range (coordIdem X i V)) := fun i => Module.finBasis k _
  constructor
  · intro x x' h
    funext j i
    exact (entryInv_entrySum F V b x j i).symm.trans
      ((congrArg (entryInv F V i j (b i)) h).trans (entryInv_entrySum F V b x' j i))
  · intro z
    exact ⟨fun j i => entryInv F V i j (b i) z,
      (entrySum_apply F V _).trans (sum_entryMap_entryInv F V b z)⟩

/-- The comparison isomorphism between the 1-morphism of the matrix of `F` and `F`, as a natural
isomorphism of functors. -/
noncomputable def ofMatrixIso : ofMatrixFunctor F.matrix ≅ F.functor :=
  NatIso.ofComponents
    (fun V =>
      let e := LinearEquiv.ofBijective (ofMatrixHom F V) (bijective_ofMatrixHom F V)
      { hom := FGModuleCat.ofHom e.toLinearMap
        inv := FGModuleCat.ofHom e.symm.toLinearMap
        hom_inv_id := by
          apply FGModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact e.symm_apply_apply x
        inv_hom_id := by
          apply FGModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact e.apply_symm_apply x })
    (fun {V W} f => by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (map_entrySum F f x).symm)

/-- **Classification of the 1-morphisms of `Vect₂`.** Every 1-morphism `F : m → n`, an additive
`k`-linear functor `Mod_fd(kᵐ) ⥤ Mod_fd(kⁿ)`, is isomorphic to the 1-morphism of its own matrix
`(eⱼ F(Sᵢ))ᵢⱼ`, for all ranks `m`, `n`. -/
theorem nonempty_iso_ofMatrix {X Y : KV2Vect k} (F : X ⟶ Y) :
    Nonempty (F ≅ ofMatrix F.matrix) :=
  ⟨isoMk (ofMatrixIso F).symm⟩

end Classify

end KV2Vect
