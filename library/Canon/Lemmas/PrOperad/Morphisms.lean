/-
Morphisms of families of locally presentable linear categories and the functors of several
variables that they stand for.
-/
import Canon.Lemmas.PrOperad.Cells

/-!
# Morphisms of families and functors of several variables

A morphism of families `(α, Φ)` is a functor between the products.  This file shows that it is
what the definition is meant to give:

* the `j`-th coordinate of `Φ` depends only on the variables `i` with `α i = j`
  (`PrOp.Fam.Hom.functor_obj_congr`);
* the morphisms from a family to a one-member family that send every index to the index of the
  target are the functors of all the variables that are cocontinuous and linear in each
  variable (`PrOp.Fam.Hom.isCocontinuousMultilinear_multi`, `PrOp.Fam.Hom.ofMulti_multi`);
* for families with no, one and two members these are the objects, the cocontinuous linear
  functors and the functors of two variables that are cocontinuous and linear in each variable
  (`PrOp.Fam.Hom.ofObj_toObj`, `PrOp.Fam.Hom.additive_linear_preservesColimits_toFunctor`,
  `PrOp.Fam.Hom.ofFunctor_toFunctor`, `PrOp.Fam.Hom.additive_linear_preservesColimits_toBifunctor`);
* two morphisms to a one-member family have isomorphic functors exactly when their functors of
  all the variables are isomorphic (`PrOp.Fam.Hom.nonempty_functor_iso_iff`).
-/

universe w

open CategoryTheory CategoryTheory.Limits

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

/-- The `j`-th coordinate of the value of a morphism of families depends only on the variables
whose index is sent to `j`. -/
theorem Hom.functor_obj_congr {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) (j : Fin Y.1) {x x' : X.total}
    (h : ∀ i, Hom.index f i = some j → x i = x' i) :
    (Hom.functor f).obj x j = (Hom.functor f).obj x' j := by
  obtain ⟨G, -, hG⟩ := f.2.2 j
  have h₁ := Functor.congr_obj hG x
  have h₂ := Functor.congr_obj hG x'
  have h₃ : (Pi.comap (fun i => X.cat i)
      (Subtype.val : {i : Fin X.1 // f.1.1 (some i) = some j} → Fin X.1)).obj x =
        (Pi.comap (fun i => X.cat i) Subtype.val).obj x' :=
    funext fun i => h i.1 i.2
  exact h₁.trans ((congrArg G.obj h₃).trans h₂.symm)

/-- A coordinate of a morphism of families to which no index is sent is constant. -/
theorem Hom.functor_obj_eq_of_forall_ne {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) (j : Fin Y.1)
    (h : ∀ i, Hom.index f i ≠ some j) (x x' : X.total) :
    (Hom.functor f).obj x j = (Hom.functor f).obj x' j :=
  Hom.functor_obj_congr f j fun i hi => absurd hi (h i)

/-- The functor of all the variables of a morphism to a one-member family that sends every
index to the index of the target is cocontinuous and linear in each variable. -/
theorem Hom.isCocontinuousMultilinear_multi {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k}
    (f : X ⟶ single D) (hf : ∀ i, Hom.index f i = some 0) :
    IsCocontinuousMultilinear k (Hom.multi f) := by
  obtain ⟨G, hG, hGeq⟩ := f.2.2 0
  have h : Hom.multi f = Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := hGeq
  rw [h]
  intro i x
  have key := hG ⟨i, hf i⟩ (fun i' => x i'.1)
  rw [← single_comp_comap x (ι := fun i' : {i : Fin X.1 // f.1.1 (some i) = some 0} => i'.1)
    Subtype.val_injective ⟨i, hf i⟩] at key
  exact key

/-- A morphism to a one-member family that sends every index to the index of the target is
the morphism defined by its functor of all the variables. -/
theorem Hom.ofMulti_multi {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} (f : X ⟶ single D)
    (hf : ∀ i, Hom.index f i = some 0) :
    Hom.ofMulti (Hom.multi f) (Hom.isCocontinuousMultilinear_multi f hf) = f := by
  refine Hom.ext' (funext fun i => (hf i).symm) (Functor.pi_ext _ _ fun j => ?_)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- Two morphisms to a one-member family that send every index to the index of the target and
have the same functor of all the variables are equal. -/
theorem Hom.eq_of_multi_eq {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} {f g : X ⟶ single D}
    (hf : ∀ i, Hom.index f i = some 0) (hg : ∀ i, Hom.index g i = some 0)
    (h : Hom.multi f = Hom.multi g) : f = g := by
  rw [← Hom.ofMulti_multi f hf, ← Hom.ofMulti_multi g hg]
  congr 1

/-- A morphism from the empty family to a one-member family is the morphism defined by its
object. -/
theorem Hom.ofObj_toObj {D : Pr.{w, w, w+1} k} (f : empty k ⟶ single D) :
    Hom.ofObj (Hom.toObj f) = f := by
  refine Hom.ext' (funext fun i => i.elim0) (Functor.pi_ext _ _ fun j => ?_)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hx : ∀ x : (empty k).total, x = fun i => i.elim0 := fun x => funext fun i => i.elim0
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y g => ?_
  · rw [hx x]
    rfl
  · obtain rfl := hx x
    obtain rfl := hx y
    obtain rfl : g = 𝟙 _ := funext fun i => i.elim0
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      eqToHom_trans]
    rfl

end PrOp.Fam

/-- The category of an object of `Pr` has all small colimits. -/
theorem hasColimitsOfSize_carrier (C : Pr.{w, w, w+1} k) :
    HasColimitsOfSize.{w, w} C.carrier := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal.{w} C.carrier
  infer_instance

/-- The category of an object of `Pr` has an object: it has an initial object. -/
theorem nonempty_carrier (C : Pr.{w, w, w+1} k) : Nonempty C.carrier := by
  have := hasColimitsOfSize_carrier C
  exact ⟨⊥_ C.carrier⟩

namespace PrOp.Fam

/-! ### Functors of one variable -/

/-- For a family with one member, the functor that lets its only variable vary is the
identification of the member with the product of the family. -/
theorem single_eq_pi' {C : Pr.{w, w, w+1} k} (x : (single C).total) :
    PrTensor.single x (0 : Fin 1) = Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier :=
  Functor.pi_ext _ _ fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact single_comp_eval_self x 0

/-- The projection of the product of a one-member family followed by the identification of
the member with the product is the identity. -/
theorem eval_comp_pi' (C : Pr.{w, w, w+1} k) :
    Pi.eval (fun i => (single C).cat i) (0 : Fin 1) ⋙
      (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (single C).total) =
        𝟭 (single C).total :=
  Functor.pi_ext _ _ fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- The functor of a morphism between one-member families that sends the index to the index
is additive, linear and cocontinuous. -/
theorem Hom.additive_linear_preservesColimits_toFunctor {C D : Pr.{w, w, w+1} k}
    (f : single C ⟶ single D) (hf : Hom.index f 0 = some 0) :
    (Hom.toFunctor f).Additive ∧ (Hom.toFunctor f).Linear k ∧
      PreservesColimitsOfSize.{w, w} (Hom.toFunctor f) := by
  obtain ⟨c⟩ := nonempty_carrier C
  have h := Hom.isCocontinuousMultilinear_multi f
    (fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact hf) 0 (fun _ => c)
  rw [single_eq_pi'] at h
  exact h

/-- A morphism between one-member families that sends the index to the index is the morphism
defined by its functor. -/
theorem Hom.ofFunctor_toFunctor {C D : Pr.{w, w, w+1} k} (f : single C ⟶ single D)
    (hf : Hom.index f 0 = some 0) :
    Hom.ofFunctor (Hom.toFunctor f) (Hom.additive_linear_preservesColimits_toFunctor f hf) =
      f := by
  refine Hom.eq_of_multi_eq (fun _ => rfl)
    (fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact hf) ?_
  change Pi.eval (fun i => (single C).cat i) (0 : Fin 1) ⋙
    (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (single C).total) ⋙ Hom.multi f = _
  rw [← Functor.assoc, eval_comp_pi']
  rfl

/-- The functor of a morphism between one-member families that sends the index to the base
point is constant. -/
theorem Hom.exists_toFunctor_eq_const {C D : Pr.{w, w, w+1} k} (f : single C ⟶ single D)
    (hf : Hom.index f 0 = none) :
    ∃ d : D.carrier, ∀ c : C.carrier, (Hom.toFunctor f).obj c = d := by
  obtain ⟨c₀⟩ := nonempty_carrier C
  refine ⟨(Hom.toFunctor f).obj c₀, fun c => ?_⟩
  refine Hom.functor_obj_eq_of_forall_ne f 0 (fun i => ?_) _ _
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hf]
  exact (Option.some_ne_none _).symm

/-! ### Functors of two variables -/

/-- Fixing the first variable of the identification of the product of two categories with the
product of the family of the two lets the second variable of the family vary. -/
theorem sectR_comp_pairFunctor (A B : Pr.{w, w, w+1} k) (a : A.carrier) (b : B.carrier) :
    Prod.sectR a B.carrier ⋙ pairFunctor A B =
      PrTensor.single ((pairFunctor A B).obj (a, b)) (1 : Fin 2) :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · exact (single_comp_eval_of_ne ((pairFunctor A B).obj (a, b))
        (by decide : (1 : Fin 2) ≠ 0)).symm
    · exact (single_comp_eval_self ((pairFunctor A B).obj (a, b)) (1 : Fin 2)).symm

/-- Fixing the second variable of the identification of the product of two categories with
the product of the family of the two lets the first variable of the family vary. -/
theorem sectL_comp_pairFunctor (A B : Pr.{w, w, w+1} k) (a : A.carrier) (b : B.carrier) :
    Prod.sectL A.carrier b ⋙ pairFunctor A B =
      PrTensor.single ((pairFunctor A B).obj (a, b)) (0 : Fin 2) :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · exact (single_comp_eval_self ((pairFunctor A B).obj (a, b)) (0 : Fin 2)).symm
    · exact (single_comp_eval_of_ne ((pairFunctor A B).obj (a, b))
        (by decide : (0 : Fin 2) ≠ 1)).symm

/-- The functor of two variables of a morphism from a family of two categories to a
one-member family that sends both indices to the index of the target is additive, linear and
cocontinuous in the second variable, for every object in the first, and in the first
variable, for every object in the second. -/
theorem Hom.additive_linear_preservesColimits_toBifunctor {A B D : Pr.{w, w, w+1} k}
    (f : pair A B ⟶ single D) (hf : ∀ i, Hom.index f i = some 0) :
    (∀ a, ((Hom.toBifunctor f).obj a).Additive ∧ ((Hom.toBifunctor f).obj a).Linear k ∧
        PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).obj a)) ∧
      ∀ b, ((Hom.toBifunctor f).flip.obj b).Additive ∧
        ((Hom.toBifunctor f).flip.obj b).Linear k ∧
          PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).flip.obj b) := by
  have hG := Hom.isCocontinuousMultilinear_multi f hf
  refine ⟨fun a => ?_, fun b => ?_⟩
  · obtain ⟨b⟩ := nonempty_carrier B
    have h := hG 1 ((pairFunctor A B).obj (a, b))
    rw [← sectR_comp_pairFunctor] at h
    exact h
  · obtain ⟨a⟩ := nonempty_carrier A
    have h := hG 0 ((pairFunctor A B).obj (a, b))
    rw [← sectL_comp_pairFunctor] at h
    exact h

/-! ### Families of functors of one variable -/

/-- A family of additive, linear and cocontinuous functors `F i` from `C i` to `D i` is the
functor of a morphism from the family `C` to the family `D` whose index map is the
identity. -/
theorem Hom.exists_functor_eq_pi {n : ℕ} (C D : Fin n → Pr.{w, w, w+1} k)
    (F : ∀ i, (C i).carrier ⥤ (D i).carrier)
    (hF : ∀ i, (F i).Additive ∧ (F i).Linear k ∧ PreservesColimitsOfSize.{w, w} (F i)) :
    ∃ f : of C ⟶ of D, Hom.index f = some ∧ Hom.functor f = Functor.pi F := by
  refine ⟨Hom.mk' (X := of C) (Y := of D) some
    (fun j => Pi.eval (fun i : {i : Fin n // some i = some j} => (C i.1).carrier) ⟨j, rfl⟩ ⋙ F j)
    (fun j i x => ?_), rfl, Functor.pi_ext _ _ fun j => rfl⟩
  obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
  rw [← Functor.assoc, single_comp_eval_self]
  exact hF j

/-- The index map of the projection of a family to its `i`-th member sends `i` to the index
of the target and every other index to the base point. -/
theorem Hom.index_proj (X : PrOp.Fam.{w} k) (i j : Fin X.1) :
    Hom.index (Hom.proj X i) j = if j = i then some 0 else none := by
  by_cases h : j = i
  · subst h
    rw [if_pos rfl]
    exact Hom.index_proj_self X j
  · rw [if_neg h]
    exact Hom.index_proj_of_ne X h

/-! ### Isomorphisms -/

/-- Two morphisms to a one-member family have isomorphic functors if and only if their
functors of all the variables are isomorphic. -/
theorem Hom.nonempty_functor_iso_iff {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k}
    (f g : X ⟶ single D) :
    Nonempty (Hom.functor f ≅ Hom.functor g) ↔ Nonempty (Hom.multi f ≅ Hom.multi g) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨Functor.isoWhiskerRight e _⟩
  · rintro ⟨e⟩
    refine ⟨NatIso.pi' fun j => ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact e

end PrOp.Fam

end PrTensor
