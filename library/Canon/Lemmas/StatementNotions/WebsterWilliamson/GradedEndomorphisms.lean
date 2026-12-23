import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Endomorphisms of all degrees

In a linear category with shifts, the morphisms from an object to its shifts form a graded algebra
under composition, and a functor that commutes with shifts gives a map of graded algebras.
-/

open CategoryTheory DirectSum

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Shift

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [HasShift C ℤ] [HasShift D ℤ]
  [HasShift E ℤ]

/-- The degree of a composite may be written in another way. -/
theorem mk_comp {X Y Z : C} {a b c : ℤ} (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b)
    (h : b + a = c) : (⟨b + a, f.comp g rfl⟩ : Σ n, ShiftedHom X Z n) = ⟨c, f.comp g h⟩ := by
  subst h; rfl

/-- Composition as the multiplication of endomorphisms of all degrees. -/
@[implicit_reducible]
def endGMul (X : C) : GradedMonoid.GMul fun n : ℤ ↦ ShiftedHom X X n where
  mul a b := b.comp a rfl

/-- The identity as an endomorphism of degree zero. -/
@[implicit_reducible]
def endGOne (X : C) : GradedMonoid.GOne fun n : ℤ ↦ ShiftedHom X X n where
  one := ShiftedHom.mk₀ 0 rfl (𝟙 X)

attribute [local instance] endGMul endGOne in
/-- The endomorphisms of all degrees of an object, multiplied by composition. -/
@[implicit_reducible]
def endGMonoid (X : C) : GradedMonoid.GMonoid fun n : ℤ ↦ ShiftedHom X X n where
  one_mul := fun ⟨n, a⟩ ↦ (mk_comp a _ (zero_add n)).trans
    (congrArg (Sigma.mk n) (a.comp_mk₀_id 0 rfl))
  mul_one := fun ⟨n, a⟩ ↦ (mk_comp _ a (add_zero n)).trans
    (congrArg (Sigma.mk n) (a.mk₀_id_comp 0 rfl))
  mul_assoc := fun ⟨l, a⟩ ⟨m, b⟩ ⟨n, c⟩ ↦
    (mk_comp c (b.comp a rfl) (add_assoc l m n)).trans
      (congrArg (Sigma.mk _) (ShiftedHom.comp_assoc c b a rfl rfl (add_assoc l m n)).symm)

/-- The image of an endomorphism of degree `n` under a functor, with the image of the object
replaced by an isomorphic object. -/
def transport (F : C ⥤ D) [F.CommShift ℤ] {X : C} {Y : D} (e : F.obj X ≅ Y) {n : ℤ}
    (a : ShiftedHom X X n) : ShiftedHom Y Y n :=
  e.inv ≫ a.map F ≫ e.hom⟦n⟧'

/-- Transport is compatible with composition. -/
theorem transport_comp (F : C ⥤ D) [F.CommShift ℤ] {X : C} {Y : D} (e : F.obj X ≅ Y) {l m n : ℤ}
    (a : ShiftedHom X X l) (b : ShiftedHom X X m) (h : m + l = n) :
    transport F e (a.comp b h) = (transport F e a).comp (transport F e b) h := by
  have h₁ := (shiftFunctorAdd' D m l n h).inv.naturality e.hom
  have h₂ : e.hom⟦l⟧' ≫ e.inv⟦l⟧' = 𝟙 _ := by simp [← Functor.map_comp]
  dsimp at h₁
  rw [transport, ShiftedHom.map_comp]
  simp only [transport, ShiftedHom.comp, Functor.map_comp, Category.assoc, h₁, reassoc_of% h₂]

/-- Transport takes the identity to the identity. -/
theorem transport_one (F : C ⥤ D) [F.CommShift ℤ] {X : C} {Y : D} (e : F.obj X ≅ Y) :
    transport F e (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X)) = ShiftedHom.mk₀ 0 rfl (𝟙 Y) := by
  have h := (shiftFunctorZero' D (0 : ℤ) rfl).inv.naturality e.hom
  dsimp at h
  rw [transport, ShiftedHom.map_mk₀]
  simp [ShiftedHom.mk₀, ← h]

/-- Transport along a composite of functors. -/
theorem transport_transport {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ]
    [H.CommShift ℤ] (c : F ⋙ G ≅ H) [NatTrans.CommShift c.hom ℤ] {X : C} {Y : D} {Z : E}
    (e₁ : F.obj X ≅ Y) (e₂ : G.obj Y ≅ Z) (e₃ : H.obj X ≅ Z)
    (h : G.map e₁.hom ≫ e₂.hom = c.hom.app X ≫ e₃.hom) {n : ℤ} (a : ShiftedHom X X n) :
    transport G e₂ (transport F e₁ a) = transport H e₃ a := by
  have h₁ := a.map_naturality c.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at h₁
  have h₂ : e₂.inv ≫ G.map e₁.inv ≫ c.hom.app X = e₃.inv := by
    rw [← cancel_mono e₃.hom, Category.assoc, Category.assoc, ← h, ← G.map_comp_assoc]
    simp
  have h₃ : (G.map e₁.hom)⟦n⟧' ≫ e₂.hom⟦n⟧' = (c.hom.app X)⟦n⟧' ≫ e₃.hom⟦n⟧' := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc] at h₁
  simp only [transport, ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality_assoc, h₃, reassoc_of% h₁, reassoc_of% h₂]

end Shift

section Linear

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The graded ring of endomorphisms of all degrees of an object. -/
@[implicit_reducible]
def endGRing (X : C) : GRing fun n : ℤ ↦ ShiftedHom X X n where
  toGMonoid := endGMonoid X
  mul_zero a := ShiftedHom.zero_comp X _ a rfl
  zero_mul a := ShiftedHom.comp_zero X a rfl
  mul_add a b c := ShiftedHom.add_comp b c a rfl
  add_mul a b c := ShiftedHom.comp_add c a b rfl
  natCast m := ShiftedHom.mk₀ 0 rfl (m • 𝟙 X)
  natCast_zero := by simp
  natCast_succ m := by simp [add_smul]; rfl
  intCast m := ShiftedHom.mk₀ 0 rfl (m • 𝟙 X)
  intCast_ofNat m := by simp
  intCast_negSucc_ofNat m := by simp [Int.negSucc_eq, add_smul]

attribute [local instance] endGRing

/-- Composites are products. -/
theorem directSum_of_comp {X : C} {l m n : ℤ} (h : l + m = n) (c : ShiftedHom X X l)
    (b : ShiftedHom X X m) :
    DirectSum.of (fun n ↦ ShiftedHom X X n) n (b.comp c h) =
      DirectSum.of (fun n ↦ ShiftedHom X X n) l c *
        DirectSum.of (fun n ↦ ShiftedHom X X n) m b := by
  subst h
  exact (DirectSum.of_mul_of c b).symm

variable {k : Type*} [CommRing k] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- The graded algebra of endomorphisms of all degrees of an object. -/
@[implicit_reducible]
def endGAlgebra (X : C) : GAlgebra k fun n : ℤ ↦ ShiftedHom X X n :=
  have h {n : ℤ} (a : ShiftedHom X X n) (r : k) :
      a.comp (ShiftedHom.mk₀ 0 rfl (r • 𝟙 X)) (zero_add n) = r • a := by simp
  have h' {n : ℤ} (a : ShiftedHom X X n) (r : k) :
      (ShiftedHom.mk₀ 0 rfl (r • 𝟙 X)).comp a (add_zero n) = r • a := by simp
  { toFun :=
      { toFun := fun r ↦ ShiftedHom.mk₀ 0 rfl (r • 𝟙 X)
        map_zero' := by simp
        map_add' := fun r s ↦ by simp [add_smul] }
    map_one := by simp; rfl
    map_mul := fun r s ↦
      (congrArg (Sigma.mk 0) (by simp [mul_smul])).trans (mk_comp _ _ (zero_add 0)).symm
    commutes := fun r ⟨n, a⟩ ↦ (mk_comp a _ (zero_add n)).trans
      ((congrArg (Sigma.mk n) ((h a r).trans (h' a r).symm)).trans (mk_comp _ a (add_zero n)).symm)
    smul_def := fun r ⟨n, a⟩ ↦
      (congrArg (Sigma.mk n) (h a r).symm).trans (mk_comp a _ (zero_add n)).symm }

attribute [local instance] endGAlgebra

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Linear k]
  (F : C ⥤ D) [F.CommShift ℤ] [F.Additive] [F.Linear k] {X : C} {Y : D} (e : F.obj X ≅ Y)

variable (k) in
/-- Transport is linear. -/
def transportLinear (n : ℤ) : ShiftedHom X X n →ₗ[k] ShiftedHom Y Y n where
  toFun a := transport F e a
  map_add' a b := by simp [transport]
  map_smul' r a := by simp [transport]

variable (k) in
/-- The map between the algebras of endomorphisms of all degrees given by a functor. -/
def transportHom : (⨁ n : ℤ, ShiftedHom X X n) →ₐ[k] ⨁ n : ℤ, ShiftedHom Y Y n :=
  DirectSum.toAlgebra k _
    (fun n ↦ (DirectSum.lof k ℤ (fun n ↦ ShiftedHom Y Y n) n).comp (transportLinear k F e n))
    (congrArg (DirectSum.of _ 0) (transport_one F e))
    (fun a b ↦ (congrArg (DirectSum.of _ _) (transport_comp F e b a rfl)).trans
      (DirectSum.of_mul_of _ _).symm)

@[simp]
theorem transportHom_of {n : ℤ} (a : ShiftedHom X X n) :
    transportHom k F e (DirectSum.of (fun n ↦ ShiftedHom X X n) n a) =
      DirectSum.of (fun n ↦ ShiftedHom Y Y n) n (transport F e a) :=
  DirectSum.toAddMonoid_of (fun n ↦ ((DirectSum.lof k ℤ (fun n ↦ ShiftedHom Y Y n) n).comp
    (transportLinear k F e n)).toAddMonoidHom) n a

end Linear

end StatementNotions.WebsterWilliamson
