/-
Loops coloured plaquette by plaquette in a Levin-Wen model with boundary.
-/
import Canon.Lemmas.StringNet.GappedBoundary.Product
import Canon.Lemmas.TensorCat.GappedBoundary.TrivialLoops
import Canon.Lemmas.TensorCat.GappedBoundary.VacuumVertex

/-!
# Loops coloured plaquette by plaquette

A colouring of the plaquettes gives insertions at all labellings: an edge with the label `y`
between colours `s` and `t` carries `s ⊗ (y ⊗ tᘁ)` and the spins get the loops of the colours at
their corners. An end at a vertex where nothing is inserted is weighed by the coefficient of the
unitor, which makes sense when the two colours beside it are trivial.

* `StringNet.homScalar`: the coefficient of a morphism between representatives.
* `StringNet.SurfaceLattice.colourFamily`, `StringNet.SurfaceLattice.colourOperator`.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary

section Scalar

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D]

open Classical in
/-- The coefficient of a morphism between chosen representatives of classes of simple objects:
zero between different classes, the scalar on one class. -/
def homScalar (y y' : SimpleClass D) : (y.out ⟶ y'.out) →ₗ[k] k :=
  if h : y = y' then
    GappedBoundary.scalarMap k (IsLocallyFinite.bijective_algebraMap_end k y.out) ∘ₗ
      Linear.rightComp k y.out (eqToHom (congrArg SimpleClass.out h).symm)
  else 0

/-- The coefficient of the identity is one. -/
@[simp]
theorem homScalar_id (y : SimpleClass D) : homScalar k y y (𝟙 y.out) = 1 := by
  simp [homScalar, GappedBoundary.scalarMap, endScalar_id k (SimpleClass.id_out_ne_zero y)]

/-- A morphism between representatives is its coefficient times the identification. -/
theorem eq_homScalar_smul {y : SimpleClass D} (f : y.out ⟶ y.out) :
    f = homScalar k y y f • 𝟙 y.out := by
  simp only [homScalar, dite_true, eqToHom_refl, LinearMap.comp_apply, Linear.rightComp_apply,
    Category.comp_id, GappedBoundary.scalarMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact (endScalar_smul_self k
    (let ⟨c, hc⟩ := (IsLocallyFinite.bijective_algebraMap_end k y.out).2 f
     ⟨c, (Algebra.algebraMap_eq_smul_one c).symm.trans hc⟩)).symm

/-- The coefficient is multiplicative. -/
theorem homScalar_comp {y z x : SimpleClass D} (f : y.out ⟶ z.out) (g : z.out ⟶ x.out) :
    homScalar k y x (f ≫ g) = homScalar k y z f * homScalar k z x g := by
  have : Limits.HasKernels D := IsLocallyFinite.hasKernels k D
  rcases eq_or_ne y z with rfl | h
  · rw [eq_homScalar_smul k f, Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul,
      map_smul, homScalar_id, smul_eq_mul, mul_one]
  · have hf : f = 0 := SimpleClass.homOrthogonal_out.eq_zero h f
    subst hf
    simp

end Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Loops inserted at the three corners of a bulk vertex, the colours being read from the
edges. -/
def bulkInsert (split : Bool) {a b sM q r sR : C} (e₁ : a = b) (e₂ : q = sM) (e₃ : r = sR)
    (A B D : C) : bulkSpin k split A B D →ₗ[k]
      bulkSpin k split (bulkEdge a sR A) (bulkEdge b q B) (bulkEdge sM r D) :=
  match split with
  | true =>
    { toFun := fun φ : A ⟶ B ⊗ D => (splitInsert a sM sR φ ≫
        (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 D)) :
          bulkEdge a sR A ⟶ bulkEdge b q B ⊗ bulkEdge sM r D)
      map_add' := fun (φ φ' : A ⟶ B ⊗ D) => 
        (congrArg (· ≫ _) (splitInsert_add a sM sR φ φ')).trans (Preadditive.add_comp ..)
      map_smul' := fun c (φ : A ⟶ B ⊗ D) => 
        (congrArg (· ≫ _) (splitInsert_smul a sM sR c φ)).trans (Linear.smul_comp ..) }
  | false =>
    { toFun := fun φ : B ⊗ D ⟶ A =>
        ((bulkMap (eqToHom e₁.symm) (eqToHom e₂.symm) (𝟙 B) ⊗ₘ
          bulkMap (𝟙 sM) (eqToHom e₃.symm) (𝟙 D)) ≫ mergeInsert a sM sR φ :
          bulkEdge b q B ⊗ bulkEdge sM r D ⟶ bulkEdge a sR A)
      map_add' := fun (φ φ' : B ⊗ D ⟶ A) => 
        (congrArg (_ ≫ ·) (mergeInsert_add a sM sR φ φ')).trans (Preadditive.comp_add ..)
      map_smul' := fun c (φ : B ⊗ D ⟶ A) => 
        (congrArg (_ ≫ ·) (mergeInsert_smul a sM sR c φ)).trans (Linear.comp_smul ..) }

/-- Loops inserted at the two corners of a boundary vertex, the colour `B` before it and `A`
after it along the boundary. -/
def boundaryInsert (split : Bool) {p q B A : C} (e₁ : p = bif split then B else A)
    (e₂ : q = bif split then A else B) (x : C) (m n : M) : boundarySpin k split x m n →ₗ[k]
      boundarySpin k split (bulkEdge p q x) (B ⊙ₗ m) (A ⊙ₗ n) :=
  match split, e₁, e₂ with
  | true, e₁, e₂ =>
    { toFun := fun φ : m ⟶ x ⊙ₗ n => (outInsert B A φ ≫
        (bulkMap (eqToHom e₁.symm) (eqToHom e₂) (𝟙 x) ⊙ₗₘ 𝟙 (A ⊙ₗ n)) :
          B ⊙ₗ m ⟶ bulkEdge p q x ⊙ₗ A ⊙ₗ n)
      map_add' := fun (φ φ' : m ⟶ x ⊙ₗ n) => 
        (congrArg (· ≫ _) (outInsert_add (k := k) B A φ φ')).trans (Preadditive.add_comp ..)
      map_smul' := fun c (φ : m ⟶ x ⊙ₗ n) => 
        (congrArg (· ≫ _) (outInsert_smul B A c φ)).trans (Linear.smul_comp ..) }
  | false, e₁, e₂ =>
    { toFun := fun φ : x ⊙ₗ m ⟶ n => ((bulkMap (eqToHom e₁) (eqToHom e₂.symm) (𝟙 x) ⊙ₗₘ
        𝟙 (B ⊙ₗ m)) ≫ inInsert A B φ : bulkEdge p q x ⊙ₗ B ⊙ₗ m ⟶ A ⊙ₗ n)
      map_add' := fun (φ φ' : x ⊙ₗ m ⟶ n) => 
        (congrArg (_ ≫ ·) (inInsert_add (k := k) A B φ φ')).trans (Preadditive.comp_add ..)
      map_smul' := fun c (φ : x ⊙ₗ m ⟶ n) => 
        (congrArg (_ ≫ ·) (inInsert_smul A B c φ)).trans (Linear.comp_smul ..) }

namespace SurfaceLattice

variable (C M) {V W E : Type*} (L : SurfaceLattice V W E) [IsAlgClosed k] [IsLocallyFinite k C]
  [IsLocallyFinite k M] (s : L.Plaquette → C)

open Classical in
/-- The insertions of the loops of a colouring. -/
def colourFamily : L.InsertionFamily k C M where
  obj e y := bulkEdge (s (L.leftPlaquette e)) (s (L.rightPlaquette e)) y.out
  bdryObj w m := s (L.sidePlaquette w) ⊙ₗ m.out
  bulk v y₀ y₁ y₂ := bulkInsert k (L.split v) (congrArg s (L.leftPlaquette_leg_one v).symm)
    (congrArg s (L.rightPlaquette_leg_one v)) (congrArg s (L.rightPlaquette_leg_two v))
    y₀.out y₁.out y₂.out
  bdry w y m n := boundaryInsert k (L.boundarySplit w)
    (by cases h : L.boundarySplit w <;> simp [L.leftPlaquette_boundaryLeg w, h])
    (by cases h : L.boundarySplit w <;> simp [L.rightPlaquette_boundaryLeg w, h])
    y.out m.out n.out
  endIn e x y :=
    if h : s (L.leftPlaquette e) = 𝟙_ C ∧ s (L.rightPlaquette e) = 𝟙_ C then
      homScalar k y x ∘ₗ Linear.rightComp k y.out (bulkUnitAt h.1 h.2 x.out).hom
    else 0
  endOut e x y :=
    if h : s (L.leftPlaquette e) = 𝟙_ C ∧ s (L.rightPlaquette e) = 𝟙_ C then
      homScalar k x y ∘ₗ Linear.leftComp k y.out (bulkUnitAt h.1 h.2 x.out).inv
    else 0
  bdryEndIn w x m :=
    if h : s (L.sidePlaquette w) = 𝟙_ C then
      homScalar k m x ∘ₗ Linear.rightComp k m.out (bdryUnitAt h x.out).hom
    else 0
  bdryEndOut w x m :=
    if h : s (L.sidePlaquette w) = 𝟙_ C then
      homScalar k x m ∘ₗ Linear.leftComp k m.out (bdryUnitAt h x.out).inv
    else 0

variable [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- The operator that inserts the loops of a colouring at the chosen vertices and resolves the
edges. -/
def colourOperator (act : V → Prop) (actB : W → Prop) : Module.End k (L.Space k C M) :=
  ∑ l, resolved act actB ((L.colourFamily k C M s).at l) (fun _ => 𝟙 _) fun _ => 𝟙 _

end SurfaceLattice

end StringNet
