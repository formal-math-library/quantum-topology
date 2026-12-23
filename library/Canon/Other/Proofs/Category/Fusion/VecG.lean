import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Canon.Other.Proofs.Category.GradedVect
import Canon.Other.Proofs.Category.ThreeCocycle
import Canon.Other.Proofs.Lemmas.Category.GradedVect
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Graded vector spaces twisted by a three-cocycle

For a monoid `G` and a three-cocycle `ω` with values in the units of `k`, `VecG ω` is the bundled
monoidal category of finite-dimensional `G`-graded vector spaces with tensor product multiplying
degrees and with associativity constraint given by `ω` on homogeneous vectors; where a type is
expected it stands for its objects, on which the category and monoidal structures of the bundle are
instances. It is rigid when `G` is a group, and abelian when `k` is a field.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped Kronecker

namespace Canon

open GradedVect

namespace VecG

section Monomial

variable {k : Type v} [CommRing k] {G : Type u}

/-- The morphism matching two homogeneous bases along a bijection, with a scalar at each vector. -/
noncomputable def monomial {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = X.degree s) (c : X.Index → k) : X ⟶ Y :=
  open scoped Classical in
  homMk (fun s t => if e s = t then c s else 0)
    fun s t h => if_neg fun est => h (by rw [← est, he])

variable {X Y Z X' Y' Z' : GradedVect k G}

open scoped Classical in
theorem matrix_monomial (e : X.Index ≃ Y.Index) (he) (c : X.Index → k) (s : X.Index)
    (t : Y.Index) : matrix (monomial e he c) s t = if e s = t then c s else 0 :=
  rfl

theorem monomial_comp_apply (e : X.Index ≃ Y.Index) (he) (c : X.Index → k) (f : Y ⟶ Z)
    (s : X.Index) (u : Z.Index) :
    matrix (monomial e he c ≫ f) s u = c s * matrix f (e s) u := by
  classical
  simp [Matrix.mul_apply, matrix_monomial]

theorem comp_monomial_apply (f : X ⟶ Y) (e : Y.Index ≃ Z.Index) (he) (c : Y.Index → k)
    (s : X.Index) (u : Z.Index) :
    matrix (f ≫ monomial e he c) s u = matrix f s (e.symm u) * c (e.symm u) := by
  classical
  simp only [matrix_comp, Matrix.mul_apply, matrix_monomial]
  rw [Finset.sum_eq_single (e.symm u)]
  · simp
  · intro t _ ht
    rw [if_neg fun h => ht (by simp [← h]), mul_zero]
  · simp

theorem monomial_comp_monomial (e : X.Index ≃ Y.Index) (he) (c : X.Index → k)
    (e' : Y.Index ≃ Z.Index) (he') (c' : Y.Index → k) :
    monomial e he c ≫ monomial e' he' c' =
      monomial (e.trans e') (fun s => (he' (e s)).trans (he s)) (fun s => c s * c' (e s)) := by
  classical
  ext s u
  rw [monomial_comp_apply, matrix_monomial]
  show _ = if e' (e s) = u then c s * c' (e s) else 0
  split_ifs <;> simp

theorem monomial_congr {e e' : X.Index ≃ Y.Index} (he) (he') {c c' : X.Index → k}
    (h₁ : ∀ s, e s = e' s) (h₂ : ∀ s, c s = c' s) :
    monomial e he c = monomial e' he' c' := by
  classical
  ext s t
  simp [matrix_monomial, h₁, h₂]

theorem id_eq_monomial (X : GradedVect k G) :
    𝟙 X = monomial (Equiv.refl _) (fun _ => rfl) (fun _ => 1) := by
  classical
  ext s t
  show _ = if s = t then (1 : k) else 0
  simp [matrix_id, Matrix.one_apply]

/-- The isomorphism matching two homogeneous bases along a bijection, with invertible scalars. -/
@[simps hom]
noncomputable def monomialIso {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = X.degree s) (c : X.Index → kˣ) : X ≅ Y where
  hom := monomial e he fun s => (c s : k)
  inv := monomial e.symm (fun t => by rw [← he, e.apply_symm_apply])
    fun t => ((c (e.symm t))⁻¹ : kˣ)
  hom_inv_id := by
    rw [monomial_comp_monomial, id_eq_monomial]
    exact monomial_congr _ _ (by simp) (by simp)
  inv_hom_id := by
    rw [monomial_comp_monomial, id_eq_monomial]
    exact monomial_congr _ _ (by simp) (by simp)

end Monomial

section Monoid

variable {k : Type v} [CommRing k] {G : Type u} [Monoid G] {X Y Z X' Y' Z' : GradedVect k G}

/-- The tensor product of based graded spaces: pairs of basis vectors, with degrees multiplied. -/
abbrev tensorObj (X Y : GradedVect k G) : GradedVect k G :=
  ⟨X.Index × Y.Index, fun p => X.degree p.1 * Y.degree p.2⟩

/-- The unit: one basis vector of degree `1`. -/
abbrev unitObj : GradedVect k G :=
  single (1 : G)

/-- The tensor product of morphisms, given by Kronecker products of matrices. -/
def tensorHom (f : X ⟶ Y) (f' : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  homMk (fun p q => matrix f p.1 q.1 * matrix f' p.2 q.2) fun p q h => by
    by_cases h₁ : X.degree p.1 = Y.degree q.1
    · rw [matrix_eq_zero f' fun h₂ => h (by simp only [h₁, h₂]), mul_zero]
    · rw [matrix_eq_zero f h₁, zero_mul]

@[simp]
theorem matrix_tensorHom (f : X ⟶ Y) (f' : X' ⟶ Y') :
    matrix (tensorHom f f') = matrix f ⊗ₖ matrix f' :=
  rfl

theorem tensorHom_id_id (X Y : GradedVect k G) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  classical
  apply matrix_injective
  ext p q
  simp only [matrix_tensorHom, matrix_id, Matrix.one_kronecker_one, Matrix.one_apply]

theorem tensorHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    tensorHom (f ≫ g) (f' ≫ g') = tensorHom f f' ≫ tensorHom g g' := by
  apply matrix_injective
  simp only [matrix_tensorHom, matrix_comp, Matrix.mul_kronecker_mul]

theorem matrix_id_apply_self (X : GradedVect k G) (s : X.Index) : matrix (𝟙 X) s s = 1 := by
  classical
  rw [matrix_id, Matrix.one_apply_eq]

theorem monomialIso_comp_apply {e : X.Index ≃ Y.Index} {he} {c : X.Index → kˣ} (f : Y ⟶ Z)
    (s : X.Index) (u : Z.Index) :
    matrix ((monomialIso e he c).hom ≫ f) s u = (c s : k) * matrix f (e s) u :=
  monomial_comp_apply e he (fun s => (c s : k)) f s u

theorem comp_monomialIso_apply {e : Y.Index ≃ Z.Index} {he} {c : Y.Index → kˣ} (f : X ⟶ Y)
    (s : X.Index) (u : Z.Index) :
    matrix (f ≫ (monomialIso e he c).hom) s u = matrix f s (e.symm u) * (c (e.symm u) : k) :=
  comp_monomial_apply f e he (fun s => (c s : k)) s u

theorem monomialIso_inv_comp_apply {e : X.Index ≃ Y.Index} {he} {c : X.Index → kˣ} (f : X ⟶ Z)
    (s : Y.Index) (u : Z.Index) :
    matrix ((monomialIso e he c).inv ≫ f) s u =
      (((c (e.symm s))⁻¹ : kˣ) : k) * matrix f (e.symm s) u := by
  classical
  show matrix (monomial (Y := X) e.symm (fun t => by rw [← he, e.apply_symm_apply])
    (fun t => (((c (e.symm t))⁻¹ : kˣ) : k)) ≫ f) s u = _
  rw [monomial_comp_apply]

theorem tensorHom_monomial (e : X.Index ≃ Y.Index) (he) (c : X.Index → k)
    (e' : X'.Index ≃ Y'.Index) (he') (c' : X'.Index → k) :
    tensorHom (monomial e he c) (monomial e' he' c') =
      monomial (X := tensorObj X X') (Y := tensorObj Y Y') (e.prodCongr e')
        (fun p => by simp [he, he']) (fun p => c p.1 * c' p.2) := by
  classical
  ext p q
  simp only [matrix_tensorHom, Matrix.kroneckerMap_apply, matrix_monomial, Equiv.prodCongr_apply,
    Prod.map, Prod.ext_iff]
  split_ifs <;> simp_all

variable (ω : ThreeCocycle G kˣ)

/-- The associativity constraint: `ω` of the three degrees. -/
noncomputable def associator (X Y Z : GradedVect k G) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  monomialIso (Equiv.prodAssoc _ _ _) (fun _ => (mul_assoc _ _ _).symm)
    fun p => ω (X.degree p.1.1) (Y.degree p.1.2) (Z.degree p.2)

/-- The left unit constraint. -/
noncomputable def leftUnitor (X : GradedVect k G) : tensorObj unitObj X ≅ X :=
  monomialIso (Equiv.punitProd _) (fun _ => (one_mul _).symm)
    fun p => (ω 1 1 (X.degree p.2))⁻¹

/-- The right unit constraint. -/
noncomputable def rightUnitor (X : GradedVect k G) : tensorObj X unitObj ≅ X :=
  monomialIso (Equiv.prodPUnit _) (fun _ => (mul_one _).symm) fun p => ω (X.degree p.1) 1 1

theorem associator_naturality (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ (associator ω X' Y' Z').hom =
      (associator ω X Y Z).hom ≫ tensorHom f (tensorHom g h) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  show matrix f a a' * matrix g b b' * matrix h c c' *
      (ω (X'.degree a') (Y'.degree b') (Z'.degree c') : k) =
    (ω (X.degree a) (Y.degree b) (Z.degree c) : k) *
      (matrix f a a' * (matrix g b b' * matrix h c c'))
  by_cases h₁ : matrix f a a' = 0
  · simp [h₁]
  by_cases h₂ : matrix g b b' = 0
  · simp [h₂]
  by_cases h₃ : matrix h c c' = 0
  · simp [h₃]
  rw [degree_eq_of_matrix_ne_zero f h₁, degree_eq_of_matrix_ne_zero g h₂,
    degree_eq_of_matrix_ne_zero h h₃]
  ring

theorem leftUnitor_naturality (f : X ⟶ Y) :
    tensorHom (𝟙 unitObj) f ≫ (leftUnitor ω Y).hom = (leftUnitor ω X).hom ≫ f := by
  classical
  ext ⟨⟨⟩, a⟩ a'
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  show matrix (𝟙 unitObj) PUnit.unit PUnit.unit * matrix f a a' *
      ((ω 1 1 (Y.degree a'))⁻¹ : kˣ) = ((ω 1 1 (X.degree a))⁻¹ : kˣ) * matrix f a a'
  rw [matrix_id_apply_self, one_mul]
  by_cases h₁ : matrix f a a' = 0
  · simp [h₁]
  rw [degree_eq_of_matrix_ne_zero f h₁]
  ring

theorem rightUnitor_naturality (f : X ⟶ Y) :
    tensorHom f (𝟙 unitObj) ≫ (rightUnitor ω Y).hom = (rightUnitor ω X).hom ≫ f := by
  classical
  ext ⟨a, ⟨⟩⟩ a'
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  show matrix f a a' * matrix (𝟙 unitObj) PUnit.unit PUnit.unit *
      (ω (Y.degree a') 1 1 : k) = (ω (X.degree a) 1 1 : k) * matrix f a a'
  rw [matrix_id_apply_self, mul_one]
  by_cases h₁ : matrix f a a' = 0
  · simp [h₁]
  rw [degree_eq_of_matrix_ne_zero f h₁]
  ring

theorem pentagon (W X Y Z : GradedVect k G) :
    tensorHom (associator ω W X Y).hom (𝟙 Z) ≫ (associator ω W (tensorObj X Y) Z).hom ≫
        tensorHom (𝟙 W) (associator ω X Y Z).hom =
      (associator ω (tensorObj W X) Y Z).hom ≫ (associator ω W X (tensorObj Y Z)).hom := by
  simp only [associator, id_eq_monomial]
  erw [tensorHom_monomial, tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial,
    monomial_comp_monomial]
  refine monomial_congr _ _ (fun p => rfl) fun p => ?_
  simp only [Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Equiv.coe_refl, Prod.map, id_eq,
    mul_one, one_mul, ← Units.val_mul, Units.val_inj]
  rw [← mul_assoc]
  exact (ω.isThreeCocycle _ _ _ _).symm
  all_goals intro s; simp [mul_assoc]

theorem triangle (X Y : GradedVect k G) :
    (associator ω X unitObj Y).hom ≫ tensorHom (𝟙 X) (leftUnitor ω Y).hom =
      tensorHom (rightUnitor ω X).hom (𝟙 Y) := by
  simp only [associator, leftUnitor, rightUnitor, id_eq_monomial]
  erw [tensorHom_monomial, tensorHom_monomial, monomial_comp_monomial]
  refine monomial_congr _ _ (fun p => rfl) fun p => ?_
  simp only [Equiv.prodAssoc_apply, mul_one, one_mul, ← Units.val_mul, Units.val_inj]
  rw [ω.apply_one_middle (X.degree p.1.1), mul_inv_cancel_right]
  all_goals intro s; simp [mul_assoc]

/-- The twisted tensor product on graded spaces: degrees multiply, morphisms tensor as matrices,
and the associator multiplies a triple of homogeneous vectors by `ω` of their degrees. -/
@[instance_reducible]
noncomputable def twistedMonoidalCategory : MonoidalCategory (GradedVect k G) :=
  letI : MonoidalCategoryStruct (GradedVect k G) :=
    { tensorObj := tensorObj
      tensorHom := tensorHom
      whiskerLeft := fun X _ _ f => tensorHom (𝟙 X) f
      whiskerRight := fun f Y => tensorHom f (𝟙 Y)
      tensorUnit := unitObj
      associator := associator ω
      leftUnitor := leftUnitor ω
      rightUnitor := rightUnitor ω }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ => associator_naturality ω f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => leftUnitor_naturality ω f)
    (rightUnitor_naturality := fun f => rightUnitor_naturality ω f)
    (pentagon := pentagon ω)
    (triangle := triangle ω)

end Monoid

end VecG

/-- `Vec_G^ω`: the monoidal category of finite-dimensional `G`-graded vector spaces over `k`, with
the tensor product that multiplies degrees and the associator given by the three-cocycle `ω`.


-/
noncomputable def VecG {k : Type v} [CommRing k] {G : Type u} [Monoid G] (ω : ThreeCocycle G kˣ) :
    Bundled fun C : Type (u + 1) => Σ' (_ : Category.{max u v} C), MonoidalCategory C :=
  ⟨GradedVect k G, ⟨GradedVect.category, VecG.twistedMonoidalCategory ω⟩⟩

namespace VecG

section Monoid

variable {k : Type v} [CommRing k] {G : Type u} [Monoid G] {X Y Z X' Y' Z' : GradedVect k G}
  (ω : ThreeCocycle G kˣ)

noncomputable instance instCategory : Category.{max u v} (VecG ω) :=
  (VecG ω).str.1

noncomputable instance instPreadditive : Preadditive (VecG ω) :=
  GradedVect.preadditive

noncomputable instance instLinear : Linear k (VecG ω) :=
  GradedVect.linear

noncomputable instance instMonoidalCategory : MonoidalCategory (VecG ω) :=
  (VecG ω).str.2

@[simp]
theorem degree_tensorUnit (s : GradedVect.Index (𝟙_ (VecG ω) : GradedVect k G)) :
    GradedVect.degree (𝟙_ (VecG ω) : GradedVect k G) s = 1 :=
  rfl

@[simp]
theorem degree_tensor (A B : VecG ω)
    (s : GradedVect.Index (A ⊗ B : VecG ω)) :
    GradedVect.degree (A ⊗ B : VecG ω) s = GradedVect.degree A s.1 * GradedVect.degree B s.2 :=
  rfl

theorem tensorHom_add_right (f : X ⟶ Y) (g g' : X' ⟶ Y') :
    tensorHom f (g + g') = tensorHom f g + tensorHom f g' :=
  matrix_injective (Matrix.kronecker_add _ _ _)

theorem add_tensorHom (f f' : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHom (f + f') g = tensorHom f g + tensorHom f' g :=
  matrix_injective (Matrix.add_kronecker _ _ _)

theorem tensorHom_smul_right (f : X ⟶ Y) (r : k) (g : X' ⟶ Y') :
    tensorHom f (r • g) = r • tensorHom f g :=
  matrix_injective (Matrix.kronecker_smul _ _ _)

theorem smul_tensorHom (r : k) (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHom (r • f) g = r • tensorHom f g :=
  matrix_injective (Matrix.smul_kronecker _ _ _)

noncomputable instance instMonoidalPreadditive : MonoidalPreadditive (VecG ω) where
  whiskerLeft_zero {X _ _} := matrix_injective (Matrix.kronecker_zero (matrix (𝟙 X)))
  zero_whiskerRight {X _ _} := matrix_injective (Matrix.zero_kronecker (matrix (𝟙 X)))
  whiskerLeft_add {X _ _} f g := tensorHom_add_right (𝟙 X) f g
  add_whiskerRight {X _ _} f g := add_tensorHom f g (𝟙 X)

noncomputable instance instMonoidalLinear : MonoidalLinear k (VecG ω) where
  whiskerLeft_smul X _ _ r f := tensorHom_smul_right (𝟙 X) r f
  smul_whiskerRight r _ _ f X := smul_tensorHom r f (𝟙 X)

/-- The one-dimensional object `δ_g` of degree `g`.

-/
def δ (g : G) : VecG ω :=
  single g

/-- `δ_g ⊗ δ_h ≅ δ_{gh}`. -/
noncomputable def tensorδIso (g h : G) : δ ω g ⊗ δ ω h ≅ δ ω (g * h) :=
  monomialIso (X := tensorObj (single g) (single h)) (Y := single (g * h))
    (Equiv.punitProd _) (fun _ => rfl) fun _ => 1

end Monoid

section Group

variable {k : Type v} [CommRing k] {G : Type u} [Group G] (ω : ThreeCocycle G kˣ)

/-- The coevaluation for two bases in inverse degrees. -/
noncomputable def coev {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = (X.degree s)⁻¹) : (unitObj : GradedVect k G) ⟶ tensorObj X Y :=
  open scoped Classical in
  homMk (fun _ p => if e p.1 = p.2 then 1 else 0)
    fun _ p h => if_neg fun hp => h (by simp [← hp, he])

/-- The evaluation for two bases in inverse degrees, scaled so as to be an exact pairing with the
coevaluation. -/
noncomputable def ev {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = (X.degree s)⁻¹) : tensorObj Y X ⟶ (unitObj : GradedVect k G) :=
  open scoped Classical in
  homMk (fun p _ => if e p.2 = p.1 then
      (((ω (X.degree p.2) (X.degree p.2)⁻¹ (X.degree p.2) * ω 1 1 (X.degree p.2) *
        ω (X.degree p.2) 1 1)⁻¹ : kˣ) : k) else 0)
    fun p _ h => if_neg fun hp => h (by simp [← hp, he])

theorem coev_ev_scalar (g : G) :
    (ω g g⁻¹ g * ω g⁻¹ g g⁻¹) * (ω 1 1 g * ω g 1 1) * (ω g⁻¹ 1 1 * ω 1 1 g⁻¹) = 1 := by
  have h₁ := ω.isThreeCocycle g g⁻¹ g g⁻¹
  simp only [mul_inv_cancel, inv_mul_cancel, ω.apply_one_middle g g⁻¹] at h₁
  have h₂ : ω 1 g g⁻¹ * ω 1 1 g = 1 := by
    have := ω.isThreeCocycle 1 1 g g⁻¹
    simp only [one_mul, mul_inv_cancel] at this
    have h11 : ω 1 1 1 = 1 := by simpa using ω.apply_one_middle 1 1
    rw [h11, mul_one] at this
    rw [mul_comm (ω 1 1 g)] at this
    exact mul_right_cancel (b := ω 1 g g⁻¹) (by rw [one_mul]; exact this.symm)
  have h₃ : ω g g⁻¹ 1 * ω g⁻¹ 1 1 = 1 := by
    have := ω.isThreeCocycle g g⁻¹ 1 1
    simp only [mul_one, mul_inv_cancel] at this
    have h11 : ω 1 1 1 = 1 := by simpa using ω.apply_one_middle 1 1
    rw [h11, one_mul, mul_assoc] at this
    exact (left_eq_mul.1 this)
  calc ω g g⁻¹ g * ω g⁻¹ g g⁻¹ * (ω 1 1 g * ω g 1 1) * (ω g⁻¹ 1 1 * ω 1 1 g⁻¹)
      = ω g g⁻¹ g * (ω g 1 1 * ω 1 1 g⁻¹) * ω g⁻¹ g g⁻¹ * (ω 1 1 g * ω g⁻¹ 1 1) := by
        ac_rfl
    _ = ω 1 g g⁻¹ * ω 1 1 g * (ω g g⁻¹ 1 * ω g⁻¹ 1 1) := by
        rw [← h₁]; exact mul_mul_mul_comm _ _ _ _
    _ = 1 := by rw [h₂, h₃, one_mul]

theorem coev_ev {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = (X.degree s)⁻¹) :
    tensorHom (𝟙 Y) (coev e he) ≫ (associator ω Y X Y).inv ≫
        tensorHom (ev ω e he) (𝟙 Y) =
      (rightUnitor ω Y).hom ≫ (leftUnitor ω Y).inv := by
  classical
  ext ⟨t, ⟨⟩⟩ ⟨⟨⟩, t'⟩
  refine Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm
  rw [matrix_comp]
  refine (Finset.sum_eq_single (t, (e.symm t, t)) (fun q _ hq => ?_) (by simp)).trans ?_
  · obtain ⟨a, b, c⟩ := q
    refine (congrArg (_ * ·) (monomialIso_inv_comp_apply _ _ _)).trans ?_
    show (matrix (𝟙 Y) t a * (if e b = c then (1 : k) else 0)) *
      (_ * ((if e b = a then _ else 0) * matrix (𝟙 Y) c t')) = 0
    rcases eq_or_ne t a with rfl | h
    · by_cases h₁ : e b = c
      · by_cases h₂ : e b = t
        · refine absurd ?_ hq
          simp [← h₁, h₂, Equiv.eq_symm_apply]
        · rw [if_neg h₂, zero_mul, mul_zero, mul_zero]
      · rw [if_neg h₁, mul_zero, zero_mul]
    · rw [matrix_id, Matrix.one_apply_ne h, zero_mul, zero_mul]
  · refine (congrArg (_ * ·) (monomialIso_inv_comp_apply _ _ _)).trans ?_
    show (matrix (𝟙 Y) t t * (if e (e.symm t) = t then (1 : k) else 0)) *
      (((ω (Y.degree t) (X.degree (e.symm t)) (Y.degree t))⁻¹ : kˣ) *
        ((if e (e.symm t) = t then _ else 0) * matrix (𝟙 Y) t t')) =
      (ω (Y.degree t) 1 1 : k) * matrix (leftUnitor ω Y).inv t (PUnit.unit, t')
    rw [matrix_id_apply_self, if_pos (e.apply_symm_apply t), if_pos (e.apply_symm_apply t),
      one_mul, one_mul]
    simp only [leftUnitor, monomialIso]
    erw [matrix_monomial]
    by_cases h : t = t'
    · subst h
      rw [matrix_id_apply_self, if_pos (by simp), mul_one, ← Units.val_mul, ← Units.val_mul,
        Units.val_inj, inv_inv]
      show (ω (Y.degree t) (X.degree (e.symm t)) (Y.degree t))⁻¹ *
          (ω (X.degree (e.symm t)) (X.degree (e.symm t))⁻¹ (X.degree (e.symm t)) *
            ω 1 1 (X.degree (e.symm t)) * ω (X.degree (e.symm t)) 1 1)⁻¹ =
        ω (Y.degree t) 1 1 * ω 1 1 (Y.degree t)
      generalize hg : X.degree (e.symm t) = g
      have ht : Y.degree t = g⁻¹ := by rw [← hg, ← he, e.apply_symm_apply]
      rw [ht, ← mul_inv, inv_eq_iff_mul_eq_one]
      refine Eq.trans ?_ (coev_ev_scalar ω g)
      ac_rfl
    · rw [matrix_id, Matrix.one_apply_ne h, if_neg (by simpa using h), mul_zero, mul_zero,
        mul_zero]

theorem ev_coev {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = (X.degree s)⁻¹) :
    tensorHom (coev e he) (𝟙 X) ≫ (associator ω X Y X).hom ≫ tensorHom (𝟙 X) (ev ω e he) =
      (leftUnitor ω X).hom ≫ (rightUnitor ω X).inv := by
  classical
  ext ⟨⟨⟩, a⟩ ⟨a', ⟨⟩⟩
  refine Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm
  rw [matrix_comp]
  refine (Finset.sum_eq_single ((a, e a), a) (fun q _ hq => ?_) (by simp)).trans ?_
  · obtain ⟨⟨x, y⟩, z⟩ := q
    refine (congrArg (_ * ·) (monomialIso_comp_apply _ _ _)).trans ?_
    show ((if e x = y then (1 : k) else 0) * matrix (𝟙 X) a z) *
      (_ * (matrix (𝟙 X) x a' * (if e z = y then _ else 0))) = 0
    rcases eq_or_ne a z with rfl | h
    · by_cases h₁ : e x = y
      · by_cases h₂ : e a = y
        · refine absurd ?_ hq
          simp [h₂, e.injective (h₁.trans h₂.symm)]
        · rw [if_neg h₂, mul_zero, mul_zero, mul_zero]
      · rw [if_neg h₁, zero_mul, zero_mul]
    · rw [matrix_id, Matrix.one_apply_ne h, mul_zero, zero_mul]
  · refine (congrArg (_ * ·) (monomialIso_comp_apply _ _ _)).trans ?_
    show ((if e a = e a then (1 : k) else 0) * matrix (𝟙 X) a a) *
      ((ω (X.degree a) (Y.degree (e a)) (X.degree a) : k) *
        (matrix (𝟙 X) a a' * (if e a = e a then _ else 0))) =
      (((ω 1 1 (X.degree a))⁻¹ : kˣ) : k) * matrix (rightUnitor ω X).inv a (a', PUnit.unit)
    rw [matrix_id_apply_self, if_pos rfl, if_pos rfl, one_mul, one_mul]
    simp only [rightUnitor, monomialIso]
    erw [matrix_monomial]
    by_cases h : a = a'
    · subst h
      rw [matrix_id_apply_self, if_pos (by simp), one_mul, ← Units.val_mul, ← Units.val_mul,
        Units.val_inj]
      show ω (X.degree a) (Y.degree (e a)) (X.degree a) *
          (ω (X.degree a) (X.degree a)⁻¹ (X.degree a) * ω 1 1 (X.degree a) *
            ω (X.degree a) 1 1)⁻¹ =
        (ω 1 1 (X.degree a))⁻¹ * (ω (X.degree a) 1 1)⁻¹
      rw [he, mul_assoc (ω (X.degree a) (X.degree a)⁻¹ (X.degree a)), mul_inv,
        mul_inv_cancel_left, mul_inv]
    · rw [matrix_id, Matrix.one_apply_ne h, if_neg (by simpa using h), zero_mul, mul_zero,
        mul_zero]

/-- Based spaces with a bijection of bases inverting degrees form an exact pairing. -/
@[implicit_reducible]
noncomputable def exactPairing {X Y : VecG ω} (e : GradedVect.Index X ≃ GradedVect.Index Y)
    (he : ∀ s, GradedVect.degree Y (e s) = (GradedVect.degree X s)⁻¹) : ExactPairing X Y where
  coevaluation' := coev e he
  evaluation' := ev ω e he
  coevaluation_evaluation' := coev_ev ω e he
  evaluation_coevaluation' := ev_coev ω e he

/-- The dual object: the same basis in inverse degrees. -/
def dual (X : VecG ω) : VecG ω :=
  @GradedVect.mk k G (GradedVect.Index X) (GradedVect.instFintypeIndex X)
    fun s => (GradedVect.degree X s)⁻¹

/-- `Vec_G^ω` is rigid.


-/
noncomputable instance instRigidCategory : RigidCategory (VecG ω) where
  rightDual X :=
    { rightDual := dual ω X
      exact := exactPairing ω (Equiv.refl _) fun _ => rfl }
  leftDual X :=
    { leftDual := dual ω X
      exact := exactPairing ω (X := dual ω X) (Y := X) (Equiv.refl (GradedVect.Index X))
        fun s => (inv_inv (GradedVect.degree X s)).symm }

end Group

section Abelian

variable {k : Type v} [Field k] {G : Type u} [Group G] (ω : ThreeCocycle G kˣ)

noncomputable instance instAbelian : Abelian (VecG ω) :=
  GradedVect.abelian

instance isLocallyFinite_finiteHom (X Y : VecG ω) : Module.Finite k (X ⟶ Y) :=
  GradedVect.finite_hom X Y

end Abelian

end VecG

end Canon
