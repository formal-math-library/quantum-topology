/-
Cells of a monoidal homomorphism over a string of arrows.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.StatementNotions.SegalTricategory.StringMaps
import Canon.Lemmas.StatementNotions.Tricategory.ConstantUnit

/-!
# Cells of a monoidal homomorphism over a string of objects

Let a string of objects of a monoidal bicategory be given, with all of their products, and a string
of their images under a pseudofunctor `F` in a second one. A 1-cell `x : X ⟶ a` makes `X` an object
over the string, if `a` belongs to the string. Then the constraint cells of both monoidal
bicategories lie over the string, and the cells of a monoidal homomorphism may do so.

* `StatementNotions.HomomorphismStrings.χTri`,
  `StatementNotions.HomomorphismStrings.χNat_triangleComm`: the comparison `F X ⊗ F Y ⟶ F (X ⊗ Y)`
  over a string.
* `StatementNotions.HomomorphismStrings.ImageString`: the strings.
* `StatementNotions.HomomorphismStrings.ImageString.AssocOver`,
  `StatementNotions.HomomorphismStrings.ImageString.LeftOver`,
  `StatementNotions.HomomorphismStrings.ImageString.RightOver`: the cells of a monoidal homomorphism
  lie over a string.
-/

universe w₁ v₁ u₁ w v u

noncomputable section

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B] (F : A ⥤ᵖ B)
  {a b c o : A} {x : a ⟶ o} {y : b ⟶ o} {z : c ⟶ o} {u u' : a ⟶ b} {v : b ⟶ c}

/-- The image of a triangle. -/
def tri (n : u ≫ y ≅ x) : F.map u ≫ F.map y ≅ F.map x :=
  (F.mapComp u y).symm ≪≫ F.map₂Iso n

/-- The image of a 2-cell over an object lies over the image of the object. -/
theorem tri_map₂ {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {t : u ⟶ u'} (h : TriangleComm n n' t) :
    TriangleComm (F.tri n) (F.tri n') (F.map₂ t) := by
  unfold TriangleComm at *
  simp [tri, ← h, F.map₂_whisker_right]

/-- The comparison of identities lies over an object. -/
theorem tri_mapId (x : a ⟶ o) : TriangleComm (F.tri (λ_ x)) (λ_ (F.map x)) (F.mapId a).hom := by
  simp [TriangleComm, tri, F.map₂_left_unitor]

/-- The comparison of composites lies over an object. -/
theorem tri_mapComp (n : u ≫ y ≅ x) (m : v ≫ z ≅ y) :
    TriangleComm (F.tri (compTri n m)) (compTri (F.tri n) (F.tri m)) (F.mapComp u v).hom := by
  simp only [TriangleComm, tri, compTri, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_associator, F.map₂_whisker_left]
  simp

/-- The image of a triangle whose ends are composites. -/
theorem tri_comp {z' : A} {k : o ⟶ z'} (n : u ≫ y ≅ x) :
    F.tri ((α_ u y k).symm ≪≫ whiskerRightIso n k) =
      conjTri (F.mapTri n (F.map k)) (F.mapComp x k).symm (F.mapComp y k).symm := by
  ext
  simp only [tri, mapTri, conjTri, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Whitehead.map₂_associator_inv' F, F.map₂_whisker_right, Iso.symm_inv]
  simp

end CategoryTheory.Pseudofunctor

/-- A triangle with its ends replaced along identities. -/
theorem CategoryTheory.Bicategory.conjTri_refl {B : Type u} [Bicategory.{w, v} B] {a b z : B}
    {x : a ⟶ z} {y : b ⟶ z} {u : a ⟶ b} (n : u ≫ y ≅ x) :
    conjTri n (Iso.refl x) (Iso.refl y) = n := by
  ext
  simp [conjTri]

namespace CategoryTheory.Bicategory.TensorAssociator

open StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] (M : TensorAssociator B)

section Tensor

variable {a b c : B} (i : M.tensorObj a b ⟶ c) {X X' X'' Y Y' Y'' : B} {x : X ⟶ a} {x' : X' ⟶ a}
  {x'' : X'' ⟶ a} {y : Y ⟶ b} {y' : Y' ⟶ b} {y'' : Y'' ⟶ b}

/-- The triangle of a tensor product of two 1-cells. -/
def tri {u : X ⟶ X'} {v : Y ⟶ Y'} (n : u ≫ x' ≅ x) (m : v ≫ y' ≅ y) :
    M.tensorHom u v ≫ M.tensorHom x' y' ≫ i ≅ M.tensorHom x y ≫ i :=
  M.tensor.mapTri (x := x ×ₘ y) (Iso.prod n m) i

/-- Tensor products of 2-cells over objects lie over an object. -/
theorem tri_map₂ {u u₂ : X ⟶ X'} {v v₂ : Y ⟶ Y'} {n : u ≫ x' ≅ x} {n₂ : u₂ ≫ x' ≅ x}
    {m : v ≫ y' ≅ y} {m₂ : v₂ ≫ y' ≅ y} {t : u ⟶ u₂} {s : v ⟶ v₂} (ht : TriangleComm n n₂ t)
    (hs : TriangleComm m m₂ s) :
    TriangleComm (M.tri i n m) (M.tri i n₂ m₂) (M.tensor.map₂ (t ×ₘ s)) :=
  SegalTricategory.map₂_triangleComm (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) i ht hs

/-- The interchange lies over an object. -/
theorem tri_tensorator {u : X ⟶ X'} {u' : X' ⟶ X''} {v : Y ⟶ Y'} {v' : Y' ⟶ Y''}
    (n : u ≫ x' ≅ x) (n' : u' ≫ x'' ≅ x') (m : v ≫ y' ≅ y) (m' : v' ≫ y'' ≅ y') :
    TriangleComm (compTri (M.tri i n m) (M.tri i n' m')) (M.tri i (compTri n n') (compTri m m'))
      (tensorator M.tensor u u' v v').hom :=
  SegalTricategory.compTensorator_triangleComm (Hom := fun _ _ : Unit => B)
    (comp := fun _ _ _ => M.tensor) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) i n n' m m'

/-- The comparison of the identities of a tensor product lies over an object. -/
theorem tri_tensorIdIso (x : X ⟶ a) (y : Y ⟶ b) :
    TriangleComm (M.tri i (λ_ x) (λ_ y)) (λ_ (M.tensorHom x y ≫ i)) (M.tensorIdIso X Y).hom :=
  SegalTricategory.compIdIso_triangleComm (Hom := fun _ _ : Unit => B)
    (comp := fun _ _ _ => M.tensor) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) i x y

end Tensor

section Associator

variable {a b c ab bc abc : B} {i₀₁₂ : M.tensorObj a b ⟶ ab} {i₀₂₃ : M.tensorObj ab c ⟶ abc}
  {i₁₂₃ : M.tensorObj b c ⟶ bc} {i₀₁₃ : M.tensorObj a bc ⟶ abc}
  (ω : M.assocApp a b c ≫ M.tensorHom (𝟙 a) i₁₂₃ ≫ i₀₁₃ ≅ M.tensorHom i₀₁₂ (𝟙 c) ≫ i₀₂₃)
  {X X' Y Y' Z Z' : B}

/-- The triangle of the associator. -/
def assocTri (x : X ⟶ a) (y : Y ⟶ b) (z : Z ⟶ c) :
    M.assocApp X Y Z ≫ M.tensorHom x (M.tensorHom y z ≫ i₁₂₃) ≫ i₀₁₃ ≅
      M.tensorHom (M.tensorHom x y ≫ i₀₁₂) z ≫ i₀₂₃ :=
  SegalTricategory.assocTri (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) (d := ⟨⟩) (fun _ _ _ _ => M.associator) ω x y z

/-- The naturality cells of the associator lie over an object. -/
theorem assocTri_assocNat {x : X ⟶ a} {x' : X' ⟶ a} {y : Y ⟶ b} {y' : Y' ⟶ b} {z : Z ⟶ c}
    {z' : Z' ⟶ c} {u : X ⟶ X'} {v : Y ⟶ Y'} {w : Z ⟶ Z'} (n : u ≫ x' ≅ x) (m : v ≫ y' ≅ y)
    (l : w ≫ z' ≅ z) :
    TriangleComm (compTri (M.tri i₀₂₃ (M.tri i₀₁₂ n m) l) (M.assocTri ω x' y' z'))
      (compTri (M.assocTri ω x y z) (M.tri i₀₁₃ n (M.tri i₁₂₃ m l))) (M.assocNat u v w).hom :=
  SegalTricategory.assocNat_triangleComm (Hom := fun _ _ : Unit => B)
    (comp := fun _ _ _ => M.tensor) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) (d := ⟨⟩)
    (fun _ _ _ _ => M.associator) ω n m l

end Associator

end CategoryTheory.Bicategory.TensorAssociator

namespace CategoryTheory.TensorUnit

open StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {M : TensorAssociator B} (U : TensorUnit M)
  {a i : B} {ι : U.unit ⟶ i}

/-- The triangle of the unit object, as an identity. -/
theorem unitTri_eq : SegalTricategory.unitTri (Hom := fun _ _ : Unit => B)
    (id := fun _ => Pseudofunctor.constPt U.unit) (a := ⟨⟩) ι = λ_ ι := by
  ext
  exact (Bicategory.id_whiskerRight _ _ =≫ _).trans (Category.id_comp _)

section Left

variable {χ : M.tensorObj i a ⟶ a} (γ : M.tensorHom ι (𝟙 a) ≫ χ ≅ U.lApp a) {X X' : B}

/-- The triangle of the left unitor. -/
def lTri (x : X ⟶ a) : U.lApp X ≫ x ≅ M.tensorHom ι x ≫ χ :=
  SegalTricategory.leftTri (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (id := fun _ => Pseudofunctor.constPt U.unit) (a := ⟨⟩) (b := ⟨⟩)
    (fun _ _ => constantLeft U.leftUnitor) γ x

/-- The naturality cells of the left unitor lie over an object. -/
theorem lTri_lNat {x : X ⟶ a} {x' : X' ⟶ a} {u : X ⟶ X'} (n : u ≫ x' ≅ x) :
    TriangleComm (compTri (M.tri χ (λ_ ι) n) (U.lTri γ x')) (compTri (U.lTri γ x) n)
      (U.lNat u).hom := by
  rw [← unitTri_eq]
  exact SegalTricategory.lNat_triangleComm (Hom := fun _ _ : Unit => B)
    (comp := fun _ _ _ => M.tensor) (id := fun _ => Pseudofunctor.constPt U.unit) (a := ⟨⟩)
    (b := ⟨⟩) (fun _ _ => constantLeft U.leftUnitor) γ n

end Left

section Right

variable {χ : M.tensorObj a i ⟶ a} (δ : M.tensorHom (𝟙 a) ι ≫ χ ≅ U.rApp a) {X X' : B}

/-- The triangle of the right unitor. -/
def rTri (x : X ⟶ a) : U.rApp X ≫ x ≅ M.tensorHom x ι ≫ χ :=
  SegalTricategory.rightTri (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (id := fun _ => Pseudofunctor.constPt U.unit) (a := ⟨⟩) (b := ⟨⟩)
    (fun _ _ => constantRight U.rightUnitor) δ x

/-- The naturality cells of the right unitor lie over an object. -/
theorem rTri_rNat {x : X ⟶ a} {x' : X' ⟶ a} {u : X ⟶ X'} (n : u ≫ x' ≅ x) :
    TriangleComm (compTri (M.tri χ n (λ_ ι)) (U.rTri δ x')) (compTri (U.rTri δ x) n)
      (U.rNat u).hom := by
  rw [← unitTri_eq]
  exact SegalTricategory.rNat_triangleComm (Hom := fun _ _ : Unit => B)
    (comp := fun _ _ _ => M.tensor) (id := fun _ => Pseudofunctor.constPt U.unit) (a := ⟨⟩)
    (b := ⟨⟩) (fun _ _ => constantRight U.rightUnitor) δ n

end Right

section Inverse

variable {χ : M.tensorObj a i ⟶ a} (δ : M.tensorHom (𝟙 a) ι ≫ χ ≅ U.rApp a) {X : B} (x : X ⟶ a)

/-- The triangle of the inverse of the right unitor. -/
def rInvTri : U.rInvApp X ≫ M.tensorHom x ι ≫ χ ≅ x :=
  whiskerLeftIso _ (U.rTri δ x).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (U.rCounitIso X) x ≪≫
    λ_ x

/-- The counit of the right unitor lies over an object. -/
theorem rInvTri_rCounitIso :
    TriangleComm (compTri (U.rInvTri δ x) (U.rTri δ x)) (λ_ x) (U.rCounitIso X).hom := by
  simp [TriangleComm, compTri, rInvTri]

/-- The unit of the right unitor lies over an object. -/
theorem rTri_rUnitIso :
    TriangleComm (compTri (U.rTri δ x) (U.rInvTri δ x)) (λ_ (M.tensorHom x ι ≫ χ))
      (U.rUnitIso X).hom := by
  have h : (U.rUnitIso X).inv ▷ U.rApp X ⊗≫ U.rApp X ◁ (U.rCounitIso X).hom =
      (λ_ (U.rApp X)).hom ≫ (ρ_ (U.rApp X)).inv :=
    (Equivalence.appAdjunction U.rightUnitor X).left_triangle
  simp only [TriangleComm, compTri, rInvTri, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  rw [← cancel_epi ((U.rUnitIso X).inv ▷ (M.tensorHom x ι ≫ χ)), inv_hom_whiskerRight_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((U.rUnitIso X).inv ▷ (M.tensorHom x ι ≫ χ) ≫
          (U.rApp X ≫ U.rInvApp X) ◁ (U.rTri δ x).inv) ⊗≫ U.rApp X ◁ (U.rCounitIso X).hom ▷ x ⊗≫
          (U.rTri δ x).hom := by bicategory
    _ = 𝟙 _ ⊗≫ (U.rTri δ x).inv ⊗≫ ((U.rUnitIso X).inv ▷ U.rApp X ⊗≫
          U.rApp X ◁ (U.rCounitIso X).hom) ▷ x ⊗≫ (U.rTri δ x).hom := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((U.rTri δ x).inv ≫ (U.rTri δ x).hom) := by
      rw [h]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

end Inverse

end CategoryTheory.TensorUnit

namespace StatementNotions.HomomorphismStrings

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {S : TensorAssociator A} {M : TensorAssociator B} {F : A ⥤ᵖ B}
  (χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F)

section Comparison

variable {a b c : A} {i : S.tensorObj a b ⟶ c} {j : M.tensorObj (F.obj a) (F.obj b) ⟶ F.obj c}
  (m : χApp χ a b ≫ F.map i ≅ j) {X X' Y Y' : A} {x : X ⟶ a} {x' : X' ⟶ a} {y : Y ⟶ b}
  {y' : Y' ⟶ b} {u : X ⟶ X'} {v : Y ⟶ Y'}

variable (x y) in
/-- The triangle of the comparison of tensor products. -/
def χTri : χApp χ X Y ≫ F.map (S.tensorHom x y ≫ i) ≅ M.tensorHom (F.map x) (F.map y) ≫ j :=
  whiskerLeftIso _ (F.mapComp _ _) ≪≫ χ.appTri (o := (a, b)) m (x ×ₘ y)

variable (x y) in
/-- The triangle of the comparison, from that of a transformation. -/
theorem χTri_eq : χTri χ m x y = conjTri (χ.appTri (o := (a, b)) m (x ×ₘ y)) (Iso.refl _)
    (F.mapComp (S.tensorHom x y) i).symm :=
  congrArg (_ ≪≫ ·) (Iso.trans_refl _).symm

/-- The naturality cells of a comparison of tensor products lie over a string. -/
theorem tensorComparisonNat_triangleComm (n : u ≫ x' ≅ x) (k : v ≫ y' ≅ y) :
    TriangleComm
      (compTri (M.tensor.mapTri (x := F.map x ×ₘ F.map y) (Iso.prod (F.tri n) (F.tri k)) j)
        (χTri χ m x' y'))
      (compTri (χTri χ m x y) (F.tri (S.tensor.mapTri (x := x ×ₘ y) (Iso.prod n k) i)))
      (tensorComparisonNat χ u v).hom := by
  have h := (χ.naturality_triangleComm (o := (a, b)) m (x := x ×ₘ y) (y := x' ×ₘ y') (u := u ×ₘ v)
    (Iso.prod n k)).comp_conjTri (Iso.refl _) (Iso.refl _) (F.mapComp (S.tensorHom x y) i).symm
      (F.mapComp (S.tensorHom x' y') i).symm
  have h₁ : conjTri (((F.prod F).comp M.tensor).mapTri (a := (X, Y)) (b := (X', Y'))
      (o := (a, b)) (x := x ×ₘ y) (y := x' ×ₘ y') (u := u ×ₘ v) (Iso.prod n k) j) (Iso.refl _)
        (Iso.refl _) = M.tensor.mapTri (x := F.map x ×ₘ F.map y) (Iso.prod (F.tri n) (F.tri k)) j :=
    (conjTri_refl _).trans (Pseudofunctor.mapTri_comp (F.prod F) M.tensor (a := (X, Y))
      (b := (X', Y')) (o := (a, b)) (x := x ×ₘ y) (y := x' ×ₘ y') (u := u ×ₘ v) (Iso.prod n k) j)
  have h₂ : conjTri ((S.tensor.comp F).mapTri (a := (X, Y)) (b := (X', Y'))
      (o := (a, b)) (x := x ×ₘ y) (y := x' ×ₘ y') (u := u ×ₘ v) (Iso.prod n k) (F.map i))
        (F.mapComp (S.tensorHom x y) i).symm (F.mapComp (S.tensorHom x' y') i).symm =
      F.tri (S.tensor.mapTri (x := x ×ₘ y) (Iso.prod n k) i) :=
    (congrArg (fun t => conjTri t _ _) (Pseudofunctor.mapTri_comp S.tensor F (a := (X, Y))
      (b := (X', Y')) (o := (a, b)) (x := x ×ₘ y) (y := x' ×ₘ y') (u := u ×ₘ v) (Iso.prod n k)
        (F.map i))).trans (F.tri_comp _).symm
  rw [h₁, h₂, ← χTri_eq, ← χTri_eq] at h
  exact h

/-- The naturality cells of `χ` lie over a string. -/
theorem χNat_triangleComm (n : u ≫ x' ≅ x) (k : v ≫ y' ≅ y) :
    TriangleComm (compTri (M.tri j (F.tri n) (F.tri k)) (χTri χ m x' y'))
      (compTri (χTri χ m x y) (F.tri (S.tri i n k))) (χNat χ u v).hom :=
  tensorComparisonNat_triangleComm χ m n k

end Comparison

section Strings

variable {U : TensorUnit S} {V : TensorUnit M} (ι : V.unit ⟶ F.obj U.unit)

variable (U V) in
/-- A string of objects with all their products, and the products of their images. -/
structure ImageString (n : ℕ) where
  /-- The objects. -/
  obj (i j : Fin (n + 1)) (ij : i ≤ j) : A
  /-- The comparisons of products. -/
  s {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    S.tensorObj (obj i j ij) (obj j k jk) ⟶ obj i k (ij.trans jk)
  /-- They are equivalences. -/
  isEquivalence_s {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.IsEquivalence (s ij jk)
  /-- The comparisons of units. -/
  e (i : Fin (n + 1)) : U.unit ⟶ obj i i le_rfl
  /-- They are equivalences. -/
  isEquivalence_e (i : Fin (n + 1)) : Bicategory.IsEquivalence (e i)
  /-- The comparisons of products of the images. -/
  m {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    M.tensorObj (F.obj (obj i j ij)) (F.obj (obj j k jk)) ⟶ F.obj (obj i k (ij.trans jk))
  /-- The comparisons of units with the images. -/
  u (i : Fin (n + 1)) : V.unit ⟶ F.obj (obj i i le_rfl)
  /-- The comparisons with `χ`. -/
  χ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    χApp χ (obj i j ij) (obj j k jk) ≫ F.map (s ij jk) ≅ m ij jk
  /-- The comparisons with `ι`. -/
  ι (i : Fin (n + 1)) : ι ≫ F.map (e i) ≅ u i
  /-- The comparisons with the associator. -/
  ωS {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    S.assocApp (obj i j ij) (obj j k jk) (obj k l kl) ≫ S.tensorHom (𝟙 _) (s jk kl) ≫
      s ij (jk.trans kl) ≅ S.tensorHom (s ij jk) (𝟙 _) ≫ s (ij.trans jk) kl
  /-- The comparisons with the left unitor. -/
  γS {i j : Fin (n + 1)} (ij : i ≤ j) :
    S.tensorHom (e i) (𝟙 (obj i j ij)) ≫ s le_rfl ij ≅ U.lApp (obj i j ij)
  /-- The comparisons with the right unitor. -/
  δS {i j : Fin (n + 1)} (ij : i ≤ j) :
    S.tensorHom (𝟙 (obj i j ij)) (e j) ≫ s ij le_rfl ≅ U.rApp (obj i j ij)
  /-- The comparisons with the associator, for the images. -/
  ωM {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    M.assocApp (F.obj (obj i j ij)) (F.obj (obj j k jk)) (F.obj (obj k l kl)) ≫
      M.tensorHom (𝟙 _) (m jk kl) ≫ m ij (jk.trans kl) ≅
      M.tensorHom (m ij jk) (𝟙 _) ≫ m (ij.trans jk) kl
  /-- The comparisons with the left unitor, for the images. -/
  γM {i j : Fin (n + 1)} (ij : i ≤ j) :
    M.tensorHom (u i) (𝟙 (F.obj (obj i j ij))) ≫ m le_rfl ij ≅ V.lApp (F.obj (obj i j ij))
  /-- The comparisons with the right unitor, for the images. -/
  δM {i j : Fin (n + 1)} (ij : i ≤ j) :
    M.tensorHom (𝟙 (F.obj (obj i j ij))) (u j) ≫ m ij le_rfl ≅ V.rApp (F.obj (obj i j ij))

variable {χ ι} {n : ℕ} (σ : ImageString χ U V ι n)

namespace ImageString

section Cells

variable {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) {X Y Z : A}
  (x : X ⟶ σ.obj i j ij) (y : Y ⟶ σ.obj j k jk) (z : Z ⟶ σ.obj k l kl)

/-- The triangle of the path at which an associativity cell starts. -/
abbrev assocStart :=
  compTri (M.assocTri (σ.ωM ij jk kl) (F.map x) (F.map y) (F.map z))
    (compTri (M.tri (σ.m ij (jk.trans kl)) (λ_ (F.map x)) (χTri χ (σ.χ jk kl) y z))
      (χTri χ (σ.χ ij (jk.trans kl)) x (S.tensorHom y z ≫ σ.s jk kl)))

/-- The triangle of the path at which an associativity cell ends. -/
abbrev assocEnd :=
  compTri (M.tri (σ.m (ij.trans jk) kl) (χTri χ (σ.χ ij jk) x y) (λ_ (F.map z)))
    (compTri (χTri χ (σ.χ (ij.trans jk) kl) (S.tensorHom x y ≫ σ.s ij jk) z)
      (F.tri (S.assocTri (σ.ωS ij jk kl) x y z)))

/-- The triangle of the path at which a left unit cell starts. -/
abbrev leftStart :=
  compTri (M.tri (σ.m le_rfl ij) (σ.ι i) (λ_ (F.map x)))
    (compTri (χTri χ (σ.χ le_rfl ij) (σ.e i) x) (F.tri (U.lTri (σ.γS ij) x)))

/-- The triangle of the path at which a right unit cell starts. -/
abbrev rightStart :=
  compTri (M.tri (σ.m ij le_rfl) (λ_ (F.map x)) (σ.ι j))
    (compTri (χTri χ (σ.χ ij le_rfl) x (σ.e j)) (F.tri (U.rTri (σ.δS ij) x)))

end Cells

/-- The associativity cells of a homomorphism lie over the string. -/
def AssocOver (ω : ∀ X Y Z, AssocCell χ X Y Z) : Prop :=
  ∀ {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) {X Y Z : A}
    (x : X ⟶ σ.obj i j ij) (y : Y ⟶ σ.obj j k jk) (z : Z ⟶ σ.obj k l kl),
    TriangleComm (σ.assocStart ij jk kl x y z) (σ.assocEnd ij jk kl x y z) (ωFig χ ω X Y Z).hom

/-- The left unit cells of a homomorphism lie over the string. -/
def LeftOver (γ : ∀ X, LeftUnitCell χ ι X) : Prop :=
  ∀ {i j : Fin (n + 1)} (ij : i ≤ j) {X : A} (x : X ⟶ σ.obj i j ij),
    TriangleComm (σ.leftStart ij x) (V.lTri (σ.γM ij) (F.map x)) (γFig χ ι γ X).hom

/-- The right unit cell, typed through `χApp`. -/
def rightFig (δ : ∀ X, RightUnitCell χ ι X) (X : A) :
    M.tensorHom (𝟙 (F.obj X)) ι ≫ χApp χ X U.unit ≫ F.map (U.rApp X) ≅ V.rApp (F.obj X) :=
  δ X

/-- The right unit cells of a homomorphism lie over the string. -/
def RightOver (δ : ∀ X, RightUnitCell χ ι X) : Prop :=
  ∀ {i j : Fin (n + 1)} (ij : i ≤ j) {X : A} (x : X ⟶ σ.obj i j ij),
    TriangleComm (σ.rightStart ij x) (V.rTri (σ.δM ij) (F.map x)) (rightFig δ X).hom

/-- The pentagonator of the source lies over the string. -/
def PentagonOver (π : Pentagonator S) : Prop :=
  ∀ {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m) {X Y Z W : A}
    (x : X ⟶ σ.obj i j ij) (y : Y ⟶ σ.obj j k jk) (z : Z ⟶ σ.obj k l kl) (w : W ⟶ σ.obj l m lm),
    TriangleComm
      (compTri (S.tri (σ.s (ij.trans (jk.trans kl)) lm) (S.assocTri (σ.ωS ij jk kl) x y z) (λ_ w))
        (compTri (S.assocTri (σ.ωS ij (jk.trans kl) lm) x (S.tensorHom y z ≫ σ.s jk kl) w)
          (S.tri (σ.s ij (jk.trans (kl.trans lm))) (λ_ x) (S.assocTri (σ.ωS jk kl lm) y z w))))
      (compTri (S.assocTri (σ.ωS (ij.trans jk) kl lm) (S.tensorHom x y ≫ σ.s ij jk) z w)
        (S.assocTri (σ.ωS ij jk (kl.trans lm)) x y (S.tensorHom z w ≫ σ.s kl lm)))
      (π.app X Y Z W).hom

/-- The pentagonator of the target lies over the string. -/
def ImagePentagonOver (π : Pentagonator M) : Prop :=
  ∀ {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m) {X Y Z W : B}
    (x : X ⟶ F.obj (σ.obj i j ij)) (y : Y ⟶ F.obj (σ.obj j k jk)) (z : Z ⟶ F.obj (σ.obj k l kl))
    (w : W ⟶ F.obj (σ.obj l m lm)),
    TriangleComm
      (compTri (M.tri (σ.m (ij.trans (jk.trans kl)) lm) (M.assocTri (σ.ωM ij jk kl) x y z) (λ_ w))
        (compTri (M.assocTri (σ.ωM ij (jk.trans kl) lm) x (M.tensorHom y z ≫ σ.m jk kl) w)
          (M.tri (σ.m ij (jk.trans (kl.trans lm))) (λ_ x) (M.assocTri (σ.ωM jk kl lm) y z w))))
      (compTri (M.assocTri (σ.ωM (ij.trans jk) kl lm) (M.tensorHom x y ≫ σ.m ij jk) z w)
        (M.assocTri (σ.ωM ij jk (kl.trans lm)) x y (M.tensorHom z w ≫ σ.m kl lm)))
      (π.app X Y Z W).hom

/-- The middle unit cells of the source lie over the string. -/
def MiddleOver (ν : TwoUnitors U) : Prop :=
  ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) {X Y : A} (x : X ⟶ σ.obj i j ij)
    (y : Y ⟶ σ.obj j k jk),
    TriangleComm
      (compTri (S.assocTri (σ.ωS ij le_rfl jk) x (σ.e j) y)
        (S.tri (σ.s ij jk) (λ_ x) (U.lTri (σ.γS jk) y)))
      (S.tri (σ.s ij jk) (U.rTri (σ.δS ij) x) (λ_ y)) (ν.middleApp X Y).hom

/-- The middle unit cells of the target lie over the string. -/
def ImageMiddleOver (ν : TwoUnitors V) : Prop :=
  ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) {X Y : B} (x : X ⟶ F.obj (σ.obj i j ij))
    (y : Y ⟶ F.obj (σ.obj j k jk)),
    TriangleComm
      (compTri (M.assocTri (σ.ωM ij le_rfl jk) x (σ.u j) y)
        (M.tri (σ.m ij jk) (λ_ x) (V.lTri (σ.γM jk) y)))
      (M.tri (σ.m ij jk) (V.rTri (σ.δM ij) x) (λ_ y)) (ν.middleApp X Y).hom

end ImageString

end Strings

end StatementNotions.HomomorphismStrings
