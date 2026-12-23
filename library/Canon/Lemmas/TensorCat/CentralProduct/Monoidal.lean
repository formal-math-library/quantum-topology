/-
The monoidal structure on a relative product of monoidal bimodules.
-/
import Canon.Lemmas.PrTensor.TensorTransport
import Canon.Lemmas.TensorCat.CentralProduct.Balancing
import Canon.Lemmas.TensorCat.CentralProduct.Transformations
import Canon.Lemmas.TensorCat.Dual.CompositeLeftAction
import Canon.Lemmas.TensorCat.Dual.ProductMonoidal
import Canon.FurtherNotions.MonoidalBimodule

/-!
# The monoidal structure on a relative product of monoidal bimodules

Let `P` be a monoidal `A`–`B`-bimodule and `Q` a monoidal `B`–`C`-bimodule whose carriers are finite
monoidal categories, and let `T : P × Q ⥤ R`, written `(x, y) ↦ x ⊠ y`, exhibit `R` as the relative
Deligne tensor product of their carriers over `B`.

* `TensorCat.CentralBimodule.productTensorData`: a functor of two variables on `R`, right exact and
  linear in each, with `(x₁ ⊠ y₁, x₂ ⊠ y₂) ↦ (x₁ ⊗ x₂) ⊠ (y₁ ⊗ y₂)`, compatibly with the balancings.
* `TensorCat.CentralBimodule.productMonoidalData`: it makes `R` a monoidal category in which
  `(x, y) ↦ x ⊠ y` is monoidal.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory ComparisonTheorems.MonoidalBimodule

open CategoryTheory.Functor (uncurry_obj_map_fst uncurry_obj_map_snd)

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

universe w v u

attribute [local instance] endofunctorMonoidalCategory sectLUnitMonoidal sectRUnitMonoidal
  leftAction rightAction

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {P : CentralBimodule.{w, v, u} k A B} {Q : CentralBimodule.{w, v, u} k B C}

variable [IsFiniteMonoidal k P.carrier] [IsFiniteMonoidal k Q.carrier]
  {R : Type u} [Category.{v} R] [Abelian R] [Linear k R]
  {T : BalancedFunctor k B P.carrier Q.carrier R} (hT : IsRelativeDeligneProduct k T)
  (hgen : ∀ r : R, ∃ (x : P.carrier) (y : Q.carrier) (π : (T.functor.obj x).obj y ⟶ r), Epi π)

/-- The functor of two variables on the relative product whose value at `x₁ ⊠ y₁`, `x₂ ⊠ y₂` is
`(x₁ ⊗ x₂) ⊠ (y₁ ⊗ y₂)`. -/
def productTensorData : DenseTensorData (Functor.uncurry.obj T.functor) :=
  let S := doublyBalancedProduct T (IsFiniteMonoidal.tensor_bilinear (k := k) (C := P.carrier))
    (IsFiniteMonoidal.tensor_bilinear (k := k) (C := Q.carrier))
  have hM := IsLocallyFinite.abelian (k := k) (C := P.carrier)
  have hN := IsLocallyFinite.abelian (k := k) (C := Q.carrier)
  { tens := S.bifunctor hT hgen hM hN
    μ := fun X Y => S.bifunctorIso hT hgen hM hN X.1 X.2 Y.1 Y.2
    μ_natural_left := fun {X X'} f Y =>
      (congrArg (fun t => NatTrans.app t _ ≫ _) ((S.bifunctor hT hgen hM hN).map_comp _ _)).trans
        (Transport.square₂ (S.bifunctorIso_naturality_fst hT hgen hM hN f.1 X.2 Y.1 Y.2).symm
          (S.bifunctorIso_naturality_snd hT hgen hM hN X'.1 f.2 Y.1 Y.2).symm).symm
    μ_natural_right := fun X {Y Y'} g =>
      (congrArg (· ≫ _) (((S.bifunctor hT hgen hM hN).obj _).map_comp _ _)).trans
        (Transport.square₂ (S.bifunctorIso_naturality_fst' hT hgen hM hN X.1 X.2 g.1 Y.2).symm
          (S.bifunctorIso_naturality_snd' hT hgen hM hN X.1 X.2 Y'.1 g.2).symm).symm }

/-- The tensor product is right exact and linear in each variable. -/
theorem isRightExactBilinear_productTensorData :
    IsRightExactBilinear k (productTensorData hT hgen).tens :=
  DoublyBalanced.isRightExactBilinear_bifunctor _ hT hgen _ _

/-- The balancing in the first variable passes the second through the half-braiding of `P`. -/
theorem productTensorData_balancing (b : B) (x : P.carrier) (y : Q.carrier)
    (Y : P.carrier × Q.carrier) :
    ((productTensorData hT hgen).tens.map (balancingHom T b x y)).app
          ((Functor.uncurry.obj T.functor).obj Y) ≫
        ((productTensorData hT hgen).μ (x, (Q.leftCenter.obj b).1 ⊗ y) Y).hom =
      ((productTensorData hT hgen).μ (x ⊗ (P.rightCenter.obj b).1, y) Y).hom ≫
        Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b)
          ((α_ x (P.rightCenter.obj b).1 Y.1).hom ≫ x ◁ ((P.rightCenter.obj b).2.β Y.1).hom ≫
            (α_ x Y.1 (P.rightCenter.obj b).1).inv)
          (α_ (Q.leftCenter.obj b).1 y Y.2).inv := by
  exact (DoublyBalanced.bifunctorIso_balancing _ hT hgen _ _ x b y Y.1 Y.2).trans
    (congrArg (_ ≫ ·) (productBalancing_hom T x b y Y.1 Y.2))

/-- The balancing in the second variable passes the first through the half-braiding of `Q`. -/
theorem productTensorData_balancing' (X : P.carrier × Q.carrier) (b : B) (x : P.carrier)
    (y : Q.carrier) :
    ((productTensorData hT hgen).tens.obj ((Functor.uncurry.obj T.functor).obj X)).map
          (balancingHom T b x y) ≫
        ((productTensorData hT hgen).μ X (x, (Q.leftCenter.obj b).1 ⊗ y)).hom =
      ((productTensorData hT hgen).μ X (x ⊗ (P.rightCenter.obj b).1, y)).hom ≫
        Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b)
          (α_ X.1 x (P.rightCenter.obj b).1).inv
          ((α_ (Q.leftCenter.obj b).1 X.2 y).inv ≫ ((Q.leftCenter.obj b).2.β X.2).hom ▷ y ≫
            (α_ X.2 (Q.leftCenter.obj b).1 y).hom) := by
  exact (DoublyBalanced.bifunctorIso_balancing' _ hT hgen _ _ X.1 X.2 x b y).trans
    (congrArg (_ ≫ ·) (productBalancing'_hom T X.1 X.2 x b y))

/-- The associators of `P` and `Q` give an associator of the tensor product. -/
theorem exists_associator :
    ∃ φ : bifunctorComp₁₂ (productTensorData hT hgen).tens (productTensorData hT hgen).tens ≅
        bifunctorComp₂₃ (productTensorData hT hgen).tens (productTensorData hT hgen).tens,
      ∀ X Y Z, ((φ.hom.app ((Functor.uncurry.obj T.functor).obj X)).app
          ((Functor.uncurry.obj T.functor).obj Y)).app ((Functor.uncurry.obj T.functor).obj Z) =
        ((productTensorData hT hgen).assocIso X Y Z).hom := by
  have ht := isRightExactBilinear_productTensorData hT hgen
  let t := productTensorData hT hgen
  exact hT.exists_natIso₃ ⟨inferInstance, rfl⟩ hgen (ht.bifunctorComp₁₂ ht) (ht.bifunctorComp₂₃ ht)
    t.assocIso (fun f Y Z => t.assocIso_natural₁ f Y Z)
    (fun x b y Y Z => Transport.assoc_word₁ t.tens _ t.μ (balancingHom T b)
      (map_comp_balancingHom T b) t.μ_natural_left (productTensorData_balancing hT hgen b) x y Y Z)
    (fun X _ _ f Z => t.assocIso_natural₂ X f Z)
    (fun X x b y Z => Transport.assoc_word₂ t.tens _ t.μ (balancingHom T b)
      (map_comp_balancingHom T b) t.μ_natural_left t.μ_natural_right
      (productTensorData_balancing hT hgen b)
      (fun X => productTensorData_balancing' hT hgen X b) X x y Z)
    (fun X Y _ _ f => t.assocIso_natural₃ X Y f)
    (fun X Y x b y => Transport.assoc_word₃ t.tens _ t.μ (balancingHom T b)
      (map_comp_balancingHom T b) t.μ_natural_right
      (fun X => productTensorData_balancing' hT hgen X b) X Y x y)

/-- The left unitors of `P` and `Q` give a left unitor of the tensor product. -/
theorem exists_leftUnitor :
    ∃ φ : (productTensorData hT hgen).tens.obj ((Functor.uncurry.obj T.functor).obj (𝟙_ _)) ≅ 𝟭 R,
      ∀ X, φ.hom.app ((Functor.uncurry.obj T.functor).obj X) =
        ((productTensorData hT hgen).leftUnitIso X).hom := by
  let t := productTensorData hT hgen
  obtain ⟨φ, hφ⟩ := hT.exists_iso_of_naturality ⟨inferInstance, rfl⟩
    ((isRightExactBilinear_productTensorData hT hgen).1 _) isRightExactLinear_id
    (fun x y => t.leftUnitIso (x, y))
    (fun {x x'} f y => by
      have h := t.leftUnitIso_natural (f ×ₘ 𝟙 y)
      rw [uncurry_obj_map_fst] at h
      exact h)
    (fun x {y y'} g => by
      have h := t.leftUnitIso_natural (𝟙 x ×ₘ g)
      rw [uncurry_obj_map_snd] at h
      exact h)
    (fun x b y => Transport.leftUnit_word t.tens _ t.μ (balancingHom T b)
      (map_comp_balancingHom T b) (fun X => productTensorData_balancing' hT hgen X b) x y)
  exact ⟨φ, fun X => hφ X.1 X.2⟩

/-- The right unitors of `P` and `Q` give a right unitor of the tensor product. -/
theorem exists_rightUnitor :
    ∃ φ : (productTensorData hT hgen).tens.flip.obj
        ((Functor.uncurry.obj T.functor).obj (𝟙_ _)) ≅ 𝟭 R,
      ∀ X, φ.hom.app ((Functor.uncurry.obj T.functor).obj X) =
        ((productTensorData hT hgen).rightUnitIso X).hom := by
  let t := productTensorData hT hgen
  obtain ⟨φ, hφ⟩ := hT.exists_iso_of_naturality ⟨inferInstance, rfl⟩
    ((isRightExactBilinear_productTensorData hT hgen).2 _) isRightExactLinear_id
    (fun x y => t.rightUnitIso (x, y))
    (fun {x x'} f y => by
      have h := t.rightUnitIso_natural (f ×ₘ 𝟙 y)
      rw [uncurry_obj_map_fst] at h
      exact h)
    (fun x {y y'} g => by
      have h := t.rightUnitIso_natural (𝟙 x ×ₘ g)
      rw [uncurry_obj_map_snd] at h
      exact h)
    (fun x b y => Transport.rightUnit_word t.tens _ t.μ (balancingHom T b)
      (map_comp_balancingHom T b) (productTensorData_balancing hT hgen b) x y)
  exact ⟨φ, fun X => hφ X.1 X.2⟩

/-- The monoidal structure on the relative product: the tensor product of `x₁ ⊠ y₁` and `x₂ ⊠ y₂` is
`(x₁ ⊗ x₂) ⊠ (y₁ ⊗ y₂)`, and the unit object is `𝟙 ⊠ 𝟙`. -/
def productMonoidalData : DenseMonoidalData (Functor.uncurry.obj T.functor) :=
  have ht := isRightExactBilinear_productTensorData hT hgen
  { tens := (productTensorData hT hgen).tens
    unit := (Functor.uncurry.obj T.functor).obj (𝟙_ _)
    ε := Iso.refl _
    μ := (productTensorData hT hgen).μ
    μ_natural_left := (productTensorData hT hgen).μ_natural_left
    μ_natural_right := (productTensorData hT hgen).μ_natural_right
    assoc := (exists_associator hT hgen).choose
    assoc_hom_app := (exists_associator hT hgen).choose_spec
    leftUnitor := (exists_leftUnitor hT hgen).choose
    leftUnitor_hom_app := fun X => by
      rw [(exists_leftUnitor hT hgen).choose_spec X]
      simp [DenseTensorData.leftUnitIso]
    rightUnitor := (exists_rightUnitor hT hgen).choose
    rightUnitor_hom_app := fun X => by
      rw [(exists_rightUnitor hT hgen).choose_spec X]
      simp [DenseTensorData.rightUnitIso]
    exists_epi := fun r => by
      obtain ⟨x, y, π, hπ⟩ := hgen r
      exact ⟨(x, y), π, hπ⟩
    epi_app := fun f hf q => by
      have := (ht.2 q).preservesEpimorphisms
      exact ((productTensorData hT hgen).tens.flip.obj q).map_epi f
    epi_map := fun p _ _ g hg => by
      have := (ht.1 p).preservesEpimorphisms
      exact ((productTensorData hT hgen).tens.obj p).map_epi g }

end TensorCat.CentralBimodule
