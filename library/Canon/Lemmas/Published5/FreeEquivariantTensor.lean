/-
Tensor products of free modules over the functions on a group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.Published5.MonoidalComp
import Canon.Lemmas.TensorCat.Equivariantization

/-!
# Tensor products of free modules

Let `D` be a monoidal category over the representations of a finite group `G`, and `A` the algebra
of functions on `G` in `D`. The product `(A ⊗ X) ⊗ (A ⊗ Y) ⟶ A ⊗ (X ⊗ Y)` moves the second factor
`A` past `X` and multiplies the two factors `A`. It is a split coequalizer of the two actions of
`A`, so it identifies the tensor product over `A` of two free modules with a free module, and it
commutes with the right translations of the functions.

* `Published5.freeProduct`: the product, and `Published5.freeLaxMonoidal`: its laws.
* `Published5.freeProductIsSplitCoequalizer`: it is a split coequalizer, and
  `Published5.existsUnique_iso_of_isSplitCoequalizer`: so it is the tensor product over `A`.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

section Algebra

open FreeFactsBare

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {A : D}

/-- A map out of a split quotient is linear when its composite with the projection is. -/
theorem smul_comp_of_isSplitEpi {X Y Z : D} {p : X ⟶ Y} [IsSplitEpi p] {f : Y ⟶ Z} {π : X ⟶ Z}
    (hf : p ≫ f = π) {q : A ⊗ X ⟶ X} {sY : A ⊗ Y ⟶ Y} {sZ : A ⊗ Z ⟶ Z} (hY : A ◁ p ≫ sY = q ≫ p)
    (hZ : A ◁ π ≫ sZ = q ≫ π) : sY ≫ f = A ◁ f ≫ sZ := by
  have : Epi (A ◁ p) := inferInstanceAs (Epi ((tensorLeft A).map p))
  rw [← cancel_epi (A ◁ p), reassoc_of% hY, hf, ← whiskerLeft_comp_assoc, hf, hZ]

variable [MonObj A]

/-- A linear map out of an algebra `A` is determined at the unit of `A`. -/
theorem eq_of_one_comp {Y : D} {s : A ⊗ Y ⟶ Y} {f f' : A ⟶ Y} (hf : MonObj.mul ≫ f = A ◁ f ≫ s)
    (hf' : MonObj.mul ≫ f' = A ◁ f' ≫ s) (h : MonObj.one ≫ f = MonObj.one ≫ f') : f = f' := by
  rw [← cancel_epi (ρ_ A).hom, ← MonObj.mul_one, Category.assoc, Category.assoc, hf, hf',
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, h]

variable {b : ∀ U : D, U ⊗ A ⟶ A ⊗ U}

/-- The product of two free modules is natural in the first factor. -/
theorem whiskerRight_nuB {X Y : D} {f : X ⟶ Y} (h : f ▷ A ≫ b Y = b X ≫ A ◁ f) (Z : D) :
    (A ◁ f) ▷ (A ⊗ Z) ≫ nuB A b Y Z = nuB A b X Z ≫ A ◁ f ▷ Z := by
  simp only [nuB, ra, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← associator_naturality_middle,
    ← comp_whiskerRight_assoc _ (α_ A Y A).hom, associator_naturality_middle,
    comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (A ◁ f ▷ A),
    ← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (A ◁ A ◁ f),
    associator_inv_naturality_right, comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc ((A ⊗ A) ◁ f), whisker_exchange, comp_whiskerRight_assoc]

/-- The product of two free modules is natural in the second factor. -/
theorem whiskerLeft_nuB (X : D) {Y Z : D} (f : Y ⟶ Z) :
    (A ⊗ X) ◁ A ◁ f ≫ nuB A b X Z = nuB A b X Y ≫ A ◁ X ◁ f := by
  rw [nuB, nuB, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right, Category.assoc, Category.assoc]

/-- A map of algebras that commutes with the maps `X ⊗ A ⟶ A ⊗ X` is compatible with the products of
free modules. -/
theorem tensorHom_nuB {r : A ⟶ A} [IsMonHom r] {X : D} (h : X ◁ r ≫ b X = b X ≫ r ▷ X) (Y : D) :
    (r ▷ X ⊗ₘ r ▷ Y) ≫ nuB A b X Y = nuB A b X Y ≫ r ▷ (X ⊗ Y) := by
  have h1 : (r ▷ X ⊗ₘ r) ≫ ra A b X = ra A b X ≫ r ▷ X := by
    simp only [ra, Category.assoc]
    rw [← comp_whiskerRight, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
      MonoidalCategory.tensorHom_def, Category.assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, comp_whiskerRight,
      comp_whiskerRight, associator_inv_naturality_middle_assoc,
      associator_inv_naturality_left_assoc, Category.assoc]
  rw [nuB, ← tensorHom_id r Y, associator_inv_naturality_assoc, tensorHom_id,
    ← comp_whiskerRight_assoc, h1, comp_whiskerRight_assoc, associator_naturality_left,
    Category.assoc, Category.assoc]

end Algebra

open CentralFunctor FreeFactsBare

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (Φ : CentralFunctor (Rep.FinDim k G) D)

/-- Right translation of the functions by `g`, as an automorphism of the algebra `A`. -/
def regularTranslationAut (g : G) : Φ.regularAlgebra.X ≅ Φ.regularAlgebra.X where
  hom := (Φ.regularTranslation g).hom
  inv := (Φ.regularTranslation g⁻¹).hom
  hom_inv_id := (Φ.translationIso g).inv_hom_id
  inv_hom_id := (Φ.translationIso g).hom_inv_id

instance (g : G) : IsMonHom (regularTranslationAut Φ g).hom :=
  inferInstanceAs (IsMonHom (Φ.regularTranslation g).hom)

/-- Right translation by `h` and then by `g` is right translation by `g * h`. -/
theorem regularTranslationAut_comp (g h : G) :
    (regularTranslationAut Φ h).hom ≫ (regularTranslationAut Φ g).hom =
      (regularTranslationAut Φ (g * h)).hom :=
  congrArg Mon.Hom.hom (show Φ.regularTranslation h ≫ Φ.regularTranslation g = _ from
    (Functor.map_comp _ _ _).symm.trans
      (congrArg _ (Rep.FinDim.regularAlgebraTranslation_comp k G h g)))

/-- An automorphism `e` of an algebra `A` is linear from the free module on `X`, on which `A` acts
through the inverse of `e`, to this module. -/
theorem smul_whiskerRight_aut {A : D} [MonObj A] (e : A ≅ A) [IsMonHom e.hom] (X : D) :
    (e.inv ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ MonObj.mul ▷ X) ≫ e.hom ▷ X =
      A ◁ e.hom ▷ X ≫ (α_ A A X).inv ≫ MonObj.mul ▷ X := by
  rw [Category.assoc, Category.assoc, ← comp_whiskerRight, IsMonHom.mul_hom,
    MonoidalCategory.tensorHom_def', comp_whiskerRight, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_middle_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_left_assoc, inv_hom_whiskerRight_assoc]

/-- The free module functor `X ↦ A ⊗ X`, with values in the modules over the algebra of
functions. -/
def freeOver : D ⥤ Mod D Φ.regularAlgebra.X :=
  Φ.free

/-- The inverse half-braiding of the functions on `G` is natural. -/
theorem whiskerRight_regularBraiding_inv {X Y : D} (f : X ⟶ Y) :
    f ▷ Φ.regularAlgebra.X ≫ (Φ.regularBraiding Y).inv =
      (Φ.regularBraiding X).inv ≫ Φ.regularAlgebra.X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact ((Φ.toFunctor.obj (Rep.FinDim.regularAlgebraMon k G).X).2.naturality f).symm

/-- Right translation commutes with the half-braiding of the functions. -/
theorem whiskerLeft_regularTranslationAut (g : G) (X : D) :
    X ◁ (regularTranslationAut Φ g).hom ≫ (Φ.regularBraiding X).inv =
      (Φ.regularBraiding X).inv ≫ (regularTranslationAut Φ g).hom ▷ X := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact ((Φ.toFunctor.map (Rep.FinDim.rightTranslation k G g)).comm X).symm

/-- The product `(a ⊗ x) ⊗ (b ⊗ y) ↦ a b ⊗ (x ⊗ y)` of two free modules: the second factor `A` is
moved past `X` by the inverse of its half-braiding. -/
def freeProduct (X Y : D) :
    ((freeOver Φ).obj X).X ⊗ ((freeOver Φ).obj Y).X ⟶ ((freeOver Φ).obj (X ⊗ Y)).X :=
  nuB Φ.regularAlgebra.X (fun U => (Φ.regularBraiding U).inv) X Y

/-- The products of free modules make `X ↦ A ⊗ X` a lax monoidal functor. -/
@[instance_reducible]
def freeLaxMonoidal : (tensorLeft Φ.regularAlgebra.X).LaxMonoidal where
  ε := (λ_ (𝟙_ D)).inv ≫ MonObj.one ▷ 𝟙_ D
  μ := freeProduct Φ
  μ_natural_left f Z := whiskerRight_nuB (whiskerRight_regularBraiding_inv Φ f) Z
  μ_natural_right Z f := whiskerLeft_nuB Z f
  associativity X Y Z := nuB_assoc Φ.regularAlgebra.X (fun U => (Φ.regularBraiding U).inv)
    (𝔸 Φ).β_inv_mul (𝔸 Φ).β_inv_tensor X Y Z
  left_unitality X := (nuB_leftUnit Φ.regularAlgebra.X (fun U => (Φ.regularBraiding U).inv)
    (𝔸 Φ).β_inv_unit X).symm
  right_unitality X := (nuB_rightUnit Φ.regularAlgebra.X (fun U => (Φ.regularBraiding U).inv)
    (𝔸 Φ).β_inv_one X).symm

/-- The product of two free modules is a split coequalizer of the two actions of `A`. -/
def freeProductIsSplitCoequalizer (X Y : D) : IsSplitCoequalizer
    (Φ.regularRightAction ((freeOver Φ).obj X) ▷ ((freeOver Φ).obj Y).X)
    ((α_ _ Φ.regularAlgebra.X _).hom ≫ ((freeOver Φ).obj X).X ◁
      ModObj.smul (M := Φ.regularAlgebra.X) (X := ((freeOver Φ).obj Y).X)) (freeProduct Φ X Y) :=
  (show (𝔸 Φ).nu ⟨X⟩ ⟨Y⟩ = freeProduct Φ X Y from
    nuB'_eq (A := Φ.regularAlgebra.X) (b := fun U => (Φ.regularBraiding U).inv)
      (𝔸 Φ).β_inv_tensor (𝔸 Φ).mul_comm X Y) ▸ (𝔸 Φ).nu_isSplitCoequalizer ⟨X⟩ ⟨Y⟩

variable [IsIdempotentComplete D] {Φ}

/-- Maps of modules out of the unit object are determined at the unit of `A`. -/
theorem modUnit_hom_ext {M : Mod D Φ.regularAlgebra.X}
    {f f' : 𝟙_ (Mod D Φ.regularAlgebra.X) ⟶ M}
    (h : ε (Mod.forget (D := D) Φ.regularAlgebra.X) ≫ f.hom =
      ε (Mod.forget (D := D) Φ.regularAlgebra.X) ≫ f'.hom) : f = f' := by
  obtain ⟨u, hu⟩ := Φ.tensorCategory_spec.1.1
  rw [hu] at h
  rw [← cancel_epi u.hom]
  exact Mod.hom_ext _ _ (eq_of_one_comp (A := Φ.regularAlgebra.X) (u.hom ≫ f).isModHom.smul_hom
    (u.hom ≫ f').isModHom.smul_hom
    ((Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))))

/-- A split coequalizer of the two actions of `A` on `M ⊗ N`, on which `A` acts through `M`, is the
tensor product over `A`. -/
theorem existsUnique_iso_of_isSplitCoequalizer {M N P : Mod D Φ.regularAlgebra.X}
    {π : M.X ⊗ N.X ⟶ P.X}
    (s : IsSplitCoequalizer (Φ.regularRightAction M ▷ N.X) ((α_ M.X Φ.regularAlgebra.X N.X).hom ≫
      M.X ◁ ModObj.smul (M := Φ.regularAlgebra.X) (X := N.X)) π)
    (hπ : Φ.regularAlgebra.X ◁ π ≫ ModObj.smul (M := Φ.regularAlgebra.X) (X := P.X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X) ▷ N.X ≫ π) :
    ∃! f : M ⊗ N ≅ P, μ (Mod.forget Φ.regularAlgebra.X) M N ≫ f.hom.hom = π := by
  obtain ⟨w, ⟨c⟩⟩ := Φ.tensorCategory_spec.1.2.2 M N
  have ha := Φ.tensorCategory_spec.1.2.1 M N
  let f : (M ⊗ N).X ≅ P.X := IsColimit.coconePointUniqueUpToIso c s.isCoequalizer
  have hf : μ (Mod.forget Φ.regularAlgebra.X) M N ≫ f.hom = π :=
    IsColimit.comp_coconePointUniqueUpToIso_hom c s.isCoequalizer WalkingParallelPair.one
  have : IsSplitEpi (μ (Mod.forget Φ.regularAlgebra.X) M N) :=
    isSplitEpi_of_comp_hom f hf s.rightSection_π
  exact ⟨modIsoMk f (smul_comp_of_isSplitEpi hf (ha.trans (Category.assoc _ _ _).symm)
    (hπ.trans (Category.assoc _ _ _).symm)), hf, fun f' hf' =>
      Iso.ext (Mod.hom_ext _ _ (Cofork.IsColimit.hom_ext c (hf'.trans hf.symm)))⟩

/-- The projection from the tensor product of two free modules to the tensor product over `A` is a
split epimorphism. -/
theorem isSplitEpi_μ_free {X Y : D} (f : (freeOver Φ).obj X ⊗ (freeOver Φ).obj Y ≅
      (freeOver Φ).obj (X ⊗ Y))
    (hf : μ (Mod.forget Φ.regularAlgebra.X) _ _ ≫ f.hom.hom = freeProduct Φ X Y) :
    IsSplitEpi (μ (Mod.forget Φ.regularAlgebra.X) ((freeOver Φ).obj X) ((freeOver Φ).obj Y)) :=
  isSplitEpi_of_comp_hom ((Mod.forget _).mapIso f) hf
    (freeProductIsSplitCoequalizer Φ X Y).rightSection_π

end Published5

end
