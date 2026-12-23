/-
The unit of a tensor product of families, realised inside a monoidal category.
-/
import Canon.Lemmas.Published5.Realisation
import Canon.Lemmas.Published5.SingleMonoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Realisations of a family with a unit

* `Published5.FamilyTensor.Realisation.sumSingle`: the direct sum of a family that is zero outside
  one degree.
* `Published5.FamilyTensor.Realisation.sumTensorator`: when the unit of the families is carried to
  the unit of `D`, the functor `X ↦ ⨁ X g` is monoidal.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe t v u v' u'

namespace FamilyTensor.Realisation

/-- The inclusion of a summand is an isomorphism when the other summands are zero. -/
theorem isIso_biproduct_ι {D J : Type*} [Category* D] [HasZeroMorphisms D] {f : J → D}
    [HasBiproduct f] {j : J} (h : ∀ i, j ≠ i → IsZero (f i)) : IsIso (biproduct.ι f j) := by
  refine ⟨biproduct.π f j, biproduct.ι_π_self f j, biproduct.hom_ext' _ _ fun i => ?_⟩
  by_cases p : j = i
  · subst p
    exact (biproduct.ι_π_self_assoc f j _).trans (Category.comp_id _).symm
  · exact (h i p).eq_of_src _ _

variable {G : Type t} [Monoid G] [Finite G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)] {T : FamilyTensor M} {D : Type u'}
  [Category.{v'} D] [Preadditive D] [MonoidalCategory D] [HasFiniteBiproducts D]
  (R : T.Realisation D)

instance isIso_ι_single {g : G} (x : M g) : IsIso (R.ι ((single M g).obj x) g) :=
  isIso_biproduct_ι fun _ p => (R.functor _).map_isZero (isZero_single p x)

/-- The direct sum of a family that is zero outside degree `g`. -/
def sumSingle {g : G} (x : M g) : (R.functor g).obj x ≅ R.sumObj ((single M g).obj x) :=
  (R.functor g).mapIso (singleSelf x).symm ≪≫ asIso (R.ι ((single M g).obj x) g)

theorem sumSingle_hom {g : G} (x : M g) :
    (R.sumSingle x).hom = (R.functor g).map (singleSelf x).inv ≫ R.ι ((single M g).obj x) g :=
  rfl

@[reassoc]
theorem sumSingle_naturality {g : G} {x y : M g} (f : x ⟶ y) :
    (R.functor g).map f ≫ (R.sumSingle y).hom =
      (R.sumSingle x).hom ≫ R.sumMap ((single M g).map f) := by
  rw [sumSingle_hom, sumSingle_hom, Category.assoc, ι_sumMap, single_map_apply,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]

variable [MonoidalPreadditive D]

/-- The tensor product of two objects of degree one. -/
@[reassoc]
theorem sumSingle_join (x y : M 1) :
    ((R.sumSingle x).hom ⊗ₘ (R.sumSingle y).hom) ≫
        R.join ((single M 1).obj x) ((single M 1).obj y) ≫ R.sumMap (T.singleMul x y).hom =
      (R.mul (one_mul 1) x y).inv ≫ (R.sumSingle (((T.mul (one_mul 1)).obj x).obj y)).hom := by
  rw [sumSingle_hom, sumSingle_hom, ← tensorHom_comp_tensorHom_assoc,
    ι_join_assoc R _ _ (one_mul 1), ι_sumMap, ← Functor.map_comp_assoc, inj_singleMul, tensorHom_def',
    Category.assoc, mul_inv_left_assoc, mul_inv_right_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc, Iso.map_inv_hom_id_app_assoc,
    Iso.map_inv_hom_id_assoc, sumSingle_hom]

/-- The functor `X ↦ ⨁ X g`. -/
def sum : (∀ g, M g) ⥤ D where
  obj := R.sumObj
  map := R.sumMap
  map_id X := biproduct.hom_ext' _ _ fun g => by
    rw [ι_sumMap, Category.comp_id]
    exact (congrArg (· ≫ _) ((R.functor g).map_id (X g))).trans (Category.id_comp _)
  map_comp φ ψ := biproduct.hom_ext' _ _ fun g => by
    rw [ι_sumMap, ι_sumMap_assoc, ι_sumMap, Pi.comp_apply, Functor.map_comp, Category.assoc]

theorem sumSingle_unit (u : T.Unit) {ε : 𝟙_ D ⟶ (R.functor 1).obj u.obj}
    (hε : ε ▷ 𝟙_ D ≫ (R.functor 1).obj u.obj ◁ ε ≫ (R.mul (one_mul 1) u.obj u.obj).inv ≫
      (R.functor 1).map u.iso.hom = (λ_ (𝟙_ D)).hom ≫ ε) :
    (ε ≫ (R.sumSingle u.obj).hom) ▷ 𝟙_ D ≫
        R.sumObj ((single M 1).obj u.obj) ◁ (ε ≫ (R.sumSingle u.obj).hom) ≫
          R.join ((single M 1).obj u.obj) ((single M 1).obj u.obj) ≫
            R.sum.map ((T.singleMul u.obj u.obj).hom ≫ (single M 1).map u.iso.hom) =
      (λ_ (𝟙_ D)).hom ≫ ε ≫ (R.sumSingle u.obj).hom := by
  rw [Functor.map_comp, ← tensorHom_def_assoc, ← tensorHom_comp_tensorHom_assoc]
  have h := R.sumSingle_join_assoc u.obj u.obj (R.sumMap ((single M 1).map u.iso.hom))
  rw [← sumSingle_naturality] at h
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [tensorHom_def_assoc, ← reassoc_of% hε]

/-- The functor `X ↦ ⨁ X g` is monoidal when the unit of the families is carried to the unit of the
monoidal category. -/
def sumTensorator (u : T.Unit) (ε : 𝟙_ D ≅ (R.functor 1).obj u.obj)
    (hε : ε.hom ▷ 𝟙_ D ≫ (R.functor 1).obj u.obj ◁ ε.hom ≫ (R.mul (one_mul 1) u.obj u.obj).inv ≫
      (R.functor 1).map u.iso.hom = (λ_ (𝟙_ D)).hom ≫ ε.hom) :
    letI := u.total.monoidalCategory
    UnitalTensorator R.sum :=
  letI := u.total.monoidalCategory
  { ε := ε ≪≫ R.sumSingle u.obj
    μ := R.sumTensor
    μ_natural_left := R.join_left
    μ_natural_right := fun X _ _ φ => R.join_right X φ
    associativity := R.join_assoc
    unit := (congrArg (fun f => _ ≫ _ ≫ _ ≫ R.sum.map f) u.total.leftUnitor_unit).trans
      (R.sumSingle_unit u hε) }

omit [Finite G] [∀ g, HasFiniteBiproducts (M g)] [HasFiniteBiproducts D] [MonoidalPreadditive D] in
/-- The functor on the category of degree one is monoidal when the unit of the families is carried
to the unit of the monoidal category. -/
def oneTensorator (u : T.Unit) (ε : 𝟙_ D ≅ (R.functor 1).obj u.obj)
    (hε : ε.hom ▷ 𝟙_ D ≫ (R.functor 1).obj u.obj ◁ ε.hom ≫ (R.mul (one_mul 1) u.obj u.obj).inv ≫
      (R.functor 1).map u.iso.hom = (λ_ (𝟙_ D)).hom ≫ ε.hom) :
    letI := u.one.monoidalCategory
    UnitalTensorator (R.functor 1) :=
  letI := u.one.monoidalCategory
  { ε := ε
    μ := fun x y => (R.mul (one_mul 1) x y).symm
    μ_natural_left := fun φ y => R.mul_inv_left (one_mul 1) φ y
    μ_natural_right := fun x _ _ φ => R.mul_inv_right (one_mul 1) x φ
    associativity := R.mul_assoc_inv _ _ _ _
    unit := (congrArg (fun f => _ ≫ _ ≫ _ ≫ (R.functor 1).map f) u.one.leftUnitor_unit).trans hε }

omit [MonoidalPreadditive D] in
/-- The direct sum of the families that are zero outside degree one. -/
def singleSum : R.functor 1 ≅ single M 1 ⋙ R.sum :=
  NatIso.ofComponents R.sumSingle fun f => R.sumSingle_naturality f

theorem isMonoidal_singleSum (u : T.Unit) (ε : 𝟙_ D ≅ (R.functor 1).obj u.obj)
    (hε : ε.hom ▷ 𝟙_ D ≫ (R.functor 1).obj u.obj ◁ ε.hom ≫ (R.mul (one_mul 1) u.obj u.obj).inv ≫
      (R.functor 1).map u.iso.hom = (λ_ (𝟙_ D)).hom ≫ ε.hom) :
    letI := u.one.monoidalCategory
    letI := u.total.monoidalCategory
    letI := (R.oneTensorator u ε hε).coreMonoidal.toMonoidal
    letI := (R.sumTensorator u ε hε).coreMonoidal.toMonoidal
    letI := u.singleTensorator.coreMonoidal.toMonoidal
    NatTrans.IsMonoidal R.singleSum.hom :=
  letI := u.one.monoidalCategory
  letI := u.total.monoidalCategory
  letI := (R.oneTensorator u ε hε).coreMonoidal.toMonoidal
  letI := (R.sumTensorator u ε hε).coreMonoidal.toMonoidal
  letI := u.singleTensorator.coreMonoidal.toMonoidal
  { unit := ((congrArg (_ ≫ ·) (R.sum.map_id _)).trans (Category.comp_id _)).symm
    tensor x y := (R.sumSingle_join x y).symm }

end FamilyTensor.Realisation

end Published5

end
