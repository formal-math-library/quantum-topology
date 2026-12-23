/-
Functors of pairs of objects that give surface defects: the models used in tests.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.WittGroup.ClassMonoid
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare

/-!
# Models of surface defects

* `TensorCat.SurfaceDefectModels.pair`, `twistedPair`: `(x, y) ↦ x ⊗ y` in the centre of a
  modular category, and the same after a braided autoequivalence of the first factor.
* `TensorCat.SurfaceDefectModels.vectPair`: for vector spaces, the tensor product of the objects
  under two central objects.
* `TensorCat.SurfaceDefectModels.three`, `conj`: graded vector spaces of `ℤ/3` with
  `c(x, y) = ω ^ (x y)`, and charge conjugation.
-/

noncomputable section

namespace TensorCat.SurfaceDefectModels

open CategoryTheory MonoidalCategory groupCohomology DrinfeldCenter
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open Functor.LaxMonoidal

universe w v u u'

section Pair

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `(x, y) ↦ x ⊗ y`, with the two embeddings of a braided category into its centre. -/
abbrev pair : C × C ⥤ DrinfeldCenter C :=
  (ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)

variable {C} {D : Type u'} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- Braidedness survives a braided functor on each factor, into the reversed second factor. -/
theorem isProdBraided_prod_comp {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] (F : D ⥤ C) [F.Braided] (G : D ⥤ C) [G.Braided] (T : C × C ⥤ E)
    [T.Monoidal] (h : @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) E _ _ _ T _) :
    @IsProdBraided D _ _ _ D _ _ (reverseBraiding D) E _ _ _ (F.prod G ⋙ T) _ := by
  intro X X' Y Y'
  have h₁ := h (F.obj X) (F.obj X') (G.obj Y) (G.obj Y')
  have hG := Functor.LaxBraided.braided (F := G) Y' Y
  change (μ T (F.obj X, G.obj Y) (F.obj X', G.obj Y') ≫
      T.map (Prod.mkHom (μ F X X') (μ G Y Y'))) ≫
        T.map (Prod.mkHom (F.map (β_ X X').hom) (G.map (β_ Y' Y).inv)) =
    (β_ (T.obj (F.obj X, G.obj Y)) (T.obj (F.obj X', G.obj Y'))).hom ≫
      μ T (F.obj X', G.obj Y') (F.obj X, G.obj Y) ≫
        T.map (Prod.mkHom (μ F X' X) (μ G Y' Y))
  rw [Category.assoc, ← T.map_comp, ← reassoc_of% h₁, ← T.map_comp]
  refine congrArg (fun f => μ T (F.obj X, G.obj Y) (F.obj X', G.obj Y') ≫ T.map f)
    (Prod.ext (Functor.LaxBraided.braided (F := F) X X') ?_)
  change μ G Y Y' ≫ G.map (β_ Y' Y).inv = (β_ (G.obj Y') (G.obj Y)).inv ≫ μ G Y' Y
  rw [Iso.eq_inv_comp, ← reassoc_of% hG, ← G.map_comp, Iso.hom_inv_id, G.map_id]
  exact Category.comp_id _

end Pair

section Vect

attribute [local instance] NondegenerateBraidedFusionCat.category NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

variable (k : Type w) [Field k]

/-- A half-braiding on vector spaces is the symmetry. -/
theorem halfBraiding_eq_braiding_vect (z : DrinfeldCenter (FinTensorCat.vect k).carrier)
    (U : FGModuleCat.{w} k) :
    (halfBraiding z U).hom = (β_ ((DrinfeldCenter.forget (FGModuleCat.{w} k)).obj z : FGModuleCat.{w} k) U).hom :=
  halfBraiding_hom_eq_braiding (unitDetects_fgModuleCat k) _ U

/-- The symmetry of vector spaces. -/
instance : BraidedCategory (FinTensorCat.vect k).carrier :=
  inferInstanceAs (BraidedCategory (FGModuleCat.{w} k))

/-- Forgetting the half-braiding is braided for vector spaces. -/
instance forgetVectBraided : (DrinfeldCenter.forget (FinTensorCat.vect k).carrier).Braided where
  braided X Y := by
    change μ (DrinfeldCenter.forget (FGModuleCat.{w} k)) X Y ≫
        (DrinfeldCenter.forget (FGModuleCat.{w} k)).map (β_ X Y).hom =
      (β_ ((DrinfeldCenter.forget (FGModuleCat.{w} k)).obj X) ((DrinfeldCenter.forget (FGModuleCat.{w} k)).obj Y)).hom ≫
        μ (DrinfeldCenter.forget (FGModuleCat.{w} k)) Y X
    refine (Category.id_comp _).trans ?_
    exact (halfBraiding_eq_braiding_vect k X _).trans (Category.comp_id _).symm

instance : (DrinfeldCenter.forget (FinTensorCat.vect k).carrier).IsEquivalence where
  full := ⟨fun {X Y} f => ⟨homMk f fun U => by
    refine ((congrArg (_ ≫ ·) (halfBraiding_eq_braiding_vect k Y U)).trans
      (BraidedCategory.braiding_naturality_left (C := FGModuleCat.{w} k) f U)).trans
        (congrArg (· ≫ _) (halfBraiding_eq_braiding_vect k X U).symm), rfl⟩⟩
  essSurj := ⟨fun X => ⟨(ofBraided (FGModuleCat.{w} k)).obj X, ⟨Iso.refl _⟩⟩⟩

/-- `(z, w) ↦ z ⊗ w` from the centre of vector spaces to itself. -/
abbrev vectPair : DrinfeldCenter (FinTensorCat.vect k).carrier ×
    DrinfeldCenter (FinTensorCat.vect k).carrier ⥤ DrinfeldCenter (FinTensorCat.vect k).carrier :=
  ((DrinfeldCenter.forget _).prod (DrinfeldCenter.forget _)) ⋙ pair (FinTensorCat.vect k).carrier

theorem isProdBraided_vectPair :
    @IsProdBraided _ _ _ _ _ _ _ (reverseBraiding (DrinfeldCenter (FinTensorCat.vect k).carrier))
      _ _ _ _ (vectPair k) _ :=
  isProdBraided_prod_comp _ _ _ isProdBraided_ofBraided_ofReverseBraided

theorem isDeligneProduct_vectPair [IsAlgClosed k] [CharZero k] :
    IsDeligneProduct k (vectPair k) := by
  have : IsFusion k (FinTensorCat.vect k).carrier := fgModuleCat_isFusion
  obtain ⟨V, hV, -⟩ := NondegenerateBraidedFusionCat.exists_isBraidedEquivalent_fgModuleCat k
  have hM : HasTrivialMugerCenter (FinTensorCat.vect k).carrier :=
    hV.hasTrivialMugerCenter_iff.1 V.2.2.2.2.2.2.2
  exact IsDeligneProduct.prod_comp k
    (isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter hM) _ _

end Vect

section Three

open VecG

/-- Graded vector spaces of `ℤ/3` with `c(x, y) = ω ^ (x y)`. -/
abbrev three : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)

instance : IsFusion ℂ three.carrier :=
  VecG.isFusion (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle cyclicThreeComplex)
instance : BraidedCategory three.carrier :=
  inferInstanceAs (BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
instance : RightRigidCategory three.carrier :=
  inferInstanceAs (RightRigidCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
instance : PivotalCategoryB three.carrier :=
  inferInstanceAs (PivotalCategoryB (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
instance : IsSpherical three.carrier :=
  inferInstanceAs (IsSpherical (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))

theorem isModular_three :
    IsModular ℂ (pivotalTwist three.carrier pivotalIso pivotalIso_naturality) := by
  change IsModular ℂ (pivotalTwist (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex))
    pivotalIso pivotalIso_naturality)
  rw [pivotalTwist_eq_twist]
  exact isModular_cyclicThreeComplex

/-- Charge conjugation `x ↦ -x` of `ℤ/3`. -/
def conjHom : AbelianCocycleHom cyclicThreeComplex cyclicThreeComplex where
  toMonoidHom :=
    { toFun := fun g => g⁻¹
      map_one' := inv_one
      map_mul' := fun a b => mul_inv a b }
  map_cocycle a b c := by
    change cyclicAssoc cubeRootUnit a⁻¹ b⁻¹ c⁻¹ = cyclicAssoc cubeRootUnit a b c
    rw [cyclicAssoc_eq_one _ cubeRootUnit_pow_three, cyclicAssoc_eq_one _ cubeRootUnit_pow_three]
  map_braid a b := by
    rw [cyclicThreeComplex_braid, cyclicThreeComplex_braid, cubeRootUnit_pow_eq_pow_iff]
    change a⁻¹.toAdd.val * b⁻¹.toAdd.val ≡ a.toAdd.val * b.toAdd.val [MOD 3]
    revert a b
    decide

/-- Charge conjugation as a braided functor. -/
def conj : three.carrier ⥤ three.carrier := pushforward conjHom.toCocycleHom

instance : conj.Braided := inferInstanceAs (pushforward conjHom.toCocycleHom).Braided
instance : conj.Additive := inferInstanceAs (pushforward conjHom.toCocycleHom).Additive
instance : conj.Linear ℂ := inferInstanceAs ((pushforward conjHom.toCocycleHom).Linear ℂ)
instance : conj.IsEquivalence where
  faithful := pushforward_faithful conjHom.toCocycleHom
  full := pushforward_full conjHom.toCocycleHom inv_injective
  essSurj := ⟨fun X => (essImage_pushforward_iff conjHom.toCocycleHom X).2 fun i =>
    ⟨(X.deg i)⁻¹, inv_inv _⟩⟩

theorem isDeligneProduct_pair_three : IsDeligneProduct ℂ (pair three.carrier) :=
  isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist isModular_three

/-- `(x, y) ↦ (-x) ⊗ y`. -/
abbrev conjPair : three.carrier × three.carrier ⥤ DrinfeldCenter three.carrier :=
  conj.prod (𝟭 three.carrier) ⋙ pair three.carrier

theorem isDeligneProduct_conjPair : IsDeligneProduct ℂ conjPair :=
  IsDeligneProduct.prod_comp ℂ isDeligneProduct_pair_three conj (𝟭 three.carrier)

theorem isProdBraided_conjPair :
    @IsProdBraided _ _ _ _ _ _ _ (reverseBraiding three.carrier) _ _ _ _ conjPair _ :=
  isProdBraided_prod_comp _ _ _ isProdBraided_ofBraided_ofReverseBraided

/-- The degree-one simple object. -/
abbrev gen : three.carrier :=
  single ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1)

theorem isEmpty_conj_gen_iso : IsEmpty (conj.obj gen ≅ gen) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨j, hj⟩ := exists_deg_eq_of_iso e PUnit.unit
  change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) at hj
  exact absurd hj (by decide)

theorem not_centralize_gen : ¬ Centralize gen gen := fun h => by
  have h' := (VecG.centralize_iff _ _).1 h PUnit.unit PUnit.unit
  change cyclicThreeComplex.1.2 (Multiplicative.ofAdd (1 : ZMod 3)) _ * _ = 1 at h'
  rw [cyclicThreeComplex_braid, ← pow_add, ← pow_zero cubeRootUnit,
    cubeRootUnit_pow_eq_pow_iff] at h'
  revert h'
  decide

end Three

end TensorCat.SurfaceDefectModels

end
