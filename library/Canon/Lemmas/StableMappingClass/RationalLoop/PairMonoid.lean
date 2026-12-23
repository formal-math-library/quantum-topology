import Canon.Lemmas.StableMappingClass.RationalLoop.LinearPart
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Products of homotopy monoids

The product of two connected homotopy monoids is one, and the linear part of its identity kills
the tensor product of the two reduced parts.

## Main definitions

* `StableMappingClass.RationalLoop.HMonoid.pair`: the product monoid.
* `StableMappingClass.RationalLoop.reducedMap`: the action of a map on reduced parts.
* `StableMappingClass.RationalLoop.pairIncl`, `pairRetract`: the tensor product of two reduced
  parts as a direct summand of the reduced part of a product.

## Main results

* `StableMappingClass.RationalLoop.HMonoid.homolMap_seqCoeff_tensor_eq_zero`: the vanishing.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace StableMappingClass.RationalLoop

variable {X Y L : SSet.{0}}

/-- Homology commutes with the extraction of coefficients. -/
theorem homolMap_seqCoeff {M N : SMod} (D r : ℕ) (u : ℕ → (M ⟶ N)) (n : ℕ) :
    homolMap (seqCoeff D r u) n = seqCoeff D r fun i => homolMap (u i) n := by
  let H : (M ⟶ N) →+ (homol M n →ₗ[ℚ] homol N n) :=
    { toFun := fun f => homolMap f n
      map_zero' := homolMap_zero n
      map_add' := fun f g => homolMap_add f g n }
  exact map_seqCoeff H.toRatLinearMap D r u

/-- The action of a map on reduced parts. -/
def reducedMap (f : X ⟶ Y) : reduced X ⟶ reduced Y :=
  kerLift (augment Y) (kerIncl (augment X) ≫ freeS.map f) (by
    rw [Category.assoc, show freeS.map f ≫ augment Y = augment X from
      NatTrans.ext (funext fun n => map_coeffSum (f.app n)), kerIncl_comp])

/-- Maps out of a reduced part agree if they agree on the differences with the base simplices. -/
theorem reduced_ext {v : X _⦋0⦌} {n : SimplexCategoryᵒᵖ} {M : ModuleCat.{0} ℚ}
    {f g : (reduced X).obj n ⟶ M}
    (h : ∀ x, f.hom (((reduce (𝟙 X) (SSet.const v)).app n).hom (simplexElt x)) =
      g.hom (((reduce (𝟙 X) (SSet.const v)).app n).hom (simplexElt x))) : f = g := by
  have e : (kerIncl (augment X)).app n ≫ (reduce (𝟙 X) (SSet.const v)).app n = 𝟙 _ := by
    ext1
    refine LinearMap.ext fun y => Subtype.ext ?_
    show ((freeS.map (𝟙 X)).app n).hom y.1 - ((freeS.map (SSet.const v : X ⟶ X)).app n).hom y.1 =
      y.1
    rw [CategoryTheory.Functor.map_id]
    have hc : ((freeS.map (SSet.const v : X ⟶ X)).app n).hom =
        LinearMap.smulRight (show (freeS.obj X).obj n →ₗ[ℚ] ℚ from ((augment X).app n).hom)
          (simplexElt (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v)) := by
      refine congrArg ModuleCat.Hom.hom (freeS_ext (g := ModuleCat.ofHom _) fun x => ?_)
      refine (map_simplexElt _ _ _).trans ?_
      show _ = (show ℚ from ((augment X).app n).hom (simplexElt x)) •
        simplexElt (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v)
      rw [augment_simplexElt, one_smul]
      rfl
    rw [hc]
    show y.1 - (show ℚ from ((augment X).app n).hom y.1) • _ = y.1
    rw [show (show ℚ from ((augment X).app n).hom y.1) = 0 from y.2, zero_smul, sub_zero]
  have e' : ∀ k : (reduced X).obj n ⟶ M,
      (kerIncl (augment X)).app n ≫ (reduce (𝟙 X) (SSet.const v)).app n ≫ k = k := fun k => by
    rw [← Category.assoc, e, Category.id_comp]
  rw [← e' f, ← e' g]
  exact congrArg _ (freeS_ext h)

/-- The reduced part is a direct summand of the free vector space. -/
theorem kerIncl_reduce (v : X _⦋0⦌) :
    kerIncl (augment X) ≫ reduce (𝟙 X) (SSet.const v) = 𝟙 (reduced X) := by
  refine NatTrans.ext (funext fun n => reduced_ext (v := v) fun x => Subtype.ext ?_)
  show ((freeS.map (𝟙 X)).app n).hom (((kerIncl (augment X)).app n).hom
    (((reduce (𝟙 X) (SSet.const v)).app n).hom (simplexElt x))) -
      ((freeS.map (SSet.const v : X ⟶ X)).app n).hom (((kerIncl (augment X)).app n).hom
        (((reduce (𝟙 X) (SSet.const v)).app n).hom (simplexElt x))) =
    ((kerIncl (augment X)).app n).hom (((reduce (𝟙 X) (SSet.const v)).app n).hom (simplexElt x))
  rw [incl_reduce_simplexElt, map_sub, map_sub, map_simplexElt, map_simplexElt, map_simplexElt,
    map_simplexElt]
  exact (congrArg _ (sub_self _)).trans (sub_zero _)

/-- The reduced part injects in homology. -/
theorem homolMap_kerIncl_injective (v : X _⦋0⦌) (n : ℕ) :
    Function.Injective (homolMap (kerIncl (augment X)) n) := by
  refine Function.LeftInverse.injective (g := homolMap (reduce (𝟙 X) (SSet.const v)) n) fun x => ?_
  rw [← LinearMap.comp_apply, ← homolMap_comp, kerIncl_reduce, homolMap_id, LinearMap.id_apply]

/-- The inclusion of the tensor product of two reduced parts in that of a product. -/
def pairIncl (X Y : SSet.{0}) : reduced X ⊗ reduced Y ⟶ reduced (X ⊗ Y) :=
  kerLift (augment (X ⊗ Y))
    ((kerIncl (augment X) ⊗ₘ kerIncl (augment Y)) ≫ (freeTensor X Y).hom) (by
      have h : (freeTensor X Y).hom ≫ augment (X ⊗ Y) =
          (augment X ⊗ₘ augment Y) ≫ (λ_ (𝟙_ SMod)).hom := by
        refine NatTrans.ext (funext fun n => ?_)
        ext1
        refine TensorProduct.ext ?_
        refine congrArg ModuleCat.Hom.hom (freeS_ext (f := ModuleCat.ofHom _)
          (g := ModuleCat.ofHom _) fun u => LinearMap.ext fun w => ?_)
        refine LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (freeS_ext
          (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _) fun w' => ?_)) w
        show ((augment (X ⊗ Y)).app n).hom (((freeTensor X Y).hom.app n).hom
            (simplexElt u ⊗ₜ[ℚ] simplexElt w')) =
          ((show ℚ from ((augment X).app n).hom (simplexElt u)) *
            (show ℚ from ((augment Y).app n).hom (simplexElt w')))
        rw [freeTensor_hom_tmul, augment_simplexElt, augment_simplexElt]
        exact (augment_simplexElt (X := X ⊗ Y) n (u, w')).trans (one_mul (1 : ℚ)).symm
      rw [Category.assoc, h, ← Category.assoc, tensorHom_comp_tensorHom, kerIncl_comp,
        kerIncl_comp]
      refine NatTrans.ext (funext fun n => ?_)
      ext1
      refine TensorProduct.ext' fun u w => ?_
      exact (congrArg ((λ_ (𝟙_ SMod)).hom.app n).hom (TensorProduct.zero_tmul _ _)).trans
        (map_zero _))

/-- A retraction of `pairIncl`. -/
def pairRetract (v : X _⦋0⦌) (w : Y _⦋0⦌) : reduced (X ⊗ Y) ⟶ reduced X ⊗ reduced Y :=
  kerIncl (augment (X ⊗ Y)) ≫ (freeTensor X Y).inv ≫
    (reduce (𝟙 X) (SSet.const v) ⊗ₘ reduce (𝟙 Y) (SSet.const w))

/-- The retraction retracts. -/
theorem pairIncl_retract (v : X _⦋0⦌) (w : Y _⦋0⦌) :
    pairIncl X Y ≫ pairRetract v w = 𝟙 _ := by
  rw [pairRetract, ← Category.assoc, pairIncl, kerLift_incl, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom, kerIncl_reduce, kerIncl_reduce, id_tensorHom_id]

/-- The inclusion is natural. -/
theorem pairIncl_natural {X' Y' : SSet.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (reducedMap f ⊗ₘ reducedMap g) ≫ pairIncl X' Y' = pairIncl X Y ≫ reducedMap (f ⊗ₘ g) := by
  refine ker_hom_ext _ ?_
  rw [Category.assoc, Category.assoc, reducedMap, reducedMap, reducedMap, pairIncl, pairIncl,
    kerLift_incl, kerLift_incl, ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
    kerLift_incl, kerLift_incl, kerLift_incl, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, freeTensor_natural]

/-- A projection on the generators of the tensor product of two reduced parts. -/
theorem map_pairIncl_generator {Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (v : X _⦋0⦌) (w : Y _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (x : X.obj n) (y : Y.obj n) :
    ((freeS.map F).app n).hom (((kerIncl (augment (X ⊗ Y))).app n).hom (((pairIncl X Y).app n).hom
      (((reduce (𝟙 X) (SSet.const v)).app n).hom (simplexElt x) ⊗ₜ[ℚ]
        ((reduce (𝟙 Y) (SSet.const w)).app n).hom (simplexElt y)))) =
      simplexElt (F.app n (x, y)) - simplexElt (F.app n (x, (SSet.const w : Y ⟶ Y).app n y)) -
        (simplexElt (F.app n ((SSet.const v : X ⟶ X).app n x, y)) -
          simplexElt (F.app n ((SSet.const v : X ⟶ X).app n x,
            (SSet.const w : Y ⟶ Y).app n y))) := by
  let Φ : (freeS.obj X).obj n ⊗[ℚ] (freeS.obj Y).obj n →ₗ[ℚ] (freeS.obj Z).obj n :=
    ((freeS.map F).app n).hom ∘ₗ ((freeTensor X Y).hom.app n).hom
  have hΦ : ∀ a b, Φ (simplexElt a ⊗ₜ[ℚ] simplexElt b) = simplexElt (F.app n (a, b)) :=
    fun a b => (congrArg ((freeS.map F).app n).hom (freeTensor_hom_tmul n a b)).trans
      (map_simplexElt F n _)
  show Φ ((((kerIncl (augment X)).app n).hom
      (((reduce (𝟙 X) (SSet.const v)).app n).hom (simplexElt x))) ⊗ₜ[ℚ]
    (((kerIncl (augment Y)).app n).hom
      (((reduce (𝟙 Y) (SSet.const w)).app n).hom (simplexElt y)))) = _
  rw [incl_reduce_simplexElt, incl_reduce_simplexElt, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, TensorProduct.tmul_sub, map_sub, map_sub, map_sub, hΦ, hΦ, hΦ, hΦ]
  rfl

/-- The tensor product of reduced parts dies under the projections. -/
theorem pairIncl_proj (X Y : SSet.{0}) (v : X _⦋0⦌) (w : Y _⦋0⦌) :
    pairIncl X Y ≫ kerIncl (augment (X ⊗ Y)) ≫ freeS.map (fst X Y) = 0 ∧
      pairIncl X Y ≫ kerIncl (augment (X ⊗ Y)) ≫ freeS.map (snd X Y) = 0 := by
  constructor <;>
  · refine NatTrans.ext (funext fun n => ?_)
    ext1
    refine TensorProduct.ext ?_
    refine congrArg ModuleCat.Hom.hom (reduced_ext (v := v) (f := ModuleCat.ofHom _)
      (g := ModuleCat.ofHom _) fun x => LinearMap.ext fun z => ?_)
    refine LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (reduced_ext (v := w)
      (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _) fun y => ?_)) z
    refine (map_pairIncl_generator _ v w n x y).trans ?_
    first
      | exact sub_self _
      | exact (congrArg₂ (· - ·) (sub_self _) (sub_self _)).trans (sub_zero _)

namespace HMonoid

variable (A : HMonoid X) (B : HMonoid Y)

/-- The multiplication of a product. -/
def pairMul : (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y :=
  lift ((fst X Y ⊗ₘ fst X Y) ≫ A.mul) ((snd X Y ⊗ₘ snd X Y) ≫ B.mul)

/-- Multiplying in a product is componentwise. -/
theorem lift_pairMul (f g : L ⟶ X ⊗ Y) : lift f g ≫ A.pairMul B =
    lift (A.prod (f ≫ fst X Y) (g ≫ fst X Y)) (B.prod (f ≫ snd X Y) (g ≫ snd X Y)) := by
  ext : 1 <;> simp [pairMul, prod, ← Category.assoc, lift_map]

/-- The product monoid. -/
def pair : HMonoid (X ⊗ Y) where
  mul := A.pairMul B
  one := (A.one, B.one)
  one_mul := by
    rw [A.lift_pairMul B]
    have e₁ : (SSet.const (A.one, B.one) : X ⊗ Y ⟶ X ⊗ Y) ≫ fst X Y = A.unit _ := rfl
    have e₂ : (SSet.const (A.one, B.one) : X ⊗ Y ⟶ X ⊗ Y) ≫ snd X Y = B.unit _ := rfl
    rw [e₁, e₂, Category.id_comp, Category.id_comp]
    exact (((A.unit_prod _).lift_left _).trans (Homotopic.lift_right _ (B.unit_prod _))).trans
      (Homotopic.of_eq (by ext : 1 <;> simp))
  mul_assoc := by
    let P := X ⊗ Y
    let f := fst (P ⊗ P) P ≫ fst P P
    let g := fst (P ⊗ P) P ≫ snd P P
    let k := snd (P ⊗ P) P
    have e₁ : (α_ P P P).hom ≫ P ◁ A.pairMul B =
        CartesianMonoidalCategory.lift f (CartesianMonoidalCategory.lift g k ≫ A.pairMul B) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerLeft_fst, associator_hom_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc]
        refine congrArg (· ≫ A.pairMul B) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [Category.assoc, associator_hom_snd_fst, lift_fst]
        · rw [Category.assoc, associator_hom_snd_snd, lift_snd]
    have e₂ : A.pairMul B ▷ P =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift f g ≫ A.pairMul B) k := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [whiskerRight_fst, lift_fst]
        refine congrArg (· ≫ A.pairMul B) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [lift_fst]
        · rw [lift_snd]
      · rw [whiskerRight_snd, lift_snd]
    rw [← Category.assoc (α_ P P P).hom, e₁, e₂, A.lift_pairMul B, A.lift_pairMul B,
      A.lift_pairMul B, A.lift_pairMul B, lift_fst, lift_snd, lift_fst, lift_snd]
    exact ((A.prod_assoc _ _ _).symm.lift_left _).trans
      (Homotopic.lift_right _ (B.prod_assoc _ _ _).symm)
  mul_comm := by
    rw [← Category.comp_id (A.pairMul B), ← Category.assoc,
      show (β_ (X ⊗ Y) (X ⊗ Y)).hom = CartesianMonoidalCategory.lift (snd _ _) (fst _ _) from
        CartesianMonoidalCategory.hom_ext _ _
          ((braiding_hom_fst _ _).trans (lift_fst _ _).symm)
          ((braiding_hom_snd _ _).trans (lift_snd _ _).symm),
      A.lift_pairMul B, Category.comp_id, show A.pairMul B = lift
        (A.prod (fst _ _ ≫ fst X Y) (snd _ _ ≫ fst X Y))
        (B.prod (fst _ _ ≫ snd X Y) (snd _ _ ≫ snd X Y)) by
          rw [← A.lift_pairMul B]; simp]
    exact ((A.prod_comm _ _).lift_left _).trans (Homotopic.lift_right _ (B.prod_comm _ _))

/-- The product of connected monoids is connected. -/
theorem pair_isConnected (hA : A.IsConnected) (hB : B.IsConnected) :
    (A.pair B).IsConnected := by
  rintro ⟨v, w⟩
  have h₁ : zeroClass (simplexElt (X := X ⊗ Y) (n := op ⦋0⦌) (v, w)) =
      zeroClass (simplexElt (X := X ⊗ Y) (n := op ⦋0⦌) (A.one, w)) := by
    let i : X ⟶ X ⊗ Y := lift (𝟙 X) (SSet.const w)
    have e : ∀ u : X _⦋0⦌, zeroClass (simplexElt (X := X ⊗ Y) (n := op ⦋0⦌) (u, w)) =
        mapH i 0 (zeroClass (simplexElt u)) := fun u => by
      rw [mapH, homolMap_zeroClass, map_simplexElt]
      refine congrArg zeroClass (congrArg simplexElt (Prod.ext rfl ?_))
      show w = Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
          SimplexCategory.isTerminalZero.hom_ext _ _,
        op_id, Functor.map_id_apply]
    rw [e, e, hA v]
  refine h₁.trans ?_
  let i : Y ⟶ X ⊗ Y := lift (SSet.const A.one) (𝟙 Y)
  have e : ∀ u : Y _⦋0⦌, zeroClass (simplexElt (X := X ⊗ Y) (n := op ⦋0⦌) (A.one, u)) =
      mapH i 0 (zeroClass (simplexElt u)) := fun u => by
    rw [mapH, homolMap_zeroClass, map_simplexElt]
    refine congrArg zeroClass (congrArg simplexElt (Prod.ext ?_ rfl))
    show A.one = X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op A.one
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _,
      op_id, Functor.map_id_apply]
  rw [e, hB w, ← e]
  rfl

/-- The powers in a product are componentwise. -/
theorem pair_power : ∀ k, (A.pair B).power k = A.power k ⊗ₘ B.power k
  | 0 => by ext : 1 <;> rfl
  | k + 1 => by
    show lift (𝟙 (X ⊗ Y)) ((A.pair B).power k) ≫ A.pairMul B = _
    rw [A.lift_pairMul B, pair_power k]
    ext : 1 <;> simp [power, multiple, comp_prod]

/-- The linear part of the product monoid kills the tensor product of the reduced parts. -/
theorem homolMap_seqCoeff_tensor_eq_zero (hA : A.IsConnected) (hB : B.IsConnected) {D d : ℕ}
    (hd : d ≤ D) :
    homolMap (seqCoeff D 1 fun k => reducedMap (A.power k) ⊗ₘ reducedMap (B.power k)) d = 0 := by
  let ι := pairIncl X Y ≫ kerIncl (augment (X ⊗ Y))
  have hι : Function.Injective (homolMap ι d) := by
    have h1 : Function.Injective (homolMap (pairIncl X Y) d) :=
      Function.LeftInverse.injective (g := homolMap (pairRetract A.one B.one) d) fun x => by
        rw [← LinearMap.comp_apply, ← homolMap_comp, pairIncl_retract, homolMap_id,
          LinearMap.id_apply]
    rw [homolMap_comp]
    exact (homolMap_kerIncl_injective (X := X ⊗ Y) (A.one, B.one) d).comp h1
  have hP := A.pair_isConnected B hA hB
  let i₁ : X ⟶ X ⊗ Y := lift (𝟙 X) (B.unit X)
  let i₂ : Y ⟶ X ⊗ Y := lift (A.unit Y) (𝟙 Y)
  have hid : (A.pair B).linearPart (𝟙 (X ⊗ Y)) d =
      (A.pair B).linearPart i₁ d ∘ₗ mapH (fst X Y) d +
        (A.pair B).linearPart i₂ d ∘ₗ mapH (snd X Y) d := by
    rw [← linearPart_comp, ← linearPart_comp, ← linearPart_prod _ hP]
    refine (A.pair B).linearPart_congr ?_ d
    show Homotopic _ (lift (fst X Y ≫ i₁) (snd X Y ≫ i₂) ≫ A.pairMul B)
    rw [A.lift_pairMul B]
    simp only [i₁, i₂, Category.assoc, lift_fst, lift_snd, Category.comp_id, comp_unit]
    exact ((((A.prod_unit _).lift_left _).trans (Homotopic.lift_right _ (B.unit_prod _))).trans
      (Homotopic.of_eq (by ext : 1 <;> simp))).symm
  have hcomm : ∀ k, (reducedMap (A.power k) ⊗ₘ reducedMap (B.power k)) ≫ ι =
      ι ≫ freeS.map ((A.pair B).power k) := fun k => by
    rw [← Category.assoc, pairIncl_natural, Category.assoc, reducedMap, kerLift_incl,
      pair_power, Category.assoc]
  refine LinearMap.ext fun x => hι ?_
  rw [LinearMap.zero_apply, map_zero, homolMap_seqCoeff]
  have e : homolMap ι d ∘ₗ seqCoeff D 1 (fun k =>
      homolMap (reducedMap (A.power k) ⊗ₘ reducedMap (B.power k)) d) =
        seqCoeff D 1 (fun k => mapH ((A.pair B).power k) d) ∘ₗ homolMap ι d := by
    refine LinearMap.ext fun y => ?_
    simp only [seqCoeff, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
      map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← LinearMap.comp_apply, ← homolMap_comp, mapH, ← LinearMap.comp_apply, ← homolMap_comp,
      hcomm]
  refine (LinearMap.congr_fun e x).trans ?_
  rw [(A.pair B).seqCoeff_power_eq hP hd, hid, LinearMap.add_comp, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (mapH (fst X Y) d),
    ← LinearMap.comp_apply (mapH (snd X Y) d), mapH, mapH, ← homolMap_comp, ← homolMap_comp,
    Category.assoc, Category.assoc, (pairIncl_proj X Y A.one B.one).1,
    (pairIncl_proj X Y A.one B.one).2,
    homolMap_zero, homolMap_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero,
    add_zero]

end HMonoid

end StableMappingClass.RationalLoop
