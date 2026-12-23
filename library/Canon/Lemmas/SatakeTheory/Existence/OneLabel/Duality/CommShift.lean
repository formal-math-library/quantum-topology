import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityShift
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.OppositeShift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Duality commutes with shifts

The signs of the shifts of cochains are additive in the shift, so the complex of homomorphisms, as
a functor on the opposite category with the opposite shifts, commutes with shifts.  So does duality
on the derived category.

## Main results

* `ClassicalLanglands.SheafHomComplex.commShift_functor`: complexes of homomorphisms.
* `ClassicalLanglands.commShift_duality`: duality.
-/

noncomputable section

universe w u

open CategoryTheory Limits TopologicalSpace Opposite Pretriangulated.Opposite

namespace CochainComplex.HomComplex.Cochain

variable {C : Type*} [Category* C] [Preadditive C] {K L : CochainComplex C ℤ} {n : ℤ}

/-- The signs of shifts of the source are additive. -/
theorem negOnePow_leftShift (n a b : ℤ) :
    ((b * (n + a + b) + b * (b - 1) / 2) + (a * (n + a) + a * (a - 1) / 2)).negOnePow =
      ((a + b) * (n + a + b) + (a + b) * (a + b - 1) / 2).negOnePow := by
  have h : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
    obtain ⟨s, hs⟩ := (Int.even_mul_pred_self a).two_dvd
    obtain ⟨t, ht⟩ := (Int.even_mul_pred_self b).two_dvd
    rw [hs, ht, show (a + b) * (a + b - 1) = 2 * (s + t + a * b) by linear_combination hs + ht]
    simp
  rw [h, Int.negOnePow_eq_iff]
  exact ⟨-(a * b), by ring⟩

/-- Shifting the source twice is shifting it by the sum. -/
theorem leftShift_leftShift (z : Cochain K L n) (a b c : ℤ) (h : a + b = c) (n' n'' : ℤ)
    (h₁ : n + a = n') (h₂ : n' + b = n'') :
    (Cochain.ofHom ((CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) a b c h).hom.app K)).comp
      ((z.leftShift a n' h₁).leftShift b n'' h₂) (zero_add n'') =
      z.leftShift c n'' (by lia) := by
  subst h h₁ h₂
  ext p q hpq
  rw [zero_cochain_comp_v, ofHom_v, leftShift_v _ b _ rfl p q hpq (p + b) (by lia),
    leftShift_v _ a _ rfl (p + b) q (by lia) (p + b + a) (by lia),
    leftShift_v _ (a + b) _ _ p q hpq (p + b + a) (by lia), ← negOnePow_leftShift,
    Int.negOnePow_add (b * (n + a + b) + b * (b - 1) / 2), Linear.comp_units_smul,
    Linear.comp_units_smul, Linear.comp_units_smul, smul_smul]
  congr 1
  rw [shiftFunctorAdd'_hom_app_f']
  simp only [shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, eqToIso.hom]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  rfl

/-- Shifting the source by zero. -/
theorem leftShift_zero' (z : Cochain K L n) :
    z.leftShift 0 n (add_zero n) = (Cochain.ofHom
      ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app K)).comp z (zero_add n) := by
  ext p q hpq
  rw [zero_cochain_comp_v, ofHom_v, leftShift_v _ 0 n _ p q hpq p hpq, shiftFunctorZero_hom_app_f]
  simp [shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]
  rfl

end CochainComplex.HomComplex.Cochain

namespace ClassicalLanglands.SheafHomComplex

open CochainComplex.HomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- The complex of cochains out of the complex shifted by `c`, for `m = -c`. -/
def shiftIso (K : CochainComplex (SheafOfModules.{u} R) ℤ) {c m : ℤ} (h : m = -c) :
    (complex hcomm I K)⟦m⟧ ≅ complex hcomm I (K⟦c⟧) :=
  h ▸ complexShiftIso hcomm I K c

theorem shiftIso_hom_apply (K : CochainComplex (SheafOfModules.{u} R) ℤ) {c m : ℤ} (h : m = -c)
    (n : ℤ) (U : (Opens T)ᵒᵖ) (z : Sections I K (n + m) φ U.unop) :
    (((shiftIso hcomm I K h).hom.f n).val.app U z : Sections I (K⟦c⟧) n φ U.unop) =
      z.leftShift c n (by omega) := by
  subst h
  rfl

/-- Maps out of the complex of cochains shifted agree if they do on sections. -/
theorem shift_hom_ext {K : CochainComplex (SheafOfModules.{u} R) ℤ} {m : ℤ}
    {L : CochainComplex (SheafOfModules.{u} S) ℤ} {f g : (complex hcomm I K)⟦m⟧ ⟶ L}
    (h : ∀ (n : ℤ) (U : (Opens T)ᵒᵖ) (z : Sections I K (n + m) φ U.unop),
      (f.f n).val.app U z = (g.f n).val.app U z) : f = g :=
  HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun U => ModuleCat.hom_ext (LinearMap.ext (h n U)))

theorem shiftIso_naturality {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (f : K ⟶ L) {c m : ℤ}
    (h : m = -c) :
    (complexMap hcomm I f)⟦m⟧' ≫ (shiftIso hcomm I K h).hom =
      (shiftIso hcomm I L h).hom ≫ complexMap hcomm I ((shiftFunctor _ c).map f) := by
  subst h
  exact ((functorShiftIso hcomm I c).inv.naturality f.op)

/-- The complex of homomorphisms commutes with shifts: those of the opposite category are the
opposite shifts. -/
def functorCommShiftIso (n : ℤ) :
    shiftFunctor (CochainComplex (SheafOfModules.{u} R) ℤ)ᵒᵖ n ⋙ functor hcomm I ≅
      functor hcomm I ⋙ shiftFunctor (CochainComplex (SheafOfModules.{u} S) ℤ) n :=
  (NatIso.ofComponents (fun K => shiftIso hcomm I K.unop (neg_neg n).symm)
    fun f => shiftIso_naturality hcomm I f.unop (neg_neg n).symm).symm

theorem leftShift_XIsoOfEq (K : CochainComplex (SheafOfModules.{u} R) ℤ) {m m' : ℤ} (h : m = m')
    (U : (Opens T)ᵒᵖ) (z : Sections I K m φ U.unop) (c n : ℤ) (hc : m' + c = n) :
    Cochain.leftShift (show Sections I K m' φ U.unop from
      ((complex hcomm I K).XIsoOfEq h).hom.val.app U z) c n hc = z.leftShift c n (by omega) := by
  subst h
  rfl

instance commShift_functor : (functor hcomm I (φ := φ) (ψ := ψ)).CommShift ℤ where
  commShiftIso := functorCommShiftIso hcomm I
  commShiftIso_zero := by
    refine Iso.symm_bijective.injective (Iso.ext (NatTrans.ext (funext fun K => ?_)))
    refine shift_hom_ext hcomm I fun n U z => ?_
    refine (shiftIso_hom_apply hcomm I K.unop (neg_neg 0).symm n U z).trans ?_
    rw [Iso.symm_hom, Functor.CommShift.isoZero_inv_app]
    exact (leftShift_XIsoOfEq hcomm I K.unop (add_zero n) U z 0 n (add_zero n)).symm.trans
      (Cochain.leftShift_zero' _)
  commShiftIso_add a b := by
    refine Iso.symm_bijective.injective (Iso.ext (NatTrans.ext (funext fun K => ?_)))
    refine shift_hom_ext hcomm I fun n U z => ?_
    refine (shiftIso_hom_apply hcomm I K.unop (neg_neg (a + b)).symm n U z).trans ?_
    rw [Iso.symm_hom, Functor.CommShift.isoAdd_inv_app]
    refine (leftShift_XIsoOfEq hcomm I K.unop (show n + (a + b) = n + b + a by omega) U z
      (-(a + b)) n (by omega)).symm.trans ?_
    refine (Cochain.leftShift_leftShift _ (-a) (-b) (-(a + b)) (by omega) (n + b) n (by omega)
      (by omega)).symm.trans ?_
    let w : Sections I K.unop (n + b + a) φ U.unop :=
      ((complex hcomm I K.unop).XIsoOfEq (show n + (a + b) = n + b + a by omega)).hom.val.app U z
    have e₁ := shiftIso_hom_apply hcomm I K.unop (neg_neg a).symm (n + b) U w
    have e₂ := shiftIso_hom_apply hcomm I (K.unop⟦-a⟧) (neg_neg b).symm n U
      (w.leftShift (-a) (n + b) (by omega))
    have e₃ : ((shiftFunctorAdd (CochainComplex (SheafOfModules.{u} R) ℤ)ᵒᵖ a b).inv.app K).unop =
        (shiftFunctorAdd' _ (-a) (-b) (-(a + b)) (by omega)).hom.app K.unop := by
      rw [← shiftFunctorAdd'_eq_shiftFunctorAdd, Pretriangulated.shiftFunctorAdd'_op_inv_app K a b
        (a + b) rfl (-a) (-b) (-(a + b)) (by omega) (by omega) (by omega)]
      dsimp only [Pretriangulated.shiftFunctorOpIso, eqToIso, eqToHom_refl]
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    refine (congrArg (fun f => (Cochain.ofHom f).comp _ (zero_add n)) e₃.symm).trans ?_
    refine congrArg (fun y => (((complexMap hcomm I ((shiftFunctorAdd
      (CochainComplex (SheafOfModules.{u} R) ℤ)ᵒᵖ a b).inv.app K).unop).f n).val.app U y :
        Sections I (K.unop⟦-(a + b)⟧) n φ U.unop)) (e₂.symm.trans ?_)
    exact congrArg (fun y => ((shiftIso hcomm I (K.unop⟦-a⟧) (neg_neg b).symm).hom.f n).val.app U y)
      e₁.symm

theorem functor_commShiftIso_hom_app (n m : ℤ) (h : n + m = 0)
    (K : (CochainComplex (SheafOfModules.{u} R) ℤ)ᵒᵖ) :
    ((functor hcomm I).commShiftIso n).hom.app K =
      (functor hcomm I).map ((Pretriangulated.shiftFunctorOpIso _ n m h).hom.app K) ≫
        (shiftIso hcomm I K.unop (show n = -m by omega)).inv := by
  obtain rfl : m = -n := by omega
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((functor hcomm I).map_id _).symm

/-- The shift of cochains, in one degree. -/
def cochainShift (K : CochainComplex (SheafOfModules.{u} R) ℤ) {c m : ℤ} (h : m = -c) (n : ℤ) :
    cochainSheaf hcomm I K (n + m) ⟶ cochainSheaf hcomm I (K⟦c⟧) n :=
  (shiftIso hcomm I K h).hom.f n

end ClassicalLanglands.SheafHomComplex

namespace ClassicalLanglands

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

instance commShift_dualComplexFunctor
    (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) :
    (dualComplexFunctor X I).CommShift ℤ :=
  inferInstanceAs ((SheafHomComplex.functor _ I).CommShift ℤ)

/-- The dual of a complex as a lift of the complex of maps into the resolution. -/
@[instance_reducible]
def liftingDuality : Localization.Lifting DerivedCategory.Q.op
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op (dualComplexFunctor X (dualityResolution X) ⋙ DerivedCategory.Q)
    (duality X) := ⟨dualityQIso X⟩

instance commShift_duality : (duality X).CommShift ℤ :=
  letI := liftingDuality X
  Functor.commShiftOfLocalization DerivedCategory.Q.op
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op ℤ (dualComplexFunctor X (dualityResolution X) ⋙ DerivedCategory.Q)
    (duality X)

instance commShift_dualityQIso : NatTrans.CommShift (dualityQIso X).hom ℤ :=
  letI := liftingDuality X
  NatTrans.commShift_iso_hom_of_localization DerivedCategory.Q.op
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op ℤ (dualComplexFunctor X (dualityResolution X) ⋙ DerivedCategory.Q)
    (duality X)

end ClassicalLanglands

end
