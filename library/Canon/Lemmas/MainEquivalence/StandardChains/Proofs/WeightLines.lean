import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftedUnits
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TwistedCrystals
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.InvariantLines
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WeightValues
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorCharacters
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ZerosClasses

/-!
# The line of the zeros of a section

A line bundle with connection on a curve gives one on the base of every family of lines with a
section.  On the scheme of ordered zeros it is the product of the values at the zeros.

## Main results

* `MainEquivalence.prod_weightValue`: products of values of a weight.
* `MainEquivalence.SectionOfLine.exists_units_pullbackClass_eq_prod`: the line.
* `MainEquivalence.SectionOfLine.exists_units_prod_weightValue`: its shift is the product of the
  values of a weight.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial
open ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory LanglandsSpectral
open LanglandsStatement SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass QCoh IsLineBundle toPoint)

namespace SatakeTheory.MainEquivalence

variable (k : Type u) [Field k] [CharZero k]

/-- The trivial shift. -/
theorem shiftClass_zero : shiftClass k 0 = 1 :=
  (Prestack.sheafClass_eq_iff.2 ⟨(shiftFunctorZero (StableHomotopy
    (Prestack.isStableCategory_qcoh (Prestack.point k))) ℤ).app _⟩).trans sheafClass_unitObject

/-- Powers of shifts. -/
theorem shiftClass_pow (n : ℤ) (m : ℕ) : shiftClass k n ^ m = shiftClass k (m * n) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, shiftClass_zero]
  | succ m h => rw [pow_succ, h, ← shiftClass_add, Nat.cast_succ, add_mul, one_mul]

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {A : CommAlgCat.{u} k}

/-- The value of a sheaf at a point of a curve, on the spectrum. -/
theorem pullbackClass_pointOnCurve (x : testScheme A ⟶ X)
    (l : SheafClasses (CrystalPoint.schemePrestack X).deRham) :
    pullbackClass (deRhamMap (pointOnCurve x)) l = pullbackClass (deRhamMap (toSpec A))
      (pullbackClass ((Prestack.schemeDeRham k).map x) l) := by
  let a : (CrystalPoint.schemePrestack X).obj := ⟨A, x⟩
  let F := (toSpec A).comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map x))
  have e : a = F.obj ⟨A, 𝟙 A⟩ := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change x = ((algSpec (.of k)).map (𝟙 A).op ≫ 𝟙 _) ≫ x
    simp
  obtain ⟨α⟩ := nonempty_pointsTo_comp_natTrans (BasedFunctor.id _) (a := a) F (m := eqToHom e)
    (IsHomLift.eqToHom_domain_lift_id e rfl)
  exact (DFunLike.congr_fun (SatakeTheory.Tori.pullbackClass_eq_of_natTrans α) l).trans
    (Eq.trans (congrArg (fun f => pullbackClass f l) (LanglandsTheory.deRhamMap_comp_eq _ _).symm)
      (Prestack.pullbackClass_pullbackClass _ _ l).symm)

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (κ : Λ →+ ℤ)

/-- **Products of values of a weight** are shifts of products of values. -/
theorem prod_weightValue {ι : Type*} [Fintype ι]
    (l : SheafClasses (CrystalPoint.schemePrestack X).deRham) (x : ι → (testScheme A ⟶ X)) :
    ∏ i, weightValue P κ l (x i) = pullbackClass (deRhamMap (toSpec A))
      (∏ i, pullbackClass ((Prestack.schemeDeRham k).map (x i)) l) *
        pullbackClass (toPoint _) (shiftClass k (-(Fintype.card ι * κ P.twoRho))) := by
  have h (x : testScheme A ⟶ X) : weightValue P κ l x = pullbackClass (deRhamMap (toSpec A))
      (pullbackClass ((Prestack.schemeDeRham k).map x) l) *
        pullbackClass (toPoint _) (shiftClass k (-(κ P.twoRho))) := by
    refine congrArg₂ (· * ·) (pullbackClass_pointOnCurve x l) ((sheafClass_shift _ _).trans ?_)
    rw [sheafClass_unitObject, one_mul]
  rw [Finset.prod_congr rfl fun i _ => h (x i), Finset.prod_mul_distrib, Finset.prod_const,
    ← map_pow, shiftClass_pow, Finset.card_univ, mul_neg]
  exact congrArg (· * _) (map_prod _ _ _).symm

variable [IsSmoothProjectiveCurve X.hom] {BL : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hη : IsClassifyingStack k _ η)
  {M : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle (schemeDeRham X) M)
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  (s : SectionOfLine ℓ)

include hη hM

/-- **The line of the zeros of a section**: on every base change where the section has labelled
zeros, it is the product of the values of a line on the curve at the zeros. -/
theorem SectionOfLine.exists_units_pullbackClass_eq_prod :
    ∃ l : (SheafClasses (schemeDeRham ((algSpec (.of k)).obj (op S))))ˣ,
      ∀ {T : Over (Spec (CommRingCat.of k))} {ι : Type u} [Fintype ι]
        {p : T ⟶ (algSpec (.of k)).obj (op S)} {y : ι → (T ⟶ X)},
        (s.pullback (X ◁ p)).HasZeros y → pullbackClass ((Prestack.schemeDeRham k).map p) l.val =
          ∏ i, pullbackClass ((Prestack.schemeDeRham k).map (y i)) (sheafClass M) := by
  obtain ⟨E, hE, h⟩ := exists_divisorCharacter hη hM
  let v : BunPoint X (lineUnits k) := ⟨S, ℓ⟩
  have hu : IsUnit (restrictClass v (sheafClass E)) := (RK1.isUnit_sheafClass hE).map _
  refine ⟨hu.unit, fun {T ι} _ p y hy => ?_⟩
  have e : p ≫ (algSpec (.of k)).map (BunPoint.Hom.map (𝟙 v)).op = p :=
    (congrArg (p ≫ ·) ((algSpec (.of k)).map_id _)).trans (Category.comp_id p)
  have h₁ := hy.pullbackClass_eq_prod (𝟙 v) (h ι)
  rw [e] at h₁
  exact h₁

/-- **The line of the zeros of a section, with a weight**: the shift of the line of the zeros is, on
the ordered zeros, the product of the values of the weight. -/
theorem SectionOfLine.exists_units_prod_weightValue {T : Over (Spec (CommRingCat.of k))}
    {ι : Type u} [Fintype ι] {p : T ⟶ (algSpec (.of k)).obj (op S)} {y : ι → (T ⟶ X)}
    (hy : (s.pullback (X ◁ p)).HasZeros y) {q : (algSpec (.of k)).obj (op A) ⟶ T}
    {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (hφ : q ≫ p = (algSpec (.of k)).map (affineMap φ).op) :
    ∃ (l : (SheafClasses ((Prestack.schemeDeRham k).obj ((algSpec (.of k)).obj (op S))))ˣ)
      (l₀ : (SheafClasses (affineBase S).deRham)ˣ),
      pullbackClass ((Prestack.schemeDeRham k).map p) l.val =
        ∏ i, pullbackClass ((Prestack.schemeDeRham k).map (y i)) (sheafClass M) ∧
      (l₀ : SheafClasses (affineBase S).deRham) = pullbackClass (deRhamMap (toSpec S)) l.val *
        pullbackClass (toPoint _) (shiftClass k (-(Fintype.card ι * κ P.twoRho))) ∧
      pullbackClass (deRhamMap φ) l₀.val = ∏ i, weightValue P κ (sheafClass M) (q ≫ y i) := by
  obtain ⟨l, hl⟩ := s.exists_units_pullbackClass_eq_prod hη hM
  have hs (n : ℤ) : IsUnit (shiftClass k n) := .of_mul_eq_one (shiftClass k (-n))
    (by rw [← shiftClass_add, add_neg_cancel, shiftClass_zero])
  have hu : IsUnit (pullbackClass (deRhamMap (toSpec S)) l.val *
      pullbackClass (toPoint _) (shiftClass k (-(Fintype.card ι * κ P.twoRho)))) :=
    (l.isUnit.map _).mul ((hs _).map _)
  refine ⟨l, hu.unit, hl hy, rfl, ?_⟩
  rw [prod_weightValue]
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (pullbackClass_toPoint _ _))
  refine (pullbackClass_deRhamMap_affine φ _).trans ((alongMap_toSpec _ _).trans
    (congrArg (pullbackClass (deRhamMap (toSpec A))) ?_))
  rw [← hφ]
  refine (inverseClass_comp q p _).trans ((congrArg (inverseClass q) (hl hy)).trans ?_)
  exact (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => (inverseClass_comp q (y i) _).symm)

end MainEquivalence

end
