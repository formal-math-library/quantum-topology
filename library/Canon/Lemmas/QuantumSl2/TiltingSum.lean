/-
Direct sums of weight modules of quantum `sl₂` with divided powers, and of tilting modules.
-/
import Canon.QuantumSl2.Lusztig
import Canon.Lemmas.QuantumSl2.Weyl

/-!
# Direct sums of tilting modules of quantum `sl₂`

The direct sum of two weight modules with divided powers is the direct sum of the weight modules
on which the divided powers act by block diagonal matrices; the inclusions and the projections
commute with the divided powers.  Direct sums of tilting modules are tilting, so the category of
tilting modules has a zero object and finite biproducts.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory Limits

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace LusztigModule

/-- The zero weight module with divided powers. -/
abbrev empty (q : kˣ) : LusztigModule q :=
  mk (WeightModuleB.empty q) (fun _ => 0) (fun _ => 0)

/-- The identity of the zero weight module with divided powers is zero. -/
theorem id_empty (q : kˣ) : 𝟙 (empty q) = 0 :=
  hom_ext (WeightModuleB.id_empty q)

/-- The direct sum of two weight modules with divided powers: the direct sum of the weight
modules, on which the divided powers act by block diagonal matrices. -/
abbrev sum (X Y : LusztigModule q) : LusztigModule q :=
  mk (X.obj.sum Y.obj) (fun r => Matrix.fromBlocks (X.divE r) 0 0 (Y.divE r))
    (fun r => Matrix.fromBlocks (X.divF r) 0 0 (Y.divF r))

/-- The inclusion of the first summand of a direct sum of weight modules with divided powers. -/
def sumInl (X Y : LusztigModule q) : X ⟶ X.sum Y :=
  ⟨WeightModuleB.sumInl X.obj Y.obj, fun r => by
    constructor
    · change Matrix.fromRows (1 : Matrix X.obj.ι X.obj.ι k) (0 : Matrix Y.obj.ι X.obj.ι k) *
          X.divE r = Matrix.fromBlocks (X.divE r) 0 0 (Y.divE r) * Matrix.fromRows 1 0
      rw [Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
      simp
    · change Matrix.fromRows (1 : Matrix X.obj.ι X.obj.ι k) (0 : Matrix Y.obj.ι X.obj.ι k) *
          X.divF r = Matrix.fromBlocks (X.divF r) 0 0 (Y.divF r) * Matrix.fromRows 1 0
      rw [Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
      simp⟩

/-- The inclusion of the second summand of a direct sum of weight modules with divided
powers. -/
def sumInr (X Y : LusztigModule q) : Y ⟶ X.sum Y :=
  ⟨WeightModuleB.sumInr X.obj Y.obj, fun r => by
    constructor
    · change Matrix.fromRows (0 : Matrix X.obj.ι Y.obj.ι k) (1 : Matrix Y.obj.ι Y.obj.ι k) *
          Y.divE r = Matrix.fromBlocks (X.divE r) 0 0 (Y.divE r) * Matrix.fromRows 0 1
      rw [Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
      simp
    · change Matrix.fromRows (0 : Matrix X.obj.ι Y.obj.ι k) (1 : Matrix Y.obj.ι Y.obj.ι k) *
          Y.divF r = Matrix.fromBlocks (X.divF r) 0 0 (Y.divF r) * Matrix.fromRows 0 1
      rw [Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
      simp⟩

/-- The projection to the first summand of a direct sum of weight modules with divided
powers. -/
def sumFst (X Y : LusztigModule q) : X.sum Y ⟶ X :=
  ⟨WeightModuleB.sumFst X.obj Y.obj, fun r => by
    constructor
    · change Matrix.fromCols (1 : Matrix X.obj.ι X.obj.ι k) (0 : Matrix X.obj.ι Y.obj.ι k) *
          Matrix.fromBlocks (X.divE r) 0 0 (Y.divE r) = X.divE r * Matrix.fromCols 1 0
      rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
      simp
    · change Matrix.fromCols (1 : Matrix X.obj.ι X.obj.ι k) (0 : Matrix X.obj.ι Y.obj.ι k) *
          Matrix.fromBlocks (X.divF r) 0 0 (Y.divF r) = X.divF r * Matrix.fromCols 1 0
      rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
      simp⟩

/-- The projection to the second summand of a direct sum of weight modules with divided
powers. -/
def sumSnd (X Y : LusztigModule q) : X.sum Y ⟶ Y :=
  ⟨WeightModuleB.sumSnd X.obj Y.obj, fun r => by
    constructor
    · change Matrix.fromCols (0 : Matrix Y.obj.ι X.obj.ι k) (1 : Matrix Y.obj.ι Y.obj.ι k) *
          Matrix.fromBlocks (X.divE r) 0 0 (Y.divE r) = Y.divE r * Matrix.fromCols 0 1
      rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
      simp
    · change Matrix.fromCols (0 : Matrix Y.obj.ι X.obj.ι k) (1 : Matrix Y.obj.ι Y.obj.ι k) *
          Matrix.fromBlocks (X.divF r) 0 0 (Y.divF r) = Y.divF r * Matrix.fromCols 0 1
      rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
      simp⟩

/-- The first inclusion followed by the first projection is the identity. -/
theorem sumInl_comp_sumFst (X Y : LusztigModule q) : sumInl X Y ≫ sumFst X Y = 𝟙 X :=
  hom_ext (WeightModuleB.sumInl_comp_sumFst X.obj Y.obj)

/-- The second inclusion followed by the second projection is the identity. -/
theorem sumInr_comp_sumSnd (X Y : LusztigModule q) : sumInr X Y ≫ sumSnd X Y = 𝟙 Y :=
  hom_ext (WeightModuleB.sumInr_comp_sumSnd X.obj Y.obj)

/-- The first inclusion followed by the second projection is zero. -/
theorem sumInl_comp_sumSnd (X Y : LusztigModule q) : sumInl X Y ≫ sumSnd X Y = 0 :=
  hom_ext (WeightModuleB.sumInl_comp_sumSnd X.obj Y.obj)

/-- The second inclusion followed by the first projection is zero. -/
theorem sumInr_comp_sumFst (X Y : LusztigModule q) : sumInr X Y ≫ sumFst X Y = 0 :=
  hom_ext (WeightModuleB.sumInr_comp_sumFst X.obj Y.obj)

/-- The two idempotents of a direct sum of weight modules with divided powers add up to the
identity. -/
theorem sumFst_comp_sumInl_add (X Y : LusztigModule q) :
    sumFst X Y ≫ sumInl X Y + sumSnd X Y ≫ sumInr X Y = 𝟙 (X.sum Y) :=
  hom_ext (WeightModuleB.sumFst_comp_sumInl_add X.obj Y.obj)

end LusztigModule

/-- A weight module with divided powers whose identity is a finite sum of morphisms that factor
through tilting modules is a tilting module. -/
theorem IsTilting.of_sum {X : LusztigModule q} {R : Type} [Fintype R]
    (B : R → LusztigModule q) (hB : ∀ r, IsTilting q (B r)) (u : ∀ r, X ⟶ B r)
    (v : ∀ r, B r ⟶ X) (h : ∑ r, u r ≫ v r = 𝟙 X) : IsTilting q X := by
  choose J hJ a i p hip using hB
  refine ⟨Σ r, J r, inferInstance, fun x => a x.1 x.2, fun x => u x.1 ≫ i x.1 x.2,
    fun x => p x.1 x.2 ≫ v x.1, ?_⟩
  rw [Fintype.sum_sigma, ← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ∀ t, (u r ≫ i r t) ≫ p r t ≫ v r = u r ≫ (i r t ≫ p r t) ≫ v r := fun t => by
    simp only [Category.assoc]
  simp only [h1]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hip, Category.id_comp]

/-- The zero weight module with divided powers is a tilting module. -/
theorem isTilting_empty : IsTilting q (LusztigModule.empty q) :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, fun j => j.elim, by
    rw [Finset.univ_eq_empty, Finset.sum_empty, LusztigModule.id_empty]⟩

/-- The tilting modules are closed under direct sums. -/
theorem IsTilting.sum {X Y : LusztigModule q} (hX : IsTilting q X) (hY : IsTilting q Y) :
    IsTilting q (X.sum Y) := by
  refine IsTilting.of_sum (R := Bool) (fun b => if b then X else Y)
    (fun b => by cases b <;> assumption)
    (fun b => match b with
      | true => LusztigModule.sumFst X Y
      | false => LusztigModule.sumSnd X Y)
    (fun b => match b with
      | true => LusztigModule.sumInl X Y
      | false => LusztigModule.sumInr X Y) ?_
  rw [Fintype.sum_bool]
  exact LusztigModule.sumFst_comp_sumInl_add X Y

namespace TiltingCat

/-- The category of tilting modules has a zero object, the zero module. -/
instance hasZeroObject : HasZeroObject (TiltingCat q) :=
  ⟨⟨⟨LusztigModule.empty q, isTilting_empty⟩, by
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ (LusztigModule.id_empty q)⟩⟩

/-- The biproduct of two tilting modules: their direct sum. -/
def biprodBicone (X Y : TiltingCat q) : BinaryBicone X Y where
  pt := ⟨X.obj.sum Y.obj, X.property.sum Y.property⟩
  fst := ObjectProperty.homMk (LusztigModule.sumFst X.obj Y.obj)
  snd := ObjectProperty.homMk (LusztigModule.sumSnd X.obj Y.obj)
  inl := ObjectProperty.homMk (LusztigModule.sumInl X.obj Y.obj)
  inr := ObjectProperty.homMk (LusztigModule.sumInr X.obj Y.obj)
  inl_fst := ObjectProperty.hom_ext _ (LusztigModule.sumInl_comp_sumFst _ _)
  inl_snd := ObjectProperty.hom_ext _ (LusztigModule.sumInl_comp_sumSnd _ _)
  inr_fst := ObjectProperty.hom_ext _ (LusztigModule.sumInr_comp_sumFst _ _)
  inr_snd := ObjectProperty.hom_ext _ (LusztigModule.sumInr_comp_sumSnd _ _)

/-- The direct sum of two tilting modules is their biproduct. -/
def biprodBiconeIsBilimit (X Y : TiltingCat q) : (biprodBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (ObjectProperty.hom_ext _ (LusztigModule.sumFst_comp_sumInl_add _ _))

/-- The category of tilting modules has binary biproducts. -/
instance hasBinaryBiproducts : HasBinaryBiproducts (TiltingCat q) :=
  ⟨fun X Y => HasBinaryBiproduct.mk ⟨biprodBicone X Y, biprodBiconeIsBilimit X Y⟩⟩

/-- The category of tilting modules has finite biproducts. -/
instance hasFiniteBiproducts (q : kˣ) : HasFiniteBiproducts (TiltingCat q) :=
  have : HasFiniteProducts (TiltingCat q) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

end TiltingCat

end QuantumSl2
