import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Category.ReverseBraided
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix
import Canon.Other.Proofs.Lemmas.Category.Modular.Vafa
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The reverse of a ribbon category

The category `C` with the reverse braiding and the inverse twist is ribbon, with the same traces
and the inverse twists. For a pre-modular category with positive dimensions its Hopf link scalars
are the complex conjugates, so the reverse of a modular one is modular.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (C : Type u)

/-- A copy of `C`, to carry the reverse braiding. -/
def Reversed : Type u := C

namespace Reversed

variable [Category.{v} C]

instance : Category.{v} (Reversed C) := inferInstanceAs (Category C)

noncomputable instance [Abelian C] : Abelian (Reversed C) := inferInstanceAs (Abelian C)

instance {k : Type w} [Semiring k] [Abelian C] [Linear k C] : Linear k (Reversed C) :=
  inferInstanceAs (Linear k C)

variable [MonoidalCategory C]

instance : MonoidalCategory (Reversed C) := inferInstanceAs (MonoidalCategory C)

instance [Abelian C] [MonoidalPreadditive C] : MonoidalPreadditive (Reversed C) :=
  inferInstanceAs (MonoidalPreadditive C)

instance {k : Type w} [Semiring k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] : MonoidalLinear k (Reversed C) :=
  inferInstanceAs (MonoidalLinear k C)

instance [RigidCategory C] : RigidCategory (Reversed C) := inferInstanceAs (RigidCategory C)

variable [BraidedCategory C]

instance : BraidedCategory (Reversed C) := reverseBraidedCategory C

/-- The inverse twist balances the reverse braiding. -/
theorem twist_tensor_inv [RightRigidCategory C] [RibbonCategory C] (X Y : C) :
    (RibbonCategory.twist (X ⊗ Y)).inv = (β_ Y X).inv ≫ (β_ X Y).inv ≫
      ((RibbonCategory.twist X).inv ⊗ₘ (RibbonCategory.twist Y).inv) := by
  rw [← cancel_mono (RibbonCategory.twist (X ⊗ Y)).hom, Iso.inv_hom_id,
    RibbonCategory.twist_tensor]
  simp only [Category.assoc]
  rw [reassoc_of% monodromy_naturality (RibbonCategory.twist X).inv (RibbonCategory.twist Y).inv,
    tensorHom_comp_tensorHom]
  simp

/-- The inverse twist is natural. -/
theorem twist_inv_naturality [RightRigidCategory C] [RibbonCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ (RibbonCategory.twist Y).inv = (RibbonCategory.twist X).inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (RibbonCategory.twist_naturality f).symm

/-- The inverse twist of a dual is the mate of the inverse twist. -/
theorem twist_rightDual_inv [RightRigidCategory C] [RibbonCategory C] (X : C) :
    (RibbonCategory.twist (Xᘁ : C)).inv = ((RibbonCategory.twist X).inv)ᘁ := by
  rw [← cancel_mono (RibbonCategory.twist (Xᘁ : C)).hom, Iso.inv_hom_id,
    RibbonCategory.twist_rightDual, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]

noncomputable instance [RigidCategory C] [RibbonCategory C] : RibbonCategory (Reversed C) where
  twist X := (RibbonCategory.twist (C := C) X).symm
  twist_naturality f := twist_inv_naturality C f
  twist_tensor X Y := twist_tensor_inv C X Y
  twist_rightDual X := twist_rightDual_inv C X

variable [RigidCategory C] [RibbonCategory C]

/-- Untwisting and crossing the other way gives the trace. -/
theorem catTrace_eq_untwist {X : C} (f : X ⟶ X) :
    η_ X (Xᘁ : C) ≫ (f ≫ (RibbonCategory.twist X).inv) ▷ (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv ≫
      ε_ X (Xᘁ : C) = catTrace f := by
  rw [IsSpherical.trace_eq, RibbonCategory.rightCatTrace_eq, twist_inv_naturality]

/-- The trace does not see the reversal. -/
theorem catTrace_eq {X : C} (f : X ⟶ X) :
    catTrace (C := Reversed C) (X := X) f = catTrace f :=
  (RibbonCategory.catTrace_eq (C := Reversed C) (X := X) f).trans (catTrace_eq_untwist C f)

variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFusionCategory ℂ C]

instance : IsFusionCategory ℂ (Reversed C) := inferInstanceAs (IsFusionCategory ℂ C)

/-- The dimensions are those of `C`. -/
theorem qdim_eq (X : C) : qdim ℂ (C := Reversed C) X = qdim ℂ X :=
  congrArg (endScalar ℂ)
    ((catTrace_id (C := Reversed C) X).symm.trans ((catTrace_eq C (𝟙 X)).trans (catTrace_id X)))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusionCategory ℂ C] in
/-- Reversal preserves positivity of dimensions. -/
theorem hasPositiveDimensions (h : HasPositiveDimensions C) :
    HasPositiveDimensions (Reversed C) := fun X hX => by
  obtain ⟨r, hr, he⟩ := h X (hX : Simple (C := Reversed C) X)
  exact ⟨r, hr,
    ((catTrace_id (C := Reversed C) X).symm.trans ((catTrace_eq C (X := X) (𝟙 _)).trans
      (catTrace_id (C := C) X))).trans he⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusionCategory ℂ C] in
/-- The twists are inverted. -/
theorem twistScalar_eq (X : C) [HasScalarEnd_o ℂ X] [HasScalarEnd_o ℂ (C := Reversed C) X] :
    twistScalar ℂ (C := Reversed C) X = (twistScalar ℂ X)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  change endScalar ℂ (RibbonCategory.twist X).inv * endScalar ℂ (RibbonCategory.twist X).hom = 1
  rw [← endScalar_comp, Iso.inv_hom_id, endScalar_id]

/-- The Hopf link scalars of the reverse are the complex conjugates. -/
theorem hopfLinkScalar_eq (hpos : HasPositiveDimensions C) (X Y : C) [Simple X] [Simple Y] :
    hopfLinkScalar ℂ (C := Reversed C) X Y = starRingEnd ℂ (hopfLinkScalar ℂ X Y) := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Simple (C := Reversed C) X := inferInstanceAs (Simple (C := C) X)
  have : Simple (C := Reversed C) Y := inferInstanceAs (Simple (C := C) Y)
  have : HasScalarEnd_o ℂ (C := Reversed C) X := inferInstanceAs (HasScalarEnd_o ℂ (C := C) X)
  have : HasScalarEnd_o ℂ (C := Reversed C) Y := inferInstanceAs (HasScalarEnd_o ℂ (C := C) Y)
  have : Finite (SimpleClass (Reversed C)) :=
    IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have hθ : ∀ (Z : C) [Simple Z], starRingEnd ℂ (twistScalar ℂ Z) = (twistScalar ℂ Z)⁻¹ := by
    intro Z _
    rw [← twistScalar_congr (SimpleClass.rep_mk Z).some]
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_twistScalar (k := ℂ) (SimpleClass.mk Z))
    exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one he hn.ne')).symm
  have hd : ∀ s : SimpleClass C, starRingEnd ℂ (qdim ℂ s.rep) = qdim ℂ s.rep := fun s => by
    obtain ⟨r, -, hr⟩ := hpos.exists_qdim_eq s.rep
    rw [hr, Complex.conj_ofReal]
  have h1 := congrArg (starRingEnd ℂ) (twist_mul_twist_mul_hopfLinkScalar (k := ℂ) X Y)
  simp only [map_mul, map_sum, map_natCast, hd, hθ] at h1
  have h2 := twist_mul_twist_mul_hopfLinkScalar (k := ℂ) (C := Reversed C) X Y
  rw [twistScalar_eq C X, twistScalar_eq C Y] at h2
  refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (twistScalar_ne_zero (k := ℂ) X))
    (inv_ne_zero (twistScalar_ne_zero (k := ℂ) Y))) (h2.trans (Eq.trans ?_ h1.symm))
  have inst : ∀ W : SimpleClass C, HasScalarEnd_o ℂ (C := Reversed C) (SimpleClass.rep (C := C) W) :=
    fun W => inferInstanceAs (HasScalarEnd_o ℂ (C := C) W.rep)
  have key : ∀ W : SimpleClass C,
      twistScalar ℂ (C := Reversed C) (SimpleClass.rep (C := C) W) = (twistScalar ℂ W.rep)⁻¹ :=
    fun W => twistScalar_eq C W.rep
  exact Finset.sum_congr rfl fun W _ =>
    congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (key W) (qdim_eq C (SimpleClass.rep (C := C) W)))

omit [IsFusionCategory ℂ C] in
/-- The reverse of a modular category with positive dimensions is modular. -/
theorem isModularCategory [IsModularCategory ℂ C] (hpos : HasPositiveDimensions C) :
    IsModularCategory ℂ (Reversed C) where
  isUnit_sMatrix := by
    intro _
    have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
    have h := (IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)).map (starRingEnd ℂ).mapMatrix
    have e : (starRingEnd ℂ).mapMatrix (sMatrix ℂ C) = sMatrix ℂ (Reversed C) :=
      funext fun s => funext fun t =>
        (hopfLinkScalar_eq C hpos (SimpleClass.rep (C := C) s) (SimpleClass.rep (C := C) t)).symm
    exact Eq.subst (motive := IsUnit (M := Matrix (SimpleClass C) (SimpleClass C) ℂ)) e h

end Reversed

end Canon
