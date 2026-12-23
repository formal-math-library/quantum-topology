import Canon.CategoryTheory.Monoidal.Tannakian
import Canon.CategoryTheory.Monoidal.Tannakian.Sanity
import Mathlib.Data.ZMod.Basic

universe u v

open CategoryTheory MonoidalCategory

namespace NT.Witnesses.CategoryTheory.Monoidal.Tannakian

/-- The ambient category `Rep(G)` taken to be all of `FDRep E G`, the first guiding example of
Fontaine §1.1 (p. 118): every finite-dimensional `E`-linear representation of `G`. -/
def ambientTop (E : Type u) [Field E] (G : Type v) [Group G] : FDRep.AmbientSubcategory E G where
  property := ⊤
  isClosedUnderSubobjects := ⟨fun _ _ _ => trivial⟩
  isClosedUnderQuotients := ⟨fun _ _ _ => trivial⟩
  isClosedUnderBinaryProducts := ⟨fun _ _ => trivial⟩
  tensor_mem := fun _ _ _ _ => trivial
  dual_mem := fun _ _ => trivial
  exists_finrank_ne_zero := ⟨𝟙_ (FDRep E G), trivial, by
    change Module.finrank E E ≠ 0
    rw [Module.finrank_self]
    exact one_ne_zero⟩

/-- The ambient category `Rep(ℤ/2)`: all of `FDRep ℚ (ℤ/2)`, the finite-dimensional
`ℚ`-linear representations of the group of order two, taken as the ambient subcategory
(Fontaine §1.1, p. 118, first guiding example, at `E = ℚ`, `G = ℤ/2`). -/
def ambientTopRatZModTwo : FDRep.AmbientSubcategory ℚ (Multiplicative (ZMod 2)) :=
  ambientTop ℚ (Multiplicative (ZMod 2))

/-- Every object of `FDRep ℚ (ℤ/2)` lies in `ambientTopRatZModTwo`. -/
theorem ambientTopRatZModTwo_property (X : FDRep ℚ (Multiplicative (ZMod 2))) :
    ambientTopRatZModTwo.property X :=
  trivial

/-- The forgetful functor `Rep_ℚ(ℤ/2) ⥤ Vec_ℚ`, sending a representation to its underlying
`ℚ`-vector space: the standard neutral fibre functor of `Rep(G)` (Fontaine 1.2.1, p. 119;
Deligne–Milne, Example 2.19). It is braided, `ℚ`-linear, faithful and exact. -/
noncomputable def forgetFiberFunctorRatZModTwo :
    FiberFunctorOver ℚ ℚ (FDRep ℚ (Multiplicative (ZMod 2))) where
  toFunctor := Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))
  map_smul := fun c f => by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact Action.smul_hom c f

/-- `End(𝟙) = ℚ` in `Rep_ℚ(ℤ/2)`: an endomorphism of the trivial line is a scalar. -/
theorem bijective_smul_id_unit_ratZModTwo :
    Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) := by
  have hV := FGModuleCat.bijective_smul_id_unit ℚ
  constructor
  · intro c d h
    apply hV.1
    have h1 := congrArg Action.Hom.hom h
    rw [Action.smul_hom, Action.smul_hom, Action.id_hom] at h1
    exact h1
  · intro f
    obtain ⟨c, hc⟩ := hV.2 f.hom
    refine ⟨c, Action.Hom.ext ?_⟩
    rw [Action.smul_hom, Action.id_hom]
    exact hc

/-- `Rep_ℚ(ℤ/2)` is a Tannakian category over `ℚ` (Fontaine 1.2.1, p. 118; [De90], §2): abelian,
`ℚ`-linear, symmetric rigid, `End(𝟙) = ℚ`, with the forgetful functor as fibre functor. -/
theorem tannakianCategory_fdRepRatZModTwo :
    TannakianCategory ℚ (FDRep ℚ (Multiplicative (ZMod 2))) where
  bijective_smul_id_unit := bijective_smul_id_unit_ratZModTwo
  exists_fiberFunctorOver := ⟨ℚ, inferInstance, inferInstance, ⟨forgetFiberFunctorRatZModTwo⟩⟩

/-- `Rep_ℚ(ℤ/2)` is a neutral Tannakian category over `ℚ`: the forgetful functor is a fibre
functor with values in `ℚ`-vector spaces (Fontaine 1.2.1, p. 119). -/
theorem neutralTannakianCategory_fdRepRatZModTwo :
    NeutralTannakianCategory ℚ (FDRep ℚ (Multiplicative (ZMod 2))) where
  toTannakianCategory := tannakianCategory_fdRepRatZModTwo
  nonempty_fiberFunctorOver_self := ⟨forgetFiberFunctorRatZModTwo⟩

end NT.Witnesses.CategoryTheory.Monoidal.Tannakian

