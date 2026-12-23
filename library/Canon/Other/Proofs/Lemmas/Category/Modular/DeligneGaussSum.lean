import Canon.Other.Proofs.Category.Modular.DeligneProduct
import Canon.Other.Proofs.Lemmas.Category.Braided.Trace
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.SimpleClass
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix

/-!
# Gauss sums of a Deligne product

A ribbon Deligne product carries pairs of simple objects to the simple objects, the pairs of
twists to the twists and the pairs of dimensions to the dimensions: the trace of a ribbon category
is computed from the crossing and any dual, both of which the functor preserves. Hence the Gauss
sums multiply.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u v₁ u₁ v₂ u₂

/-- The dimension of an object is the trace of its inverse twist closed by a braiding. -/
theorem qdim_eq_endScalar_braidedTrace {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)] (X : C) :
    qdim k X = endScalar k (braidedTrace (RibbonCategory.twist X).inv) := by
  rw [qdim, ← catTrace_id, IsSpherical.trace_eq, RibbonCategory.rightCatTrace_eq,
    Category.comp_id]
  rfl

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory k C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear k C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory k C₂]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory k C]
  {F : C₁ × C₂ ⥤ C} [F.Monoidal] (hF : IsRibbonDeligneProduct k F)

include hF

omit [IsFusionCategory k C] in
/-- The twist of the image of a pair of simple objects is the product of the twists. -/
theorem twistScalar_pairObj (p : SimpleClass C₁ × SimpleClass C₂)
    [HasScalarEnd_o k (pairObj F p)] :
    twistScalar k (pairObj F p) = twistScalar k p.1.rep * twistScalar k p.2.rep := by
  refine endScalar_eq_iff.2 ?_
  rw [← hF.map_twist (p.1.rep, p.2.rep)]
  refine (congrArg₂ (fun a b => F.map (Prod.mkHom a b))
    (endScalar_smul_id (k := k) (RibbonCategory.twist p.1.rep).hom).symm
    (endScalar_smul_id (k := k) (RibbonCategory.twist p.2.rep).hom).symm).trans ?_
  exact (map_pair_smul hF.isDeligneProduct _ _ (𝟙 p.1.rep) (𝟙 p.2.rep)).trans
    (congrArg _ (F.map_id _))

omit [IsAlgClosed k] in
/-- The dimension of the image of a pair is the product of the dimensions. -/
theorem qdim_map_pair (X : C₁) (Y : C₂) :
    qdim k (F.obj (X, Y)) = qdim k X * qdim k Y := by
  let := prodExactPairing X (Xᘁ : C₁) Y (Yᘁ : C₂)
  let := mapExactPairing F (X, Y) ((Xᘁ : C₁), (Yᘁ : C₂))
  have ht : F.map (Prod.mkHom (RibbonCategory.twist X).inv (RibbonCategory.twist Y).inv :
      (X, Y) ⟶ (X, Y)) = (RibbonCategory.twist (F.obj (X, Y))).inv := by
    rw [← Iso.comp_hom_eq_id, ← hF.map_twist (X, Y), ← F.map_comp, ← F.map_id]
    exact congrArg F.map (Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _))
  have hb : (β_ (F.obj ((Xᘁ : C₁), (Yᘁ : C₂))) (F.obj (X, Y))).inv ≫
      μ F ((Xᘁ : C₁), (Yᘁ : C₂)) (X, Y) = μ F (X, Y) ((Xᘁ : C₁), (Yᘁ : C₂)) ≫
        F.map (Prod.mkHom (β_ (Xᘁ : C₁) X).inv (β_ (Yᘁ : C₂) Y).inv) := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hF.map_braiding, Category.assoc, ← F.map_comp]
    refine (Category.comp_id _).symm.trans (congrArg _ ((F.map_id _).symm.trans ?_))
    exact congrArg F.map (Prod.ext (Iso.hom_inv_id _).symm (Iso.hom_inv_id _).symm)
  rw [qdim_eq_endScalar_braidedTrace, qdim_eq_endScalar_braidedTrace,
    qdim_eq_endScalar_braidedTrace, endScalar_eq_iff,
    braidedTrace_eq_closure (F.obj ((Xᘁ : C₁), (Yᘁ : C₂)))]
  set t₁ := braidedTrace (RibbonCategory.twist X).inv
  set t₂ := braidedTrace (RibbonCategory.twist Y).inv
  calc braidedClosure (F.obj (X, Y)) (F.obj ((Xᘁ : C₁), (Yᘁ : C₂)))
        (RibbonCategory.twist (F.obj (X, Y))).inv
      = ε F ≫ F.map (Prod.mkHom t₁ t₂) ≫ η F := by
        rw [braidedClosure, ← ht]
        change (ε F ≫ F.map _ ≫ δ F _ _) ≫ F.map _ ▷ _ ≫ _ ≫ μ F _ _ ≫ F.map _ ≫ η F = _
        simp only [Category.assoc]
        rw [reassoc_of% hb, ← Functor.Monoidal.map_whiskerRight_assoc, ← F.map_comp_assoc,
          ← F.map_comp_assoc, ← F.map_comp_assoc]
        simp only [Category.assoc]
        rfl
    _ = _ := by
        rw [← endScalar_smul_id (k := k) t₁, ← endScalar_smul_id (k := k) t₂,
          map_pair_smul hF.isDeligneProduct, endScalar_smul_id, endScalar_smul_id,
          Linear.smul_comp, Linear.comp_smul]
        refine congrArg _ ?_
        erw [F.map_id, Category.id_comp, Functor.Monoidal.ε_η]

variable [Finite (SimpleClass C₁)] [Finite (SimpleClass C₂)] [Finite (SimpleClass C)]

/-- The Gauss sums of a ribbon Deligne product are the products of those of the factors. -/
theorem gaussSum_deligneProduct :
    gaussSum k C = gaussSum k C₁ * gaussSum k C₂ ∧
      gaussSumInv k C = gaussSumInv k C₁ * gaussSumInv k C₂ := by
  obtain ⟨e, he⟩ := exists_equiv_simpleClass hF.isDeligneProduct
  have hs := hasScalarEnd_pairObj hF.isDeligneProduct
  have hθ : ∀ p, twistScalar k (e p).rep = twistScalar k p.1.rep * twistScalar k p.2.rep := fun p =>
    (twistScalar_congr (he p).some).trans (twistScalar_pairObj hF p)
  have hd : ∀ p, qdim k (e p).rep = qdim k p.1.rep * qdim k p.2.rep := fun p =>
    (qdim_congr (he p).some).trans (qdim_map_pair hF _ _)
  constructor
  · rw [gaussSum, gaussSum, gaussSum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hθ, hd]
    ring
  · rw [gaussSumInv, gaussSumInv, gaussSumInv, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hθ, hd, mul_inv]
    ring

end Canon
