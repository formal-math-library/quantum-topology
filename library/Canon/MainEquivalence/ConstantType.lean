import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Push.Bundles
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Bundles for a Borel subgroup of constant type

Let `B → T` be the projection of a Borel subgroup to its torus, and `F` a bundle for `T` on a curve.
The bundles for `B` of type `F` are the points of the stack of bundles with fixed torus bundle `F`.

## Main definitions

* `MainEquivalence.constantType`: a bundle on a curve as a family over the ground field.
* `MainEquivalence.constantTypeFunctor`: the points of the stack of bundles with fixed torus bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard HopfAlgebra
open HopfAlgebra.BorelTorus TensorProduct

namespace MainEquivalence

section Types

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]

/-- The map from a bundle of type `V` to `V` is equivariant. -/
theorem BundlesOfType.act_toType {V : BunPoint X M} (E : BundlesOfType X π V) :
    E.right.torsor.act ≫ E.toType = lift (fst _ _ ≫ E.toType) (snd _ _ ≫ π) ≫ V.torsor.act := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.hom.torsor.hom)
    (act_toInducedAlong π E.right.torsor)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) E.hom.torsor.act_hom).trans ((comp_lift_assoc _ _ _ _).trans ?_))))
  refine congrArg (· ≫ V.torsor.act) (congrArg₂ lift ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.hom.torsor.hom)
      (lift_fst _ _)).trans (Category.assoc _ _ _))
  · exact lift_snd _ _

/-- A bundle of type `V` maps equivariantly to a torsor of which `V` is an inverse image. -/
theorem BundlesOfType.act_toType_pullbackFst {A : CommAlgCat.{u} k}
    {Y : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor M Y}
    {q : X ⊗ (algSpec (.of k)).obj (op A) ⟶ Y} (E : BundlesOfType X π ⟨A, F.pullback q⟩) :
    E.right.torsor.act ≫ E.toType ≫ F.pullbackFst q =
      lift (fst _ _ ≫ E.toType ≫ F.pullbackFst q) (snd _ _ ≫ π) ≫ F.act := by
  rw [← Category.assoc, E.act_toType, Category.assoc]
  refine (congrArg (_ ≫ ·) (F.act_pullbackFst q)).trans ?_
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]

end Types

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- A bundle for the torus on the curve, as a family over the ground field. -/
abbrev constantType (F : SchemeTorsor P.torusGroup X) : BunPoint X P.torusGroup :=
  ⟨.of k k, F.pullback (fst X _)⟩

variable {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) (F : SchemeTorsor P.torusGroup X)

include hinj hr in
/-- A bundle of constant type induces the given bundle for the torus. -/
theorem inducesTorusTorsor_toType (E : BundlesOfType X (groupMap r) (constantType F)) :
    InducesTorusTorsor (fst X _) E.right.torsor F (E.toType ≫ F.pullbackFst _) := by
  refine (inducesTorusTorsor_iff hinj hr).2 ⟨?_, E.act_toType_pullbackFst⟩
  rw [Category.assoc, SchemeTorsor.pullbackFst_proj, reassoc_of% E.toType_proj, whiskerLeft_fst]

variable [Algebra.FiniteType k H]

/-- A bundle of constant type as a point of the stack of bundles with fixed torus bundle. -/
def constantTypePoint (E : BundlesOfType X (groupMap r) (constantType F)) :
    BunUnipotentPoint P X F where
  borel := E.right
  toFixed := E.toType ≫ F.pullbackFst _
  fixed := inducesTorusTorsor_toType hinj hr F E
  group := inducedAlong P.borelInclusion E.right.torsor
  toGroup := toInducedAlong P.borelInclusion E.right.torsor
  inducesGroup := ⟨(toInducedAlong_proj _ _).trans (Category.comp_id _).symm,
    act_toInducedAlong _ _⟩

/-- The map of points of a map of bundles of constant type. -/
def constantTypeMap {E E' : BundlesOfType X (groupMap r) (constantType F)} (m : E ⟶ E') :
    constantTypePoint hinj hr F E ⟶ constantTypePoint hinj hr F E' where
  borel := m.right
  group := (inducedFunctor X P.borelInclusion).map m.right
  group_map := rfl
  hom_toFixed := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ F.pullbackFst _) (BundlesOfType.hom_toType m))
  hom_toGroup := (toInducedAlong_inducedMapOver (π := P.borelInclusion) m.right.torsor).symm

/-- The bundles of constant type as points of the stack of bundles with fixed torus bundle. -/
def constantTypeFunctor :
    BundlesOfType X (groupMap r) (constantType F) ⥤ BunUnipotentPoint P X F where
  obj := constantTypePoint hinj hr F
  map := constantTypeMap hinj hr F
  map_id E := BunUnipotentPoint.Hom.ext rfl ((inducedFunctor X P.borelInclusion).map_id E.right)
  map_comp m n := BunUnipotentPoint.Hom.ext rfl
    ((inducedFunctor X P.borelInclusion).map_comp m.right n.right)

end MainEquivalence

end
