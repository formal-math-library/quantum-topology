import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.TestCategories
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Families of functors out of a balanced Deligne–Kelly product

A family of balanced functors, cocontinuous in each variable and, on every pair of objects,
cocontinuous and linear in the parameter, extends to a family of functors on the product that is
cocontinuous and linear in the parameter as well.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u₃ u₄ u u'

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  [Small.{max u (v + 1)} L]
  {Z : Type u₄} [Category.{v} Z]
  {B : BalancedFunctor k A M N P} (hB : B.IsBalancedDeligneKellyProduct)
  (F : Z ⥤ CocontinuousBalancedFunctor k A M N L)

/-- The extensions of a family of balanced functors, functorially in the parameter. -/
noncomputable def liftFamily : Z ⥤ P ⥤ L :=
  letI := hB.isEquivalence_small L
  F ⋙ (cocontinuousPostcomp hB.isCocontinuousBilinear L).asEquivalence.inverse ⋙
    ObjectProperty.ι _

/-- Every member of the extended family is cocontinuous and linear. -/
theorem isCocontinuousLinear_liftFamily_obj (z : Z) :
    IsCocontinuousLinear k ((hB.liftFamily F).obj z) :=
  let := hB.isEquivalence_small L
  ((cocontinuousPostcomp hB.isCocontinuousBilinear L).asEquivalence.inverse.obj (F.obj z)).property

/-- The extended family restricts to the family on pure tensors. -/
noncomputable def liftFamilyIso (z : Z) (m : M) (n : N) :
    ((hB.liftFamily F).obj z).obj ((B.toFunctor.obj m).obj n) ≅
      ((F.obj z).obj.toFunctor.obj m).obj n :=
  letI := hB.isEquivalence_small L
  letI ι := (cocontinuousPostcomp hB.isCocontinuousBilinear L).asEquivalence.counitIso
  { hom := ((BalancedTransformation.toNatTrans (ι.hom.app (F.obj z)).hom).app m).app n
    inv := ((BalancedTransformation.toNatTrans (ι.inv.app (F.obj z)).hom).app m).app n
    hom_inv_id := congrArg
      (fun t => ((BalancedTransformation.toNatTrans (InducedCategory.Hom.hom t)).app m).app n)
      (ι.hom_inv_id_app (F.obj z))
    inv_hom_id := congrArg
      (fun t => ((BalancedTransformation.toNatTrans (InducedCategory.Hom.hom t)).app m).app n)
      (ι.inv_hom_id_app (F.obj z)) }

/-- The comparison on pure tensors is natural in the first variable. -/
@[reassoc]
theorem liftFamilyIso_naturality_left (z : Z) {m m' : M} (f : m ⟶ m') (n : N) :
    ((hB.liftFamily F).obj z).map ((B.toFunctor.map f).app n) ≫
        (hB.liftFamilyIso F z m' n).hom =
      (hB.liftFamilyIso F z m n).hom ≫ ((F.obj z).obj.toFunctor.map f).app n := by
  let := hB.isEquivalence_small L
  exact congr_app ((BalancedTransformation.toNatTrans
    ((cocontinuousPostcomp hB.isCocontinuousBilinear L).asEquivalence.counitIso.hom.app
      (F.obj z)).hom).naturality f) n

/-- The comparison on pure tensors is natural in the second variable. -/
@[reassoc]
theorem liftFamilyIso_naturality_right (z : Z) (m : M) {n n' : N} (g : n ⟶ n') :
    ((hB.liftFamily F).obj z).map ((B.toFunctor.obj m).map g) ≫
        (hB.liftFamilyIso F z m n').hom =
      (hB.liftFamilyIso F z m n).hom ≫ ((F.obj z).obj.toFunctor.obj m).map g := by
  let := hB.isEquivalence_small L
  exact ((BalancedTransformation.toNatTrans
    ((cocontinuousPostcomp hB.isCocontinuousBilinear L).asEquivalence.counitIso.hom.app
      (F.obj z)).hom).app m).naturality g

/-- The comparison on pure tensors commutes with the balancings. -/
@[reassoc]
theorem liftFamilyIso_balance (z : Z) (m : M) (a : A) (n : N) :
    ((hB.liftFamily F).obj z).map (B.balance m a n).hom ≫
        (hB.liftFamilyIso F z m (a ⊙ₗ n)).hom =
      (hB.liftFamilyIso F z (m ⊙ᵣ a) n).hom ≫ ((F.obj z).obj.balance m a n).hom := by
  let := hB.isEquivalence_small L
  exact BalancedTransformation.comm
    ((cocontinuousPostcomp hB.isCocontinuousBilinear L).asEquivalence.counitIso.hom.app
      (F.obj z)).hom m a n

/-- The comparison on pure tensors is natural in the parameter. -/
@[reassoc]
theorem liftFamilyIso_naturality_param {z z' : Z} (f : z ⟶ z') (m : M) (n : N) :
    ((hB.liftFamily F).map f).app ((B.toFunctor.obj m).obj n) ≫
        (hB.liftFamilyIso F z' m n).hom =
      (hB.liftFamilyIso F z m n).hom ≫
        ((BalancedTransformation.toNatTrans (F.map f).hom).app m).app n := by
  let := hB.isEquivalence_small L
  exact congrArg (fun t => ((BalancedTransformation.toNatTrans t.hom).app m).app n)
    ((cocontinuousPostcomp hB.isCocontinuousBilinear L).asEquivalence.counitIso.hom.naturality
      (F.map f))

variable [Preadditive Z] [Linear k Z]

/-- The extended family is cocontinuous and linear in the parameter if the family is so on every
pair of objects. -/
theorem isCocontinuousLinear_liftFamily_flip
    (val : M → N → Z ⥤ L) (hval : ∀ m n, IsCocontinuousLinear k (val m n))
    (e : ∀ z m n, ((hB.liftFamily F).obj z).obj ((B.toFunctor.obj m).obj n) ≅ (val m n).obj z)
    (he : ∀ {z z' : Z} (f : z ⟶ z') m n,
      ((hB.liftFamily F).map f).app _ ≫ (e z' m n).hom = (e z m n).hom ≫ (val m n).map f)
    (p : P) : IsCocontinuousLinear k ((hB.liftFamily F).flip.obj p) := by
  let S := hB.liftFamily F
  have hS := hB.isCocontinuousLinear_liftFamily_obj F
  let ev : ∀ m n, S.flip.obj ((B.toFunctor.obj m).obj n) ≅ val m n := fun m n =>
    NatIso.ofComponents (fun z => e z m n) (fun f => he f m n)
  have hpure : ∀ m n, IsCocontinuousLinear k (S.flip.obj ((B.toFunctor.obj m).obj n)) :=
    fun m n => by
      obtain ⟨_, _, _⟩ := hval m n
      exact ⟨Functor.additive_of_iso (ev m n).symm, Functor.linear_of_iso k (ev m n).symm,
        preservesColimits_of_natIso (ev m n).symm⟩
  have hadd : ∀ {z z' : Z} (f g : z ⟶ z'), S.map (f + g) = S.map f + S.map g := fun f g =>
    hB.natTrans_ext (hS _) (hS _) fun m n => by
      have := (hpure m n).additive
      exact (S.flip.obj ((B.toFunctor.obj m).obj n)).map_add
  have hsmul : ∀ {z z' : Z} (a : k) (f : z ⟶ z'), S.map (a • f) = a • S.map f := fun a f =>
    hB.natTrans_ext (hS _) (hS _) fun m n => by
      have := (hpure m n).additive
      have := (hpure m n).linear
      exact (S.flip.obj ((B.toFunctor.obj m).obj n)).map_smul a f
  refine ⟨⟨fun {_ _ f g} => congr_app (hadd f g) p⟩, ⟨fun f a => congr_app (hsmul a f) p⟩,
    ⟨fun {J _} => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩⟩
  have := hasColimitsOfSize_of_isLocallyPresentable L
  have : PreservesColimitsOfSize.{v, v} (K ⋙ S).flip :=
    preservesColimits_of_evaluation _ fun j =>
      (show PreservesColimitsOfSize.{v, v} ((K ⋙ S).obj j) from (hS _).preservesColimits)
  let G : P ⥤ L := (K ⋙ S).flip ⋙ colim
  have hι : ∀ {q q' : P} (u : q ⟶ q') (j : J),
      colimit.ι ((K ⋙ S).flip.obj q) j ≫ G.map u =
        (S.obj (K.obj j)).map u ≫ colimit.ι ((K ⋙ S).flip.obj q') j :=
    fun u j => ι_colimMap _ j
  have hG : IsCocontinuousLinear k G := by
    refine ⟨⟨fun {q q' f g} => colimit.hom_ext fun j => ?_⟩,
      ⟨fun {q q'} f r => colimit.hom_ext fun j => ?_⟩, inferInstanceAs
        (PreservesColimitsOfSize.{v, v} ((K ⋙ S).flip ⋙ colim))⟩
    · have := (hS (K.obj j)).additive
      rw [Preadditive.comp_add, hι, hι, hι, Functor.map_add, Preadditive.add_comp]
    · have := (hS (K.obj j)).additive
      have := (hS (K.obj j)).linear
      rw [Linear.comp_smul, hι, hι, Functor.map_smul, Linear.smul_comp]
  let ψ : G ⟶ S.obj c.pt :=
    { app := fun q => colimit.desc _ ((S.flip.obj q).mapCocone c)
      naturality := fun q q' u => colimit.hom_ext fun j => by
        rw [← Category.assoc, hι, Category.assoc]
        erw [colimit.ι_desc, colimit.ι_desc_assoc]
        exact ((S.map (c.ι.app j)).naturality u) }
  have hψ : ∀ m n, IsIso (ψ.app ((B.toFunctor.obj m).obj n)) := fun m n => by
    have := (hpure m n).preservesColimits
    exact ((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitOfPreserves (S.flip.obj ((B.toFunctor.obj m).obj n)) hc)).isIso_hom
  obtain ⟨α, hα⟩ := hB.exists_natIso hG (hS _) (fun m n => ψ.app _)
    (fun f n => ψ.naturality _) (fun m _ _ g => ψ.naturality _) (fun m a n => ψ.naturality _) hψ
  have : IsIso ψ := by
    rw [← hB.natTrans_ext hG (hS _) hα]
    infer_instance
  have : IsIso ((colimit.isColimit (K ⋙ S.flip.obj p)).desc ((S.flip.obj p).mapCocone c)) :=
    NatIso.isIso_app_of_isIso ψ p
  exact ⟨IsColimit.ofPointIso (t := (S.flip.obj p).mapCocone c)
    (colimit.isColimit (K ⋙ S.flip.obj p))⟩

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
