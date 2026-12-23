import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.UniversalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeTensorLift
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Balanced functors with a parameter

A family of balanced functors, right exact linear in a parameter on every pair of objects,
extends to a relative tensor product right exactly and linearly in the parameter as well.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {k : Type w} [CommRing k]

/-- The cokernel of a transformation of right exact linear functors is right exact linear. -/
theorem isRightExactLinear_cokernel {A : Type u₁} [Category.{v₁} A] [Abelian A] [Linear k A]
    {L : Type u₂} [Category.{v₂} L] [Abelian L] [Linear k L] {F G : A ⥤ L}
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) (α : F ⟶ G) :
    IsRightExactLinear k (cokernel α) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  have hepi : ∀ a, Epi ((cokernel.π α).app a) :=
    (NatTrans.epi_iff_epi_app (cokernel.π α)).1 inferInstance
  have hα : ∀ a, α.app a ≫ (cokernel.π α).app a = 0 := fun a => by
    rw [← NatTrans.comp_app, cokernel.condition]; rfl
  have : (cokernel α).Additive := ⟨fun {a b f g} => by
    rw [← cancel_epi ((cokernel.π α).app a)]
    simp [← NatTrans.naturality]⟩
  have : (cokernel α).Linear k := ⟨fun {a b} f r => by
    rw [← cancel_epi ((cokernel.π α).app a)]
    simp [← NatTrans.naturality]⟩
  refine ⟨inferInstance, inferInstance,
    ((cokernel α).preservesFiniteColimits_tfae.out 2 3).1 ?_⟩
  intro a b u
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel u) ?_
  apply (CokernelCofork.isColimitMapCoconeEquiv _ (cokernel α)).2
  have : Epi ((cokernel α).map (cokernel.π u)) := by
    have : Epi ((cokernel.π α).app b ≫ (cokernel α).map (cokernel.π u)) := by
      rw [← NatTrans.naturality]
      infer_instance
    exact epi_of_epi ((cokernel.π α).app b) _
  have hT : IsColimit ((CokernelCofork.ofπ _ (cokernel.condition u)).map G) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel u) G
  have hS : IsColimit ((CokernelCofork.ofπ _ (cokernel.condition α)).map
      ((evaluation A L).obj (cokernel u))) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel α) ((evaluation A L).obj (cokernel u))
  refine CokernelCofork.IsColimit.ofπ' ((cokernel α).map (cokernel.π u))
    (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])
    (fun {z} h hh => ?_) (hp := this)
  have h₁ : G.map u ≫ (cokernel.π α).app b ≫ h = 0 := by
    rw [← Category.assoc, NatTrans.naturality, Category.assoc, hh, comp_zero]
  obtain ⟨l, hl⟩ : { l : G.obj (cokernel u) ⟶ z //
      G.map (cokernel.π u) ≫ l = (cokernel.π α).app b ≫ h } :=
    CokernelCofork.IsColimit.desc' hT _ h₁
  have h₂ : α.app (cokernel u) ≫ l = 0 := by
    rw [← cancel_epi (F.map (cokernel.π u)), comp_zero, ← Category.assoc, α.naturality,
      Category.assoc, hl, reassoc_of% (hα b), zero_comp]
  obtain ⟨l', hl'⟩ : { l' : (cokernel α).obj (cokernel u) ⟶ z //
      (cokernel.π α).app (cokernel u) ≫ l' = l } :=
    CokernelCofork.IsColimit.desc' hS l h₂
  exact ⟨l', by
    rw [← cancel_epi ((cokernel.π α).app b), ← reassoc_of% ((cokernel.π α).naturality), hl', hl]⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
  {R : Type u₄} [Category.{v₄} R] [Abelian R] [Linear k R]
  {B : BalancedFunctor k C M N P} (hB : B.IsRelativeTensor)
  (F : R ⥤ BalancedFunctor k C M N L)

/-- The extensions of a family of balanced functors, functorially in the parameter. -/
noncomputable def BalancedFunctor.IsRelativeTensor.liftFamily : R ⥤ P ⥤ L :=
  letI := hB.postcomp_isEquivalence L
  F ⋙ (B.postcomp L).asEquivalence.inverse ⋙ (rightExactLinearFunctors k).ι

/-- The value of the extension of a family on a product of objects. -/
noncomputable def BalancedFunctor.IsRelativeTensor.liftFamilyIso (r : R) (m : M) (n : N) :
    ((hB.liftFamily F).obj r).obj ((B.toFunctor.obj m).obj n) ≅
      ((F.obj r).toFunctor.obj m).obj n :=
  letI := hB.postcomp_isEquivalence L
  { hom := ((BalancedTransformation.toNatTrans
      ((B.postcomp L).asEquivalence.counitIso.hom.app (F.obj r))).app m).app n
    inv := ((BalancedTransformation.toNatTrans
      ((B.postcomp L).asEquivalence.counitIso.inv.app (F.obj r))).app m).app n
    hom_inv_id := congrArg (fun t => ((BalancedTransformation.toNatTrans t).app m).app n)
      ((B.postcomp L).asEquivalence.counitIso.hom_inv_id_app (F.obj r))
    inv_hom_id := congrArg (fun t => ((BalancedTransformation.toNatTrans t).app m).app n)
      ((B.postcomp L).asEquivalence.counitIso.inv_hom_id_app (F.obj r)) }

namespace BalancedFunctor.IsRelativeTensor

omit [Abelian R] [Linear k R] in
theorem isRightExactLinear_liftFamily_obj (r : R) :
    IsRightExactLinear k ((hB.liftFamily F).obj r) :=
  let := hB.postcomp_isEquivalence L
  ((B.postcomp L).asEquivalence.inverse.obj (F.obj r)).property

omit [Abelian R] [Linear k R] in
@[reassoc]
theorem liftFamilyIso_naturality_left (r : R) {m m' : M} (f : m ⟶ m') (n : N) :
    ((hB.liftFamily F).obj r).map ((B.toFunctor.map f).app n) ≫
        (hB.liftFamilyIso F r m' n).hom =
      (hB.liftFamilyIso F r m n).hom ≫ ((F.obj r).toFunctor.map f).app n := by
  let := hB.postcomp_isEquivalence L
  exact congr_app ((BalancedTransformation.toNatTrans
    ((B.postcomp L).asEquivalence.counitIso.hom.app (F.obj r))).naturality f) n

omit [Abelian R] [Linear k R] in
@[reassoc]
theorem liftFamilyIso_naturality_right (r : R) (m : M) {n n' : N} (g : n ⟶ n') :
    ((hB.liftFamily F).obj r).map ((B.toFunctor.obj m).map g) ≫
        (hB.liftFamilyIso F r m n').hom =
      (hB.liftFamilyIso F r m n).hom ≫ ((F.obj r).toFunctor.obj m).map g := by
  let := hB.postcomp_isEquivalence L
  exact ((BalancedTransformation.toNatTrans
    ((B.postcomp L).asEquivalence.counitIso.hom.app (F.obj r))).app m).naturality g

omit [Abelian R] [Linear k R] in
@[reassoc]
theorem liftFamilyIso_balance (r : R) (m : M) (c : C) (n : N) :
    ((hB.liftFamily F).obj r).map (B.balance m c n).hom ≫
        (hB.liftFamilyIso F r m (c ⊙ₗ n)).hom =
      (hB.liftFamilyIso F r (m ⊙ᵣ c) n).hom ≫ ((F.obj r).balance m c n).hom := by
  let := hB.postcomp_isEquivalence L
  exact BalancedTransformation.comm
    ((B.postcomp L).asEquivalence.counitIso.hom.app (F.obj r)) m c n

omit [Abelian R] [Linear k R] in
@[reassoc]
theorem liftFamilyIso_naturality_param {r r' : R} (f : r ⟶ r') (m : M) (n : N) :
    ((hB.liftFamily F).map f).app ((B.toFunctor.obj m).obj n) ≫
        (hB.liftFamilyIso F r' m n).hom =
      (hB.liftFamilyIso F r m n).hom ≫
        ((BalancedTransformation.toNatTrans (F.map f)).app m).app n := by
  let := hB.postcomp_isEquivalence L
  exact congrArg (fun t => ((BalancedTransformation.toNatTrans t).app m).app n)
    ((B.postcomp L).asEquivalence.counitIso.hom.naturality (F.map f))

/-- The extension of a family is right exact linear in the parameter if the family is so on
every pair of objects. -/
theorem isRightExactLinear_liftFamily_flip
    (val : ∀ (_ : M) (_ : N), R ⥤ L) (hval : ∀ m n, IsRightExactLinear k (val m n))
    (e : ∀ r m n, ((hB.liftFamily F).obj r).obj ((B.toFunctor.obj m).obj n) ≅ (val m n).obj r)
    (he : ∀ {r r' : R} (f : r ⟶ r') m n,
      ((hB.liftFamily F).map f).app _ ≫ (e r' m n).hom = (e r m n).hom ≫ (val m n).map f)
    (p : P) : IsRightExactLinear k ((hB.liftFamily F).flip.obj p) := by
  let S := hB.liftFamily F
  have hS := hB.isRightExactLinear_liftFamily_obj F
  let ev : ∀ m n, S.flip.obj ((B.toFunctor.obj m).obj n) ≅ val m n := fun m n =>
    NatIso.ofComponents (fun r => e r m n) (fun f => he f m n)
  have hpure : ∀ m n, IsRightExactLinear k (S.flip.obj ((B.toFunctor.obj m).obj n)) :=
    fun m n => by
      obtain ⟨_, _, _⟩ := hval m n
      refine ⟨Functor.additive_of_iso (ev m n).symm,
        Functor.linear_of_iso k (ev m n).symm, preservesFiniteColimits_of_natIso (ev m n).symm⟩
  have hadd : ∀ {r r' : R} (f g : r ⟶ r'), S.map (f + g) = S.map f + S.map g := fun f g =>
    hB.natTrans_ext (hS _) (hS _) fun m n => by
      have := (hpure m n).additive
      exact (S.flip.obj ((B.toFunctor.obj m).obj n)).map_add
  have hsmul : ∀ {r r' : R} (a : k) (f : r ⟶ r'), S.map (a • f) = a • S.map f := fun a f =>
    hB.natTrans_ext (hS _) (hS _) fun m n => by
      have := (hpure m n).additive
      have := (hpure m n).linear
      exact (S.flip.obj ((B.toFunctor.obj m).obj n)).map_smul a f
  have : (S.flip.obj p).Additive := ⟨fun {_ _ f g} => congr_app (hadd f g) p⟩
  have : (S.flip.obj p).Linear k := ⟨fun f a => congr_app (hsmul a f) p⟩
  refine ⟨inferInstance, inferInstance,
    ((S.flip.obj p).preservesFiniteColimits_tfae.out 2 3).1 ?_⟩
  intro r r' f
  -- compare the cokernel of the extensions with the extension at the cokernel
  have w : S.map f ≫ S.map (cokernel.π f) = 0 := by
    refine hB.natTrans_ext (hS _) (hS _) fun m n => ?_
    have := (hpure m n).additive
    change ((S.flip.obj ((B.toFunctor.obj m).obj n)).map f) ≫ (S.flip.obj _).map _ = 0
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  let ψ : cokernel (S.map f) ⟶ S.obj (cokernel f) := cokernel.desc _ _ w
  have hK := isRightExactLinear_cokernel (hS r) (hS r') (S.map f)
  have hψ : ∀ m n, IsIso (ψ.app ((B.toFunctor.obj m).obj n)) := fun m n => by
    obtain ⟨_, _, _⟩ := hpure m n
    let x := (B.toFunctor.obj m).obj n
    have h₁ : IsColimit ((CokernelCofork.ofπ _ (cokernel.condition (S.map f))).map
        ((evaluation P L).obj x)) :=
      CokernelCofork.mapIsColimit _ (cokernelIsCokernel (S.map f)) ((evaluation P L).obj x)
    have h₂ : IsColimit ((CokernelCofork.ofπ _ (cokernel.condition f)).map (S.flip.obj x)) :=
      CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) (S.flip.obj x)
    have : ψ.app x = (h₁.coconePointUniqueUpToIso h₂).hom := by
      refine Cofork.IsColimit.hom_ext h₁ ?_
      change (cokernel.π (S.map f)).app x ≫ ψ.app x = (cokernel.π (S.map f)).app x ≫ _
      rw [← NatTrans.comp_app, cokernel.π_desc]
      exact (h₁.comp_coconePointUniqueUpToIso_hom h₂ WalkingParallelPair.one).symm
    rw [this]
    exact Iso.isIso_hom _
  obtain ⟨α, hα⟩ := hB.exists_natIso hK (hS _) (fun m n => ψ.app _)
    (fun f n => ψ.naturality _) (fun m _ _ g => ψ.naturality _)
    (fun m c n => ψ.naturality _) hψ
  have : IsIso ψ := by
    rw [← hB.natTrans_ext hK (hS _) hα]
    infer_instance
  have hψp : IsIso (ψ.app p) := NatIso.isIso_app_of_isIso ψ p
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f) ?_
  apply (CokernelCofork.isColimitMapCoconeEquiv _ (S.flip.obj p)).2
  refine IsColimit.ofIsoColimit (CokernelCofork.mapIsColimit _ (cokernelIsCokernel (S.map f))
    ((evaluation P L).obj p)) (Cofork.ext (@asIso _ _ _ _ (ψ.app p) hψp) ?_)
  change (cokernel.π (S.map f)).app p ≫ ψ.app p = (S.map (cokernel.π f)).app p
  rw [← NatTrans.comp_app, cokernel.π_desc]

end BalancedFunctor.IsRelativeTensor

end Canon
