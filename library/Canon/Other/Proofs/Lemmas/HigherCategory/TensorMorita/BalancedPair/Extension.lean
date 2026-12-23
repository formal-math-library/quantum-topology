import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeTensorLift

/-!
# Extension along the universal balanced functor

Transformations between right exact linear functors out of the relative tensor product are the
transformations between their restrictions to balanced pairs, and a linear functor on balanced
pairs that is right exact in each half extends to the relative tensor product.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.2.17.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped ModuleCat

namespace Canon

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace BalancedPair

section Natural

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]
  {S T : BalancedPair k C M N ⥤ L} [S.Additive] [T.Additive] [S.Linear k] [T.Linear k]

/-- A transformation of the restricted bifunctors that commutes with balancings is natural on
balanced pairs. -/
theorem natural_of_bifunctor
    (η : pairing k C M N ⋙ (Functor.whiskeringRight N _ _).obj S ⟶
      pairing k C M N ⋙ (Functor.whiskeringRight N _ _).obj T)
    (hbal : ∀ m c n, S.map (balanceHom k m c n) ≫ (η.app m).app (c ⊙ₗ n) =
      (η.app (m ⊙ᵣ c)).app n ≫ T.map (balanceHom k m c n))
    {y z : BalancedPair k C M N} (a : y ⟶ z) :
    S.map a ≫ (η.app z.fst).app z.snd = (η.app y.fst).app y.snd ≫ T.map a := by
  refine natural_of_balance S T (fun y ↦ (η.app y.fst).app y.snd) (fun {y z} f g ↦ ?_) hbal a
  have e : (pair f g : y ⟶ z) = (pair f (𝟙 y.snd) : y ⟶ ⟨z.fst, y.snd⟩) ≫
      (pair (𝟙 z.fst) g : (⟨z.fst, y.snd⟩ : BalancedPair k C M N) ⟶ z) := by
    rw [pair_comp_pair, Category.comp_id, Category.id_comp]
  rw [e, S.map_comp, T.map_comp]
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) ((η.app z.fst).naturality g)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (congr_app (η.naturality f) y.snd)).trans (Category.assoc _ _ _)))

end Natural

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [IsFiniteCategory k C] [RigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  [IsLocallyFinite k M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  (x : BalancedPair k C M N) [Projective x.fst] [Projective x.snd]
  (hU : ∀ m : M, ∃ (n : ℕ) (s : Fin n → (x.fst ⟶ m)), ∀ {Z : M} (f g : m ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)
  (hV : ∀ y : N, ∃ (n : ℕ) (s : Fin n → (x.snd ⟶ y)), ∀ {Z : N} (f g : y ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)

include hU hV in
/-- Transformations between right exact linear functors out of modules over the endomorphisms of
a pair are the transformations between their restrictions to balanced pairs. -/
theorem bijective_whiskerLeft_toModules {L : Type u₄} [Category.{v₄} L] [Abelian L] [Linear k L]
    {G G' : FGModuleCat.{w} (EndAlgebra x) ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') :
    Function.Bijective fun η : G ⟶ G' ↦ Functor.whiskerLeft (toModules x) η := by
  obtain ⟨_, _, _⟩ := hG
  obtain ⟨_, _, _⟩ := hG'
  have hgen := generator_jointly_epi x
  refine ⟨fun η θ h ↦ natTrans_ext_of_generator hgen (congr_app h x), fun t ↦ ?_⟩
  obtain ⟨η, hη⟩ := exists_natTrans_of_projective_generator (S := G) (T := G') hgen
    (t.app x) fun r ↦ by
      rw [← toModules_map_toHom x r]
      exact t.naturality _
  refine ⟨η, NatTrans.ext (funext fun y ↦ ?_)⟩
  let B := (toModulesBalanced x).postcompObj
    (⟨G, ⟨‹_›, ‹_›, ‹_›⟩⟩ : RightExactLinearFunctor k _ L)
  let W {S S' : BalancedPair k C M N ⥤ L} (s : S ⟶ S') :=
    Functor.whiskerLeft (pairing k C M N) ((Functor.whiskeringRight N _ _).map s)
  have h : W (Functor.whiskerLeft (toModules x) η) = W t :=
    bifunctor_natTrans_ext B.rightExactLinear_left B.rightExactLinear_right hU hV hη
  exact congr_app (congr_app h y.fst) y.snd

include hU hV in
/-- A linear functor on balanced pairs that is right exact in each half extends to a right exact
linear functor out of modules over the endomorphisms of a pair of generators. -/
theorem exists_toModules_comp_iso {L : Type (w + 1)} [Category.{w} L] [Abelian L] [Linear k L]
    (F : BalancedPair k C M N ⥤ L) [F.Additive] [F.Linear k]
    (h₁ : ∀ m, IsRightExactLinear k ((pairing k C M N).obj m ⋙ F))
    (h₂ : ∀ n, IsRightExactLinear k ((pairing k C M N).flip.obj n ⋙ F)) :
    ∃ G : FGModuleCat.{w} (EndAlgebra x) ⥤ L, IsRightExactLinear k G ∧
      Nonempty (toModules x ⋙ G ≅ F) := by
  have := (isRelativeTensor_toModulesBalanced x hU hV).postcomp_isEquivalence L
  let Φ := ((toModulesBalanced x).postcomp L)
  let B := toBalanced F h₁ h₂
  let G := Φ.objPreimage B
  let e : Φ.obj G ≅ B := Φ.objObjPreimageIso B
  obtain ⟨_, _, _⟩ := G.property
  refine ⟨G.obj, G.property, ⟨NatIso.ofComponents (fun y ↦
    { hom := (e.hom.toNatTrans.app y.fst).app y.snd
      inv := (e.inv.toNatTrans.app y.fst).app y.snd
      hom_inv_id := congr_app (congr_app
        (congrArg BalancedTransformation.toNatTrans e.hom_inv_id) y.fst) y.snd
      inv_hom_id := congr_app (congr_app
        (congrArg BalancedTransformation.toNatTrans e.inv_hom_id) y.fst) y.snd }) ?_⟩⟩
  intro y z a
  exact natural_of_bifunctor (S := toModules x ⋙ G.obj) (T := F) e.hom.toNatTrans
    (fun m c n ↦ e.hom.comm m c n) a

end BalancedPair

end Canon
