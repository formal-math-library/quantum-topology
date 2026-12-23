import Canon.Lemmas.Links3.Proofs.TensorMorita.RelativeTensor
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct

/-!
# Balanced pairs in the relative Deligne tensor product

Let `M` and `N` be finite module categories over a finite rigid category `C`. The linear category of
balanced pairs, with the pairing of `M` and `N` into it, is a concrete piece of the relative Deligne
tensor product `M ⊠_C N`: the universal balanced functor factors through the pairing, and the
morphisms of balanced pairs out of a pair of projective objects are the morphisms between the
products of the objects.

## Main results

* `Published3.Links.BalancedPair.extend_map_bijective`: the morphisms of balanced pairs are those of
  the relative Deligne tensor product.
* `Published3.Links.BalancedPair.exists_pairing_comp_eq`: the pairing and the universal balanced
  functor.
* `Published3.Links.BalancedPair.eq_pair_iff`: pairs of morphisms.
-/

open CategoryTheory MonoidalCategory
open Canon.BalancedPair

universe w

namespace Published3.Links.BalancedPair

variable {k : Type w} [Field k]
  {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [Canon.IsFiniteCategory k C]
  {M : Type (w + 1)} [Category.{w} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (w + 1)} [Category.{w} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

section Modules

variable [Canon.IsLocallyFinite k M] [Canon.IsLocallyFinite k N]
  (x : Canon.BalancedPair k C M N) [Projective x.fst]
  {y z : Canon.BalancedPair k C M N}

/-- If `y` is a retract of a sum of copies of `x`, then the morphisms from `y` are the maps between
the modules of morphisms out of `x`. -/
theorem toModules_map_bijective
    (hy : ∃ (n : ℕ) (p : Fin n → (y ⟶ x)) (s : Fin n → (x ⟶ y)), ∑ i, p i ≫ s i = 𝟙 y) :
    Function.Bijective ((toModules x).map : (y ⟶ z) → _) := by
  obtain ⟨n, p, s, h⟩ := hy
  refine ⟨fun a b hab => ?_, fun φ => ?_⟩
  · have key (q : x ⟶ y) : q ≫ a = q ≫ b := by
      have hq : HomModule.toHom (HomModule.map a (HomModule.toHom.symm q)) =
          HomModule.toHom (HomModule.map b (HomModule.toHom.symm q)) :=
        congrArg (fun r => HomModule.toHom (r.hom.hom (HomModule.toHom.symm q))) hab
      rwa [HomModule.toHom_map, HomModule.toHom_map, LinearEquiv.apply_symm_apply] at hq
    calc a = ∑ i, p i ≫ s i ≫ a := by
          simp only [← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]
      _ = ∑ i, p i ≫ s i ≫ b := by simp only [key]
      _ = b := by
          simp only [← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]
  · let φ' : HomModule x y →ₗ[EndAlgebra x] HomModule x z := φ.hom.hom
    refine ⟨∑ i, p i ≫ HomModule.toHom (φ' (HomModule.toHom.symm (s i))),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun q : HomModule x y =>
        HomModule.toHom.injective ?_))⟩
    have hq : q = ∑ i, ofEnd x (HomModule.toHom q ≫ p i) •
        (HomModule.toHom.symm (s i) : HomModule x y) := HomModule.toHom.injective (by
      simp only [map_sum, HomModule.toHom_smul, toEnd_ofEnd, LinearEquiv.apply_symm_apply,
        Category.assoc, ← Preadditive.comp_sum, h, Category.comp_id])
    change HomModule.toHom (HomModule.map _ q) = HomModule.toHom (φ' q)
    rw [HomModule.toHom_map, Preadditive.comp_sum]
    conv_rhs => rw [hq]
    simp only [map_sum, map_smul, HomModule.toHom_smul, toEnd_ofEnd, Category.assoc]

end Modules

section Product

variable [RigidCategory C] [Canon.IsFiniteCategory k M] [Canon.IsFiniteCategory k N]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P]
  {B : TensorCat.BalancedFunctor k C M N P}

/-- Morphisms of balanced pairs out of a pair of projective objects are the morphisms between the
products of the objects in the relative Deligne tensor product. -/
theorem extend_map_bijective (hB : TensorCat.IsRelativeDeligneTensorProduct k B)
    (y z : Canon.BalancedPair k C M N) [Projective y.fst] [Projective y.snd] :
    Function.Bijective ((extend B.toOther).map : (y ⟶ z) → _) := by
  obtain ⟨U, hU, hU'⟩ := Canon.exists_projective_generator k M
  obtain ⟨V, hV, hV'⟩ := Canon.exists_projective_generator k N
  let x : Canon.BalancedPair k C M N := ⟨U, V⟩
  have : Projective x.fst := hU
  have : Projective x.snd := hV
  have h := (isRelativeTensor_iff.{w, w, w + 1} (toModulesBalanced x)).1
    (isRelativeTensor_toModulesBalanced x hU' hV')
  obtain ⟨e, he, ⟨φ⟩⟩ := TensorCat.IsRelativeDeligneProduct.exists_equivalence
    ⟨h.1, h.2⟩ (⟨hB.1, hB.2⟩ : TensorCat.IsRelativeDeligneProduct k B)
  have := he.1
  have := he.2.1
  let S : Canon.BalancedPair k C M N ⥤ P := toModules x ⋙ e.functor
  let T : Canon.BalancedPair k C M N ⥤ P := extend B.toOther
  let t (y : Canon.BalancedPair k C M N) : S.obj y ≅ T.obj y :=
    ((TensorCat.BalancedFunctor.functorIso φ).app y.fst).app y.snd
  have nat {y z : Canon.BalancedPair k C M N} (a : y ⟶ z) :
      S.map a ≫ (t z).hom = (t y).hom ≫ T.map a := by
    refine natural_of_balance S T (fun y => (t y).hom) (fun {y z} f g => ?_) (fun m c n => ?_) a
    · have hS : S.map (pair f g : y ⟶ z) = S.map (pair f (𝟙 y.snd) : y ⟶ ⟨z.fst, y.snd⟩) ≫
          S.map (pair (𝟙 z.fst) g : (⟨z.fst, y.snd⟩ : Canon.BalancedPair k C M N) ⟶ z) := by
        rw [← S.map_comp, pair_comp_pair, Category.comp_id, Category.id_comp]
      have hT : T.map (pair f g : y ⟶ z) =
          (B.functor.map f).app y.snd ≫ (B.functor.obj z.fst).map g :=
        extendMap_pair B.toOther f g
      have h₁ : S.map (pair (𝟙 z.fst) g : (⟨z.fst, y.snd⟩ : Canon.BalancedPair k C M N) ⟶ z) ≫
          (t z).hom = (t ⟨z.fst, y.snd⟩).hom ≫ (B.functor.obj z.fst).map g :=
        (φ.hom.natTrans.app z.fst).naturality g
      have h₂ : S.map (pair f (𝟙 y.snd) : y ⟶ ⟨z.fst, y.snd⟩) ≫ (t ⟨z.fst, y.snd⟩).hom =
          (t y).hom ≫ (B.functor.map f).app y.snd :=
        congr_app (φ.hom.natTrans.naturality f) y.snd
      rw [hS, hT, Category.assoc, h₁]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (B.functor.obj z.fst).map g) h₂).trans (Category.assoc _ _ _))
    · have hT : T.map (balanceHom k m c n) = (B.balancing m c n).hom :=
        (extendMap_homMk B.toOther c _ _).trans (by simp)
      rw [hT]
      exact φ.hom.comm m c n
  have hT : (T.map : (y ⟶ z) → _) = (t y).homCongr (t z) ∘ S.map := funext fun a => by
    rw [Function.comp_apply, Iso.homCongr_apply, nat, Iso.inv_hom_id_assoc]
  obtain ⟨n, p, f, g, hy⟩ := exists_retract x hU' hV' y
  have he : Function.Bijective
      (e.functor.map : ((toModules x).obj y ⟶ (toModules x).obj z) → _) :=
    ⟨e.functor.map_injective, e.functor.map_surjective⟩
  have hS : Function.Bijective (S.map : (y ⟶ z) → _) :=
    he.comp (toModules_map_bijective x ⟨n, p, fun i => pair (f i) (g i), hy⟩)
  exact hT ▸ (Equiv.bijective _).comp hS

/-- The universal balanced functor into a relative Deligne tensor product is the pairing into
balanced pairs followed by a linear functor, which is bijective on the morphisms out of a pair of
projective objects. -/
theorem exists_pairing_comp_eq (hB : TensorCat.IsRelativeDeligneTensorProduct k B) :
    ∃ F : Canon.BalancedPair k C M N ⥤ P, F.Additive ∧ F.Linear k ∧
      pairing k C M N ⋙ (Functor.whiskeringRight N _ P).obj F = B.functor ∧
        ∀ y z : Canon.BalancedPair k C M N, Projective y.fst → Projective y.snd →
          Function.Bijective (F.map : (y ⟶ z) → _) := by
  refine ⟨extend B.toOther, inferInstance, inferInstance, ?_,
    fun y z _ _ => extend_map_bijective hB y z⟩
  refine CategoryTheory.Functor.ext (fun m => CategoryTheory.Functor.ext (fun n => rfl)
    fun n n' g => ?_) fun m m' f => NatTrans.ext (funext fun n => ?_)
  · exact (extendMap_pair (x := ⟨m, n⟩) (y := ⟨m, n'⟩) B.toOther (𝟙 m) g).trans
      ((congrArg (· ≫ _) (congr_app (B.functor.map_id m) n)).trans
        (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
  · simp only [NatTrans.comp_app, eqToHom_app]
    exact (extendMap_pair (x := ⟨m, n⟩) (y := ⟨m', n⟩) B.toOther f (𝟙 n)).trans
      ((congrArg (_ ≫ ·) ((B.functor.obj m').map_id n)).trans (Category.id_comp _).symm)

/-- In a relative Deligne tensor product, the pair of two morphisms out of projective objects is the
morphism of balanced pairs that goes to the product of the two morphisms. -/
theorem eq_pair_iff (hB : TensorCat.IsRelativeDeligneTensorProduct k B)
    {y z : Canon.BalancedPair k C M N} [Projective y.fst] [Projective y.snd]
    (f : y.fst ⟶ z.fst) (g : y.snd ⟶ z.snd) (a : y ⟶ z) :
    a = pair f g ↔ (extend B.toOther).map a =
      (B.functor.map f).app y.snd ≫ (B.functor.obj z.fst).map g :=
  ((extend_map_bijective hB y z).1.eq_iff' (extendMap_pair B.toOther f g)).symm

end Product

end Published3.Links.BalancedPair
