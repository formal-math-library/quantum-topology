import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.HomFunctor
import Mathlib.CategoryTheory.Sites.Continuous

/-!
# The complex of the sheaves of maps and inverse images

A functor `u` between sites takes maps between the restrictions of complexes to `u X` to maps
between the restrictions of the inverse images to `X`.

## Main definitions

* `WebsterWilliamson.inverseImageHom J T R u`: the map from the inverse image of the complex
  `Hom(K, L)` to the complex `Hom` of the inverse images. It is an isomorphism, if `u` identifies
  the objects over `X` with those over `u X`.
-/

open CategoryTheory Opposite CochainComplex.HomComplex

noncomputable section

namespace WebsterWilliamson

/-- A linear map between the small copies of two modules. -/
def shrinkMap {R : Type} [CommRing R] {M N : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Small.{0} M] [Small.{0} N] (φ : M →ₗ[R] N) :
    ModuleCat.of R (Shrink.{0} M) ⟶ ModuleCat.of R (Shrink.{0} N) :=
  ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ φ ∘ₗ
    (Shrink.linearEquiv R _).toLinearMap)

theorem shrinkMap_comp_eq {R : Type} [CommRing R] {M N P Q : Type 1} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Small.{0} M] [Small.{0} N] [Small.{0} P] [Small.{0} Q] {a : M →ₗ[R] N} {b : N →ₗ[R] Q}
    {c : M →ₗ[R] P} {d : P →ₗ[R] Q} (h : ∀ x, b (a x) = d (c x)) :
    shrinkMap a ≫ shrinkMap b = shrinkMap c ≫ shrinkMap d := by
  ext z
  simp [shrinkMap, h]

theorem isIso_shrinkMap {R : Type} [CommRing R] {M N : Type 1} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Small.{0} M] [Small.{0} N] {φ : M →ₗ[R] N}
    (h : Function.Bijective φ) : IsIso (shrinkMap φ) :=
  (ConcreteCategory.isIso_iff_bijective _).2 ((Shrink.linearEquiv R N).symm.bijective.comp
    (h.comp (Shrink.linearEquiv R M).bijective))

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (T : GrothendieckTopology D) (R : Type) [CommRing R] (u : C ⥤ D) [u.IsContinuous J T]

variable {J R} in
/-- A map of complexes of sheaves is an isomorphism, if it is one on sections. -/
theorem isIso_of_isIso_sections {K L : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} {f : K ⟶ L}
    (h : ∀ n X, IsIso ((f.f n).hom.app X)) : IsIso f := by
  have h' (n) : IsIso (f.f n) := by
    have : IsIso ((sheafToPresheaf _ _).map (f.f n)) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (h n)
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  exact HomologicalComplex.Hom.isIso_of_components _

instance additive_inverseImage :
    (u.sheafPushforwardContinuous (ModuleCat.{0} R) J T).Additive where

/-- The inverse image of complexes of sheaves. -/
abbrev inverseImageComplex : CochainComplex (Sheaf T (ModuleCat.{0} R)) ℤ ⥤
    CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ :=
  (u.sheafPushforwardContinuous _ J T).mapHomologicalComplex _

variable {J T R} {K K' L L' : CochainComplex (Sheaf T (ModuleCat.{0} R)) ℤ} {X Y : C} {n m : ℤ}

/-- The inverse image of cochains. -/
def pullCochain (X : C) :
    Cochain (restrictedComplex K (u.obj X)) (restrictedComplex L (u.obj X)) n →ₗ[R]
      Cochain (restrictedComplex ((inverseImageComplex J T R u).obj K) X)
        (restrictedComplex ((inverseImageComplex J T R u).obj L) X) n where
  toFun z t := Functor.whiskerLeft (Over.post u).op (z t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullCochain_δ
    (z : Cochain (restrictedComplex K (u.obj X)) (restrictedComplex L (u.obj X)) n) :
    pullCochain (J := J) u X (δ n m z) = δ n m (pullCochain u X z) := by
  by_cases h : n + 1 = m
  · ext p q hpq : 1
    rw [δ_v n m h _ p q hpq _ _ rfl rfl]
    exact congrArg (Functor.whiskerLeft (Over.post u).op) (δ_v n m h z p q hpq _ _ rfl rfl)
  · rw [δ_shape n m h, δ_shape n m h, map_zero]

theorem restrictCochain_pullCochain (f : X ⟶ Y)
    (z : Cochain (restrictedComplex K (u.obj Y)) (restrictedComplex L (u.obj Y)) n) :
    restrictCochain f (pullCochain (J := J) u Y z) =
      pullCochain u X (restrictCochain (u.map f) z) :=
  funext fun t ↦ NatTrans.ext (funext fun W ↦ ModuleCat.hom_ext
    (congrArg (restrictedApp (K := (K.X t.p).obj) (L := (L.X t.q).obj) (z t))
      (u.map_comp W.unop.hom f)))

theorem cochainMap_pullCochain (f : K' ⟶ K) (g : L ⟶ L')
    (z : Cochain (restrictedComplex K (u.obj X)) (restrictedComplex L (u.obj X)) n) :
    cochainMap R (restrictedMap ((inverseImageComplex J T R u).map f) X)
        (restrictedMap ((inverseImageComplex J T R u).map g) X) n (pullCochain u X z) =
      pullCochain u X
        (cochainMap R (restrictedMap f (u.obj X)) (restrictedMap g (u.obj X)) n z) := by
  ext p q h : 1
  refine (cochainMap_v R _ _ _ p q h).trans (Eq.trans ?_
    (congrArg (Functor.whiskerLeft (Over.post u).op) (cochainMap_v R (restrictedMap f (u.obj X))
      (restrictedMap g (u.obj X)) z p q h).symm))
  rfl

section

variable [∀ X, (Over.post (X := X) u).IsEquivalence]

/-- Let the objects over `X` and over `u X` be the same. Then the maps are the same. -/
theorem bijective_pullCochain (X : C) :
    Function.Bijective (pullCochain (J := J) (K := K) (L := L) (n := n) u X) := by
  have h (t : Triplet n) := (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ (ModuleCat.{0} R)).obj (Over.post (X := X) u).op)).map_bijective
      ((restrictedComplex K (u.obj X)).X t.p) ((restrictedComplex L (u.obj X)).X t.q)
  exact Function.Bijective.piMap h

end

variable [EssentiallySmall.{0} C] [EssentiallySmall.{0} D]

variable (J T R) in
/-- The map from the inverse image of the complex `Hom(K, L)` to the complex `Hom` of the inverse
images. -/
def inverseImageHom : homFunctor T R ⋙ inverseImageComplex J T R u ⟶
    (inverseImageComplex J T R u).op.prod (inverseImageComplex J T R u) ⋙ homFunctor J R where
  app P :=
    { f n := ⟨{
        app X := shrinkMap (pullCochain u X.unop)
        naturality X Y f :=
          shrinkMap_comp_eq fun z ↦ (restrictCochain_pullCochain u f.unop z).symm }⟩
      comm' n m _ := Sheaf.hom_ext (NatTrans.ext (funext fun X ↦
        shrinkMap_comp_eq fun z ↦ (pullCochain_δ u z).symm)) }
  naturality P Q f := by
    ext n : 1
    refine Sheaf.hom_ext (NatTrans.ext (funext fun X ↦ ?_))
    exact shrinkMap_comp_eq fun z ↦ (cochainMap_pullCochain u f.1.unop f.2 z).symm

instance [∀ X, (Over.post (X := X) u).IsEquivalence] : IsIso (inverseImageHom J T R u) := by
  have h (P) : IsIso ((inverseImageHom J T R u).app P) :=
    isIso_of_isIso_sections fun n X ↦ isIso_shrinkMap (bijective_pullCochain u X.unop)
  exact NatIso.isIso_of_isIso_app _

end WebsterWilliamson
