import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorModules
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSection

/-!
# The tensor product over the functions as a functor of two modules

On a smooth scheme over a field of characteristic zero the tensor product over the functions of
two D-modules is, on stalks, their tensor product over the local rings. So it is additive in each
factor, takes short exact sequences that split on stalks to short exact sequences, and is exact
in one factor when the other has flat stalks.

## Main definitions

* `LanglandsSatake.tensorFunctor`: `(M, N) ↦ M ⊗_O N`, the curried `tensorModules`.
* `LanglandsSatake.tensorStalkEquiv`: its stalks.

## Main results

* `LanglandsSatake.tensorStalkEquiv_map`: naturality.
* `LanglandsSatake.shortExact_map_tensorFunctor`: sequences split on stalks.
* `LanglandsSatake.exact_tensorFunctor_flip`: exactness.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands LanglandsStatement SheafOfModules

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tensor product over the functions as a functor of two modules. -/
abbrev tensorFunctor : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) :=
  Functor.curry.obj (tensorModules X)

variable {X} [CharZero k] [Smooth X.hom]

/-- The stalks of the tensor product are the tensor products of the stalks. -/
def tensorStalkEquiv (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) :
    StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x ≃+
      ↑((stalkAb (differentialOperatorSheaf X) x).obj (((tensorFunctor X).obj M).obj N)) :=
  AddEquiv.ofBijective (tensorStalkMap M N x) (bijective_tensorStalkMap M N x)

/-- A functor of two variables at a pair of maps, factor by factor. -/
theorem curry_map_app_comp_obj_map {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (T : A × B ⥤ D) {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    ((Functor.curry.obj T).map f).app b ≫ ((Functor.curry.obj T).obj a').map g =
      T.map ((f, g) : (a, b) ⟶ (a', b')) :=
  (T.map_comp _ _).symm.trans
    (congrArg T.map (Prod.ext (Category.comp_id f) (Category.id_comp g)))

omit [CharZero k] [Smooth X.hom] in
/-- A map of sheaves of modules on stalks is that of the underlying presheaves. -/
theorem stalkAb_map_apply {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : A ⟶ B)
    (x : X.left) (a : (stalkAb (differentialOperatorSheaf X) x).obj A) :
    (stalkAb (differentialOperatorSheaf X) x).map g a =
      (DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).map g.val a :=
  rfl

omit [CharZero k] [Smooth X.hom] in
/-- The stalks of the tensor product of complexes are natural, for equal data. -/
theorem stalkAb_map_eq_of_heq {K K' L L' : OperatorComplex X} {φ : K ⟶ K'} {ψ : L ⟶ L'}
    {x : X.left} {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} {g : A ⟶ B}
    (hA : A = (bidifferentialBimodule X).sheafTensor.obj (pairs K L).val)
    (hB : B = (bidifferentialBimodule X).sheafTensor.obj (pairs K' L').val)
    (hg : HEq g (tensorMap φ ψ)) (t : StalkProduct (K.X 0) (L.X 0) x)
    {a : (stalkAb (differentialOperatorSheaf X) x).obj A}
    {b : (stalkAb (differentialOperatorSheaf X) x).obj B} (ha : HEq a (stalkTensorMap K L x t))
    (hb : HEq b (stalkTensorMap K' L' x (stalkProductMap (φ.f 0) (ψ.f 0) x t))) :
    (stalkAb (differentialOperatorSheaf X) x).map g a = b := by
  subst hA hB
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact (stalkAb_map_apply _ _ _).trans (stalkTensorMap_naturality φ ψ x t)

omit [CharZero k] [Smooth X.hom] in
/-- The tensor product of the stalks of composites. -/
theorem stalkProductMap_comp {M M' M'' N N' N'' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : M ⟶ M') (φ' : M' ⟶ M'') (ψ : N ⟶ N') (ψ' : N' ⟶ N'') (x : X.left)
    (t : StalkProduct M N x) :
    stalkProductMap φ' ψ' x (stalkProductMap φ ψ x t) =
      stalkProductMap (φ ≫ φ') (ψ ≫ ψ') x t := by
  have h : ∀ {A B C : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : A ⟶ B) (g : B ⟶ C),
      stalkLinearMap (f ≫ g) x = stalkLinearMap g x ∘ₗ stalkLinearMap f x := fun f g =>
    LinearMap.ext fun a => ConcreteCategory.congr_hom
      ((stalkAb (differentialOperatorSheaf X) x).map_comp f g) a
  change TensorProduct.map _ _ (TensorProduct.map _ _ t) = TensorProduct.map _ _ t
  rw [h, h, TensorProduct.map_comp, LinearMap.comp_apply]

/-- A map of sheaves of modules as one of presheaves. -/
theorem forget_map_eq {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    (SheafOfModules.forget R).map f = f.val :=
  rfl

/-- A functor that applies four functors in turn to a pair, at a pair of maps. -/
theorem heq_curry_map_comp.{v, w} {A B P : Type*} {D D' : Type w} [Category* A] [Category* B]
    [HasZeroMorphisms B] [Category* P] [iD : Category.{v} D] [iD' : Category.{v} D']
    {ι : Type*} {c : ComplexShape ι} {i : ι} {A' : Type*} [Category* A'] (S : P ⥤ D') (F : A ⥤ A')
    (E : A' × A' ⥤ HomologicalComplex B c) (V : B ⥤ P) {T : A × A ⥤ D} {M M' N N' : A}
    (φ : M ⟶ M') (ψ : N ⟶ N') {p p' : P} (g : p ⟶ p') (hD : D = D') (hi : HEq iD iD')
    (h : HEq T (F.prod F ⋙ E ⋙ HomologicalComplex.eval _ c i ⋙ V ⋙ S))
    (hp : p = V.obj ((E.obj (F.obj M, F.obj N)).X i))
    (hp' : p' = V.obj ((E.obj (F.obj M', F.obj N')).X i))
    (hg : HEq g (V.map
      ((E.map ((F.map φ, F.map ψ) : (F.obj M, F.obj N) ⟶ (F.obj M', F.obj N'))).f i))) :
    HEq (((Functor.curry.obj T).map φ).app N ≫ ((Functor.curry.obj T).obj M').map ψ)
      (S.map g) := by
  subst hD hp hp'
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (curry_map_app_comp_obj_map _ φ ψ)

omit [CharZero k] [Smooth X.hom] in
/-- The map of the tensor products over the functions, written out. -/
theorem tensorMap_eq {K K' L L' : OperatorComplex X} (φ : K ⟶ K') (ψ : L ⟶ L') :
    tensorMap φ ψ = (bidifferentialBimodule X).sheafTensor.map (((externalTensor X).map
      (show (K, L) ⟶ (K', L') from (φ, ψ))).f 0).val :=
  congrFun (congrFun (show @tensorMap k _ X K K' L L' = fun φ ψ =>
    (bidifferentialBimodule X).sheafTensor.map (((externalTensor X).map
      (show (K, L) ⟶ (K', L') from (φ, ψ))).f 0).val from rfl) φ) ψ

omit [CharZero k] [Smooth X.hom] in
/-- The tensor product of two maps of modules is that of the two maps of complexes. -/
theorem heq_tensorMap {S : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ OperatorComplex X}
    (hS : S = single _ (ComplexShape.up ℤ) 0)
    {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ M') (ψ : N ⟶ N') :
    HEq (((tensorFunctor X).map φ).app N ≫ ((tensorFunctor X).obj M').map ψ)
      (tensorMap (S.map φ) (S.map ψ)) := by
  rw [tensorMap_eq]
  exact heq_curry_map_comp (bidifferentialBimodule X).sheafTensor S
    (externalTensor X) (SheafOfModules.forget _) (T := tensorModules X) φ ψ
    _ rfl HEq.rfl (by subst hS; rfl) rfl rfl (heq_of_eq (forget_map_eq _).symm)

variable (X) in
/-- The complexes of modules in degree zero, with all that naturality needs of them. -/
theorem exists_functor_tensorStalkEquiv :
    ∃ (S : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ OperatorComplex X)
      (τ : ∀ M, M ⟶ (S.obj M).X 0), S = single _ (ComplexShape.up ℤ) 0 ∧
      (∀ {M N} (g : M ⟶ N), τ M ≫ (S.map g).f 0 = g ≫ τ N) ∧
      (∀ M N, ((tensorFunctor X).obj M).obj N =
        (bidifferentialBimodule X).sheafTensor.obj (pairs (S.obj M) (S.obj N)).val) ∧
      ∀ M N x t, HEq (tensorStalkEquiv M N x t)
        (stalkTensorMap (S.obj M) (S.obj N) x (stalkProductMap (τ M) (τ N) x t)) :=
  ⟨single _ (ComplexShape.up ℤ) 0, toSingle, rfl, fun g => by rw [single_map_f_self]; simp,
    fun _ _ => rfl, fun _ _ _ _ => HEq.rfl⟩

/-- The stalks of the tensor product are natural. -/
theorem tensorStalkEquiv_map {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : M ⟶ M') (ψ : N ⟶ N') (x : X.left)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    (stalkAb (differentialOperatorSheaf X) x).map
        (((tensorFunctor X).map φ).app N ≫ ((tensorFunctor X).obj M').map ψ)
        (tensorStalkEquiv M N x t) =
      tensorStalkEquiv M' N' x
        (TensorProduct.map (stalkLinearMap φ x) (stalkLinearMap ψ x) t) := by
  obtain ⟨S, τ, hS, hτ, ho, ht⟩ := exists_functor_tensorStalkEquiv X
  refine stalkAb_map_eq_of_heq (ho M N) (ho M' N') (heq_tensorMap hS φ ψ)
    (stalkProductMap (τ M) (τ N) x t) (ht M N x t) ((ht M' N' x _).trans (heq_of_eq ?_))
  refine congrArg (stalkTensorMap (S.obj M') (S.obj N') x) ?_
  exact (stalkProductMap_comp φ (τ M') ψ (τ N') x t).trans
    ((congrArg₂ (fun f g => stalkProductMap f g x t) (hτ φ).symm (hτ ψ).symm).trans
      (stalkProductMap_comp (τ M) _ (τ N) _ x t).symm)

/-- The tensor product with a fixed first factor on stalks. -/
theorem tensorStalkEquiv_map_right (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (ψ : N ⟶ N') (x : X.left)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    (stalkAb (differentialOperatorSheaf X) x).map (((tensorFunctor X).obj M).map ψ)
        (tensorStalkEquiv M N x t) =
      tensorStalkEquiv M N' x ((stalkLinearMap ψ x).lTensor _ t) := by
  have h := tensorStalkEquiv_map (𝟙 M) ψ x t
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  refine h.trans (congrArg _ (congrArg (fun f => TensorProduct.map f (stalkLinearMap ψ x) t) ?_))
  exact LinearMap.ext fun a => ConcreteCategory.congr_hom
    ((stalkAb (differentialOperatorSheaf X) x).map_id M) a

/-- The tensor product with a fixed second factor on stalks. -/
theorem tensorStalkEquiv_map_left {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : M ⟶ M') (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    (stalkAb (differentialOperatorSheaf X) x).map (((tensorFunctor X).map φ).app N)
        (tensorStalkEquiv M N x t) =
      tensorStalkEquiv M' N x ((stalkLinearMap φ x).rTensor _ t) := by
  have h := tensorStalkEquiv_map φ (𝟙 N) x t
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  refine h.trans (congrArg _ (congrArg (fun f => TensorProduct.map (stalkLinearMap φ x) f t) ?_))
  exact LinearMap.ext fun a => ConcreteCategory.congr_hom
    ((stalkAb (differentialOperatorSheaf X) x).map_id N) a

instance (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).obj M).Additive where
  map_add {N N' φ ψ} := hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
    obtain ⟨t, rfl⟩ := (tensorStalkEquiv M N x).surjective t
    rw [(stalkAb (differentialOperatorSheaf X) x).map_add, AddCommGrpCat.hom_add_apply,
      tensorStalkEquiv_map_right,
      tensorStalkEquiv_map_right, tensorStalkEquiv_map_right, ← map_add, ← LinearMap.add_apply,
      ← LinearMap.lTensor_add]
    refine congrArg _ (congrArg (fun f => LinearMap.lTensor _ f t) ?_)
    exact LinearMap.ext fun a => ConcreteCategory.congr_hom
      ((stalkAb (differentialOperatorSheaf X) x).map_add (f := φ) (g := ψ)) a

instance (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).flip.obj N).Additive where
  map_add {M M' φ ψ} := hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
    obtain ⟨t, rfl⟩ := (tensorStalkEquiv M N x).surjective t
    rw [(stalkAb (differentialOperatorSheaf X) x).map_add, AddCommGrpCat.hom_add_apply]
    refine (tensorStalkEquiv_map_left (φ + ψ) N x t).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (tensorStalkEquiv_map_left φ N x t)
      (tensorStalkEquiv_map_left ψ N x t)).symm
    rw [← map_add, ← LinearMap.add_apply, ← LinearMap.rTensor_add]
    refine congrArg _ (congrArg (fun f => LinearMap.rTensor _ f t) ?_)
    exact LinearMap.ext fun a => ConcreteCategory.congr_hom
      ((stalkAb (differentialOperatorSheaf X) x).map_add (f := φ) (g := ψ)) a

/-- A sequence of additive maps conjugate to a short exact one is short exact. -/
theorem shortExact_of_addEquiv {S : ShortComplex AddCommGrpCat.{u}} {A B C : Type u}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] (eA : A ≃+ S.X₁) (eB : B ≃+ S.X₂)
    (eC : C ≃+ S.X₃) {f : A →+ B} {g : B →+ C} (hf : ∀ a, S.f (eA a) = eB (f a))
    (hg : ∀ b, S.g (eB b) = eC (g b)) (hi : Function.Injective f) (hex : Function.Exact f g)
    (hs : Function.Surjective g) : S.ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff_function_exact _).2 fun b => ?_)
    ((AddCommGrpCat.mono_iff_injective _).2 fun a a' h => ?_)
    ((AddCommGrpCat.epi_iff_surjective _).2 fun c => ?_)
  · obtain ⟨b, rfl⟩ := eB.surjective b
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := (hex b).1 (eC.injective ((hg b).symm.trans (h.trans (map_zero eC).symm)))
      exact ⟨eA a, hf a⟩
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := eA.surjective a
      rw [← eB.injective ((hf a).symm.trans ha)]
      exact (hg (f a)).trans ((congrArg eC ((hex _).2 ⟨a, rfl⟩)).trans (map_zero eC))
  · obtain ⟨a, rfl⟩ := eA.surjective a
    obtain ⟨a', rfl⟩ := eA.surjective a'
    exact congrArg eA (hi (eB.injective ((hf a).symm.trans (h.trans (hf a')))))
  · obtain ⟨c, rfl⟩ := eC.surjective c
    obtain ⟨b, rfl⟩ := hs c
    exact ⟨eB b, hg b⟩

/-- **Tensoring keeps a sequence short exact if it splits on stalks.** -/
theorem shortExact_map_tensorFunctor (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (hs : ∀ x, ∃ s : StalkModule X S.X₃ x →ₗ[X.left.presheaf.stalk x] StalkModule X S.X₂ x,
      stalkLinearMap S.g x ∘ₗ s = LinearMap.id) :
    (S.map ((tensorFunctor X).obj M)).ShortExact := by
  refine (shortExact_iff_stalkAb _).2 fun x => ?_
  obtain ⟨s, hs⟩ := hs x
  have hx := hS.map_of_exact (stalkAb (differentialOperatorSheaf X) x)
  have hsurj : Function.Surjective (stalkLinearMap S.g x) :=
    (AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g
  have hinj : Function.Injective (stalkLinearMap S.f x) :=
    (AddCommGrpCat.mono_iff_injective _).1 hx.mono_f
  have hex : Function.Exact (stalkLinearMap S.f x) (stalkLinearMap S.g x) :=
    (ShortComplex.ab_exact_iff_function_exact _).1 hx.exact
  obtain ⟨l, hl⟩ := ((hex.split_tfae hinj hsurj).out 0 1).1
    (show ∃ l, stalkLinearMap S.g x ∘ₗ l = LinearMap.id from ⟨s, hs⟩)
  refine shortExact_of_addEquiv (tensorStalkEquiv M S.X₁ x) (tensorStalkEquiv M S.X₂ x)
    (tensorStalkEquiv M S.X₃ x) (f := ((stalkLinearMap S.f x).lTensor _).toAddMonoidHom)
    (g := ((stalkLinearMap S.g x).lTensor _).toAddMonoidHom)
    (tensorStalkEquiv_map_right M S.f x) (tensorStalkEquiv_map_right M S.g x) ?_
    (lTensor_exact _ hex hsurj) (LinearMap.lTensor_surjective _ hsurj)
  refine Function.LeftInverse.injective (g := l.lTensor _) fun t => ?_
  rw [LinearMap.toAddMonoidHom_coe, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hl,
    LinearMap.lTensor_id, LinearMap.id_apply]

/-- **Tensoring with a module with flat stalks is exact.** -/
theorem exact_tensorFunctor_flip (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hN : ∀ x, Module.Flat (X.left.presheaf.stalk x) (StalkModule X N x)) :
    PreservesFiniteLimits ((tensorFunctor X).flip.obj N) ∧
      PreservesFiniteColimits ((tensorFunctor X).flip.obj N) := by
  refine (((tensorFunctor X).flip.obj N).exact_tfae.out 0 3).1 fun S hS => ?_
  refine (shortExact_iff_stalkAb _).2 fun x => ?_
  have := hN x
  have hx := hS.map_of_exact (stalkAb (differentialOperatorSheaf X) x)
  have hsurj : Function.Surjective (stalkLinearMap S.g x) :=
    (AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g
  exact shortExact_of_addEquiv (tensorStalkEquiv S.X₁ N x) (tensorStalkEquiv S.X₂ N x)
    (tensorStalkEquiv S.X₃ N x) (f := ((stalkLinearMap S.f x).rTensor _).toAddMonoidHom)
    (g := ((stalkLinearMap S.g x).rTensor _).toAddMonoidHom)
    (tensorStalkEquiv_map_left S.f N x) (tensorStalkEquiv_map_left S.g N x)
    (Module.Flat.rTensor_preserves_injective_linearMap _
      ((AddCommGrpCat.mono_iff_injective _).1 hx.mono_f))
    (rTensor_exact _ ((ShortComplex.ab_exact_iff_function_exact _).1 hx.exact) hsurj)
    (LinearMap.rTensor_surjective _ hsurj)

end SatakePackage.LanglandsSatake

end
