/-
The functors of dual morphism spaces on a finite linear abelian category, and a criterion for
semisimplicity.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.TensorCat.RelativeDeligne
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual morphism spaces and a criterion for semisimplicity

Let `P` be a linear category over a field `k` with finite-dimensional morphism spaces. For an
object `p` the functor `x ↦ Hom(x, p)^*` goes from `P` to finite-dimensional vector spaces, and
a morphism `p ⟶ q` gives a natural transformation in the other direction. When `P` is abelian
these functors are right exact, and the natural transformations between them are exactly the
morphisms of `P`: the opposite of `P` is a full subcategory of the right exact linear functors
from `P` to vector spaces.

* `TensorCat.dualHom k p : P ⥤ FGModuleCat k`: the functor `x ↦ Hom(x, p)^*`;
  `TensorCat.isRightExactLinear_dualHom`: it is right exact and linear.
* `TensorCat.dualHomMap k f : dualHom k q ⟶ dualHom k p` for `f : p ⟶ q`, with
  `TensorCat.dualHomMap_injective` and `TensorCat.exists_dualHomMap_eq`: every natural
  transformation between two of these functors comes from exactly one morphism.
* `TensorCat.IsLocallyFinite.isSemisimple_of_lifting`: a locally finite category is semisimple
  as soon as, among the right exact linear functors to finite-dimensional vector spaces, every
  natural transformation factors through every natural transformation to the same functor whose
  components are epimorphisms.
* `TensorCat.IsRelativeDeligneProduct.isSemisimple_of_lifting`: the same criterion for a relative
  Deligne tensor product of module categories, in terms of balanced functors to
  finite-dimensional vector spaces and balanced transformations.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w u

section DualHom

variable (k : Type w) [Field k] {P : Type u} [Category.{w} P] [Preadditive P] [Linear k P]

/-- The functor `x ↦ Hom(x, p)^*` from a `k`-linear category to the vector spaces over `k`: a
morphism `f : x ⟶ y` acts on a linear form `ξ` on `Hom(x, p)` by `(f ξ)(g) = ξ(f ≫ g)`. -/
def dualHomModule (p : P) : P ⥤ ModuleCat.{w} k where
  obj x := ModuleCat.of k (Module.Dual k (x ⟶ p))
  map {x y} f := ModuleCat.ofHom (Linear.leftComp k p f).dualMap
  map_id x := ModuleCat.hom_ext (LinearMap.ext fun ξ => LinearMap.ext fun g => by
    change ξ (𝟙 x ≫ g) = ξ g
    rw [Category.id_comp])
  map_comp {x y z} f g := ModuleCat.hom_ext (LinearMap.ext fun ξ => LinearMap.ext fun h => by
    change ξ ((f ≫ g) ≫ h) = ξ (f ≫ g ≫ h)
    rw [Category.assoc])

instance dualHomModule_additive (p : P) : (dualHomModule k p).Additive where
  map_add {x y f g} := ModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ p)) =>
    LinearMap.ext fun h => by
      change ξ ((f + g) ≫ h) = ξ (f ≫ h) + ξ (g ≫ h)
      rw [Preadditive.add_comp, map_add])

instance dualHomModule_linear (p : P) : (dualHomModule k p).Linear k where
  map_smul {x y} f r := ModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ p)) =>
    LinearMap.ext fun h => by
      change ξ ((r • f) ≫ h) = r • ξ (f ≫ h)
      rw [Linear.smul_comp, map_smul])

variable [∀ x y : P, Module.Finite k (x ⟶ y)]

/-- The functor `x ↦ Hom(x, p)^*` from a `k`-linear category with finite-dimensional morphism
spaces to the finite-dimensional vector spaces over `k`. -/
def dualHom (p : P) : P ⥤ FGModuleCat.{w} k :=
  ObjectProperty.lift _ (dualHomModule k p) fun x =>
    (inferInstance : Module.Finite k (Module.Dual k (x ⟶ p)))

/-- The linear map underlying the value of `dualHom k p` at a morphism `f` is the transpose of
composition with `f`. -/
theorem dualHom_map_hom (p : P) {x y : P} (f : x ⟶ y) :
    ((dualHom k p).map f).hom.hom = (Linear.leftComp k p f).dualMap :=
  rfl

instance dualHom_additive (p : P) : (dualHom k p).Additive where
  map_add {x y f g} := by
    apply ObjectProperty.hom_ext
    exact (dualHomModule k p).map_add

instance dualHom_linear (p : P) : (dualHom k p).Linear k where
  map_smul {x y} f r := by
    apply ObjectProperty.hom_ext
    exact (dualHomModule k p).map_smul r f

/-- A morphism `f : p ⟶ q` gives a natural transformation from `x ↦ Hom(x, q)^*` to
`x ↦ Hom(x, p)^*`: a linear form `ξ` on `Hom(x, q)` goes to the linear form `u ↦ ξ(u ≫ f)` on
`Hom(x, p)`. -/
def dualHomMap {p q : P} (f : p ⟶ q) : dualHom k q ⟶ dualHom k p where
  app x := FGModuleCat.ofHom (Linear.rightComp k x f).dualMap
  naturality {x y} u := FGModuleCat.hom_ext (LinearMap.ext
    fun (ξ : Module.Dual k (x ⟶ q)) => LinearMap.ext fun (v : y ⟶ p) => by
      change ξ (u ≫ v ≫ f) = ξ ((u ≫ v) ≫ f)
      rw [Category.assoc])

/-- The linear map underlying a component of `dualHomMap k f` is the transpose of composition
with `f`. -/
theorem dualHomMap_app_hom {p q : P} (f : p ⟶ q) (x : P) :
    ((dualHomMap k f).app x).hom.hom = (Linear.rightComp k x f).dualMap :=
  rfl

/-- The natural transformation of the identity morphism is the identity. -/
theorem dualHomMap_id (p : P) : dualHomMap k (𝟙 p) = 𝟙 (dualHom k p) := by
  ext x : 2
  refine FGModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ p)) =>
    LinearMap.ext fun (u : x ⟶ p) => ?_)
  change ξ (u ≫ 𝟙 p) = ξ u
  rw [Category.comp_id]

/-- The natural transformation of a composite is the composite in the other order. -/
theorem dualHomMap_comp {p q r : P} (f : p ⟶ q) (g : q ⟶ r) :
    dualHomMap k (f ≫ g) = dualHomMap k g ≫ dualHomMap k f := by
  ext x : 2
  refine FGModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ r)) =>
    LinearMap.ext fun (u : x ⟶ p) => ?_)
  change ξ (u ≫ f ≫ g) = ξ ((u ≫ f) ≫ g)
  rw [Category.assoc]

/-- A morphism is determined by its natural transformation between the functors of dual
morphism spaces: linear forms separate the points of a vector space. -/
theorem dualHomMap_injective {p q : P} : Function.Injective (dualHomMap k (p := p) (q := q)) := by
  intro f g h
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ξ
  have h1 : (Linear.rightComp k p f).dualMap ξ = (Linear.rightComp k p g).dualMap ξ := by
    rw [← dualHomMap_app_hom, ← dualHomMap_app_hom, h]
  have h2 : ξ (𝟙 p ≫ f) = ξ (𝟙 p ≫ g) := LinearMap.congr_fun h1 (𝟙 p)
  rw [Category.id_comp, Category.id_comp] at h2
  rw [map_sub, h2, sub_self]

/-- Every natural transformation from `x ↦ Hom(x, q)^*` to `x ↦ Hom(x, p)^*` comes from a
morphism `p ⟶ q`: its component at `p` gives a linear form on `Hom(p, q)^*`, evaluation at the
identity of `p`, which is the evaluation at a morphism `f : p ⟶ q` because `Hom(p, q)` is finite
dimensional; by naturality the transformation is that of `f`. -/
theorem exists_dualHomMap_eq {p q : P} (θ : dualHom k q ⟶ dualHom k p) :
    ∃ f : p ⟶ q, dualHomMap k f = θ := by
  let τ : ∀ x : P, Module.Dual k (x ⟶ q) →ₗ[k] Module.Dual k (x ⟶ p) := fun x => (θ.app x).hom.hom
  have hnat : ∀ {x y : P} (u : x ⟶ y) (ξ : Module.Dual k (x ⟶ q)),
      τ y ((Linear.leftComp k q u).dualMap ξ) = (Linear.leftComp k p u).dualMap (τ x ξ) := by
    intro x y u ξ
    exact congrArg (fun m : (dualHom k q).obj x ⟶ (dualHom k p).obj y => m.hom.hom ξ)
      (θ.naturality u)
  let Φ : Module.Dual k (Module.Dual k (p ⟶ q)) :=
    (Module.Dual.eval k (p ⟶ p) (𝟙 p)).comp (τ p)
  refine ⟨(Module.evalEquiv k (p ⟶ q)).symm Φ, ?_⟩
  ext x : 2
  refine FGModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ q)) =>
    LinearMap.ext fun (u : x ⟶ p) => ?_)
  change ξ (u ≫ (Module.evalEquiv k (p ⟶ q)).symm Φ) = τ x ξ u
  have h1 : ((Linear.leftComp k q u).dualMap ξ) ((Module.evalEquiv k (p ⟶ q)).symm Φ) =
      Φ ((Linear.leftComp k q u).dualMap ξ) :=
    Module.apply_evalEquiv_symm_apply k (p ⟶ q) _ _
  have h2 : Φ ((Linear.leftComp k q u).dualMap ξ) = τ x ξ (u ≫ 𝟙 p) := by
    change τ p ((Linear.leftComp k q u).dualMap ξ) (𝟙 p) = _
    rw [hnat u ξ]
    rfl
  rw [Category.comp_id] at h2
  exact h1.trans h2

/-- For a monomorphism `f : q ⟶ p` the components of the natural transformation from
`x ↦ Hom(x, p)^*` to `x ↦ Hom(x, q)^*` are epimorphisms: the transpose of an injective linear
map is surjective. -/
theorem epi_dualHomMap_app {p q : P} (f : q ⟶ p) [Mono f] (x : P) :
    Epi ((dualHomMap k f).app x) := by
  refine FiniteModules.epi_of_surjective _ ?_
  rw [dualHomMap_app_hom]
  exact LinearMap.dualMap_surjective_of_injective fun u u' huu => (cancel_mono f).1 huu

end DualHom

section Abelian

variable (k : Type w) [Field k] {P : Type u} [Category.{w} P] [Abelian P] [Linear k P]
  [∀ x y : P, Module.Finite k (x ⟶ y)]

/-- The functor `x ↦ Hom(x, p)^*` on a linear abelian category is right exact: the functor
`Hom(-, p)` takes cokernels to kernels, and the dual of a kernel of vector spaces is a
cokernel. -/
theorem preservesFiniteColimits_dualHom (p : P) : PreservesFiniteColimits (dualHom k p) := by
  refine ((Functor.preservesFiniteColimits_tfae (dualHom k p)).out 2 3).1 ?_
  intro X Y f
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f) ?_
  apply (CokernelCofork.isColimitMapCoconeEquiv _ (dualHom k p)).2
  have w : (dualHom k p).map f ≫ (dualHom k p).map (cokernel.π f) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  have h : Nonempty (IsColimit (CokernelCofork.ofπ _ w)) := by
    refine FiniteModules.nonempty_isColimit_of_surjective _ _ w ?_ ?_
    · rw [dualHom_map_hom]
      refine LinearMap.dualMap_surjective_of_injective fun u u' huu => ?_
      exact (cancel_epi (cokernel.π f)).1 huu
    · change LinearMap.ker (Linear.leftComp k p (cokernel.π f)).dualMap ≤
        LinearMap.range (Linear.leftComp k p f).dualMap
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      intro ξ hξ
      rw [Submodule.mem_dualAnnihilator]
      intro u hu
      have hu' : f ≫ u = 0 := hu
      have h1 : ξ (cokernel.π f ≫ cokernel.desc f u hu') = 0 :=
        LinearMap.congr_fun hξ (cokernel.desc f u hu')
      rwa [cokernel.π_desc] at h1
  exact h.some

end Abelian

section Criterion

variable (k : Type w) [Field k] {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P]
  [∀ x y : P, Module.Finite k (x ⟶ y)]

/-- The functor `x ↦ Hom(x, p)^*` on a linear abelian category with finite-dimensional morphism
spaces is right exact and linear. -/
theorem isRightExactLinear_dualHom (p : P) : IsRightExactLinear k (dualHom k p) :=
  ⟨inferInstance, inferInstance, preservesFiniteColimits_dualHom k p⟩

/-- In an abelian category in which every monomorphism has a retraction, an object of finite
length is semisimple: at each step of a Jordan–Hölder series the subobject is a direct
summand. -/
theorem IsSemisimpleObject.of_hasFiniteLength_of_isSplitMono {A : Type u} [Category.{w} A]
    [Abelian A] (h : ∀ {X Y : A} (i : X ⟶ Y), Mono i → IsSplitMono i) {X : A}
    (hX : HasFiniteLength X) : IsSemisimpleObject X := by
  induction hX with
  | zero X h0 => exact IsSemisimpleObject.of_isZero h0
  | @step X Y Z i p w hi hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    have := h i hi
    exact IsSemisimpleObject.of_binaryBicone (binaryBiconeOfIsSplitMonoOfCokernel hp)
      (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel hp) ih (IsSemisimpleObject.of_simple Z)

end Criterion

section Lifting

variable (k : Type w) [Field k] {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- **A criterion for semisimplicity.** A locally finite linear abelian category `P` is
semisimple as soon as the right exact linear functors from `P` to finite-dimensional vector
spaces have the following lifting property: for every natural transformation `θ : F ⟶ G` all of
whose components are epimorphisms, every natural transformation `H ⟶ G` factors through `θ`.

Indeed, for a monomorphism `i : q ⟶ p` the transformation from `x ↦ Hom(x, p)^*` to
`x ↦ Hom(x, q)^*` has surjective components, so it has a section, and the section comes from a
retraction of `i`. -/
theorem IsLocallyFinite.isSemisimple_of_lifting [IsLocallyFinite k P]
    (h : ∀ F G H : P ⥤ FGModuleCat.{w} k, IsRightExactLinear k F → IsRightExactLinear k G →
      IsRightExactLinear k H → ∀ (θ : F ⟶ G) (φ : H ⟶ G), (∀ x, Epi (θ.app x)) →
        ∃ ψ : H ⟶ F, ψ ≫ θ = φ) :
    IsSemisimple P := by
  have hfin : ∀ x y : P, Module.Finite k (x ⟶ y) := IsLocallyFinite.finite_hom
  have hlen : ∀ x : P, HasFiniteLength x := IsLocallyFinite.hasFiniteLength k
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := P)
  subst ha
  refine ⟨fun X => IsSemisimpleObject.of_hasFiniteLength_of_isSplitMono ?_ (hlen X)⟩
  intro q p i hi
  obtain ⟨ψ, hψ⟩ := h (dualHom k p) (dualHom k q) (dualHom k q) (isRightExactLinear_dualHom k p)
    (isRightExactLinear_dualHom k q) (isRightExactLinear_dualHom k q) (dualHomMap k i) (𝟙 _)
    (fun x => epi_dualHomMap_app k i x)
  obtain ⟨r, rfl⟩ := exists_dualHomMap_eq k ψ
  refine IsSplitMono.mk' ⟨r, ?_⟩
  apply dualHomMap_injective k
  rw [dualHomMap_comp, hψ, dualHomMap_id]

end Lifting

section Balanced

open MonoidalCategory

variable (k : Type w) [Field k] {C : Type (w + 1)} [Category.{w} C] [MonoidalCategory C]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- **A criterion for the semisimplicity of a relative Deligne tensor product.** Let
`T : M × N → P` exhibit a locally finite category `P` as the relative Deligne tensor product of
`M` and `N` over `C`. Then `P` is semisimple as soon as the `C`-balanced functors from `M × N`
to finite-dimensional vector spaces have the following lifting property: for every balanced
transformation `θ : F ⟶ G` all of whose components are epimorphisms, every balanced
transformation `H ⟶ G` factors through `θ`. -/
theorem IsRelativeDeligneProduct.isSemisimple_of_lifting {T : BalancedFunctor k C M N P}
    (hT : IsRelativeDeligneProduct k T) [IsLocallyFinite k P]
    (h : ∀ (F G H : BalancedFunctor k C M N (FGModuleCat.{w} k)) (θ : F ⟶ G) (φ : H ⟶ G),
      (∀ m n, Epi ((θ.natTrans.app m).app n)) → ∃ ψ : H ⟶ F, ψ ≫ θ = φ) :
    IsSemisimple P := by
  have hE := hT.isEquivalence (FGModuleCat.{w} k)
  refine IsLocallyFinite.isSemisimple_of_lifting k fun F G H hF hG hH θ φ hθ => ?_
  let F' : (rightExactLinear k P (FGModuleCat.{w} k)).FullSubcategory := ⟨F, hF⟩
  let G' : (rightExactLinear k P (FGModuleCat.{w} k)).FullSubcategory := ⟨G, hG⟩
  let H' : (rightExactLinear k P (FGModuleCat.{w} k)).FullSubcategory := ⟨H, hH⟩
  let θ' : F' ⟶ G' := ObjectProperty.homMk θ
  let φ' : H' ⟶ G' := ObjectProperty.homMk φ
  obtain ⟨ψ', hψ'⟩ := h _ _ _ ((T.postcompFunctor (FGModuleCat.{w} k)).map θ')
    ((T.postcompFunctor (FGModuleCat.{w} k)).map φ') (fun m n => hθ _)
  obtain ⟨ψ, rfl⟩ := (T.postcompFunctor (FGModuleCat.{w} k)).map_surjective ψ'
  have hψ : ψ ≫ θ' = φ' :=
    (T.postcompFunctor (FGModuleCat.{w} k)).map_injective (by rw [Functor.map_comp, hψ'])
  exact ⟨ψ.hom, congrArg (fun m : H' ⟶ G' => m.hom) hψ⟩

end Balanced

end TensorCat
