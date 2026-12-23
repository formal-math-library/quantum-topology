import Canon.Lemmas.ComplementaryLemmas.CompactProjective.FreeLinear
import Canon.Lemmas.CategoryTheory.Linear.CauchyCompactProjective
import Canon.Lemmas.Supplements.CauchyAgreement.DualBasis

/-!
# The Cauchy completion of a linear category by matrices and by profunctors

Let `C` be a small `k`-linear category.  Its Cauchy completion `cauchyCompletion k C` consists of
the idempotent matrices over `C`.  As a category enriched in `k`-modules, `C` has another one,
`enrichedCauchyCompletion (ModuleCat k) C`: the presheaves of modules on `C` that have a right
adjoint as profunctors from the point to `C`.

* `Supplements.CauchyAgreement.exists_isEquivalence`: the two are equivalent as categories
  enriched in `k`-modules, compatibly with the inclusion of `C` in the first and its Yoneda
  embedding in the second.
* `Supplements.CauchyAgreement.hasProfunctorRightAdjoint_presheaf_iff`: a linear presheaf has a
  right adjoint as a profunctor exactly if it is compact projective.
-/

universe u v

open CategoryTheory MonoidalCategory Opposite TensorProduct
open ComplementaryLemmas.CompactProjective (linearEnrichment linearFunctor)

noncomputable section

namespace Supplements.CauchyAgreement

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance 10] linearEnrichment

variable {k : Type u} [CommRing k] {C : Type u} [SmallCategory C] [Preadditive C] [Linear k C]

/-! ### Linear presheaves and enriched presheaves -/

/-- A linear presheaf as an enriched presheaf. -/
def presheaf (F : Linear.LeftModule k C) :
    EnrichedFunctor (ModuleCat.{u} k) Cᵒᵖ (ModuleCat.{u} k) where
  obj c := F.obj.obj c
  map a b := ModuleCat.ofHom (X := b.unop ⟶ a.unop) (Y := F.obj.obj a ⟶ F.obj.obj b) {
    toFun f := F.obj.map f.op
    map_add' f g := Linear.LeftModule.map_add_op F f g
    map_smul' r f := Linear.LeftModule.map_smul_op F r f }
  map_id c := ModuleCat.hom_ext (LinearMap.ext_ring ((congrArg (fun f => F.obj.map f.op)
    (one_smul k (𝟙 c.unop))).trans ((F.obj.map_id c).trans
      (ModuleCat.hom_ext (LinearMap.ext fun x => (one_smul k x).symm)))))
  map_comp a b c := ModuleCat.MonoidalCategory.tensor_ext fun f g =>
    F.obj.map_comp (X := a) (Y := b) (Z := c) (Quiver.Hom.op f) (Quiver.Hom.op g)

/-- The map between the values of an enriched presheaf that a morphism of `C` gives. -/
def restrict (P : EnrichedFunctor (ModuleCat.{u} k) Cᵒᵖ (ModuleCat.{u} k)) {a b : C} :
    (a ⟶ b) →ₗ[k] (P.obj (op b) ⟶ P.obj (op a)) :=
  (P.map (op b) (op a)).hom

/-- An enriched presheaf as a linear presheaf.  The enriched presheaf that this one gives is the
first one by definition. -/
def linearPresheaf (P : EnrichedFunctor (ModuleCat.{u} k) Cᵒᵖ (ModuleCat.{u} k)) :
    Linear.LeftModule k C where
  obj := {
    obj c := P.obj c
    map f := restrict P f.unop
    map_id c := by
      have h : restrict P ((1 : k) • 𝟙 c.unop) =
          ((eId (ModuleCat.{u} k) (P.obj c)).hom (1 : k) : P.obj c ⟶ P.obj c) :=
        ConcreteCategory.congr_hom (P.map_id c) (1 : k)
      exact ((congrArg (restrict P) (one_smul k (𝟙 c.unop)).symm).trans h).trans
        (ModuleCat.hom_ext (LinearMap.ext fun x => one_smul k x))
    map_comp {a b c} f g := ConcreteCategory.congr_hom (P.map_comp a b c) (f.unop ⊗ₜ[k] g.unop) }
  property _ _ r f g := (map_add (restrict P) (r • f) g).trans
    (congrArg (· + restrict P g) (map_smul (restrict P) r f))

/-- The module of morphisms of linear presheaves is the end of the modules of morphisms of their
values. -/
def homRepresentableBy (F G : Linear.LeftModule k C) :
    (enrichedNatTransYoneda (presheaf F) (presheaf G)).RepresentableBy
      (ModuleCat.of k (F ⟶ G)) where
  homEquiv {A} := {
    toFun f := {
      app c := ModuleCat.ofHom (X := A) (Y := F.obj.obj c ⟶ G.obj.obj c) {
        toFun a := (f.hom a).hom.app c
        map_add' a b := congrArg (fun g : F ⟶ G => g.hom.app c) (map_add f.hom a b)
        map_smul' r a := congrArg (fun g : F ⟶ G => g.hom.app c) (map_smul f.hom r a) }
      naturality a b := ModuleCat.MonoidalCategory.tensor_ext fun x g =>
        (f.hom x).hom.naturality (X := a) (Y := b) (Quiver.Hom.op g) }
    invFun σ := ModuleCat.ofHom {
      toFun x := ObjectProperty.homMk {
        app c := (σ.app c).hom x
        naturality a b g := ConcreteCategory.congr_hom (σ.naturality a b) (x ⊗ₜ[k] g.unop) }
      map_add' x y := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c =>
        map_add (σ.app c).hom x y))
      map_smul' r x := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c =>
        map_smul (σ.app c).hom r x)) }
    left_inv _ := rfl
    right_inv _ := rfl }
  homEquiv_comp _ _ := rfl

instance hasEnrichedEnd (P Q : EnrichedFunctor (ModuleCat.{u} k) Cᵒᵖ (ModuleCat.{u} k)) :
    HasEnrichedEnd P Q :=
  (homRepresentableBy (linearPresheaf P) (linearPresheaf Q)).isRepresentable

/-- The isomorphism of the module of morphisms of linear presheaves with the hom-object of their
enriched presheaves. -/
def homIso (F G : Linear.LeftModule k C) :
    ModuleCat.of k (F ⟶ G) ≅ enrichedEnd (presheaf F) (presheaf G) :=
  (homRepresentableBy F G).uniqueUpToIso (Functor.representableBy _)

theorem homIso_hom_π (F G : Linear.LeftModule k C) (c : Cᵒᵖ) (φ : F ⟶ G) :
    (enrichedEnd.π (presheaf F) (presheaf G) c).hom ((homIso F G).hom.hom φ) = φ.hom.app c :=
  ConcreteCategory.congr_hom (FreeCocompletion.endLift_π
    ((homRepresentableBy F G).homEquiv (𝟙 (ModuleCat.of k (F ⟶ G)))) c) φ

/-- The value of an endomorphism of a linear presheaf at an element. -/
def evalAt {F : Linear.LeftModule k C} {c : Cᵒᵖ} (p : F.obj.obj c) : (F ⟶ F) →+ F.obj.obj c where
  toFun φ := (φ.hom.app c).hom p
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A linear presheaf has a right adjoint as a profunctor exactly if it is compact projective. -/
theorem hasProfunctorRightAdjoint_presheaf_iff (F : Linear.LeftModule k C) :
    (presheaf F).HasProfunctorRightAdjoint ↔ Linear.IsCompactProjective k F := by
  refine ⟨fun hF => ?_, fun hF => ?_⟩
  · obtain ⟨B⟩ := nonempty_dualBasis hF
    let v (i : B.ι) : F ⟶ (Linear.yonedaModule k C).obj (B.obj i) := ObjectProperty.homMk {
      app c := ModuleCat.ofHom (B.coord i c.unop)
      naturality a b f := ModuleCat.hom_ext (LinearMap.ext fun p => B.coord_act i f.unop p) }
    refine Linear.isCompactProjective_of_sum _
      (fun i => Linear.isCompactProjective_yonedaModule k (B.obj i))
      (fun i => Linear.yonedaModuleDesc F (B.elt i)) v ?_
    exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c => ModuleCat.hom_ext
      (LinearMap.ext fun p => (map_sum (evalAt p) _ _).trans (B.sum_act c.unop p))))
  · obtain ⟨ι, _, z, v, w, hs⟩ :=
      cauchyCompletion.exists_sum_comp_eq_id_of_isCompactProjective k F hF
    refine DualBasis.hasProfunctorRightAdjoint {
      ι := ι
      fintype := inferInstance
      obj := z
      elt i := ((w i).hom.app (op (z i))).hom (𝟙 (z i))
      coord i c := ((v i).hom.app (op c)).hom
      coord_act i c c' f p :=
        ConcreteCategory.congr_hom ((v i).hom.naturality (Quiver.Hom.op f)) p
      sum_act c p := ?_ }
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((map_sum (evalAt p) _ _).symm.trans (congrArg (evalAt p) hs))
    let f : c ⟶ z i := ((v i).hom.app (op c)).hom p
    have h : ((w i).hom.app (op c)).hom (f ≫ 𝟙 (z i)) =
        (F.obj.map f.op).hom (((w i).hom.app (op (z i))).hom (𝟙 (z i))) :=
      ConcreteCategory.congr_hom ((w i).hom.naturality f.op) (𝟙 (z i))
    rw [Category.comp_id] at h
    exact h.symm

/-! ### The Cauchy completion by profunctors -/

section Underlying

/-- The component of an identity of the Cauchy completion is an identity. -/
theorem eId_π (X : enrichedCauchyCompletion (ModuleCat.{u} k) C) (c : Cᵒᵖ) :
    eId (ModuleCat.{u} k) X ≫ enrichedEnd.π X.1 X.1 c = eId (ModuleCat.{u} k) (X.1.obj c) :=
  FreeCocompletion.endLift_π _ c

/-- The composition of the Cauchy completion is that of the components. -/
theorem eComp_π (X Y Z : enrichedCauchyCompletion (ModuleCat.{u} k) C) (c : Cᵒᵖ) :
    eComp (ModuleCat.{u} k) X Y Z ≫ enrichedEnd.π X.1 Z.1 c =
      (enrichedEnd.π X.1 Y.1 c ⊗ₘ enrichedEnd.π Y.1 Z.1 c) ≫
        eComp (ModuleCat.{u} k) (X.1.obj c) (Y.1.obj c) (Z.1.obj c) :=
  FreeCocompletion.endLift_π _ c

variable {X Y Z : enrichedCauchyCompletion (ModuleCat.{u} k) C}

/-- The component at `c` of a morphism of the underlying category of the Cauchy completion. -/
def component
    (f : ForgetEnrichment.of (ModuleCat.{u} k) X ⟶ ForgetEnrichment.of (ModuleCat.{u} k) Y)
    (c : Cᵒᵖ) : X.1.obj c ⟶ Y.1.obj c :=
  (enrichedEnd.π X.1 Y.1 c).hom ((ForgetEnrichment.homTo (ModuleCat.{u} k) f).hom (1 : k))

theorem component_ext
    {f g : ForgetEnrichment.of (ModuleCat.{u} k) X ⟶ ForgetEnrichment.of (ModuleCat.{u} k) Y}
    (h : ∀ c, component f c = component g c) : f = g :=
  FreeCocompletion.enrichedEnd_ext fun c => ModuleCat.hom_ext (LinearMap.ext_ring (h c))

theorem component_id (c : Cᵒᵖ) :
    component (𝟙 (ForgetEnrichment.of (ModuleCat.{u} k) X)) c = 𝟙 (X.1.obj c) := by
  have h : component (𝟙 (ForgetEnrichment.of (ModuleCat.{u} k) X)) c =
      ((eId (ModuleCat.{u} k) (X.1.obj c)).hom (1 : k) : X.1.obj c ⟶ X.1.obj c) :=
    ConcreteCategory.congr_hom (eId_π X c) (1 : k)
  exact h.trans (ModuleCat.hom_ext (LinearMap.ext fun x => one_smul k x))

theorem component_comp
    (f : ForgetEnrichment.of (ModuleCat.{u} k) X ⟶ ForgetEnrichment.of (ModuleCat.{u} k) Y)
    (g : ForgetEnrichment.of (ModuleCat.{u} k) Y ⟶ ForgetEnrichment.of (ModuleCat.{u} k) Z)
    (c : Cᵒᵖ) : component (f ≫ g) c = component f c ≫ component g c :=
  ConcreteCategory.congr_hom (eComp_π X Y Z c)
    ((ForgetEnrichment.homTo (ModuleCat.{u} k) f).hom (1 : k) ⊗ₜ[k]
      (ForgetEnrichment.homTo (ModuleCat.{u} k) g).hom (1 : k))

/-- A morphism of linear presheaves as one of the underlying category of the Cauchy completion. -/
def ofHom (φ : linearPresheaf X.1 ⟶ linearPresheaf Y.1) :
    ForgetEnrichment.of (ModuleCat.{u} k) X ⟶ ForgetEnrichment.of (ModuleCat.{u} k) Y :=
  ForgetEnrichment.homOf (ModuleCat.{u} k) (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
    ((homIso (linearPresheaf X.1) (linearPresheaf Y.1)).hom.hom φ)))

theorem component_ofHom (φ : linearPresheaf X.1 ⟶ linearPresheaf Y.1) (c : Cᵒᵖ) :
    component (ofHom φ) c = φ.hom.app c :=
  (congrArg (enrichedEnd.π X.1 Y.1 c).hom (one_smul k _)).trans
    (homIso_hom_π (linearPresheaf X.1) (linearPresheaf Y.1) c φ)

/-- An isomorphism of linear presheaves as one of the underlying category of the Cauchy
completion. -/
def ofIso (e : linearPresheaf X.1 ≅ linearPresheaf Y.1) :
    ForgetEnrichment.of (ModuleCat.{u} k) X ≅ ForgetEnrichment.of (ModuleCat.{u} k) Y where
  hom := ofHom e.hom
  inv := ofHom e.inv
  hom_inv_id := component_ext fun c => by
    rw [component_comp, component_ofHom, component_ofHom, component_id]
    exact congrArg (fun φ => φ.hom.app c) e.hom_inv_id
  inv_hom_id := component_ext fun c => by
    rw [component_comp, component_ofHom, component_ofHom, component_id]
    exact congrArg (fun φ => φ.hom.app c) e.inv_hom_id

end Underlying

/-- A linear functor to the linear presheaves whose values have right adjoints as profunctors, as an
enriched functor to the Cauchy completion. -/
def toCauchy {B : Type v} [Category.{u} B] [Preadditive B] [Linear k B]
    (G : B ⥤ Linear.LeftModule k C) [G.Additive] [G.Linear k]
    (hG : ∀ b, (presheaf (G.obj b)).HasProfunctorRightAdjoint) :
    EnrichedFunctor (ModuleCat.{u} k) B (enrichedCauchyCompletion (ModuleCat.{u} k) C) where
  obj b := ⟨presheaf (G.obj b), hG b⟩
  map a b := ModuleCat.ofHom (G.mapLinearMap k) ≫ (homIso (G.obj a) (G.obj b)).hom
  map_id b := by
    refine FreeCocompletion.enrichedEnd_ext fun c => ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine (homIso_hom_π (G.obj b) (G.obj b) c (G.map ((1 : k) • 𝟙 b))).trans ?_
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (eId_π ⟨presheaf (G.obj b), hG b⟩ c) (1 : k)).symm
    rw [one_smul, G.map_id]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (one_smul k x).symm)
  map_comp a b c := by
    refine FreeCocompletion.enrichedEnd_ext fun d =>
      ModuleCat.MonoidalCategory.tensor_ext fun f g => ?_
    refine (homIso_hom_π (G.obj a) (G.obj c) d (G.map (f ≫ g))).trans ?_
    have h := ConcreteCategory.congr_hom (eComp_π ⟨presheaf (G.obj a), hG a⟩
      ⟨presheaf (G.obj b), hG b⟩ ⟨presheaf (G.obj c), hG c⟩ d)
        ((homIso (G.obj a) (G.obj b)).hom.hom (G.map f) ⊗ₜ[k]
          (homIso (G.obj b) (G.obj c)).hom.hom (G.map g))
    refine Eq.trans ?_ h.symm
    refine (congrArg (fun φ => φ.hom.app d) (G.map_comp f g)).trans ?_
    exact (congrArg₂ (fun (x : (G.obj a).obj.obj d ⟶ (G.obj b).obj.obj d)
      (y : (G.obj b).obj.obj d ⟶ (G.obj c).obj.obj d) => x ≫ y)
        (homIso_hom_π (G.obj a) (G.obj b) d (G.map f))
        (homIso_hom_π (G.obj b) (G.obj c) d (G.map g))).symm

/-! ### The comparison -/

variable (k C)

instance : (Linear.yonedaModule k C).Additive where
  map_add {_ _ _ _} := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun h => Preadditive.comp_add _ _ _ h _ _)))

instance : (Linear.yonedaModule k C).Linear k where
  map_smul _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun h => Linear.comp_smul _ _ _ h _ _)))

/-- The Yoneda embedding of a linear category in its Cauchy completion by profunctors: an object `x`
goes to the presheaf `c ↦ C(c, x)`. -/
def yoneda :
    EnrichedFunctor (ModuleCat.{u} k) C (enrichedCauchyCompletion (ModuleCat.{u} k) C) :=
  toCauchy (Linear.yonedaModule k C) fun x =>
    (hasProfunctorRightAdjoint_presheaf_iff _).2 (Linear.isCompactProjective_yonedaModule k x)

/-- The functor from the Cauchy completion of a linear category by matrices to the one by
profunctors: an object goes to the presheaf of its morphisms from the objects of `C`. -/
def comparison : EnrichedFunctor (ModuleCat.{u} k) (cauchyCompletion k C)
    (enrichedCauchyCompletion (ModuleCat.{u} k) C) :=
  toCauchy (cauchyCompletion.restrictedYoneda k C) fun P =>
    (hasProfunctorRightAdjoint_presheaf_iff _).2
      (cauchyCompletion.isCompactProjective_restrictedYoneda k C P)

theorem isEquivalence_comparison : (comparison k C).IsEquivalence where
  essSurj X := by
    obtain ⟨Q, ⟨e⟩⟩ :=
      Functor.EssSurj.mem_essImage (F := cauchyCompletion.compactProjectiveFunctor k C)
        ⟨linearPresheaf X.1, (hasProfunctorRightAdjoint_presheaf_iff _).1 X.2⟩
    exact ⟨Q, ⟨ofIso ((Linear.IsCompactProjective k).ι.mapIso e)⟩⟩
  fullyFaithful P Q := by
    have h : IsIso (ModuleCat.ofHom ((cauchyCompletion.restrictedYoneda k C).mapLinearMap k
        (X := P) (Y := Q))) := (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(cauchyCompletion.restrictedYoneda k C).map_injective,
        (cauchyCompletion.restrictedYoneda k C).map_surjective⟩
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (homIso _ _).isIso_hom

/-- On `C` the comparison functor is the Yoneda embedding. -/
def yonedaIso : yoneda k C ≅
    (linearFunctor (cauchyCompletion.incl k C)).comp (ModuleCat.{u} k) (comparison k C) :=
  EnrichedFunctor.isoMk (NatIso.ofComponents
    (fun x => ofIso (cauchyCompletion.restrictedYonedaInclIso k C
      (ForgetEnrichment.to (ModuleCat.{u} k) x)).symm) fun {x y} f => component_ext fun c => by
    let x' : C := ForgetEnrichment.to (ModuleCat.{u} k) x
    let y' : C := ForgetEnrichment.to (ModuleCat.{u} k) y
    let f' : x' ⟶ y' := (ForgetEnrichment.homTo (ModuleCat.{u} k) f).hom (1 : k)
    have h₁ : component ((yoneda k C).forget.map f) c =
        ((Linear.yonedaModule k C).map f').hom.app c :=
      homIso_hom_π _ _ c _
    have h₂ : component (((linearFunctor (cauchyCompletion.incl k C)).comp (ModuleCat.{u} k)
        (comparison k C)).forget.map f) c = ((cauchyCompletion.restrictedYoneda k C).map
          ((cauchyCompletion.incl k C).map f')).hom.app c :=
      homIso_hom_π _ _ c _
    refine (component_comp _ _ c).trans (Eq.trans ?_ (component_comp _ _ c).symm)
    rw [h₁, h₂]
    refine (congrArg (_ ≫ ·) (component_ofHom _ c)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (component_ofHom _ c)).symm)
    exact ModuleCat.hom_ext (LinearMap.ext fun h => (cauchyCompletion.incl k C).map_comp h f'))

/-- **The two Cauchy completions of a small linear category agree.**  The category of idempotent
matrices over `C` is equivalent, as a category enriched in `k`-modules, to the category of the
presheaves of modules on `C` that have a right adjoint as profunctors from the point to `C`.  The
equivalence takes an object `x` of `C` to the presheaf `c ↦ C(c, x)`, naturally in `x`. -/
theorem exists_isEquivalence :
    ∃ Φ : EnrichedFunctor (ModuleCat.{u} k) (cauchyCompletion k C)
        (enrichedCauchyCompletion (ModuleCat.{u} k) C),
      Φ.IsEquivalence ∧ Nonempty ((linearFunctor (cauchyCompletion.incl k C)).comp
        (ModuleCat.{u} k) Φ ≅ yoneda k C) :=
  ⟨comparison k C, isEquivalence_comparison k C, ⟨(yonedaIso k C).symm⟩⟩

end Supplements.CauchyAgreement
