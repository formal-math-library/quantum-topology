/-
Module equivalences between the data of models related by a twisted equivalence.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Component
import Canon.Lemmas.TensorCat.GradedExtension.TensoratorPush
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelCompare

/-!
# Module equivalences from a twisted equivalence of models

A twisted equivalence between models of `D` and `D'` that carries the central structures to each
other restricts to module equivalences `Φ g` of the module categories, with induced isomorphisms
of the products that carry the associativity isomorphisms of `D` to those of `D'` up to the
twist.

* `TensorCat.ModuleGluingData.Model.exists_componentEquivalence`: the restriction to a degree.
* `TensorCat.ModuleGluingData.Model.exists_moduleFunctor`: it is a functor of module categories.
* `TensorCat.ModuleGluingData.Model.exists_moduleEquivalences`: the equivalences.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear GradedExtension

universe w t

/-- The associator of an action at two units followed by the unitor is the unitor. -/
private theorem actionAssocIso_unit {A X : Type*} [Category A] [MonoidalCategory A] [Category X]
    [MonoidalLeftAction A X] (x : X) :
    (αₗ (𝟙_ A) (𝟙_ A) x).hom ≫ 𝟙_ A ⊴ₗ (λₗ x).hom = (λ_ (𝟙_ A)).hom ⊵ₗ x := by
  rw [MonoidalCategory.unitors_equal, MonoidalLeftAction.rightUnitor_actionHom (𝟙_ A) x]

/-- Natural associative lineators are unital. -/
private theorem lineator_unitality_of_associativity {A M N : Type*} [Category A]
    [MonoidalCategory A] [Category M] [Category N] [MonoidalLeftAction A M] [MonoidalLeftAction A N] (F : M ⥤ N)
    (e : ∀ (c : A) (m : M), F.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.obj m)
    (naturality_left : ∀ {c c' : A} (f : c ⟶ c') (m : M),
      F.map (f ⊵ₗ m) ≫ (e c' m).hom = (e c m).hom ≫ f ⊵ₗ F.obj m)
    (naturality_right : ∀ (c : A) {m m' : M} (f : m ⟶ m'),
      F.map (c ⊴ₗ f) ≫ (e c m').hom = (e c m).hom ≫ c ⊴ₗ F.map f)
    (associativity : ∀ (c c' : A) (m : M),
      (e (c ⊗ c') m).hom ≫ (αₗ c c' (F.obj m)).hom =
        F.map (αₗ c c' m).hom ≫ (e c (c' ⊙ₗ m)).hom ≫ c ⊴ₗ (e c' m).hom) (m : M) :
    (e (𝟙_ A) m).hom ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom := by
  have ha := associativity (𝟙_ A) (𝟙_ A) m
  have h1 : 𝟙_ A ⊴ₗ ((e (𝟙_ A) m).hom ≫ (λₗ (F.obj m)).hom) =
      𝟙_ A ⊴ₗ F.map (λₗ m).hom := by
    rw [← cancel_epi (e (𝟙_ A) (𝟙_ A ⊙ₗ m)).hom,
      ← cancel_epi (F.map (αₗ (𝟙_ A) (𝟙_ A) m).hom),
      MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% ha, actionAssocIso_unit,
      ← naturality_right, ← naturality_left, ← Functor.map_comp_assoc, actionAssocIso_unit]
  rw [← Iso.eq_comp_inv]
  simpa [MonoidalLeftAction.unit_actionHomRight, cancel_mono, cancel_epi] using h1

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {G : Type t} [Group G] {D D' : ModuleGluingData C G}

namespace ModuleGluingData.Model

variable {ω : G → G → G → kˣ} (P : D.Model) (P' : D'.Model)

/-- A twisted equivalence restricts to equivalences of the module categories. -/
theorem exists_componentEquivalence (e : TwistedEquiv ω P.extension P'.extension) (g : G) :
    ∃ (Ψ : (D.module g).revBimod.carrier ⥤ (D'.module g).revBimod.carrier) (_ : Ψ.IsEquivalence),
      IsRightExactLinear k Ψ ∧
        Nonempty (P.compFunctor g ⋙ e.functor ≅ Ψ ⋙ P'.compFunctor g) := by
  have := e.isEquivalence
  have := e.isRightExactLinear.1
  let L := ObjectProperty.lift (P'.extension.grading.component g) (P.compFunctor g ⋙ e.functor)
    fun m => e.map_component g _ ((P.comp_essImage g _).2 (Functor.obj_mem_essImage _ m))
  have : L.EssSurj := ⟨fun y => by
    let x := e.functor.objPreimage y.obj
    have hx : P.extension.grading.component g x := by
      refine P.extension.grading.of_forall_hom_eq_zero fun b Z hb hZ f => ?_
      apply e.functor.map_injective
      rw [Functor.map_zero, ← cancel_epi (e.functor.objObjPreimageIso y.obj).inv, comp_zero]
      exact P'.extension.grading.eq_zero_of_ne (Ne.symm hb) y.property (e.map_component b Z hZ) _
    obtain ⟨m, ⟨i⟩⟩ := (P.comp_essImage g x).1 hx
    exact ⟨m, ⟨ObjectProperty.isoMk _
      (e.functor.mapIso i ≪≫ e.functor.objObjPreimageIso y.obj)⟩⟩⟩
  have : L.Full := inferInstanceAs (ObjectProperty.lift _ _ _).Full
  have : L.Faithful := inferInstanceAs (ObjectProperty.lift _ _ _).Faithful
  have : L.IsEquivalence := { }
  have hL : IsRightExactLinear k L := P'.extension.isRightExactLinear_of_comp_component_ι
    ((P.comp g).isRightExactLinear.comp e.isRightExactLinear)
  let K := P'.frame.corestrict g
  have hframe {M : G → FinBimodCat k C C} {c : ∀ {g h m : G}, g * h = m →
      FinBimodCat.Composite (M g) (M h) (M m)} (S : P'.extension.Frame c) :
      (S.corestrict g).IsEquivalence := inferInstance
  have : K.IsEquivalence := hframe P'.frame
  have hK : IsRightExactLinear k K := P'.extension.isRightExactLinear_of_comp_component_ι
    (P'.comp g).isRightExactLinear
  exact ⟨L ⋙ K.asEquivalence.inverse, inferInstance, hL.comp (hK.inverse K.asEquivalence),
    ⟨(Functor.leftUnitor (L ⋙ (P'.extension.grading.component g).ι)).symm ≪≫
      Functor.isoWhiskerLeft L (Functor.isoWhiskerRight K.asEquivalence.counitIso.symm
        (P'.extension.grading.component g).ι)⟩⟩

variable {P P'}

/-- An isomorphism that carries the left lineators through a module functor carries the right
ones, if the equivalence carries the central structures to each other. -/
theorem carriesRight_of_carriesLeft (e : TwistedEquiv ω P.extension P'.extension)
    (he : e.CarriesCentral P.central P'.central) (g : G)
    {F : (D.module g).revBimod ⟶ (D'.module g).revBimod}
    (hF : @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier)
      (D.module g) (D'.module g) F)
    (η : intoTotal (P.comp g) ⋙ e.functor ≅ intoTotal (F ≫ P'.comp g))
    (m : (D.module g).revBimod.carrier) (b : C.carrier)
    (hl : η.hom.app (b ⊙ₗ m) ≫ leftLineator (F ≫ P'.comp g) b m =
      e.functor.map (leftLineator (P.comp g) b m) ≫
        (e.tensorIso _ _).inv ≫ (e.inclIso.hom.app b ⊗ₘ η.hom.app m)) :
    η.hom.app (m ⊙ᵣ b) ≫ rightLineator (F ≫ P'.comp g) m b =
      e.functor.map (rightLineator (P.comp g) m b) ≫
        (e.tensorIso _ _).inv ≫ (η.hom.app m ⊗ₘ e.inclIso.hom.app b) := by
  have hb := (P.extension.ι.obj b).property
  have hb' := (P'.extension.ι.obj b).property
  refine (cancel_mono (P'.exchangeIso g (F.toFunctor.obj m) b).hom).1 ?_
  have hx : rightLineator (F ≫ P'.comp g) m b ≫ (P'.exchangeIso g (F.toFunctor.obj m) b).hom =
      leftLineator (F ≫ P'.comp g) b m := by
    rw [rightLineator_comp, leftLineator_comp, hF m b]
    erw [Category.assoc, P'.rightLineator_exchangeIso g (F.toFunctor.obj m) b]
    rfl
  have hy : (η.hom.app m ⊗ₘ e.inclIso.hom.app b) ≫
        (P'.exchangeIso g (F.toFunctor.obj m) b).hom =
      ((P'.central.σ (e.functor.obj ((P.compFunctor g).obj m))).β
        (e.functor.obj (P.extension.incl.obj b)) (e.map_component 1 _ hb)).hom ≫
          (e.inclIso.hom.app b ⊗ₘ η.hom.app m) := by
    erw [P'.central.β_tensorHom (η.hom.app m) (e.inclIso.hom.app b) (e.map_component 1 _ hb) hb',
      P'.central_β_comp g (F.toFunctor.obj m) b]
    rfl
  refine ((Category.assoc _ _ _).trans ((congrArg (η.hom.app _ ≫ ·) hx).trans hl)).trans ?_
  erw [Category.assoc, Category.assoc, hy,
    reassoc_of% he ((P.compFunctor g).obj m) (P.extension.incl.obj b) hb, P.central_β_comp,
    ← Functor.map_comp_assoc, P.rightLineator_exchangeIso g m b]
  rfl

/-- An isomorphism with a twisted equivalence makes an equivalence of module categories linear,
carrying the lineators to each other. -/
theorem exists_moduleFunctor (e : TwistedEquiv ω P.extension P'.extension)
    (he : e.CarriesCentral P.central P'.central) (hω : ∀ g h, ω 1 g h = 1) (g : G)
    (Ψ : (D.module g).revBimod.carrier ⥤ (D'.module g).revBimod.carrier)
    (hΨ : IsRightExactLinear k Ψ)
    (η : P.compFunctor g ⋙ e.functor ≅ Ψ ⋙ P'.compFunctor g) :
    ∃ F : (D.module g).revBimod ⟶ (D'.module g).revBimod,
      @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier)
        (D.module g) (D'.module g) F ∧
      F.toFunctor = Ψ ∧ ∃ η' : intoTotal (P.comp g) ⋙ e.functor ≅ intoTotal (F ≫ P'.comp g),
        (∀ b m, η'.hom.app (b ⊙ₗ m) ≫ leftLineator (F ≫ P'.comp g) b m =
          e.functor.map (leftLineator (P.comp g) b m) ≫
            (e.tensorIso _ _).inv ≫ (e.inclIso.hom.app b ⊗ₘ η'.hom.app m)) ∧
        ∀ m b, η'.hom.app (m ⊙ᵣ b) ≫ rightLineator (F ≫ P'.comp g) m b =
          e.functor.map (rightLineator (P.comp g) m b) ≫
            (e.tensorIso _ _).inv ≫ (η'.hom.app m ⊗ₘ e.inclIso.hom.app b) := by
  let δ : ∀ (b : C.carrier) (m : (D.module g).revBimod.carrier),
      Ψ.obj (b ⊙ₗ m) ≅ b ⊙ₗ Ψ.obj m := fun b m =>
    (P'.compFunctor g).preimageIso ((η.app (b ⊙ₗ m)).symm ≪≫
      e.functor.mapIso (asIso (leftLineator (P.comp g) b m)) ≪≫ (e.tensorIso _ _).symm ≪≫
        MonoidalCategory.tensorIso (e.inclIso.app b) (η.app m) ≪≫
          (asIso (leftLineator (P'.comp g) b (Ψ.obj m))).symm)
  have hδ : ∀ b m, η.hom.app (b ⊙ₗ m) ≫ (P'.compFunctor g).map (δ b m).hom ≫
      leftLineator (P'.comp g) b (Ψ.obj m) =
      e.functor.map (leftLineator (P.comp g) b m) ≫ (e.tensorIso _ _).inv ≫
        (e.inclIso.hom.app b ⊗ₘ η.hom.app m) := fun b m => by
    simp [δ]
  have nl : ∀ {b b' : C.carrier} (f : b ⟶ b') (m : (D.module g).revBimod.carrier),
      Ψ.map (f ⊵ₗ m) ≫ (δ b' m).hom = (δ b m).hom ≫ f ⊵ₗ Ψ.obj m := fun {b b'} f m => by
    apply (P'.compFunctor g).map_injective
    rw [← cancel_mono (leftLineator (P'.comp g) b' (Ψ.obj m)),
      ← cancel_epi (η.hom.app (b ⊙ₗ m))]
    simp only [Functor.map_comp, Category.assoc]
    erw [← reassoc_of% η.hom.naturality (f ⊵ₗ m), hδ, leftLineator_naturality_left (P'.comp g) f,
      reassoc_of% hδ b m]
    rw [← Functor.map_comp_assoc]
    erw [leftLineator_naturality_left (P.comp g) f m]
    rw [Functor.map_comp_assoc]
    erw [← e.toTensorator.tensorIso_inv_comp_whiskerRight, tensorHom_comp_whiskerRight,
      e.inclIso.hom.naturality f]
    rfl
  have nr : ∀ (b : C.carrier) {m m' : (D.module g).revBimod.carrier} (f : m ⟶ m'),
      Ψ.map (b ⊴ₗ f) ≫ (δ b m').hom = (δ b m).hom ≫ b ⊴ₗ Ψ.map f := fun b {m m'} f => by
    apply (P'.compFunctor g).map_injective
    rw [← cancel_mono (leftLineator (P'.comp g) b (Ψ.obj m')),
      ← cancel_epi (η.hom.app (b ⊙ₗ m))]
    simp only [Functor.map_comp, Category.assoc]
    erw [← reassoc_of% η.hom.naturality (b ⊴ₗ f), hδ, leftLineator_naturality (P'.comp g) b,
      reassoc_of% hδ b m]
    rw [← Functor.map_comp_assoc]
    erw [leftLineator_naturality (P.comp g) b f]
    rw [Functor.map_comp_assoc]
    erw [← e.toTensorator.tensorIso_inv_comp_whiskerLeft, tensorHom_comp_whiskerLeft,
      ← η.hom.naturality f]
    rfl
  have ha : ∀ (b b' : C.carrier) (m : (D.module g).revBimod.carrier), (δ (b ⊗ b') m).hom ≫
      (αₗ b b' (Ψ.obj m)).hom =
      Ψ.map (αₗ b b' m).hom ≫ (δ b (b' ⊙ₗ m)).hom ≫ b ⊴ₗ (δ b' m).hom := fun b b' m => by
    apply (P'.compFunctor g).map_injective
    rw [← cancel_mono (leftLineator (P'.comp g) b (b' ⊙ₗ Ψ.obj m) ≫
        (P'.extension.ι.obj b).obj ◁ leftLineator (P'.comp g) b' (Ψ.obj m)),
      ← cancel_epi (η.hom.app ((b ⊗ b') ⊙ₗ m))]
    simp only [Functor.map_comp, Category.assoc]
    erw [← GradedExtension.leftLineator_associativity (P'.comp g) b b' (Ψ.obj m),
      reassoc_of% hδ (b ⊗ b') m,
      ← reassoc_of% η.hom.naturality (αₗ b b' m).hom,
      reassoc_of% leftLineator_naturality (P'.comp g) b (δ b' m).hom,
      reassoc_of% hδ b (b' ⊙ₗ m)]
    erw [← MonoidalCategory.whiskerLeft_comp, tensorHom_comp_whiskerLeft, hδ b' m,
      e.toTensorator.tensorIso_inv_comp_whiskerLeft, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    erw [Category.assoc, ← GradedExtension.leftLineator_associativity (P.comp g) b b' m]
    simp only [Functor.map_comp, Category.assoc]
    erw [e.toTensorator.map_associator_tensorHom (P.extension.ι.obj b).property
      (P.extension.ι.obj b').property
      ((P.comp_essImage g _).2 (Functor.obj_mem_essImage _ m)) (hω 1 g)]
    erw [← reassoc_of% e.toTensorator.tensorIso_inv_comp_whiskerRight,
      reassoc_of% tensorHom_comp_whiskerRight]
    have ht : e.functor.map (Functor.OplaxMonoidal.δ P.extension.incl b b') ≫
        (e.tensorIso _ _).inv ≫ (e.inclIso.hom.app b ⊗ₘ e.inclIso.hom.app b') =
        e.inclIso.hom.app (b ⊗ b') ≫ Functor.OplaxMonoidal.δ P'.extension.incl b b' := by
      rw [← cancel_mono (Functor.LaxMonoidal.μ P'.extension.incl b b')]
      simp only [Category.assoc]
      erw [← e.inclIso_tensor b b', Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id,
        Category.id_comp, Functor.Monoidal.δ_μ]
      exact (Category.comp_id _).symm
    erw [ht]
    rfl
  let hlin : Ψ.LeftLinear C.carrier :=
    leftLinearOfLineator Ψ δ nl nr ha (lineator_unitality_of_associativity Ψ δ nl nr ha)
  let F := @SemisimpleModuleCat.moduleFunctor k _ C (reverseBraiding C.carrier) (D.module g)
    (D'.module g) Ψ hlin hΨ
  have hl : ∀ b m, η.hom.app (b ⊙ₗ m) ≫ leftLineator (F ≫ P'.comp g) b m =
      e.functor.map (leftLineator (P.comp g) b m) ≫
        (e.tensorIso _ _).inv ≫ (e.inclIso.hom.app b ⊗ₘ η.hom.app m) := hδ
  have hF : @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier)
      (D.module g) (D'.module g) F := fun _ _ => rfl
  exact ⟨F, hF, rfl, η, hl, fun m b => carriesRight_of_carriesLeft e he g hF η m b (hl b m)⟩

variable (P P')

/-- A twisted equivalence of models that carries the central structures to each other comes from
module equivalences whose induced isomorphisms of the products carry the associativity
isomorphisms of the one data to those of the other up to the twist. -/
theorem exists_moduleEquivalences (e : TwistedEquiv ω P.extension P'.extension)
    (he : e.CarriesCentral P.central P'.central) (hω₁ : ∀ g h, ω 1 g h = 1)
    (hω₂ : ∀ g h, ω g 1 h = 1) (hω₃ : ∀ g h, ω g h 1 = 1) :
    ∃ (Φ : ∀ g, (D.module g).revBimod ⟶ (D'.module g).revBimod)
      (η : ∀ g, intoTotal (P.comp g) ⋙ e.functor ≅ intoTotal (Φ g ≫ P'.comp g))
      (θ : ∀ {g h f : G} (p : g * h = f) (u : (D.module g).revBimod.carrier)
        (v : (D.module h).revBimod.carrier),
        (Φ f).toFunctor.obj (((D.product p).functor.functor.obj u).obj v) ≅
          ((D'.product p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj
            ((Φ h).toFunctor.obj v)),
      (∀ g, (Φ g).toFunctor.IsEquivalence) ∧
      (∀ g, @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier)
        (D.module g) (D'.module g) (Φ g)) ∧
      (∀ {g h f : G} (p : g * h = f),
        (D.product p).IsInducedIso (D'.product p) (Φ g) (Φ h) (Φ f) (θ p)) ∧
      (∀ {g h l gh hl f : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = f)
        (q' : g * hl = f) (u : (D.module g).revBimod.carrier) (v : (D.module h).revBimod.carrier)
        (x : (D.module l).revBimod.carrier),
        (θ p' _ x).hom ≫ ((D'.product p').functor.functor.map (θ p u v).hom).app _ ≫
            ((D'.assoc p q p' q').iso ((Φ g).toFunctor.obj u) ((Φ h).toFunctor.obj v)
              ((Φ l).toFunctor.obj x)).hom =
          (ω g h l : k) • ((Φ f).toFunctor.map ((D.assoc p q p' q').iso u v x).hom ≫
            (θ q' u _).hom ≫
              ((D'.product q').functor.functor.obj ((Φ g).toFunctor.obj u)).map (θ q v x).hom)) ∧
      (∀ g b m, e.toTensorator.CarriesLeft η (fun b => e.inclIso.app b) g b m) ∧
        ∀ g m b, e.toTensorator.CarriesRight η (fun b => e.inclIso.app b) g m b := by
  choose Ψ hΨ hlin hη using exists_componentEquivalence P P' e
  choose Φ hmod hΦΨ η hl hr using fun g =>
    exists_moduleFunctor e he hω₁ g (Ψ g) (hlin g) (hη g).some
  have hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence := fun g => (hΦΨ g).symm ▸ hΨ g
  have hmem : ∀ g u, P.extension.grading.component g ((intoTotal (P.comp g)).obj u) :=
    fun g u => (P.comp_essImage g _).2 (Functor.obj_mem_essImage _ u)
  let κ {g h f : G} (p : g * h = f) :
      Comparison (D.product p) (Φ g ≫ P'.comp g) (Φ h ≫ P'.comp h) (Φ f ≫ P'.comp f) :=
    e.toTensorator.pushComparisons η (fun b => e.inclIso.app b) hl hr hmem hω₁ hω₂ hω₃
      (fun p => P.comparison p) p
  let θ {g h f : G} (p : g * h = f) (u : (D.module g).revBimod.carrier)
      (v : (D.module h).revBimod.carrier) :
      (Φ f).toFunctor.obj (((D.product p).functor.functor.obj u).obj v) ≅
        ((D'.product p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj
          ((Φ h).toFunctor.obj v) :=
    (P'.compFunctor f).preimageIso ((κ p).iso u v ≪≫ ((P'.comparison p).iso _ _).symm)
  have hmap {g h f : G} (p : g * h = f) (u : (D.module g).revBimod.carrier)
      (v : (D.module h).revBimod.carrier) :
      (intoTotal (P'.comp f)).map (θ p u v).hom ≫ ((P'.comparison p).iso _ _).hom =
        ((κ p).iso u v).hom := by
    simp only [θ, Functor.preimageIso_hom, Functor.map_preimage]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))
  have hθ {g h f : G} (p : g * h = f) :
      (D.product p).IsInducedIso (D'.product p) (Φ g) (Φ h) (Φ f) (θ p) := by
    have := P'.comp_faithful f
    exact Comparison.isInducedIso_of_comparison (P'.comparison p) (κ p) (hmap p)
  have hκ {g h f : G} (p : g * h = f) : κ p = (P'.comparison p).precomp (hθ p) :=
    Comparison.ext' fun u v => (hmap p u v).symm
  refine ⟨Φ, η, @θ, hΦ, hmod, @hθ, fun {g h l gh hl' f} p q p' q' u v x => ?_, hl, hr⟩
  have := hΦ f
  have := P.comp_full f
  have := P.comp_faithful f
  have := P'.comp_full f
  have := P'.comp_faithful f
  have : (intoTotal (Φ f ≫ P'.comp f)).Full :=
    inferInstanceAs ((Φ f).toFunctor ⋙ intoTotal (P'.comp f)).Full
  have : (intoTotal (Φ f ≫ P'.comp f)).Faithful :=
    inferInstanceAs ((Φ f).toFunctor ⋙ intoTotal (P'.comp f)).Faithful
  have key : (Comparison.assocMap (κ p) (κ p') (κ q) (κ q') u v x).hom =
      (ω g h l : k) • (Comparison.assocMap (P.comparison p) (P.comparison p') (P.comparison q)
        (P.comparison q') u v x).hom :=
    e.toTensorator.assocMap_pushComparisons η (fun b => e.inclIso.app b) hl hr hmem hω₁ hω₂ hω₃
      (fun p => P.comparison p) p q p' q' u v x
  rw [hκ p, hκ p', hκ q, hκ q', P.assocMap_eq p q p' q'] at key
  have h := Comparison.assocMap_precomp (hP := hθ p) (hX := hθ p') (hQ := hθ q) (hY := hθ q')
    (kP := P'.comparison p) (kX := P'.comparison p') (kQ := P'.comparison q)
    (kY := P'.comparison q') u v x
  rw [key, P'.assocMap_eq p q p' q'] at h
  obtain ⟨_, _, -⟩ := (Φ f).isRightExactLinear
  rw [← h, Functor.map_smul, Linear.smul_comp]

end ModuleGluingData.Model

end TensorCat

end
