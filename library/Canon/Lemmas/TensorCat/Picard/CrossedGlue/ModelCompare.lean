/-
Models of gluing data related by module equivalences.
-/
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonInduced
import Canon.Lemmas.TensorCat.GradedExtension.FrameTwist
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelCentral

/-!
# Comparing models of gluing data

Let `P`, `P'` be models of gluing data `D`, `D'`, and let module equivalences `Φ g` with induced
isomorphisms of the products carry the associativity isomorphisms of `D` to those of `D'` up to a
unital `ω`. Then the extensions are related by a twisted equivalence that carries the one central
structure to the other.

* `TensorCat.GradedExtension.TwistedEquiv.CarriesCentral`: central structures go to each other.
* `TensorCat.GradedExtension.CentralStructure.β_tensorHom`: naturality in both objects at once.
* `TensorCat.ModuleGluingData.Model.exists_twistedEquiv`: the twisted equivalence.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear GradedExtension

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G]

/-- A twisted equivalence carries the half-braidings with the trivial component of the one
central structure to those of the other. -/
def GradedExtension.TwistedEquiv.CarriesCentral {ω : G → G → G → kˣ} {E E' : GradedExtension C G}
    (e : TwistedEquiv ω E E') (κ : E.CentralStructure) (κ' : E'.CentralStructure) : Prop :=
  ∀ (X U : E.total.carrier) (hU : E.grading.component 1 U),
    (e.tensorIso X U).inv ≫
        ((κ'.σ (e.functor.obj X)).β (e.functor.obj U) (e.map_component 1 U hU)).hom =
      e.functor.map ((κ.σ X).β U hU).hom ≫ (e.tensorIso U X).inv

/-- Half-braidings of a central structure commute with tensor products of morphisms. -/
theorem GradedExtension.CentralStructure.β_tensorHom {E : GradedExtension C G}
    (κ : E.CentralStructure) {X X' U U' : E.total.carrier} (f : X ⟶ X') (h : U ⟶ U')
    (hU : E.grading.component 1 U) (hU' : E.grading.component 1 U') :
    ((κ.σ X).β U hU).hom ≫ (h ⊗ₘ f) = (f ⊗ₘ h) ≫ ((κ.σ X').β U' hU').hom := by
  rw [MonoidalCategory.tensorHom_def f, Category.assoc, (κ.σ X').naturality hU hU' h,
    reassoc_of% κ.naturality f U hU, ← MonoidalCategory.tensorHom_def']

variable [IsSemisimple C.carrier] {D D' : ModuleGluingData C G}

namespace ModuleGluingData.Model

/-- A model as a frame of its extension over the products of the data. -/
abbrev frame (P : D.Model) :
    P.extension.Frame (M := fun g => (D.module g).revBimod) fun p => D.product p where
  map := P.comp
  full := P.comp_full
  faithful := P.comp_faithful
  essImage := P.comp_essImage
  cmp p := P.comparison p

variable {ω : G → G → G → kˣ} {P : D.Model} {P' : D'.Model}
  {Φ : ∀ g, (D.module g).revBimod ⟶ (D'.module g).revBimod}

/-- An equivalence that carries the lineators of the comparisons through module functors carries
the central structures to each other. -/
theorem carriesCentral (e : TwistedEquiv ω P.extension P'.extension)
    (η : ∀ g, intoTotal (P.comp g) ⋙ e.functor ≅ intoTotal (Φ g ≫ P'.comp g))
    (hmod : ∀ g, @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier)
      (D.module g) (D'.module g) (Φ g))
    (hl : ∀ g b m, e.toTensorator.CarriesLeft η (fun b => e.inclIso.app b) g b m)
    (hr : ∀ g m b, e.toTensorator.CarriesRight η (fun b => e.inclIso.app b) g m b) :
    e.CarriesCentral P.central P'.central := by
  intro X U hU
  have := e.isRightExactLinear.1
  obtain ⟨b, ⟨i⟩⟩ : ∃ b, Nonempty (P.extension.incl.obj b ≅ U) :=
    ⟨_, ⟨P.preimageIso U hU⟩⟩
  refine P.isCover.hom_ext (tensorRight U ⋙ e.functor) fun g m f => ?_
  let κ := P.central
  let κ' := P'.central
  have hb := (P.extension.ι.obj b).property
  have hb' := (P'.extension.ι.obj b).property
  have hFU := e.map_component 1 U hU
  have hFb := e.map_component 1 _ hb
  -- the case of a value on a component and an object of `C`
  have key : (e.tensorIso ((P.compFunctor g).obj m) (P.extension.incl.obj b)).inv ≫
      ((κ'.σ (e.functor.obj ((P.compFunctor g).obj m))).β
        (e.functor.obj (P.extension.incl.obj b)) hFb).hom =
      e.functor.map ((κ.σ ((P.compFunctor g).obj m)).β (P.extension.incl.obj b) hb).hom ≫
        (e.tensorIso (P.extension.incl.obj b) ((P.compFunctor g).obj m)).inv := by
    rw [← cancel_mono ((MonoidalCategory.tensorIso (e.inclIso.app b) ((η g).app m)).hom),
      ← cancel_epi (e.functor.map (rightLineator (P.comp g) m b))]
    simp only [MonoidalCategory.tensorIso_hom, Iso.app_hom, Category.assoc]
    have h := hl g b m
    have h' := hr g m b
    unfold Tensorator.CarriesLeft at h
    unfold Tensorator.CarriesRight at h'
    erw [κ'.β_tensorHom ((η g).hom.app m) (e.inclIso.hom.app b) hFb hb',
      ← reassoc_of% h', P.central_β_comp, ← Functor.map_comp_assoc,
      P.rightLineator_exchangeIso g m b, ← h, P'.central_β_comp g ((Φ g).toFunctor.obj m) b,
      rightLineator_comp, leftLineator_comp, hmod g m b]
    erw [Category.assoc, P'.rightLineator_exchangeIso g ((Φ g).toFunctor.obj m) b]
    rfl
  change e.functor.map (f ▷ U) ≫ _ = e.functor.map (f ▷ U) ≫ _
  rw [← cancel_epi (e.functor.map ((P.compFunctor g).obj m ◁ i.hom)), ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, whisker_exchange, ← MonoidalCategory.tensorHom_def,
    reassoc_of% e.toTensorator.tensorIso_inv_naturality, MonoidalCategory.tensorHom_def',
    Category.assoc, κ'.naturality (e.functor.map f) _ hFU,
    reassoc_of% (κ'.σ _).naturality hFb hFU (e.functor.map i.hom)]
  erw [reassoc_of% key, ← MonoidalCategory.tensorHom_def, ← e.toTensorator.tensorIso_inv_naturality,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  erw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def',
    ← reassoc_of% (κ.σ ((P.compFunctor g).obj m)).naturality hb hU i.hom]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (κ.naturality f U hU))).symm

variable (P P')

/-- Models of data related by module equivalences that carry the associativity isomorphisms to
each other up to `ω` are related by a twisted equivalence that carries one central structure to
the other. -/
theorem exists_twistedEquiv [Finite G]
    (hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence)
    (hmod : ∀ g, @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier)
      (D.module g) (D'.module g) (Φ g))
    (θ : ∀ {g h f : G} (p : g * h = f) (u : (D.module g).revBimod.carrier)
      (v : (D.module h).revBimod.carrier),
      (Φ f).toFunctor.obj (((D.product p).functor.functor.obj u).obj v) ≅
        ((D'.product p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj
          ((Φ h).toFunctor.obj v))
    (hθ : ∀ {g h f : G} (p : g * h = f),
      (D.product p).IsInducedIso (D'.product p) (Φ g) (Φ h) (Φ f) (θ p))
    (hω₁ : ∀ g h, ω 1 g h = 1) (hω₂ : ∀ g h, ω g 1 h = 1)
    (hassoc : ∀ {g h l gh hl f : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = f)
      (q' : g * hl = f) (u : (D.module g).revBimod.carrier) (v : (D.module h).revBimod.carrier)
      (x : (D.module l).revBimod.carrier),
      (θ p' _ x).hom ≫ ((D'.product p').functor.functor.map (θ p u v).hom).app _ ≫
          ((D'.assoc p q p' q').iso ((Φ g).toFunctor.obj u) ((Φ h).toFunctor.obj v)
            ((Φ l).toFunctor.obj x)).hom =
        (ω g h l : k) • ((Φ f).toFunctor.map ((D.assoc p q p' q').iso u v x).hom ≫
          (θ q' u _).hom ≫
            ((D'.product q').functor.functor.obj ((Φ g).toFunctor.obj u)).map (θ q v x).hom)) :
    ∃ (e : TwistedEquiv ω P.extension P'.extension)
      (η : ∀ g, intoTotal (P.comp g) ⋙ e.functor ≅ intoTotal (Φ g ≫ P'.comp g)),
      e.CarriesCentral P.central P'.central ∧
        (∀ g b m, e.toTensorator.CarriesLeft η (fun b => e.inclIso.app b) g b m) ∧
        ∀ g m b, e.toTensorator.CarriesRight η (fun b => e.inclIso.app b) g m b := by
  obtain ⟨e, η, -, hl, hr⟩ := P.frame.exists_twistedEquiv (P'.frame.precomp Φ hΦ @hθ) hω₁ hω₂
    fun {g h l gh hl f} p q p' q' u v x => by
      have := hΦ f
      have hfull := P'.comp_full f
      have hfaith := P'.comp_faithful f
      have : (intoTotal (Φ f ≫ P'.comp f)).Full :=
        inferInstanceAs ((Φ f).toFunctor ⋙ intoTotal (P'.comp f)).Full
      have : (intoTotal (Φ f ≫ P'.comp f)).Faithful :=
        inferInstanceAs ((Φ f).toFunctor ⋙ intoTotal (P'.comp f)).Faithful
      refine Comparison.assocMap_precomp_eq_smul (hθ p) (hθ p') (hθ q) (hθ q')
        (P'.comparison p) (P'.comparison p') (P'.comparison q) (P'.comparison q') ?_
      rw [P'.assocMap_eq p q p' q', P.assocMap_eq p q p' q']
      exact hassoc p q p' q' u v x
  exact ⟨e, η, carriesCentral e η hmod hl hr, hl, hr⟩

end ModuleGluingData.Model

end TensorCat

end
