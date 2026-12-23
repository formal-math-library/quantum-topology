/-
Twisting by a nonzero class moves every extension with a given lift.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Canon.Lemmas.TensorCat.GradedExtension.PentagonCocycle
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionRealisation
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedTwistEquiv
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelCompareConverse
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardClosed
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Transport
import Canon.Lemmas.TensorCat.Picard.InvertibleModuleBimodule

/-!
# Twisting acts freely

A twisted equivalence of an extension with lift `L` with itself restricts on each component to a
module functor that carries the double braidings to themselves, hence is isomorphic to the
identity. The comparisons it pushes forward are then scalar multiples of the original ones, so
the twist is the coboundary of these scalars.

* `TensorCat.GradedExtension.CentralStructure.model_central_β`: the central structure of the
  model of an extension with central structure is the given one.
* `TensorCat.LiftedExtension.TwistEquiv.twistedEquiv`: a twisted equivalence of lifted extensions
  as one of the underlying extensions.
* `TensorCat.LiftedExtension.TwistEquiv.map_twist`: on a component it carries the twist of the
  one realisation to that of the other.
* `TensorCat.LiftedExtension.exists_coboundary_of_twistEquiv`: twisting acts freely, the twist
  of a twisted equivalence of an extension with itself being a coboundary.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear GradedExtension

universe w t

/-- The double braidings commute with a functor when its two braidings do, in a monoidal
category. -/
private theorem twist_square {A : Type*} [Category A] [MonoidalCategory A]
    {U W X B P₀ P PW Q₀ Q UX XU PX QX : A}
    {fb : UX ⟶ XU} {fc : XU ⟶ PX} {fl : PX ⟶ QX} {tU : UX ⟶ U ⊗ X} {tX : XU ⟶ X ⊗ U}
    {tP : PX ⟶ P₀ ⊗ X} {tQ : QX ⟶ Q₀ ⊗ X} {fl₀ : P₀ ⟶ Q₀} {θ : U ⟶ W} {η : X ⟶ B}
    {n : P₀ ⟶ P} {p : P ⟶ PW} {l : PW ⟶ Q} {θQ : Q₀ ⟶ Q} {b' : U ⊗ X ⟶ X ⊗ U}
    {c' : X ⊗ U ⟶ P ⊗ X} {d : W ⊗ X ⟶ PW ⊗ X} {d' : W ⊗ B ⟶ PW ⊗ B}
    (hn : fl ≫ tQ = tP ≫ fl₀ ▷ X) (hl : fl₀ ≫ θQ = n ≫ p ≫ l)
    (hc : fc ≫ tP ≫ n ▷ X = tX ≫ c') (hb : fb ≫ tX = tU ≫ b')
    (h₁ : θ ▷ X ≫ d = (b' ≫ c') ≫ p ▷ X) (h₂ : W ◁ η ≫ d' = d ≫ PW ◁ η) :
    tU ≫ (θ ⊗ₘ η) ≫ d' ≫ l ▷ B = ((fb ≫ fc) ≫ fl) ≫ tQ ≫ (θQ ⊗ₘ η) := by
  rw [MonoidalCategory.tensorHom_def θ, MonoidalCategory.tensorHom_def θQ]
  simp only [Category.assoc]
  rw [reassoc_of% hn, ← comp_whiskerRight_assoc, hl, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc, reassoc_of% hc, reassoc_of% hb, reassoc_of% h₂,
    reassoc_of% h₁, whisker_exchange]

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

variable {G : Type t} [Group G]

/-- The central structure of the model of an extension with central structure is the given
one. -/
theorem GradedExtension.CentralStructure.model_central_β [IsSemisimple C.carrier]
    {E : GradedExtension C G} (κ : E.CentralStructure) (X U : κ.model.extension.total.carrier)
    (hU : κ.model.extension.grading.component 1 U) :
    ((κ.model.central.σ X).β U hU).hom = ((κ.σ X).β U hU).hom := by
  let P := κ.model
  refine κ.model.isCover.hom_ext (tensorRight U) fun g m f => ?_
  change f ▷ U ≫ _ = f ▷ U ≫ _
  refine (P.central.naturality f U hU).trans ((congrArg (· ≫ U ◁ f) ?_).trans
    (κ.naturality f U hU).symm)
  have hb := (E.ι.obj (P.preimageObj U hU)).property
  refine (cancel_epi ((P.compFunctor g).obj m ◁ (P.preimageIso U hU).hom)).1 ?_
  refine ((P.central.σ _).naturality hb hU (P.preimageIso U hU).hom).trans
    ((congrArg (· ≫ _ ▷ _) ((P.central_β_comp g m _).trans ?_)).trans
      ((κ.σ _).naturality hb hU (P.preimageIso U hU).hom).symm)
  refine (cancel_epi (GradedExtension.rightLineator (P.comp g) m (P.preimageObj U hU))).1
    ((P.rightLineator_exchangeIso g m _).trans ?_)
  refine (κ.leftLineator_comp _ _).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (κ.rightLineator_comp m (P.preimageObj U hU))).symm)
  exact (Iso.inv_hom_id _).symm

namespace LiftedExtension

variable {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  {Y Y' : LiftedExtension L} {ω : G → G → G → kˣ}

namespace TwistEquiv

/-- The twisted equivalence of the underlying extensions. -/
@[reducible]
def twistedEquiv (t : TwistEquiv ω Y Y') : GradedExtension.TwistedEquiv ω Y.graded Y'.graded where
  functor := t.functor
  isRightExactLinear :=
    haveI := t.isLinearEquivalence.2
    ⟨t.isLinearEquivalence.1.fst, t.isLinearEquivalence.1.snd, inferInstance⟩
  tensorIso := t.tensorIso
  tensorIso_naturality := t.tensorIso_naturality
  tensorIso_assoc := t.tensorIso_assoc
  isEquivalence := t.isLinearEquivalence.2
  map_component := t.map_component
  inclIso := t.inclIso
  inclIso_tensor := t.inclIso_tensor

/-- It carries the central structures to each other. -/
theorem carriesCentral (t : TwistEquiv ω Y Y')
    (hc : t.toTensorator.CarriesTrivialBraiding) :
    t.twistedEquiv.CarriesCentral Y.central Y'.central := fun Z U hU => by
  change (t.tensorIso Z U).inv ≫
      (Y'.crossed.trivialBraiding _ (t.map_component 1 U hU) (t.functor.obj Z)).inv =
    t.functor.map (Y.crossed.trivialBraiding U hU Z).inv ≫ (t.tensorIso U Z).inv
  rw [Iso.comp_inv_eq, Category.assoc, ← hc U hU Z, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

variable [IsSemisimple C.carrier]

/-- A functor between components through which it factors, lineators included, carries the double
braidings identified through `L` to each other. -/
theorem map_twist (t : TwistEquiv ω Y Y') (hc : t.toTensorator.CarriesTrivialBraiding) (g : G)
    (F : (Y.graded.componentModule g).revBimod ⟶ (Y'.graded.componentModule g).revBimod)
    (η : intoTotal (Y.central.comp g) ⋙ t.functor ≅ intoTotal (F ≫ Y'.central.comp g))
    (hl : ∀ b m, η.hom.app (b ⊙ₗ m) ≫ GradedExtension.leftLineator (F ≫ Y'.central.comp g) b m =
      t.functor.map (GradedExtension.leftLineator (Y.central.comp g) b m) ≫
        (t.tensorIso _ _).inv ≫ (t.inclIso.hom.app b ⊗ₘ η.hom.app m))
    (b : C.carrier) (m : (Y.graded.componentModule g).carrier) :
    letI := F.leftLinear
    δₗ (LiftRealisation.revUnderlying F) b m ≫
        (Y'.twist g b ((LiftRealisation.revUnderlying F).obj m)).hom =
      (LiftRealisation.revUnderlying F).map (Y.twist g b m).hom ≫
        δₗ (LiftRealisation.revUnderlying F) ((autFunctor L g).obj b) m := by
  let := F.leftLinear
  have hl' : ∀ (b : C.carrier) (m : (Y.graded.componentModule g).revBimod.carrier),
      η.hom.app (b ⊙ₗ m) ≫ (δₗ (LiftRealisation.revUnderlying F) b m).hom =
        (t.tensorIso _ _).inv ≫ (t.inclIso.hom.app b ⊗ₘ η.hom.app m) := fun b m => by
    have h := hl b m
    erw [leftLineator_comp, Y'.central.leftLineator_comp, Y.central.leftLineator_comp] at h
    erw [t.functor.map_id, Category.id_comp, Category.comp_id] at h
    exact h
  refine ObjectProperty.hom_ext _ ((cancel_epi (η.hom.app (b ⊙ₗ m))).1 ?_)
  change η.hom.app (b ⊙ₗ m) ≫ (δₗ (LiftRealisation.revUnderlying F) b m).hom ≫
      (Y'.twistHom g b ((LiftRealisation.revUnderlying F).obj m).obj
        ((LiftRealisation.revUnderlying F).obj m).property).hom =
    η.hom.app (b ⊙ₗ m) ≫
      (intoTotal (F ≫ Y'.central.comp g)).map (Y.twist g b m).hom ≫
        (δₗ (LiftRealisation.revUnderlying F) ((autFunctor L g).obj b) m).hom
  erw [← reassoc_of% η.hom.naturality (Y.twist g b m).hom,
    hl' ((autFunctor L g).obj b) m]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hl' b m)).trans
    ((Category.assoc _ _ _).trans ?_))
  have hb := Y.graded.incl_obj_mem b
  have hb' := Y'.graded.incl_obj_mem b
  have hn := t.tensorIso_naturality (Y.liftObjIso g b).hom (𝟙 m.obj)
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at hn
  change (t.tensorIso _ _).inv ≫ (t.inclIso.hom.app b ⊗ₘ η.hom.app m) ≫
      (Y'.crossed.doubleBraidingOne g _ hb' _ _).hom ≫ (Y'.liftObjIso g b).hom ▷ _ =
    t.functor.map (((Y.crossed.trivialBraiding _ hb m.obj).hom ≫
        (Y.crossed.braiding g m.obj m.property _).hom) ≫ (Y.liftObjIso g b).hom ▷ m.obj) ≫
      (t.tensorIso _ _).inv ≫ (t.inclIso.hom.app _ ⊗ₘ η.hom.app m)
  rw [Functor.map_comp, Functor.map_comp]
  refine twist_square ?_ (t.inclIso_lift g b) (t.map_braiding g m.obj m.property _)
    (hc _ hb m.obj)
    (Y'.crossed.doubleBraidingOne_naturality_left g (t.map_component 1 _ hb) hb'
      (t.inclIso.hom.app b) _ (t.map_component g m.obj m.property))
    (Y'.crossed.doubleBraidingOne_naturality_right g _ hb' (t.map_component g m.obj m.property)
      ((LiftRealisation.revUnderlying F).obj m).property (η.hom.app m))
  exact (Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans
    ((congrArg ((t.tensorIso _ _).inv ≫ ·) hn).trans (Iso.inv_hom_id_assoc _ _))).symm)

end TwistEquiv

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- **Twisting acts freely**: the twist of a twisted equivalence of an extension with itself is a
coboundary. -/
theorem exists_coboundary_of_twistEquiv [Finite G] (hC : HasTrivialMugerCenter C.carrier)
    (hω : IsUnitalCocycle ω) (t : TwistEquiv ω Y Y) : ∃ β : G → G → kˣ,
      ∀ g h l, ω g h l = β g h * β (g * h) l * (β h l * β g (h * l))⁻¹ := by
  obtain ⟨-, hω₁, hω₂, hω₃⟩ := hω
  have := Y.extension.total.isFusion
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨a⟩ := Y.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
    Y.extension.isFaithful
  have hc : t.toTensorator.CarriesTrivialBraiding :=
    t.carriesTrivialBraiding a fun b => ⟨hω₁ 1 b, hω₁ b 1, hω₂ b 1⟩
  let e := t.twistedEquiv
  have he : e.CarriesCentral Y.central.model.central Y.central.model.central := fun X U hU => by
    erw [Y.central.model_central_β, Y.central.model_central_β]
    exact t.carriesCentral hc X U hU
  obtain ⟨Φ, η, θ, hΦ, hmod, hθ, -, hl, hr⟩ :=
    ModuleGluingData.Model.exists_moduleEquivalences Y.central.model Y.central.model e he
      hω₁ hω₂ hω₃
  let R := Y.realisation ⟨inferInstance, hC⟩
  let Ψ : LiftRealisation.Comparison R R :=
    ⟨Φ, hmod, hΦ, fun g => t.map_twist hc g (Φ g) (η g) (hl g), fun p => ⟨θ p, hθ p⟩⟩
  let I : LiftRealisation.Comparison R R :=
    ⟨fun g => 𝟙 _, fun g => @SemisimpleModuleCat.isModuleFunctor_id k _ C
        (reverseBraiding C.carrier) (R.module g),
      fun g => inferInstanceAs (𝟭 (R.module g).carrier).IsEquivalence,
      fun g b m => (Category.id_comp _).trans (Category.comp_id _).symm,
      fun p => ⟨_, (R.product p).isInducedIso_refl⟩⟩
  let ψ (g : G) := (LiftRealisation.Comparison.nonempty_iso hC Ψ I g).some
  let ψ' (g : G) : Φ g ≫ Y.central.comp g ≅ Y.central.comp g :=
    Bicategory.whiskerRightIso (ψ g) (Y.central.comp g) ≪≫
      Bicategory.leftUnitor (Y.central.comp g)
  let η' (g : G) : intoTotal (Y.central.comp g) ⋙ e.functor ≅ intoTotal (Y.central.comp g) :=
    η g ≪≫ { hom := (ψ' g).hom.1
             inv := (ψ' g).inv.1
             hom_inv_id := congrArg Subtype.val (ψ' g).hom_inv_id
             inv_hom_id := congrArg Subtype.val (ψ' g).inv_hom_id }
  have hl' : ∀ g b m, e.toTensorator.CarriesLeft η' (fun b => e.inclIso.app b) g b m :=
    fun g b m => by
    have h := hl g b m
    unfold Tensorator.CarriesLeft at h ⊢
    change ((η g).hom.app (b ⊙ₗ m) ≫ (ψ' g).hom.1.app (b ⊙ₗ m)) ≫
        GradedExtension.leftLineator (Y.central.comp g) b m =
      t.functor.map (GradedExtension.leftLineator (Y.central.comp g) b m) ≫
        (t.tensorIso _ _).inv ≫
          (t.inclIso.hom.app b ⊗ₘ ((η g).hom.app m ≫ (ψ' g).hom.1.app m))
    refine (Category.assoc _ _ _).trans ((congrArg ((η g).hom.app _ ≫ ·)
      ((ψ' g).hom.2.1 b m).symm).trans ?_)
    erw [reassoc_of% h, tensorHom_comp_whiskerLeft]
    rfl
  have hr' : ∀ g m b, e.toTensorator.CarriesRight η' (fun b => e.inclIso.app b) g m b :=
    fun g m b => by
    have h := hr g m b
    unfold Tensorator.CarriesRight at h ⊢
    change ((η g).hom.app (m ⊙ᵣ b) ≫ (ψ' g).hom.1.app (m ⊙ᵣ b)) ≫
        GradedExtension.rightLineator (Y.central.comp g) m b =
      t.functor.map (GradedExtension.rightLineator (Y.central.comp g) m b) ≫
        (t.tensorIso _ _).inv ≫
          (((η g).hom.app m ≫ (ψ' g).hom.1.app m) ⊗ₘ t.inclIso.hom.app b)
    refine (Category.assoc _ _ _).trans ((congrArg ((η g).hom.app _ ≫ ·)
      ((ψ' g).hom.2.2 m b).symm).trans ?_)
    erw [reassoc_of% h, tensorHom_comp_whiskerRight]
    rfl
  have hmem : ∀ g u, Y.graded.grading.component g ((intoTotal (Y.central.comp g)).obj u) :=
    fun _ u => u.property
  let κ {g h f : G} (p : g * h = f) :
      Comparison (Y.central.product p) (Y.central.comp g) (Y.central.comp h) (Y.central.comp f) :=
    e.toTensorator.pushComparisons η' (fun b => e.inclIso.app b) hl' hr' hmem hω₁ hω₂ hω₃
      (fun p => Y.central.comparison p) p
  have hinv : ∀ g, (Y.graded.componentModule g).revBimod.IsInvertible := fun g =>
    @SemisimpleModuleCat.IsInvertible.toBimod k _ _ _ C (reverseBraiding C.carrier) _ (R.module g)
      (hasTrivialMugerCenter_reverseBraiding hC) (R.isInvertible g)
  have hfull : ∀ g, (intoTotal (Y.central.comp g)).Full := Y.central.model.comp_full
  have hfaith : ∀ g, (intoTotal (Y.central.comp g)).Faithful := Y.central.model.comp_faithful
  choose β hβ using fun g h : G =>
    Comparison.exists_eq_smul (hinv (g * h)) (Y.central.comparison (rfl : g * h = g * h)) (κ rfl)
  have hβ' : ∀ {g h f : G} (p : g * h = f) u v,
      ((κ p).iso u v).hom = (β g h : k) • ((Y.central.comparison p).iso u v).hom :=
    fun {g h f} p => by subst p; exact hβ g h
  refine ⟨β, fun g h l => Units.ext ?_⟩
  have q : g * (h * l) = g * h * l := (mul_assoc g h l).symm
  obtain ⟨u, v, x, s, hne⟩ := BimodClass.exists_quad_not_isZero
    (M := fun g => (Y.graded.componentModule g).revBimod) (t := fun p => Y.central.product p)
    hinv (rfl : g * h = g * h) (rfl : g * h * l = g * h * l) (mul_one (g * h * l))
  have hne' : ¬ IsZero (((Y.central.product (rfl : g * h * l = g * h * l)).functor.functor.obj
      (((Y.central.product (rfl : g * h = g * h)).functor.functor.obj u).obj v)).obj x) :=
    fun hz => hne (by
      obtain ⟨_, _, -⟩ := (Y.central.product (mul_one (g * h * l))).functor.isRightExactBilinear.2 s
      exact ((Y.central.product (mul_one (g * h * l))).functor.functor.flip.obj s).map_isZero hz)
  refine BimodClass.smul_iso_hom_injective hne' (Comparison.assocMap (Y.central.comparison rfl)
    (Y.central.comparison rfl) (Y.central.comparison rfl) (Y.central.comparison q) u v x) ?_
  exact (e.toTensorator.assocMap_pushComparisons η' (fun b => e.inclIso.app b) hl' hr' hmem hω₁
      hω₂ hω₃ (fun p => Y.central.comparison p) rfl rfl rfl q u v x).symm.trans
    (Comparison.assocMap_of_eq_smul (hβ' rfl) (hβ' rfl) (hβ' rfl) (hβ' q) u v x)

end LiftedExtension

end TensorCat

end
