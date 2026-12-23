/-
Twisted equivalences of extensions with a lift, and the equivalences among them.
-/
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.Picard.TwistedTranslations
import Canon.Lemmas.TensorCat.Picard.TwistedUnit
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedFunctor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedTensoratorCompose
import Canon.TensorCat.Picard.LiftedExtension

/-!
# Twisted equivalences of extensions with a given lift

* `TensorCat.LiftedExtension.TwistEquiv.ofTensorator`: a twisted equivalence from a tensorator
  that carries the braidings of the trivial component to the same and fixes `C` and the lift;
  `LiftedExtension.lift_of_crossing` reads the last condition through the braidings.
* `TensorCat.LiftedExtension.TwistEquiv.trans`: composites.
* `TensorCat.LiftedExtension.isEquivalent_iff_nonempty_twistEquiv`: equivalences are twisted
  equivalences with trivial twist.
-/

noncomputable section

namespace TensorCat.LiftedExtension

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  {E E' E'' : LiftedExtension L} {ω ω' : G → G → G → kˣ}

/-- An isomorphism with the inclusions respects the identifications of the action with `L` when
it does so after braiding with the objects of each degree. -/
theorem lift_of_crossing
    (t : BraidedGCrossed.Tensorator ω E.extension.total.crossed E'.extension.total.crossed)
    {e : ∀ g : G, E.extension.total.crossed.action.F g ⋙ t.functor ≅
      t.functor ⋙ E'.extension.total.crossed.action.F g} (he : t.MapsBraiding e)
    (a' : ∀ g, Grading.Anchor k E'.extension.total.crossed.grading g)
    (θ : E.incl ⋙ t.functor ≅ E'.incl) (g : G) (b : C.carrier)
    (h : ∀ (X : E.extension.total.carrier) (hX : E.extension.total.crossed.grading.component g X),
      t.functor.map ((E.extension.total.crossed.braiding g X hX (E.incl.obj b)).hom ≫
          ((E.liftIso g).hom.app b).hom ▷ X) ≫
          (t.tensorIso (E.incl.obj ((autFunctor L g).obj b)) X).inv ≫
            θ.hom.app ((autFunctor L g).obj b) ▷ t.functor.obj X =
        (t.tensorIso X (E.incl.obj b)).inv ≫ t.functor.obj X ◁ θ.hom.app b ≫
          (E'.extension.total.crossed.braiding g (t.functor.obj X) (t.map_component g X hX)
              (E'.incl.obj b)).hom ≫
            ((E'.liftIso g).hom.app b).hom ▷ t.functor.obj X) :
    t.functor.map ((E.liftIso g).hom.app b).hom ≫ θ.hom.app ((autFunctor L g).obj b) =
      (e g).hom.app (E.incl.obj b) ≫
        (E'.extension.total.crossed.action.F g).map (θ.hom.app b) ≫
          ((E'.liftIso g).hom.app b).hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
  exact t.map_comp_eq_of_braiding (a' := a') he g (θ.hom.app b)
    (θ.hom.app ((autFunctor L g).obj b)) ((E.liftIso g).hom.app b).hom
    ((E'.liftIso g).hom.app b).hom h

namespace TwistEquiv

/-- The tensorator of a twisted equivalence. -/
@[reducible]
def toTensorator (t : TwistEquiv ω E E') :
    BraidedGCrossed.Tensorator ω E.extension.total.crossed E'.extension.total.crossed where
  functor := t.functor
  additive := t.isLinearEquivalence.1.fst
  linear := t.isLinearEquivalence.1.snd
  isEquivalence := t.isLinearEquivalence.2
  map_component := t.map_component
  tensorIso := t.tensorIso
  tensorIso_naturality := t.tensorIso_naturality
  tensorIso_assoc := t.tensorIso_assoc

/-- It carries the crossed braiding to the crossed braiding. -/
theorem mapsBraiding (t : TwistEquiv ω E E') : t.toTensorator.MapsBraiding t.η :=
  t.map_braiding

/-- It carries the braidings of the trivial component to the same. -/
theorem carriesTrivialBraiding (t : TwistEquiv ω E E')
    (a' : ∀ g, Grading.Anchor k E'.extension.total.crossed.grading g)
    (hω : ∀ a, ω 1 1 a = 1 ∧ ω 1 a 1 = 1 ∧ ω a 1 1 = 1) :
    t.toTensorator.CarriesTrivialBraiding :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
  t.toTensorator.carriesTrivialBraiding_of_mapsBraiding (a' := a') hω t.mapsBraiding

/-- A twisted equivalence from a tensorator, isomorphisms with the translations carrying the
crossed braiding to the crossed braiding and an isomorphism with the inclusions. -/
def ofTensorator [IsAlgClosed k]
    (t : BraidedGCrossed.Tensorator ω E.extension.total.crossed E'.extension.total.crossed)
    {e : ∀ g : G, E.extension.total.crossed.action.F g ⋙ t.functor ≅
      t.functor ⋙ E'.extension.total.crossed.action.F g} (he : t.MapsBraiding e)
    (θ : E.incl ⋙ t.functor ≅ E'.incl)
    (hθ : ∀ b b' : C.carrier,
      (t.tensorIso (E.incl.obj b) (E.incl.obj b')).hom ≫ t.functor.map (μ E.incl b b') ≫
          θ.hom.app (b ⊗ b') = (θ.hom.app b ⊗ₘ θ.hom.app b') ≫ μ E'.incl b b')
    (hl : ∀ (g : G) (b : C.carrier),
      t.functor.map ((E.liftIso g).hom.app b).hom ≫ θ.hom.app ((autFunctor L g).obj b) =
        (e g).hom.app (E.incl.obj b) ≫
          (E'.extension.total.crossed.action.F g).map (θ.hom.app b) ≫
            ((E'.liftIso g).hom.app b).hom) :
    TwistEquiv ω E E' where
  functor := t.functor
  isLinearEquivalence := ⟨⟨t.additive, t.linear⟩, t.isEquivalence⟩
  map_component := t.map_component
  tensorIso := t.tensorIso
  tensorIso_naturality := t.tensorIso_naturality
  tensorIso_assoc := t.tensorIso_assoc
  η := e
  map_braiding := he
  η_monoidal g h x Y Z hY hZ := by
    classical
    have := E'.extension.total.isFusion
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
    have := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
    obtain ⟨a⟩ := E'.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
      E'.extension.isFaithful
    exact t.tensor_of_mapsBraiding_twisted a he g h x Y Z hY hZ
  η_comp g h x Y hY := by
    classical
    have := E'.extension.total.isFusion
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
    have := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
    obtain ⟨a⟩ := E'.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
      E'.extension.isFaithful
    exact t.compatible_γ_of_mapsBraiding_twisted a he g h x Y hY
  inclIso := θ
  inclIso_tensor := hθ
  tensorIso_unit_left hX :=
    haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
    haveI := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
    t.left_unitality_twisted (t.unitIso θ) (t.unitIso_tensor hθ) hX
  tensorIso_unit_right hX :=
    haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
    haveI := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
    t.right_unitality_twisted (t.unitIso θ) (t.unitIso_tensor hθ) hX
  inclIso_lift := hl

/-- The composite of twisted equivalences, twisted by the product. -/
def trans [IsAlgClosed k] (t : TwistEquiv ω E E') (t' : TwistEquiv ω' E' E'') :
    TwistEquiv (fun g h l => ω g h l * ω' g h l) E E'' :=
  ofTensorator (t.toTensorator.trans t'.toTensorator) (t.mapsBraiding.trans t'.mapsBraiding)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight t.inclIso t'.functor ≪≫ t'.inclIso)
    (fun b b' => by
      have h₁ := congrArg t'.functor.map (t.inclIso_tensor b b')
      simp only [Functor.map_comp] at h₁
      simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.mapIso_hom,
        Category.id_comp, Functor.comp_map, Category.assoc]
      erw [reassoc_of% h₁]
      erw [← reassoc_of% t'.tensorIso_naturality (t.inclIso.hom.app b) (t.inclIso.hom.app b')]
      erw [t'.inclIso_tensor b b', tensorHom_comp_tensorHom_assoc])
    (fun g b => by
      have h := BraidedGCrossed.Tensorator.map_comp_square
        (t.inclIso_lift g b) (t'.inclIso_lift g b)
      simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp,
        Equivariant.compComparison_hom_app, Functor.comp_map]
      exact h)

end TwistEquiv

/-- An equivalence gives a twisted equivalence with trivial twist. -/
theorem IsEquivalent.nonempty_twistEquiv [IsAlgClosed k] (h : E.IsEquivalent E') :
    Nonempty (TwistEquiv (fun _ _ _ => (1 : kˣ)) E E') := by
  obtain ⟨F, hF, θ, hθ, hl⟩ := h
  refine ⟨TwistEquiv.ofTensorator F.toTensorator F.mapsBraiding θ (fun b b' => ?_) hl⟩
  have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) b b'
  simp only [comp_μ, Category.assoc] at h
  exact h

/-- A twisted equivalence with trivial twist is an equivalence. -/
theorem TwistEquiv.isEquivalent (t : TwistEquiv ω E E') (hω : ∀ g h l, ω g h l = 1)
    (a' : ∀ g, Grading.Anchor k E'.extension.total.crossed.grading g) : E.IsEquivalent E' :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
  ⟨t.toTensorator.toHom hω (t.toTensorator.unitIso t.inclIso)
      (t.toTensorator.unitIso_tensor t.inclIso_tensor) a' t.mapsBraiding,
    t.isLinearEquivalence.2, t.inclIso,
    t.toTensorator.isMonoidal_of_inclusion hω t.inclIso_tensor, t.inclIso_lift⟩

/-- Equivalences are the twisted equivalences with trivial twist. -/
theorem isEquivalent_iff_nonempty_twistEquiv [IsAlgClosed k]
    (a' : ∀ g, Grading.Anchor k E'.extension.total.crossed.grading g) :
    E.IsEquivalent E' ↔ Nonempty (TwistEquiv (fun _ _ _ => (1 : kˣ)) E E') :=
  ⟨fun h => h.nonempty_twistEquiv, fun ⟨t⟩ => t.isEquivalent (fun _ _ _ => rfl) a'⟩

end TensorCat.LiftedExtension

end
