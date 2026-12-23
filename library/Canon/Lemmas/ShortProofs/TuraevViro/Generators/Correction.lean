/-
Values on sentences out of the unit that are right at the associator, the braiding and the twist
are right on all paragraphs after a correction of cup, copants and cap.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.ModularBend
import Canon.Lemmas.ShortProofs.TuraevViro.Units.UnitGauge

/-!
# All generators from the associator, the braiding and the twist

Let `S` be an anomaly-free modular object, `D` one in `LinCat^ss_k` with simple unit, and let
values on sentences out of the unit agree with `D` at the associator, the braiding and the twist.
They determine values of the remaining generators, which make anomaly-free data; these differ from
`D` by isomorphisms of the values of cup, copants and cap.  Corrected by these isomorphisms the
values carry every paragraph between sentences out of the unit from `S` to `D`.

## Main results

* `ShortProofs.TuraevViroExtended.SentenceValues.exists_correction`: the correction.
-/

universe w₁ v₁ u₁ w v u u'

open CategoryTheory Bicategory BordismPresentation RibbonGen₁ RibbonGen₂
  CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

section Trans

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m m' m'' : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  (c : ∀ {a b : FreeMonoidalCategory G₀} (x : G₁ a b), m x ≅ m' x)
  (c' : ∀ {a b : FreeMonoidalCategory G₀} (x : G₁ a b), m' x ≅ m'' x)

/-- The extension of a composite comparison is the composite of the extensions. -/
theorem sentenceIso_trans_hom : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    (sentenceIso (fun x => c x ≪≫ c' x) f).hom = (sentenceIso c f).hom ≫ (sentenceIso c' f).hom
  | _, _, .word (.gen _) => rfl
  | _, _, .word (.sym _) => (Category.id_comp _).symm
  | _, _, .word (.symInv _) => (Category.id_comp _).symm
  | _, _, .comp f g => by
    change _ ▷ _ ≫ _ ◁ _ = (_ ▷ _ ≫ _ ◁ _) ≫ _ ▷ _ ≫ _ ◁ _
    rw [sentenceIso_trans_hom f, sentenceIso_trans_hom g, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc, Category.assoc, ← whisker_exchange_assoc]
  | _, _, .tensor f g => by
    change tensorMap₂ N.monoidal.tensor _ _ = _
    rw [sentenceIso_trans_hom f, sentenceIso_trans_hom g]
    exact tensorMap₂_comp _ _ _ _ _

end Trans

namespace SentenceValues

section Agree

variable {N : SymMonBicat.{w₁, v₁, u₁}} {G₀ : Type u'} {oN : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u'}
  {mN : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord oN a ⟶ N.evalWord oN b)}
  {M : SymMonBicat.{w, v, u}} {oM : G₀ → M.carrier}
  {mM : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord oM a ⟶ M.evalWord oM b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u'}
  {tN : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence oN mN f ⟶ N.evalSentence oN mN g)}
  {tM : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence oM mM f ⟶ M.evalSentence oM mM g)}
  {τ : SentenceValues tN tM} {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}

/-- Agreement is kept by vertical composition. -/
theorem Agree.comp {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
    {θ : N.evalSentence oN mN g ⟶ N.evalSentence oN mN h}
    {x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g}
    {y : M.evalSentence oM mM g ⟶ M.evalSentence oM mM h}
    (hx : τ.Agree η x) (hy : τ.Agree θ y) : τ.Agree (η ≫ θ) (x ≫ y) := fun z K => by
  rw [K.map_comp, τ.value_comp, hx z K, hy z K, K.map_comp]

/-- Identities agree. -/
theorem agree_id (f : BinarySentence G₁ a b) :
    τ.Agree (𝟙 (N.evalSentence oN mN f)) (𝟙 (M.evalSentence oM mM f)) := fun z K => by
  rw [K.map_id, τ.value_id, K.map_id]

/-- A 2-cell which agrees with the inverse of an isomorphism agreeing with one in `M` is its
inverse. -/
theorem eq_inv_of_agree (hrep : τ.Represented a)
    {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
    {θ : N.evalSentence oN mN g ⟶ N.evalSentence oN mN f}
    {j : M.evalSentence oM mM f ≅ M.evalSentence oM mM g} (hi : τ.Agree η j.hom)
    {x : M.evalSentence oM mM g ⟶ M.evalSentence oM mM f} (hx : τ.Agree θ x)
    (e : θ ≫ η = 𝟙 _) : x = j.inv := by
  have h := e ▸ hx.comp hi
  exact (Iso.comp_hom_eq_id _).1 ((hrep b g g (𝟙 _)).unique h (agree_id g))

end Agree

variable {B : SymMonBicat.{w₁, v₁, u₁}} {S : ModularObjectData B}
  {k : Type w} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u} k}
  {D : ModularObjectData V.toSymMonBicat}

/-- **The correction.**  Values on sentences out of the unit that agree with `D` at the
associator, the braiding and the twist carry, after isomorphisms of the values of cup, copants and
cap, the value of every paragraph in `S` to its value in `D`. -/
theorem exists_correction (hS : S.IsAnomalyFree) (hD : D.IsAnomalyFree)
    (hsimple : HasSimpleUnit V D)
    (τ : SentenceValues (tN := dataHom₂.{w₁, v₁, u₁, u'} S) (tM := dataHom₂.{_, _, _, u'} D))
    (halpha : τ.Agree (dataHom₂ S RibbonGen₂.alpha) D.assoc.hom)
    (hbeta : τ.Agree (dataHom₂ S RibbonGen₂.beta) D.braid.hom)
    (htheta : τ.Agree (dataHom₂ S RibbonGen₂.theta) D.twist.hom) :
    ∃ c : ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}} (x : RibbonGen₁.{u'} a b),
        dataHom D x ≅ dataHom D x,
      ∀ {y : FreeMonoidalCategory PUnit.{u' + 1}} (s s' : BinarySentence RibbonGen₁.{u'} .unit y)
        (p : Paragraph RibbonGen₂.{u'} s s'),
        dataValue D p ≫ (sentenceIso c s').hom =
          (sentenceIso c s).hom ≫ τ.value s s' (dataValue S p) := by
  let ψN : ModularModel.modularRelations.{u'}.Model B :=
    { obj := (modelOfData S hS).obj, hom := (modelOfData S hS).hom
      hom₂ := (modelOfData S hS).hom₂
      rel_eq := fun p q h => (modelOfData S hS).rel_eq p q (anomalyFree_rel_of_modular h) }
  let ψM : ModularModel.modularRelations.{u'}.Model V.toSymMonBicat :=
    { obj := (modelOfData D hD).obj, hom := (modelOfData D hD).hom
      hom₂ := (modelOfData D hD).hom₂
      rel_eq := fun p q h => (modelOfData D hD).rel_eq p q (anomalyFree_rel_of_modular h) }
  have hrep : ∀ a, τ.Represented a :=
    SentenceValues.represented_modular (ψN := ψN) (ψM := ψM) τ
  choose t' ht' ht'' using fun {a b : FreeMonoidalCategory PUnit.{u' + 1}}
    {f g : BinarySentence RibbonGen₁.{u'} a b} (x : RibbonGen₂ f g) =>
      hrep a b f g (dataHom₂ S x)
  let lu : V.toSymMonBicat.monoidal.tensorHom D.unit (𝟙 D.obj) ≫ D.mul ≅
      V.toSymMonBicat.monoidal.tensorUnit.lApp D.obj :=
    { hom := t' RibbonGen₂.lam, inv := t' RibbonGen₂.lamInv
      hom_inv_id := (hrep _ _ _ _ (𝟙 _)).unique
        (S.leftUnit.hom_inv_id ▸ (ht' RibbonGen₂.lam).comp (ht' RibbonGen₂.lamInv)) (agree_id _)
      inv_hom_id := (hrep _ _ _ _ (𝟙 _)).unique
        (S.leftUnit.inv_hom_id ▸ (ht' RibbonGen₂.lamInv).comp (ht' RibbonGen₂.lam)) (agree_id _) }
  let ru : V.toSymMonBicat.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ D.mul ≅
      V.toSymMonBicat.monoidal.tensorUnit.rApp D.obj :=
    { hom := t' RibbonGen₂.rho, inv := t' RibbonGen₂.rhoInv
      hom_inv_id := (hrep _ _ _ _ (𝟙 _)).unique
        (S.rightUnit.hom_inv_id ▸ (ht' RibbonGen₂.rho).comp (ht' RibbonGen₂.rhoInv)) (agree_id _)
      inv_hom_id := (hrep _ _ _ _ (𝟙 _)).unique
        (S.rightUnit.inv_hom_id ▸ (ht' RibbonGen₂.rhoInv).comp (ht' RibbonGen₂.rho)) (agree_id _) }
  let D₁ := withHandles (withUnitors D lu ru) D.comul D.counit
    (t' RibbonGen₂.eta) (t' RibbonGen₂.epsilon) (t' RibbonGen₂.etaDagger)
    (t' RibbonGen₂.epsilonDagger) (t' RibbonGen₂.nu) (t' RibbonGen₂.mu) (t' RibbonGen₂.nuDagger)
    (t' RibbonGen₂.muDagger)
  have hgen : ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}}
      {f g : BinarySentence RibbonGen₁.{u'} a b} (x : RibbonGen₂ f g),
        τ.Agree (dataHom₂ S x) (dataHom₂ D₁ x) := by
    intro a b f g x
    cases x with
    | alpha => exact halpha
    | beta => exact hbeta
    | theta => exact htheta
    | alphaInv =>
      exact (congrArg (τ.Agree _) (eq_inv_of_agree (hrep _) halpha (ht' .alphaInv)
        S.assoc.inv_hom_id)).mp (ht' .alphaInv)
    | betaInv =>
      exact (congrArg (τ.Agree _) (eq_inv_of_agree (hrep _) hbeta (ht' .betaInv)
        S.braid.inv_hom_id)).mp (ht' .betaInv)
    | thetaInv =>
      exact (congrArg (τ.Agree _) (eq_inv_of_agree (hrep _) htheta (ht' .thetaInv)
        S.twist.inv_hom_id)).mp (ht' .thetaInv)
    | lam => exact ht' .lam
    | lamInv => exact ht' .lamInv
    | rho => exact ht' .rho
    | rhoInv => exact ht' .rhoInv
    | eta => exact ht' .eta
    | epsilon => exact ht' .epsilon
    | etaDagger => exact ht' .etaDagger
    | epsilonDagger => exact ht' .epsilonDagger
    | nu => exact ht' .nu
    | mu => exact ht' .mu
    | nuDagger => exact ht' .nuDagger
    | muDagger => exact ht' .muDagger
  have hag : ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}}
      {f g : BinarySentence RibbonGen₁.{u'} a b} (p : Paragraph RibbonGen₂.{u'} f g),
        τ.Agree (dataValue S p) (dataValue D₁ p) :=
    fun p => τ.agree_paragraph hgen p
  have hD₁ : D₁.IsAnomalyFree := isAnomalyFree_of_dataValue_eq.{_, _, _, _, _, _, u'} hS
    fun p q e => (hrep _ _ _ _ (dataValue S p)).unique (hag p) (e ▸ hag q)
  obtain ⟨c, δ, γ, h⟩ := exists_unitHandleGauge.{w, v, u, u'} V D hD hsimple lu ru D.comul D.counit
    (t' RibbonGen₂.eta) (t' RibbonGen₂.epsilon) (t' RibbonGen₂.etaDagger)
    (t' RibbonGen₂.epsilonDagger) (t' RibbonGen₂.nu) (t' RibbonGen₂.mu) (t' RibbonGen₂.nuDagger)
    (t' RibbonGen₂.muDagger) hD₁
  refine ⟨fun x => handleIso.{w, v, u, u'} (D := D) (t' RibbonGen₂.eta) (t' RibbonGen₂.epsilon)
    (t' RibbonGen₂.etaDagger) (t' RibbonGen₂.epsilonDagger) (t' RibbonGen₂.nu ≫ c.inv ▷ D.counit)
    (D.counit ◁ c.hom ≫ t' RibbonGen₂.mu) (c.hom ▷ D.counit ≫ t' RibbonGen₂.nuDagger)
    (t' RibbonGen₂.muDagger ≫ D.counit ◁ c.inv) δ γ x ≪≫
      cupIso D₁ D.leftUnit D.rightUnit c x, fun s s' p => ?_⟩
  refine (congrArg (_ ≫ ·) (sentenceIso_trans_hom _ _ s')).trans ((h p).trans ?_)
  exact congrArg₂ (· ≫ ·) (sentenceIso_trans_hom _ _ s).symm (hag p _ .hole).symm

end SentenceValues

end ShortProofs.TuraevViroExtended
