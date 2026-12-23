import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.BaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.LocallyIsoOverBase
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Trivialised

/-!
# Descent of a rigidified line bundle along a finite quotient

Let `q : T ⟶ S` be the quotient by a free action of a finite group and `L` a line bundle on
`X ×_B T` rigidified along a point `x`, isomorphic to all its translates as a rigidified bundle.
The isomorphisms are unique, so they form a linearisation; the invariant module, with the
rigidification given by the invariant values along `x`, is a rigidified bundle on `X ×_B S` whose
inverse image is `L`.

## Main results

* `AlgebraicGeometry.RigidifiedLineBundle.exists_pullback_isomorphic`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules

variable {B : Scheme.{u}} {X T S : Over B} {G : Type*} [Group G]

/-- A translation of a scheme over the base, as a morphism over the base. -/
def translationOver {σ : G →* Aut T.left} (hσ : ∀ g, (σ g).hom ≫ T.hom = T.hom) (g : G) : T ⟶ T :=
  Over.homMk (σ g).hom (hσ g)

/-- The action on a product given by an action on the second factor over the base. -/
def whiskerLeftAction (X : Over B) {σ : G →* Aut T.left}
    (hσ : ∀ g, (σ g).hom ≫ T.hom = T.hom) : G →* Aut (X ⊗ T).left :=
  MonoidHom.mk'
    (fun g => (Over.forget B).mapIso (whiskerLeftIso X (Over.isoMk (σ g) (hσ g) : T ≅ T)))
    fun g h => by
      ext1
      change (X ◁ translationOver hσ (g * h)).left =
        (X ◁ translationOver hσ h).left ≫ (X ◁ translationOver hσ g).left
      rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp]
      congr 2
      exact Over.OverMorphism.ext (Scheme.hom_map_mul g h)

theorem whiskerLeftAction_hom (X : Over B) {σ : G →* Aut T.left}
    (hσ : ∀ g, (σ g).hom ≫ T.hom = T.hom) (g : G) :
    (whiskerLeftAction X hσ g).hom = (X ◁ translationOver hσ g).left :=
  rfl

/-- The action on the product is free if the action on the factor is. -/
theorem isFreeAction_whiskerLeftAction (X : Over B) {σ : G →* Aut T.left}
    (hσ : ∀ g, (σ g).hom ≫ T.hom = T.hom) (hfree : Scheme.IsFreeAction σ) :
    Scheme.IsFreeAction (whiskerLeftAction X hσ) := fun g hg K _ p hp =>
  hfree g hg K (p ≫ (snd X T).left) <| by
    refine Eq.trans ?_ (congrArg (fun f => f ≫ (snd X T).left) hp)
    simp only [Category.assoc]
    refine congrArg (p ≫ ·) ?_
    exact (congrArg Over.Hom.left (whiskerLeft_snd X (translationOver hσ g))).symm

variable [Finite G] {σ : G →* Aut T.left} {q : T ⟶ S}

omit [Finite G] in
theorem comp_hom_of_isInvariantQuotient (hq : Scheme.IsInvariantQuotient σ q.left) (g : G) :
    (σ g).hom ≫ T.hom = T.hom := by
  rw [← Over.w q, ← Category.assoc, hq.comp_eq g]

/-- The product with a flat scheme over the base commutes with the quotient. -/
theorem isInvariantQuotient_whiskerLeft [Flat X.hom]
    (hq : Scheme.IsInvariantQuotient σ q.left) :
    Scheme.IsInvariantQuotient (whiskerLeftAction X (comp_hom_of_isInvariantQuotient hq))
      (X ◁ q).left := by
  have : Flat (snd X S).left := by
    rw [Over.snd_left]
    infer_instance
  refine hq.of_isPullback (f' := (snd X T).left) (f := (snd X S).left)
    (isPullback_whiskerLeft_left X q).flip _ (fun g => ?_) fun g => ?_
  · rw [whiskerLeftAction_hom, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    exact Over.OverMorphism.ext (hq.comp_eq g)
  · rw [whiskerLeftAction_hom, ← Over.comp_left, whiskerLeft_snd]
    rfl

namespace RigidifiedLineBundle

variable {x : 𝟙_ (Over B) ⟶ X}

/-- **Descent of a rigidified line bundle.** A rigidified line bundle on `X ×_B T` isomorphic to
its translates is the inverse image of one on `X ×_B S`. -/
theorem exists_pullback_isomorphic [Flat X.hom]
    (hS : ∀ (U : Over B) (V : U.left.Opens), Function.Surjective ((snd X U).left.app V))
    (hq : Scheme.IsInvariantQuotient σ q.left) (hσ : Scheme.IsFreeAction σ)
    (L : RigidifiedLineBundle x T)
    (hL : ∀ g, (L.pullback
      (translationOver (comp_hom_of_isInvariantQuotient hq) g)).Isomorphic L) :
    ∃ P : RigidifiedLineBundle x S, (P.pullback q).Isomorphic L := by
  let ht := comp_hom_of_isInvariantQuotient hq
  have hnat : ∀ g, (sectionAlong x T).left ≫ (whiskerLeftAction X ht g).hom =
      (σ g).hom ≫ (sectionAlong x T).left := fun g =>
    sectionAlong_naturality x (translationOver ht g)
  choose φ hφ using hL
  have hlin := Scheme.Modules.isLinearisation_of_trivialised hnat (φ := φ) hφ fun g h =>
    (bijective_pullback_sectionAlong_map x hS ((L.bundle.2.pullback _).pullback _) L.bundle.2
      (.of_iso ((Scheme.Modules.pullback (whiskerLeftAction X ht h).hom).mapIso (φ g) ≪≫ φ h))).1
  obtain ⟨N, hN, a, i, hi⟩ := Scheme.Modules.exists_trivialised_descent hnat hφ
    (sectionAlong_naturality x q) (isInvariantQuotient_whiskerLeft hq)
    (isFreeAction_whiskerLeftAction X ht hσ) hq hσ L.bundle.2 hlin
  exact ⟨⟨⟨N, hN⟩, a⟩, i, hi⟩

end RigidifiedLineBundle

end SatakeTheory.RankOne.AlgebraicGeometry
