/-
Twisted equivalences are equivalences out of the twist.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist

/-!
# Twisted equivalences

For a normalised cocycle `ω`, an equivalence twisted by `ω` of realised extensions `R` and `R'` is
the same as an equivalence of the twist of `R`, the extension with the associativity constraint of
`R` multiplied by `ω`, with `R'`.

## Main definitions

* `TensorCat.RealisedExtension.twistEquivEquiv`
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe w v₁ u₁

namespace TensorCat.RealisedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {G : Type w} [Group G] [DecidableEq G] {ω : G → G → G → kˣ}
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
  {R R' : RealisedExtension S T} (hω : IsUnitalCocycle ω)

/-- An equivalence twisted by `ω` is an equivalence out of the twist by `ω`. -/
private def TwistEquiv.ofTwist (t : TwistEquiv ω R R') :
    TwistEquiv (fun _ _ _ => 1) (R.twist hω) R' where
  functor := t.functor
  isRightExactLinear := t.isRightExactLinear
  isEquivalence := t.isEquivalence
  map_component := t.map_component
  tensorIso := t.tensorIso
  tensorIso_naturality := t.tensorIso_naturality
  tensorIso_assoc {a b c} {x y z : R.extension.total.carrier} hx hy hz := by
    refine Eq.trans ?_ (t.tensorIso_assoc hx hy hz)
    refine congrArg (fun f => (t.tensorIso x y).hom ▷ t.functor.obj z ≫ (t.tensorIso _ z).hom ≫
      t.functor.map f) ?_
    exact (one_smul k (R.extension.grading.twistAssociator ω x y z).hom).trans
      (R.extension.twist_associator_hom_of_mem hx hy hz)
  exists_unitIso := by
    obtain ⟨u, hu⟩ := t.exists_unitIso
    refine ⟨u, fun x => ⟨?_, ?_⟩⟩
    · refine Eq.trans ?_ (hu x).1
      exact congrArg (fun f => u.hom ▷ t.functor.obj x ≫ (t.tensorIso _ x).hom ≫ t.functor.map f)
        (R.extension.twist_leftUnitor_hom hω x)
    · refine Eq.trans ?_ (hu x).2
      exact congrArg (fun f => t.functor.obj x ◁ u.hom ≫ (t.tensorIso x _).hom ≫ t.functor.map f)
        (R.extension.twist_rightUnitor_hom hω x)
  inclIso := t.inclIso
  inclIso_tensor := t.inclIso_tensor
  exists_compIso g := by
    obtain ⟨η, hl, hr⟩ := t.exists_compIso g
    exact ⟨NatIso.ofComponents (fun m => η.app m) (fun f => η.hom.naturality f), hl, hr⟩
  isNormalised := ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩

/-- **Twisted equivalences.**  The equivalences of `R` with `R'` twisted by `ω` are the equivalences
with `R'` of the twist of `R`, in which the associativity constraint is multiplied by `ω`. -/
def twistEquivEquiv : TwistEquiv ω R R' ≃ TwistEquiv (fun _ _ _ => 1) (R.twist hω) R' where
  toFun := TwistEquiv.ofTwist hω
  invFun t := {
    functor := t.functor
    isRightExactLinear := t.isRightExactLinear
    isEquivalence := t.isEquivalence
    map_component := t.map_component
    tensorIso := t.tensorIso
    tensorIso_naturality := t.tensorIso_naturality
    tensorIso_assoc := fun {a b c} {x y z : R.extension.total.carrier} hx hy hz => by
      refine Eq.trans ?_ (t.tensorIso_assoc hx hy hz)
      refine congrArg (fun f => (t.tensorIso x y).hom ▷ t.functor.obj z ≫ (t.tensorIso _ z).hom ≫
        t.functor.map f) ?_
      exact ((one_smul k (R.extension.grading.twistAssociator ω x y z).hom).trans
        (R.extension.twist_associator_hom_of_mem hx hy hz)).symm
    exists_unitIso := by
      obtain ⟨u, hu⟩ := t.exists_unitIso
      refine ⟨u, fun x => ⟨?_, ?_⟩⟩
      · refine Eq.trans ?_ (hu x).1
        exact congrArg (fun f => u.hom ▷ t.functor.obj x ≫ (t.tensorIso _ x).hom ≫ t.functor.map f)
          (R.extension.twist_leftUnitor_hom hω x).symm
      · refine Eq.trans ?_ (hu x).2
        exact congrArg (fun f => t.functor.obj x ◁ u.hom ≫ (t.tensorIso x _).hom ≫ t.functor.map f)
          (R.extension.twist_rightUnitor_hom hω x).symm
    inclIso := t.inclIso
    inclIso_tensor := t.inclIso_tensor
    exists_compIso := fun g => by
      obtain ⟨η, hl, hr⟩ := t.exists_compIso g
      exact ⟨NatIso.ofComponents (fun m => η.app m) (fun f => η.hom.naturality f), hl, hr⟩
    isNormalised := ⟨hω.isCocycle, hω.map_one_mid⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

end TensorCat.RealisedExtension
