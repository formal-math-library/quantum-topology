import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindowsDerivation
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.Abstract

/-!
# Endomorphisms that respect the classes of the windows commute with both factors

Let a monoidal structure on a functor be given by its formula on windows and let the cup product
with classes `c` be a derivation.  A natural endomorphism that respects the relations which the
classes `c₁ + c₂` and `c₂` of pairs put between paired classes commutes, on the value at a product,
with the derivation on either factor.

## Main results

* `SatakeTheory.RespectsWindowClasses`: the relations are respected.
* `SatakeTheory.commute_tensor_factors_of_pairingWindows`
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory LanglandsSatake
open scoped TensorProduct

namespace SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {N : AssociatorSystem E}
  {U : PointProducts N} {C : Type u''} [Category.{v''} C] [MonoidalCategory C]
  (W : PairingWindows U C) {k : Type t} [CommRing k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)
  (c₁ c₂ : ∀ a b c n, Ext.{w}
    ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c)).obj (W.space a b)))).obj U.O)
    ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c)).obj (W.space a b)))).obj U.O) n)

/-- `η` respects the relations by `c₁ + c₂` and by `c₂` between the classes of pairs that are
paired from the values at products. -/
def RespectsWindowClasses (η : F ⟶ F) : Prop :=
  ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z z',
    let p := fun z => W.pair k A B 0 b c (bottom (A ⊗ B) c z)
    (gradedComp (c₁ 0 b c + c₂ 0 b c) (p z) = p z' →
      gradedComp (c₁ 0 b c + c₂ 0 b c) (p ((η.app (A ⊗ B)).hom z)) =
        p ((η.app (A ⊗ B)).hom z')) ∧
    (gradedComp (c₂ 0 b c) (p z) = p z' →
      gradedComp (c₂ 0 b c) (p ((η.app (A ⊗ B)).hom z)) = p ((η.app (A ⊗ B)).hom z'))

/-- **An endomorphism that respects the classes of the windows commutes with both factors of the
derivation by their cup product.** -/
theorem commute_tensor_factors_of_pairingWindows [F.Monoidal]
    (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c)
    (hinj : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (hμ : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (x : F.obj A) (y : F.obj B),
      W.pair k A B 0 b c (bottom (A ⊗ B) c ((Functor.LaxMonoidal.μ F A B).hom (x ⊗ₜ y))) =
        W.box k A B 0 b c (lift A b c x) (bottom B b y))
    (cup : F ⟶ F) (hcup : F.IsMonoidalDerivation cup)
    (c : ∀ a b n, Ext.{w} ((Φ.pull (U.terminal.from (W.space a b))).obj U.O)
      ((Φ.pull (U.terminal.from (W.space a b))).obj U.O) n)
    (hc : ∀ a b, IsEven (c a b))
    (hmult : ∀ b c',
      gradedPre ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O)
          (gradedMap (Φ.pull (W.mult 0 b c')) (c 0 c')) =
        gradedPost (c₁ 0 b c' + c₂ 0 b c')
          ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O))
    (hsnd : ∀ a b c', gradedPre (U.iota (W.space b c') (W.space a b))
        (E.extClasses (gradedOf (𝟙 _)) (c a b)) =
      gradedPost (c₂ a b c') (U.iota (W.space b c') (W.space a b)))
    (hbottom : ∀ A : C, ∃ n, ∀ b, n ≤ b → ∀ x,
      bottom A b ((cup.app A).hom x) = gradedComp (c 0 b) (bottom A b x))
    (η : F ⟶ F) (hη : RespectsWindowClasses W bottom c₁ c₂ η) (A B : C) :
    let d := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
    d ≫ (cup.app A ▷ F.obj B) = (cup.app A ▷ F.obj B) ≫ d ∧
      d ≫ (F.obj A ◁ cup.app B) = (F.obj A ◁ cup.app B) ≫ d :=
  commute_tensor_factors_of_windows (W.box k) (W.pair k) bottom lift hinj hμ cup η hcup
    (fun A a b => gradedCompLinear k (W.obj A a b) (c a b))
    (fun _ _ a b c' => gradedCompLinear k _ (c₁ a b c' + c₂ a b c'))
    (fun _ _ a b c' => gradedCompLinear k _ (c₂ a b c')) hbottom
    (fun _ _ => ⟨0, fun b c' _ _ z =>
      Φ.actClasses_cup (U.terminal.hom_ext _ _) (hmult b c') (W.psi _ _ 0 b c') z⟩)
    (fun _ _ => ⟨0, fun b c' _ _ x y =>
      E.pointBox_cup_right (U.iota _ _) x y (hc 0 b) (hsnd 0 b c')⟩)
    hη A B

end SatakeTheory

end
