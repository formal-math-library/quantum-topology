/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Kunneth

/-!
# Actions of classes for the Künneth isomorphism

When cohomology is monoidal for convolution by the Künneth isomorphism, the actions of classes on
the affine Grassmannian, read on tensor products, commute with the cup products with determinant
classes on each factor.

## Main results

* `SatakeTheory.IsKunneth.commute_actions`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

section Families

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  {space : ℕ → ℕ → V} {mult : MultFamily E space} {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  {h : IsAssociativeMult N mult} {psi : PsiFamily mult obj} {he : IsEvenFamily psi}
  {hn : IsNaturalFamily hom psi} {ha : IsAssociativeFamily hom h psi}

/-- **For the Künneth isomorphism the actions of classes commute with the factors of a derivation**
that is the cup product with a class, when they respect the classes of the windows. -/
theorem IsKunneth.commute_tensor_factors {bottom : FamilyBottom P ρ γ U obj}
    [μ : (ρ.cohomology P γ).Monoidal] {lift : FamilyLift P ρ γ U obj}
    (hK : IsKunneth P ρ γ h he hn ha bottom μ lift) {cup : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (hder : (ρ.cohomology P γ).IsMonoidalDerivation cup)
    (c : ∀ a b n, Abelian.Ext.{w} ((Φ.pull (U.terminal.from (space a b))).obj U.O)
      ((Φ.pull (U.terminal.from (space a b))).obj U.O) n) (hc : ∀ a b, IsEven (c a b))
    (c₁ c₂ : ∀ a b c' n, Abelian.Ext.{w}
      ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c')).obj (space a b)))).obj U.O)
      ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c')).obj (space a b)))).obj U.O) n)
    (hmult : ∀ b c',
      gradedPre ((Φ.compMap (mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O)
          (gradedMap (Φ.pull (mult 0 b c')) (c 0 c')) =
        gradedPost (c₁ 0 b c' + c₂ 0 b c')
          ((Φ.compMap (mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O))
    (hsnd : ∀ a b c', gradedPre (U.iota (space b c') (space a b))
        (E.extClasses (gradedOf (𝟙 _)) (c a b)) =
      gradedPost (c₂ a b c') (U.iota (space b c') (space a b)))
    (hcup : ∀ A, ∃ n, ∀ b, n ≤ b → ∀ x, bottom A b ((cup.app A).hom x) =
      gradedComp (c 0 b) (bottom A b x))
    {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (hη : RespectsWindowClasses (k := k) (ofFamilies U mult hom h psi he hn ha) bottom c₁ c₂ η)
    (A B : ρ.SatakeCategory P) :
    let F := ρ.cohomology P γ
    let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
    t ≫ (cup.app A ▷ F.obj B) = (cup.app A ▷ F.obj B) ≫ t ∧
      t ≫ (F.obj A ◁ cup.app B) = (F.obj A ◁ cup.app B) ≫ t :=
  commute_tensor_factors_of_pairingWindows (ofFamilies U mult hom h psi he hn ha) bottom c₁ c₂ lift
    hK.injective hK.pair_μ _ hder c hc hmult hsnd hcup η hη A B

end Families

variable (P ρ γ) (hγ : ∀ n, IsFundamentalClass (γ n))
  [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PsiFamily (systemMult ρ) (windowObj ρ P)} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)

set_option linter.unusedSectionVars false in
-- this linter takes minutes on the statement
set_option maxHeartbeats 1600000 in
-- the inputs are read in the spelling of the system
/-- **For the Künneth isomorphism the actions of classes commute with the cup products with
determinant classes on each factor.** -/
theorem IsKunneth.commute_actions [μ : (ρ.cohomology P γ).Monoidal]
    {lift : FamilyLift (space := windowSpace ρ) P ρ γ (systemPoints k) (windowObj ρ P)}
    (h : IsGraphKunneth P ρ γ hγ he hn ha μ lift) (i : Fin ρ.count)
    (hder : (ρ.cohomology P γ).IsMonoidalDerivation
      (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)))
    (e : ℕ) (x : Paired.LevelClasses ρ e) (η) (hη : Paired.IsActionOf ρ γ P x η)
    (A B : ρ.SatakeCategory P) :
    let F := ρ.cohomology P γ
    let e' := ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)
    let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
    t ≫ (e'.app A ▷ F.obj B) = (e'.app A ▷ F.obj B) ≫ t ∧
      t ≫ (F.obj A ◁ e'.app B) = (F.obj A ◁ e'.app B) ≫ t := by
  refine (exists_centralDerivationData ρ (P := P) γ hγ (smoothAssociatorSystem k)
    carriesPairing_smoothAssociatorSystem (systemMult ρ) fun _ _ _ => rfl).elim
    fun c h' => h'.elim fun c₁ h' => h'.elim fun c₂ h' => ?_
  exact h.commute_tensor_factors (by exact hder) (c i) (by exact h'.1 i) (c₁ i) (c₂ i)
    (by with_reducible exact h'.2.1 i) (by exact h'.2.2.2.1 i) (by exact h'.2.2.2.2.1 i)
    (respectsWindowClasses_ofFamilies _ _ _ _ (systemBottom P ρ γ hγ) (c₁ i) (c₂ i) η
      (by exact h'.2.2.2.2.2.1 i) (by exact h'.2.2.2.2.2.2 i)
      (exists_gradedComp_systemBottom_eq ρ γ hγ (psi := psi) hη)) A B

end SatakeTheory

end
