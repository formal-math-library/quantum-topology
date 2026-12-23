/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Kunneth

/-!
# Inverse images of classes and relations on products

The Künneth formula carries relations between classes on products with the unit to relations between
inverse images of classes.

## Main results

* `SatakeTheory.IsKunneth.exists_lift_of_cups`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  [MonoidalCategory (ρ.SatakeCategory P)]
  {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  {space : ℕ → ℕ → V} {mult : MultFamily E space} {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  {h : IsAssociativeMult N mult} {psi : PsiFamily mult obj} {he : IsEvenFamily psi}
  {hn : IsNaturalFamily hom psi} {ha : IsAssociativeFamily hom h psi}
  {bottom : FamilyBottom P ρ γ U obj} {μ : (ρ.cohomology P γ).Monoidal}
  {lift : FamilyLift P ρ γ U obj}

variable [∀ Q R, IsIso (U.iota Q R)]

/-- **The inverse image of a class carries an endomorphism of cohomology to a relation** that is
read on products with the unit. -/
theorem IsKunneth.exists_lift_of_cups (hK : IsKunneth P ρ γ h he hn ha bottom μ lift)
    (good : ∀ P : V, ObjectProperty (M P))
    (hprod : ∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
      Function.Bijective (ExtExternal.product (k := k) (E.ext P Q) A
        ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n))
    (hobj : ∀ A, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
    (hbottom : ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom (𝟙_ (ρ.SatakeCategory P)) b))
    (A : ρ.SatakeCategory P) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (η : ρ.cohomology P γ ⟶ ρ.cohomology P γ)
        (R : (∀ n, Abelian.Ext.{w} ((Φ.pull (U.terminal.from (space b c))).obj U.O)
          (obj A b c) n) → (∀ n, Abelian.Ext.{w} ((Φ.pull (U.terminal.from (space b c))).obj U.O)
          (obj A b c) n) → Prop)
        (R₂ : (∀ n, Abelian.Ext.{w} ((Φ.pull (U.terminal.from
          ((E.tensor.obj (space b c)).obj (space 0 b)))).obj U.O)
          (((E.ext _ _).obj (obj A b c)).obj (obj (𝟙_ _) 0 b)) n) →
          (∀ n, Abelian.Ext.{w} ((Φ.pull (U.terminal.from
          ((E.tensor.obj (space b c)).obj (space 0 b)))).obj U.O)
          (((E.ext _ _).obj (obj A b c)).obj (obj (𝟙_ _) 0 b)) n) → Prop),
        (∀ l, ∃ l', R l l') →
        (∀ l l' l₁ v, R l l' → R₂ (E.pointBox (U.iota _ _) l v) (E.pointBox (U.iota _ _) l₁ v) →
          E.pointBox (U.iota _ _) l' v = E.pointBox (U.iota _ _) l₁ v) →
        (∀ z, R₂ (Φ.actClasses U.O (mult 0 b c) (U.terminal.from _) (U.terminal.from _)
            (U.terminal.hom_ext _ _) (psi A (𝟙_ _) 0 b c) (bottom (A ⊗ 𝟙_ _) c z))
          (Φ.actClasses U.O (mult 0 b c) (U.terminal.from _) (U.terminal.from _)
            (U.terminal.hom_ext _ _) (psi A (𝟙_ _) 0 b c)
              (bottom (A ⊗ 𝟙_ _) c ((η.app (A ⊗ 𝟙_ _)).hom z)))) →
        ∀ u, R (lift A b c u) (lift A b c ((η.app A).hom u)) := by
  obtain ⟨n₁, h₁⟩ := hK.lift_spec A
  obtain ⟨m, hm⟩ := hbottom
  obtain ⟨n₂, h₂⟩ := (ofFamilies U mult hom h psi he hn ha).cancel_box_of_kunneth good
    (fun hA hB n => (hprod hA hB n).1) hobj
    bottom (μ.toLaxMonoidal.ε.hom (1 : k)) ⟨m, fun b hb h0 => one_ne_zero
      (hK.unit_bijective.1 (a₁ := 1) (a₂ := 0) (by
        simp [(hm b hb).1 (h0.trans (map_zero _).symm)]))⟩ A
  refine ⟨max n₁ n₂, fun b c hb hc η R R₂ hR hbox hact u => ?_⟩
  have h₁ := h₁ b c (by omega) (by omega)
  have h₂ := h₂ b c (by omega) (by omega)
  obtain ⟨l', hl'⟩ := hR (lift A b c u)
  have hnat : (η.app (A ⊗ 𝟙_ _)).hom (((ρ.cohomology P γ).map (ρ_ A).inv).hom u) =
      ((ρ.cohomology P γ).map (ρ_ A).inv).hom ((η.app A).hom u) :=
    congrArg (fun g => g.hom u) (η.naturality (ρ_ A).inv)
  have hz := hact (((ρ.cohomology P γ).map (ρ_ A).inv).hom u)
  rw [hnat] at hz
  have e₁ := h₁ u
  have e₂ := h₁ ((η.app A).hom u)
  have : l' = lift A b c ((η.app A).hom u) := by
    refine h₂ (hbox (lift A b c u) l' (lift A b c ((η.app A).hom u)) _ hl' ?_)
    change R₂ ((ofFamilies U mult hom h psi he hn ha).pair k A (𝟙_ _) 0 b c _)
      ((ofFamilies U mult hom h psi he hn ha).pair k A (𝟙_ _) 0 b c _) at hz
    rwa [e₁, e₂] at hz
  exact this ▸ hl'

end SatakeTheory

end
