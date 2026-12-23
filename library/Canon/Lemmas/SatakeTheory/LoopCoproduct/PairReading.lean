/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.KunnethConvolution
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PointReading
import Canon.Lemmas.SatakeTheory.LoopCoproduct.WindowActions
import Canon.Lemmas.SatakeTheory.LoopCoproduct.WindowReading

/-!
# The cohomology of convolutions on pairs of graphs

The inverse image along the multiplication of loops reads the cohomology of a convolution in the
classes of a module on the pairs of graphs.

## Main definitions

* `SatakeTheory.loopReading`
* `SatakeTheory.IsLoopKunneth`: the Künneth formula for the multiplication of loops.
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  LanglandsStatement.MatrixRealisation DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace
  LanglandsSatake.PairingWindows
open scoped CategoryTheory.MonoidalCategory TensorProduct DirectSum

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt zariskiTopologyPoints smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

section Families

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  [MonoidalCategory (ρ.SatakeCategory P)]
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
  {bottom : FamilyBottom P ρ γ U obj} {μ : (ρ.cohomology P γ).Monoidal}
  {lift : FamilyLift P ρ γ U obj} (hK : IsKunneth P ρ γ h he hn ha bottom μ lift)

include hK

omit [∀ Q, EnoughInjectives (M Q)] in
/-- The inverse image along the multiplication is injective. -/
theorem IsKunneth.injective_actClasses (A B : ρ.SatakeCategory P) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective fun z : (ρ.cohomology P γ).obj (A ⊗ B) =>
      Φ.actClasses U.O (mult 0 b c) (U.terminal.from (space 0 c))
        (U.terminal.from ((E.tensor.obj (space b c)).obj (space 0 b))) (U.terminal.hom_ext _ _)
        (psi A B 0 b c) (bottom (A ⊗ B) c z) :=
  hK.injective A B

omit [∀ Q, EnoughInjectives (M Q)] in
/-- The formula for the product of two classes. -/
theorem IsKunneth.actClasses_μ (A B : ρ.SatakeCategory P) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x y,
      Φ.actClasses U.O (mult 0 b c) (U.terminal.from (space 0 c))
        (U.terminal.from ((E.tensor.obj (space b c)).obj (space 0 b))) (U.terminal.hom_ext _ _)
        (psi A B 0 b c) (bottom (A ⊗ B) c ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
      E.pointBox (U.iota (space b c) (space 0 b)) (lift A b c x) (bottom B b y) :=
  hK.pair_μ A B

end Families

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  (Ψ : GraphPairing P ρ)

/-- The product of two objects on the pairs of graphs. -/
def loopModule (A B : ρ.SatakeCategory P) (N b : ℕ) : (loopFactorSpace k ρ N b).Modules :=
  ((externalProduct _ _).obj (windowObj ρ P A b (N + b))).obj (windowObj ρ P B 0 b)

/-- The pairing of two objects on the pairs of graphs. -/
def loopPsi (A B : ρ.SatakeCategory P) (N b : ℕ) (n : ℕ) :
    Ext ((modulePullback (pairMult k ρ N b).map).obj (windowObj ρ P (A ⊗ B) 0 (N + b)))
      (loopModule P ρ A B N b) n :=
  Ψ.psi A B 0 b (N + b) n

/-- The cohomology of an object on a window of lattices. -/
def latticeReading (A : ρ.SatakeCategory P) (b : ℕ) : (ρ.cohomology P γ).obj A →ₗ[k]
    PointClasses (windowSpace ρ 0 b) (windowObj ρ P A 0 b) :=
  systemBottom P ρ γ hγ A b

/-- The cohomology of a convolution, in classes out of the point on the pairs of graphs. -/
def loopClasses (A B : ρ.SatakeCategory P) (N b : ℕ) : (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k]
    PointClasses (loopFactorSpace k ρ N b) (loopModule P ρ A B N b) :=
  actPointLinear (pairMult k ρ N b) (loopPsi P ρ Ψ A B N b) ∘ₗ
    latticeReading P ρ γ hγ (A ⊗ B) (N + b)

theorem loopClasses_apply (A B : ρ.SatakeCategory P) (N b : ℕ)
    (z : (ρ.cohomology P γ).obj (A ⊗ B)) : loopClasses P ρ γ hγ Ψ A B N b z =
      actPoint (pairMult k ρ N b) (loopPsi P ρ Ψ A B N b)
        (latticeReading P ρ γ hγ (A ⊗ B) (N + b) z) :=
  rfl

/-- The cohomology of a convolution, in classes on the pairs of graphs. -/
def loopReading (A B : ρ.SatakeCategory P) (N b : ℕ) : (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k]
    ∀ n, Ext.{u} (structureModule (loopFactorSpace k ρ N b).toOver) (loopModule P ρ A B N b) n :=
  (readPoint (loopFactorSpace k ρ N b) (loopModule P ρ A B N b)).toLinearMap ∘ₗ
    loopClasses P ρ γ hγ Ψ A B N b

theorem loopReading_apply (A B : ρ.SatakeCategory P) (N b : ℕ)
    (z : (ρ.cohomology P γ).obj (A ⊗ B)) : loopReading P ρ γ hγ Ψ A B N b z =
      readPoint (loopFactorSpace k ρ N b) (loopModule P ρ A B N b)
        (loopClasses P ρ γ hγ Ψ A B N b z) :=
  rfl

/-- The tensorator of cohomology is the Künneth isomorphism of convolution for the pairing `Ψ`, with
the inverse images `lift` of classes on the windows of graphs. -/
def IsLoopKunneth (μ : (ρ.cohomology P γ).Monoidal) (lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k]
    PointClasses (windowSpace ρ b c) (windowObj ρ P A b c)) : Prop :=
  IsKunneth P ρ γ (isAssociativeMult_systemMult ρ) Ψ.even Ψ.natural Ψ.assoc
    (systemBottom P ρ γ hγ) μ lift

variable {P ρ γ hγ Ψ} {μ : (ρ.cohomology P γ).Monoidal}
  {lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k]
    PointClasses (windowSpace ρ b c) (windowObj ρ P A b c)}
  (hK : IsLoopKunneth P ρ γ hγ Ψ μ lift)

include hK

/-- The inverse image along the multiplication of loops is injective. -/
theorem IsLoopKunneth.injective_loopClasses (A B : ρ.SatakeCategory P) : ∃ n, ∀ N b, n ≤ N →
    n ≤ b → Function.Injective (loopClasses P ρ γ hγ Ψ A B N b) := by
  obtain ⟨n, hn⟩ := IsKunneth.injective_actClasses hK A B
  exact ⟨n, fun N b hN hb => hn b (N + b) hb (by omega)⟩

/-- The inverse image of the product of two classes is the exterior product of their inverse
images. -/
theorem IsLoopKunneth.loopClasses_μ (A B : ρ.SatakeCategory P) : ∃ n, ∀ N b, n ≤ N → n ≤ b →
    ∀ x y, loopClasses P ρ γ hγ Ψ A B N b ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y)) =
      boxClasses (lift A b (N + b) x) (latticeReading P ρ γ hγ B b y) := by
  obtain ⟨n, hn⟩ := IsKunneth.actClasses_μ hK A B
  exact ⟨n, fun N b hN hb x y => hn b (N + b) hb (by omega) x y⟩

end SatakeTheory

end
