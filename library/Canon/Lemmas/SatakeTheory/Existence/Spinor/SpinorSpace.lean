import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsSpectral.HK.RunFamilies
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.RunNodes
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorExtension
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorSquare
import Canon.Lemmas.SatakeTheory.Existence.Spinor.VectorGroup

/-!
# Vacuum lines as square roots of the relative determinants of a chain

Let the sections of the bundles of a chain at one point be lattices in a quadratic module that
spinors move to each other.  Then the vacuum lines of the runs of steps are square roots of their
relative determinants, with products.

## Main definitions

* `SatakeTheory.SpinorSpace`: chains with such a quadratic module.
* `SatakeTheory.SpinorSpace.toRooted`: the chain with its vacuum lines as roots.

## Main results

* `SatakeTheory.SpinorSpace.square_mul`: products of vacuum lines square to composites.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral TensorProduct CliffordAlgebra RankedDet LanglandsTheory.RunMul
open LanglandsStatement.FactorisationOperation (colour Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

/-- Two is invertible in algebras over a field of characteristic zero. -/
abbrev invertibleTwo {k : Type u} [Field k] [CharZero k] (R : CommAlgCat.{u} k) :
    Invertible (2 : R) :=
  (Invertible.map (algebraMap k R) 2).copy _ (map_ofNat (algebraMap k R) 2).symm

attribute [local instance] invertibleTwo

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- A quadratic form on a module in which the sections of the bundles of a chain at one point are
lattices that spinors move to each other. -/
structure SpinorSpace [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H)) (V : Type u)
    [AddCommGroup V] [Module A.algebra V] where
  /-- The quadratic form. -/
  form : QuadraticForm A.algebra V
  /-- The sections of a bundle around all labels. -/
  res {L : Set (Label A.operation)} (hL : L = Set.univ) (n : ChainNode A.operation) :
    A.SectionsOn L n →ₗ[A.algebra] V
  res_restrict {L L' : Set (Label A.operation)} (hL : L = Set.univ) (hL' : L' = Set.univ)
    {n n' : ChainNode A.operation} (hLL : L' ⊆ L) (h : n.around L ≤ n'.around L')
    (x : A.SectionsOn L n) : res hL' n' (A.sectionsRestrict hLL h x) = res hL n x
  isPolarised {L : Set (Label A.operation)} (hL : L = Set.univ) {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) :
    IsPolarised form (res hL n) (res hL n') (A.graphsSumIdeal L) (A.agreeing h)
  exists_spinor (n n' : ChainNode A.operation) : ∃ c ∈ vectorGroup form, ∃ ρ ν ε,
    IsSpinor form ρ ν ε c ∧ (LinearMap.range (res rfl n)).map (ρ : V →ₗ[A.algebra] V) =
      LinearMap.range (res rfl n')

namespace SpinorSpace

section Proper

variable [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)} {V : Type u} [AddCommGroup V]
  [Module A.algebra V] (S : SpinorSpace A V) [Subsingleton (Label A.operation)]
  {D D₁ D₂ D₃ : RootSet A.operation}

theorem range_res {L L' : Set (Label A.operation)} (hL : L = Set.univ) (hL' : L' = Set.univ)
    {n n' : ChainNode A.operation} (h : n = n') :
    LinearMap.range (S.res hL n) = LinearMap.range (S.res hL' n') := by
  subst hL hL' h
  rfl

/-- The sections of the bundle before a run. -/
@[reducible] def before (D : RootSet A.operation) : Submodule A.algebra V :=
  LinearMap.range (S.res D.labels_eq_univ D.before)

/-- The sections of the bundle after a run. -/
@[reducible] def after (D : RootSet A.operation) : Submodule A.algebra V :=
  LinearMap.range (S.res D.labels_eq_univ D.after)

/-- The vacuum line of a run. -/
@[reducible] def line (D : RootSet A.operation) :
    Submodule A.algebra (FockModule S.form (S.before D)) :=
  vacuumLine S.form (S.before D) (S.after D)

/-- The product of the vacuum lines of an earlier and of a later run. -/
def mul (h : RootSet.IsSplit D₁ D₂ D₃) :
    S.line D₁ ⊗[A.algebra] S.line D₂ →ₗ[A.algebra] S.line D₃ :=
  vacuumMulOf (S.range_res _ _ h.before_left) (S.range_res _ _ h.after_left)
    (S.range_res _ _ h.after_right)

theorem coe_mul (h : RootSet.IsSplit D₁ D₂ D₃) {x : S.line D₁} {y : S.line D₂}
    {c₁ c₂ : (CliffordAlgebra S.form)ˣ} {a b : A.algebra}
    (hx : x.1 = a • (c₁ : CliffordAlgebra S.form) • vacuum S.form _)
    (hy : y.1 = b • (c₂ : CliffordAlgebra S.form) • vacuum S.form _) :
    (S.mul h (x ⊗ₜ y)).1 = (a * b) •
      ((c₂ * c₁ : (CliffordAlgebra S.form)ˣ) : CliffordAlgebra S.form) • vacuum S.form _ :=
  coe_vacuumMulOf hx hy

/-- The products are associative. -/
theorem mul_mul {D₁₂ D₂₃ : RootSet A.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) (x : S.line D₁) (y : S.line D₂) (z : S.line D₃) :
    S.mul h (S.mul h₁₂ (x ⊗ₜ y) ⊗ₜ z) = S.mul h' (x ⊗ₜ S.mul h₂₃ (y ⊗ₜ z)) :=
  vacuumMulOf_assoc x y z

/-- An element is the determinant of a spinor that moves the sections before a run to those after
it. -/
@[reducible] def IsRunDet (D : RootSet A.operation) (c : (CliffordAlgebra S.form)ˣ)
    (ω : A.RunDet D) : Prop :=
  IsSpinorDet S.form (S.res D.labels_eq_univ D.before) (S.res D.labels_eq_univ D.after) c
    (ChainPoint.RunDet.family ω)

/-- The identification of the square of the vacuum line of a run with its relative determinant. -/
structure Square (D : RootSet A.operation) where
  /-- The map. -/
  map : S.line D ⊗[A.algebra] S.line D →ₗ[A.algebra] A.RunDet D
  bijective : Function.Bijective map
  isSpinorSquare : IsSpinorSquare S.form (S.res D.labels_eq_univ D.before)
    (S.res D.labels_eq_univ D.after) ChainPoint.RunDet.family map

variable {S}

/-- Squares of the vacuum lines make these roots. -/
structure IsRootSystem (sq : ∀ D, S.Square D) : Prop where
  invertible (D : RootSet A.operation) : Module.Invertible A.algebra (S.line D)
  mul_bijective {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    Function.Bijective (S.mul h)
  square_mul {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) (x₁ y₁ : S.line D₁)
    (x₂ y₂ : S.line D₂) : A.IsRunComposite h ((sq D₁).map (x₁ ⊗ₜ y₁)) ((sq D₂).map (x₂ ⊗ₜ y₂))
      ((sq D₃).map (S.mul h (x₁ ⊗ₜ x₂) ⊗ₜ S.mul h (y₁ ⊗ₜ y₂)))

/-- The chain with its vacuum lines as roots, for given squares. -/
def rootedOf {sq : ∀ D, S.Square D} (h : IsRootSystem sq) : RootedChainPoint.{u, w} k H X where
  chain := A
  root D := ModuleCat.of A.algebra (S.line D)
  invertible := h.invertible
  square D := (sq D).map
  square_bijective D := (sq D).bijective
  mul := S.mul
  mul_bijective := h.mul_bijective
  square_mul := h.square_mul
  mul_mul := S.mul_mul
  mul_swap h h' := absurd h' h.not_symm

end Proper

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)} {V : Type u}
  [AddCommGroup V] [Module A.algebra V] (S : SpinorSpace A V) [Subsingleton (Label A.operation)]
  {D D₁ D₂ D₃ : RootSet A.operation}

theorem exists_spinor_res {L L' : Set (Label A.operation)} (hL : L = Set.univ)
    (hL' : L' = Set.univ) (n n' : ChainNode A.operation) : ∃ c ∈ vectorGroup S.form, ∃ ρ ν ε,
    IsSpinor S.form ρ ν ε c ∧ (LinearMap.range (S.res hL n)).map (ρ : V →ₗ[A.algebra] V) =
      LinearMap.range (S.res hL' n') := by
  subst hL hL'
  exact S.exists_spinor n n'

include hH in
theorem nonempty_square (D : RootSet A.operation) : Nonempty (S.Square D) :=
  have := invertible_runDet_chainPoint hH A D
  (S.exists_spinor_res D.labels_eq_univ D.labels_eq_univ D.before D.after).elim fun _ hc =>
    hc.2.elim fun _ hc => hc.elim fun _ hc => hc.elim fun _ hc =>
      ((S.isPolarised D.labels_eq_univ D.agreesOff_before_after).exists_isSpinorSquare
        (exists_runFamilyEquiv hH A D) hc.1 hc.2).elim fun f hf => ⟨⟨f, hf.1, hf.2⟩⟩

/-- The square of the vacuum line of a run. -/
def square (D : RootSet A.operation) : S.Square D :=
  (S.nonempty_square hH D).some

/-- A spinor between two bundles has a determinant for all discs. -/
private theorem exists_isSpinorDet {L L' : Set (Label A.operation)} {hL : L = Set.univ}
    {hL' : L' = Set.univ} {n n' m m' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) {h' : ChainNode.AgreesOff m m' L'}
    {c : (CliffordAlgebra S.form)ˣ} {ω : Family A.algebra (A.graphsSumIdeal L')
      (A.agreeing h')} (hc : IsSpinorDet S.form (S.res hL' m) (S.res hL' m') c ω)
    (e : n = m) (e' : n' = m') : ∃ η : rankedDetLine A.algebra
      (A.graphsSumIdeal L) (A.agreeing h),
        IsSpinorDet S.form (S.res hL n) (S.res hL n') c η.1 :=
  hc.elim fun _ hc => hc.elim fun _ hc => hc.elim fun _ hc => hc.elim fun _ hc =>
    (S.isPolarised hL h).exists_isSpinorDet hc.1
      ((congrArg _ (S.range_res hL hL' e)).trans (hc.2.1.trans (S.range_res hL hL' e').symm))

include hH in
/-- The determinants of spinors between the ends of two runs compose. -/
theorem isRunComposite (h : RootSet.IsSplit D₁ D₂ D₃) {c₁ c₂ : (CliffordAlgebra S.form)ˣ}
    {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃}
    (h₁ : S.IsRunDet D₁ c₁ ω₁) (h₂ : S.IsRunDet D₂ c₂ ω₂) (h₃ : S.IsRunDet D₃ (c₂ * c₁) ω₃) :
    A.IsRunComposite h ω₁ ω₂ ω₃ :=
  have H₁ := isStageRestriction_sectionsRestrict hH A h.labels_left
    h.agreesOff_before_middle D₁.agreesOff_before_after h.before_le_left h.middle_le_left
    fun _ _ _ _ => D₁.labels_eq_univ.ge trivial
  have H₂ := isStageRestriction_sectionsRestrict hH A h.labels_right
    h.agreesOff_middle_after D₂.agreesOff_before_after h.middle_le_right h.after_le_right
    fun _ _ _ _ => D₂.labels_eq_univ.ge trivial
  have H₃ := isComposable_agreeing hH A h.agreesOff_before_middle
    h.agreesOff_middle_after D₃.agreesOff_before_after
  have hL := D₃.labels_eq_univ
  (S.exists_isSpinorDet (hL := hL) h.agreesOff_before_middle h₁ h.before_left.symm
    h.middle_eq).elim fun η₁ e₁ =>
  (S.exists_isSpinorDet (hL := hL) h.agreesOff_middle_after h₂ h.before_right.symm
    h.after_right.symm).elim fun η₂ e₂ => (isRunComposite_iff_family hH h).2 ⟨η₁, η₂,
      IsSpinorDet.isExtensionOf (ω := ⟨_, isCompatible_family hH A ω₁⟩) H₁ (S.isPolarised _ _)
        (S.isPolarised _ _) (S.res_restrict _ _ _ _) (S.res_restrict _ _ _ _) h₁ e₁,
      IsSpinorDet.isExtensionOf (ω := ⟨_, isCompatible_family hH A ω₂⟩) H₂ (S.isPolarised _ _)
        (S.isPolarised _ _) (S.res_restrict _ _ _ _) (S.res_restrict _ _ _ _) h₂ e₂,
      IsSpinorDet.isComposite (ω₃ := ⟨_, isCompatible_family hH A ω₃⟩) H₃ (S.isPolarised _ _)
        (S.isPolarised _ _) (S.isPolarised _ _) e₁ e₂ h₃⟩

include hH in
/-- Runs have spinors, which span their vacuum lines. -/
theorem exists_isRunDet (D : RootSet A.operation) :
    ∃ (c : (CliffordAlgebra S.form)ˣ) (ω : A.RunDet D), S.IsRunDet D c ω ∧
      ∀ x : S.line D, ∃ a : A.algebra,
        x.1 = a • (c : CliffordAlgebra S.form) • vacuum S.form _ :=
  (S.exists_spinor_res D.labels_eq_univ D.labels_eq_univ D.before D.after).elim fun c hc =>
    hc.2.elim fun _ hc => hc.elim fun _ hc => hc.elim fun _ hc =>
      have h := S.isPolarised D.labels_eq_univ D.agreesOff_before_after
      (h.exists_isSpinorDet_of_equiv (exists_runFamilyEquiv hH A D) hc.1 hc.2).elim fun ω hω =>
        ⟨c, ω, hω, fun x => hc.1.exists_eq_smul hc.2 h.isLagrangian x.2⟩

include hH in
/-- The product of spinors for two runs is one for their union. -/
theorem exists_isRunDet_mul (h : RootSet.IsSplit D₁ D₂ D₃) {c₁ c₂ : (CliffordAlgebra S.form)ˣ}
    {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} (h₁ : S.IsRunDet D₁ c₁ ω₁)
    (h₂ : S.IsRunDet D₂ c₂ ω₂) : ∃ ω₃ : A.RunDet D₃, S.IsRunDet D₃ (c₂ * c₁) ω₃ :=
  h₁.elim fun _ h₁ => h₁.elim fun _ h₁ => h₁.elim fun _ h₁ => h₁.elim fun _ h₁ =>
  h₂.elim fun _ h₂ => h₂.elim fun _ h₂ => h₂.elim fun _ h₂ => h₂.elim fun _ h₂ =>
    (S.isPolarised D₃.labels_eq_univ D₃.agreesOff_before_after).exists_isSpinorDet_of_equiv
      (exists_runFamilyEquiv hH A D₃) (h₂.1.mul h₁.1) (by
        rw [S.range_res _ D₁.labels_eq_univ h.before_left.symm,
          S.range_res _ D₂.labels_eq_univ h.after_right.symm, ← h₂.2.1,
          ← S.range_res D₁.labels_eq_univ _ h.after_left, ← h₁.2.1, ← Submodule.map_comp]
        rfl)

/-- The product of the square roots is one of the composite. -/
theorem square_mul (h : RootSet.IsSplit D₁ D₂ D₃) (x₁ y₁ : S.line D₁) (x₂ y₂ : S.line D₂) :
    A.IsRunComposite h ((S.square hH D₁).map (x₁ ⊗ₜ y₁)) ((S.square hH D₂).map (x₂ ⊗ₜ y₂))
      ((S.square hH D₃).map (S.mul h (x₁ ⊗ₜ x₂) ⊗ₜ S.mul h (y₁ ⊗ₜ y₂))) :=
  (S.exists_isRunDet hH D₁).elim fun c₁ h₁ => h₁.elim fun ω₁ h₁ =>
  (S.exists_isRunDet hH D₂).elim fun c₂ h₂ => h₂.elim fun ω₂ h₂ =>
  (S.exists_isRunDet_mul hH h h₁.1 h₂.1).elim fun ω₃ h₃ =>
  (LanglandsTheory.RunMul.exists_bijective_runCompositeMap hH A h).elim fun C hC =>
  (h₁.2 x₁).elim fun a₁ ha₁ => (h₁.2 y₁).elim fun b₁ hb₁ => (h₂.2 x₂).elim fun a₂ ha₂ =>
  (h₂.2 y₂).elim fun b₂ hb₂ => (hC.2 _ _ _).2 <| by
    have e := (hC.2 _ _ _).1 (S.isRunComposite hH h h₁.1 h₂.1 h₃)
    rw [(S.square hH D₁).isSpinorSquare c₁ ω₁ h₁.1 _ _ _ _ ha₁ hb₁,
      (S.square hH D₂).isSpinorSquare c₂ ω₂ h₂.1 _ _ _ _ ha₂ hb₂,
      (S.square hH D₃).isSpinorSquare (c₂ * c₁) ω₃ h₃ _ _ _ _ (S.coe_mul h ha₁ ha₂)
        (S.coe_mul h hb₁ hb₂), e, TensorProduct.smul_tmul_smul, map_smul, mul_mul_mul_comm]

theorem invertible_line (D : RootSet A.operation) :
    Module.Invertible A.algebra (S.line D) :=
  (S.exists_spinor_res D.labels_eq_univ D.labels_eq_univ D.before D.after).elim fun _ hc =>
    hc.2.elim fun _ hc => hc.elim fun _ hc => hc.elim fun _ hc => (hc.1.exists_vacuumEquiv
      (S.isPolarised D.labels_eq_univ D.agreesOff_before_after).isLagrangian hc.2).elim
        fun φ _ => .congr φ

theorem mul_bijective (h : RootSet.IsSplit D₁ D₂ D₃) : Function.Bijective (S.mul h) :=
  (S.exists_spinor_res D₁.labels_eq_univ D₁.labels_eq_univ D₁.before D₁.after).elim fun _ hc =>
    hc.2.elim fun _ hc => hc.elim fun _ hc => hc.elim fun _ hc =>
  (S.exists_spinor_res D₂.labels_eq_univ D₂.labels_eq_univ D₂.before D₂.after).elim fun _ he =>
    he.2.elim fun _ he => he.elim fun _ he => he.elim fun _ he =>
      bijective_vacuumMulOf (S.isPolarised D₁.labels_eq_univ D₁.agreesOff_before_after).isLagrangian
        (S.isPolarised D₂.labels_eq_univ D₂.agreesOff_before_after).isLagrangian hc.1 hc.2 he.1 he.2

theorem isRootSystem : IsRootSystem (S.square hH) :=
  ⟨S.invertible_line, S.mul_bijective, S.square_mul hH⟩

/-- The chain with its vacuum lines as roots. -/
def toRooted : RootedChainPoint.{u, w} k H X :=
  rootedOf (S.isRootSystem hH)

end SpinorSpace

end SatakeTheory
