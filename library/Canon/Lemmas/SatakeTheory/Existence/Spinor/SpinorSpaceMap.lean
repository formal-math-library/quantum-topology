import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorSpace

/-!
# Maps of vacuum lines over morphisms of chains

A semilinear isometry over a morphism of chains that takes the lattices and some spinors with their
determinants to each other gives a morphism of the chains with their vacuum lines as roots.

## Main definitions

* `SatakeTheory.IsSpinorMap`, `SatakeTheory.SpinorMap`: these isometries.
* `SatakeTheory.SpinorMap.toRooted`: the morphism of chains with roots.

## Main results

* `SatakeTheory.SpinorMap.toRooted_id`, `SatakeTheory.SpinorMap.toRooted_comp`: functoriality.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  TensorProduct CliffordAlgebra
open LanglandsStatement.FactorisationOperation (Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Definition

variable [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)} {V W : Type u}
  [AddCommGroup V] [Module A.algebra V] [AddCommGroup W] [Module B.algebra W]
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)] (S : SpinorSpace A V)
  (T : SpinorSpace B W) (f : ChainPoint.Hom A B)

/-- A semilinear isometry over a morphism of chains takes the lattices to each other and some
spinors and their determinants too. -/
structure IsSpinorMap (φ : V →ₛₗ[f.map.hom.toRingHom] W) : Prop where
  form_map (x : V) : T.form (φ x) = f.map.hom.toRingHom (S.form x)
  map_mem {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D') : ∀ x ∈ S.before D, φ x ∈ T.before D'
  exists_isPushedBy {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D') : ∃ (c : (CliffordAlgebra S.form)ˣ)
      (c' : (CliffordAlgebra T.form)ˣ) (ω : A.RunDet D) (ω' : B.RunDet D'),
        (c' : CliffordAlgebra T.form) = cliffordMap φ form_map c ∧ S.IsRunDet D c ω ∧
          T.IsRunDet D' c' ω' ∧ ChainPoint.IsRunPushed f h ω ω'

/-- The isometries that do so. -/
structure SpinorMap where
  /-- The isometry. -/
  map : V →ₛₗ[f.map.hom.toRingHom] W
  isSpinorMap : IsSpinorMap S T f map

end Definition

namespace SpinorMap

section Proper

variable [CharZero k] [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)} {V W : Type u}
  [AddCommGroup V] [Module A.algebra V] [AddCommGroup W] [Module B.algebra W]
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)] {S : SpinorSpace A V}
  {T : SpinorSpace B W} {f : ChainPoint.Hom A B} (φ : SpinorMap S T f)
  {D D₁ D₂ D₃ : RootSet A.operation} {D' E₁ E₂ E₃ : RootSet B.operation}

theorem form_map (x : V) : T.form (φ.map x) = f.map.hom.toRingHom (S.form x) :=
  φ.isSpinorMap.form_map x

theorem map_mem (h : RootSet.IsComap f.operation D D') : ∀ x ∈ S.before D, φ.map x ∈ T.before D' :=
  φ.isSpinorMap.map_mem h

theorem fockMap_mem (h : RootSet.IsComap f.operation D D') :
    ∀ s ∈ S.line D, fockMap φ.map φ.form_map (φ.map_mem h) s ∈ T.line D' :=
  (φ.isSpinorMap.exists_isPushedBy h).elim fun _ e => e.elim fun _ e => e.elim fun _ e =>
    e.elim fun _ e =>
    e.2.1.elim fun _ a => a.elim fun _ a => a.elim fun _ a => a.elim fun _ a =>
    e.2.2.1.elim fun _ b => b.elim fun _ b => b.elim fun _ b => b.elim fun _ b =>
      a.1.fockMap_mem φ.map φ.form_map _
        (S.isPolarised D.labels_eq_univ D.agreesOff_before_after).isLagrangian a.2.1 b.1 b.2.1 e.1

/-- The map of the vacuum lines. -/
def lineMap (h : RootSet.IsComap f.operation D D') :
    S.line D →ₛₗ[f.map.hom.toRingHom] T.line D' :=
  vacuumMap φ.map φ.form_map (φ.map_mem h) (φ.fockMap_mem h)

theorem span_lineMap (h : RootSet.IsComap f.operation D D') :
    Submodule.span B.algebra (Set.range (φ.lineMap h)) = ⊤ :=
  (φ.isSpinorMap.exists_isPushedBy h).elim fun _ e => e.elim fun _ e => e.elim fun _ e =>
    e.elim fun _ e =>
    e.2.1.elim fun _ a => a.elim fun _ a => a.elim fun _ a => a.elim fun _ a =>
    e.2.2.1.elim fun _ b => b.elim fun _ b => b.elim fun _ b => b.elim fun _ b =>
      a.1.span_vacuumMap φ.map φ.form_map _
        (T.isPolarised D'.labels_eq_univ D'.agreesOff_before_after).isLagrangian a.2.1 b.1 b.2.1
          e.1 _

theorem lineMap_mul (h₁ : RootSet.IsComap f.operation D₁ E₁)
    (h₂ : RootSet.IsComap f.operation D₂ E₂) (h₃ : RootSet.IsComap f.operation D₃ E₃)
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit E₁ E₂ E₃) (x : S.line D₁)
    (y : S.line D₂) :
    φ.lineMap h₃ (S.mul h (x ⊗ₜ y)) = T.mul h' (φ.lineMap h₁ x ⊗ₜ φ.lineMap h₂ y) :=
  vacuumMap_vacuumMulOf φ.map φ.form_map _ _ _ _ _ _ x y

theorem coe_lineMap (h : RootSet.IsComap f.operation D D') {c : (CliffordAlgebra S.form)ˣ}
    {c' : (CliffordAlgebra T.form)ˣ}
    (hc : (c' : CliffordAlgebra T.form) = cliffordMap φ.map φ.form_map c) {x : S.line D}
    {a : A.algebra} (hx : x.1 = a • (c : CliffordAlgebra S.form) • vacuum S.form _) :
    (φ.lineMap h x).1 =
      f.map.hom.toRingHom a • (c' : CliffordAlgebra T.form) • vacuum T.form _ := by
  refine (congrArg (fockMap φ.map φ.form_map (φ.map_mem h)) hx).trans ?_
  rw [map_smulₛₗ, fockMap_smul_vacuum, hc]

theorem lineMap_id {φ : SpinorMap S S (ChainPoint.Hom.id A)} (hφ : ∀ x, φ.map x = x)
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (x : S.line D) :
    φ.lineMap h x = x :=
  Subtype.ext (fockMap_eq_self φ.map φ.form_map (fun _ => rfl) hφ (φ.map_mem h) x.1)

theorem lineMap_lineMap {C : ChainPoint.{u, w} X (hopfGroup k H)} {Z : Type u} [AddCommGroup Z]
    [Module C.algebra Z] [Subsingleton (Label C.operation)] {U : SpinorSpace C Z}
    {g : ChainPoint.Hom B C}
    {ψ : SpinorMap T U g} {χ : SpinorMap S U (ChainPoint.Hom.comp f g)}
    (hχ : ∀ x, ψ.map (φ.map x) = χ.map x) {D'' : RootSet C.operation}
    (h : RootSet.IsComap f.operation D D') (h' : RootSet.IsComap g.operation D' D'')
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp f g).operation D D'') (x : S.line D) :
    ψ.lineMap h' (φ.lineMap h x) = χ.lineMap h'' x :=
  Subtype.ext (fockMap_fockMap φ.map φ.form_map (φ.map_mem h) (fun _ => rfl) hχ (ψ.map_mem h')
    (χ.map_mem h'') x.1)

/-- The maps of the vacuum lines square to those of relative determinants, for given squares. -/
def IsRoot (s : ∀ D, S.Square D) (t : ∀ D, T.Square D) : Prop :=
  ∀ ⦃D : RootSet A.operation⦄ ⦃D' : RootSet B.operation⦄ (h : RootSet.IsComap f.operation D D')
    (x y : S.line D), ChainPoint.IsRunPushed f h ((s D).map (x ⊗ₜ y))
      ((t D').map (φ.lineMap h x ⊗ₜ φ.lineMap h y))

variable {φ} {s : ∀ D, S.Square D} {t : ∀ D, T.Square D}

/-- The morphism of chains with roots, for given squares. -/
def rootedOf (hs : SpinorSpace.IsRootSystem s) (ht : SpinorSpace.IsRootSystem t)
    (h : φ.IsRoot s t) : SpinorSpace.rootedOf hs ⟶ SpinorSpace.rootedOf ht where
  chain := f
  root := φ.lineMap
  span_root := φ.span_lineMap
  root_square h' := h h'
  root_mul := φ.lineMap_mul

end Proper

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)} {V W : Type u}
  [AddCommGroup V] [Module A.algebra V] [AddCommGroup W] [Module B.algebra W]
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)] {S : SpinorSpace A V}
  {T : SpinorSpace B W} {f : ChainPoint.Hom A B} (φ : SpinorMap S T f)
  {D : RootSet A.operation} {D' : RootSet B.operation}

/-- The map of the vacuum lines squares to the one of relative determinants. -/
theorem isRoot : φ.IsRoot (S.square hH) (T.square hH) := fun D D' h x y =>
  (φ.isSpinorMap.exists_isPushedBy h).elim fun c e => e.elim fun c' e => e.elim fun ω e =>
    e.elim fun ω' e =>
    e.2.1.elim fun _ s => s.elim fun _ s => s.elim fun _ s => s.elim fun _ s =>
    have hL := (S.isPolarised D.labels_eq_univ D.agreesOff_before_after).isLagrangian
    (s.1.exists_eq_smul s.2.1 hL x.2).elim fun a ha => (s.1.exists_eq_smul s.2.1 hL y.2).elim
      fun b hb => (LanglandsTheory.exists_runPushMap hH f h).elim fun p hp => (hp.2 _ _).2 <| by
        rw [(S.square hH D).isSpinorSquare c ω e.2.1 _ _ _ _ ha hb,
          (T.square hH D').isSpinorSquare c' ω' e.2.2.1 _ _ _ _ (φ.coe_lineMap h e.1 ha)
            (φ.coe_lineMap h e.1 hb), (hp.2 _ _).1 e.2.2.2, map_smulₛₗ, map_mul]

/-- The morphism of chains with roots. -/
def toRooted : S.toRooted hH ⟶ T.toRooted hH :=
  rootedOf _ _ (φ.isRoot hH)

/-- The identity gives the identity. -/
theorem toRooted_id {φ : SpinorMap S S (ChainPoint.Hom.id A)} (hφ : ∀ x, φ.map x = x) :
    φ.toRooted hH = 𝟙 (S.toRooted hH) :=
  RootedChainPoint.Hom.ext' rfl fun {D D'} h h' x => by
    obtain rfl := RootSet.isComap_id_iff.1 h
    exact lineMap_id hφ h x

/-- The isometries compose as the morphisms. -/
theorem toRooted_comp {C : ChainPoint.{u, w} X (hopfGroup k H)} {Z : Type u} [AddCommGroup Z]
    [Module C.algebra Z] [Subsingleton (Label C.operation)] {U : SpinorSpace C Z}
    {g : ChainPoint.Hom B C}
    {ψ : SpinorMap T U g} {χ : SpinorMap S U (ChainPoint.Hom.comp f g)}
    (hχ : ∀ x, ψ.map (φ.map x) = χ.map x) : χ.toRooted hH = φ.toRooted hH ≫ ψ.toRooted hH :=
  RootedChainPoint.Hom.ext' rfl fun {_ _} h _ x =>
    (φ.lineMap_lineMap hχ h.of_comp (RootSet.isComap_comap _ _) h x).symm

end SpinorMap

end SatakeTheory
