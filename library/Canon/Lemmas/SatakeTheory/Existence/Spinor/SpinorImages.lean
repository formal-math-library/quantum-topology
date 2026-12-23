import Canon.Lemmas.SatakeTheory.Existence.Spinor.ImageStages
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChange
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorMap
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorSpaceMap

/-!
# Images of the spinors of a chain

A semilinear isometry that is the map of a morphism of chains on the sections of the bundles,
followed by a self-adjoint map that keeps the bundles, takes spinors to spinors and their
determinants to each other.

## Main definitions and results

* `SatakeTheory.IsPushOf`: maps of sections that come from a morphism of chains.
* `SatakeTheory.exists_isSpinorDet_map`: the images of spinors.
* `SatakeTheory.exists_isRunPushed`: the determinants.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsSpectral CliffordAlgebra QuadraticMap
open LanglandsStatement.FactorisationOperation (Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

attribute [local instance] invertibleTwo

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)} {V W : Type u}
  [AddCommGroup V] [Module A.algebra V] [AddCommGroup W] [Module B.algebra W]
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)] {S : SpinorSpace A V}
  {T : SpinorSpace B W} {f : ChainPoint.Hom A B}

/-- The sections of all bundles are polarised for another quadratic form. -/
def SpinorSpace.IsPolarisedFor (T : SpinorSpace B W) (Q : QuadraticForm B.algebra W) : Prop :=
  ∀ {L : Set (Label B.operation)} (hL : L = Set.univ) {n n' : ChainNode B.operation}
    (h : ChainNode.AgreesOff n n' L), IsPolarised Q (T.res hL n) (T.res hL n')
      (B.graphsSumIdeal L) (B.agreeing h)

/-- A semilinear map is the map of a morphism of chains on the sections before and after a run. -/
structure IsPushOf (S : SpinorSpace A V) (T : SpinorSpace B W) (g : V →ₛₗ[f.map.hom.toRingHom] W)
    {D : RootSet A.operation} {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D') :
    Prop where
  before (x : A.SectionsOn D.labels D.before) : g (S.res D.labels_eq_univ D.before x) =
    T.res D'.labels_eq_univ D'.before (ChainPoint.pushBefore f h x)
  after (x : A.SectionsOn D.labels D.after) : g (S.res D.labels_eq_univ D.after x) =
    T.res D'.labels_eq_univ D'.after (ChainPoint.pushAfter f h x)

end Proper

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)} {V W : Type u}
  [AddCommGroup V] [Module A.algebra V] [AddCommGroup W] [Module B.algebra W]
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)] {S : SpinorSpace A V}
  {T : SpinorSpace B W} {f : ChainPoint.Hom A B}

include hH in
/-- The images of spinors along a semilinear isometry. -/
theorem exists_isSpinorDet_map {Q : QuadraticForm B.algebra W} (HQ : T.IsPolarisedFor Q)
    {g : V →ₛₗ[f.map.hom.toRingHom] W}
    (hg : ∀ x, Q (g x) = f.map.hom.toRingHom (S.form x))
    {D : RootSet A.operation} {D' : RootSet B.operation}
    {h : RootSet.IsComap f.operation D D'} (h₀ : IsPushOf S T g h)
    {c : (CliffordAlgebra S.form)ˣ} (hc : c ∈ vectorGroup S.form) {ρ ν ε}
    (s : IsSpinor S.form ρ ν ε c)
    (hρ : (S.before D).map (ρ : _ →ₗ[A.algebra] _) = S.after D) :
    ∃ (c' : (CliffordAlgebra Q)ˣ) (ω' : B.RunDet D'),
      (c' : CliffordAlgebra Q) = cliffordMap g hg c ∧
        IsSpinorDet Q (T.res D'.labels_eq_univ D'.before) (T.res D'.labels_eq_univ D'.after) c'
          (ChainPoint.RunDet.family ω') :=
  let _ := f.map.hom.toRingHom.toAlgebra
  have H' := HQ D'.labels_eq_univ D'.agreesOff_before_after
  have h₁ : IsLagrangian Q (T.after D') :=
    (HQ D'.labels_eq_univ (n := D'.after) (n' := D'.before)
      fun _ _ _ _ _ => D'.labels_eq_univ.ge trivial).isLagrangian
  (exists_spinor_map (isParamChange_pushSections hH f (labels_eq_image h) D.agreesOff_before_after
      D'.agreesOff_before_after h.before_le_lift h.after_le_lift)
    (S.isPolarised D.labels_eq_univ D.agreesOff_before_after) H' h₁.isotropic
    (exists_imageStage_le hH f (labels_eq_image h) D.agreesOff_before_after
      D'.agreesOff_before_after h.before_le_lift h.after_le_lift) hg (a := 1)
    (fun x => (h₀.before x).trans (congrArg _ (one_smul _ _).symm))
    (fun x => (h₀.after x).trans (congrArg _ (one_smul _ _).symm)) hc s hρ).elim fun c' hc' =>
      hc'.2.2.elim fun _ e => e.elim fun _ e => e.elim fun _ e =>
        (H'.exists_isSpinorDet_of_equiv (exists_runFamilyEquiv hH B D') e.1 e.2).elim
          fun ω' hω' => ⟨c', ω', hc'.2.1, hω'⟩

include hH in
/-- **Images of spinors and their determinants** along an isometry over a morphism of chains,
followed by a self-adjoint map between two quadratic forms that keeps the bundles. -/
theorem exists_isRunPushed {Q : QuadraticForm B.algebra W} (HQ : T.IsPolarisedFor Q)
    {g₀ : V →ₛₗ[f.map.hom.toRingHom] W}
    (hg₀ : ∀ x, Q (g₀ x) = f.map.hom.toRingHom (S.form x)) {v : W →ₗ[B.algebra] W}
    (hv : ∀ x, T.form (v x) = Q x) (hself : ∀ x y, polar Q (v x) y = polar Q x (v y))
    {g : V →ₛₗ[f.map.hom.toRingHom] W} (hg : ∀ x, v (g₀ x) = g x)
    (hgQ : ∀ x, T.form (g x) = f.map.hom.toRingHom (S.form x))
    {D : RootSet A.operation} {D' : RootSet B.operation}
    {h : RootSet.IsComap f.operation D D'} (h₀ : IsPushOf S T g₀ h)
    (hb : (T.before D').map v = T.before D') (ha : (T.after D').map v = T.after D')
    (hst : KeepsStages Q (T.res D'.labels_eq_univ D'.before) (B.graphsSumIdeal D'.labels)
      (B.agreeing D'.agreesOff_before_after) v) :
    ∃ (c : (CliffordAlgebra S.form)ˣ) (c' : (CliffordAlgebra T.form)ˣ) (ω : A.RunDet D)
      (ω' : B.RunDet D'), (c' : CliffordAlgebra T.form) = cliffordMap g hgQ c ∧
        S.IsRunDet D c ω ∧ T.IsRunDet D' c' ω' ∧ ChainPoint.IsRunPushed f h ω ω' :=
  let _ := f.map.hom.toRingHom.toAlgebra
  have H := S.isPolarised D.labels_eq_univ D.agreesOff_before_after
  have H₁ := HQ D'.labels_eq_univ D'.agreesOff_before_after
  have H' := T.isPolarised D'.labels_eq_univ D'.agreesOff_before_after
  (S.exists_spinor_res D.labels_eq_univ D.labels_eq_univ D.before D.after).elim fun c hc =>
    hc.2.elim fun _ e => e.elim fun _ e => e.elim fun _ e =>
    (H.exists_isSpinorDet_of_equiv (exists_runFamilyEquiv hH A D) e.1 e.2).elim fun ω hω =>
    (exists_isSpinorDet_map hH HQ hg₀ h₀ hc.1 e.1 e.2).elim fun c₁ h₁ => h₁.elim fun ω₁ h₁ =>
    (exists_mem_vectorGroup_map g hgQ hc.1).elim fun c' h' =>
    have hc' : (c' : CliffordAlgebra T.form) = cliffordMap v hv c₁ := h'.2.trans <|
      (cliffordMap_cliffordMap g₀ hg₀ (fun _ => rfl) hg _).symm.trans (congrArg _ h₁.1.symm)
    (exists_isSpinor_of_mem_vectorGroup h'.1).elim fun ρ' s' => s'.elim fun _ s' =>
      s'.elim fun _ s' =>
    h₁.2.elim fun ρ₁ s₁ => s₁.elim fun _ s₁ => s₁.elim fun _ s₁ => s₁.elim fun _ s₁ =>
    have hρ' : (T.before D').map (ρ' : W →ₗ[B.algebra] W) = T.after D' := by
      have e : (ρ' : W →ₗ[B.algebra] W) ∘ₗ v = v ∘ₗ ρ₁ :=
        LinearMap.ext (s₁.1.of_cliffordMap v hv s' hc').1
      rw [← hb, ← Submodule.map_comp, e, Submodule.map_comp, s₁.2.1, ha]
    (H'.exists_isSpinorDet_of_equiv (exists_runFamilyEquiv hH B D') s' hρ').elim fun ω' hω' =>
    have hp := IsSpinorDet.isPushedBy (ω := ⟨_, isCompatible_family hH A ω⟩)
      (ω' := ⟨_, isCompatible_family hH B ω₁⟩) (isParamChange_pushSections hH f (labels_eq_image h)
        D.agreesOff_before_after D'.agreesOff_before_after h.before_le_lift h.after_le_lift) H H₁
      (exists_imageStage_le hH f (labels_eq_image h) D.agreesOff_before_after
        D'.agreesOff_before_after h.before_le_lift h.after_le_lift) hg₀
      (fun x => (h₀.before x).symm) (fun x => (h₀.after x).symm) h₁.1 hω h₁.2
    have he := IsSpinorDet.eq_of_selfAdjoint (ω := ⟨_, isCompatible_family hH B ω₁⟩)
      (ω' := ⟨_, isCompatible_family hH B ω'⟩) H₁ H' hv hself hb hst hc' h₁.2 hω'
    ⟨c, c', ω, ω', h'.2, hω, hω', (isRunPushed_iff_family hH f h ω ω').2
      (Eq.mpr (congrArg (RankedDet.IsPushedBy _ _ _) (Subtype.mk.inj he)) hp)⟩

end SatakeTheory
