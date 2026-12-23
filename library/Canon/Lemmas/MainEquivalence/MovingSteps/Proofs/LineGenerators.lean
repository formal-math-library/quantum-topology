import Canon.Lemmas.MainEquivalence.Lines.Proofs.FramedPoints
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.JoinedGenerators
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RunRoots
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts

/-!
# Generators of the lines of relative determinants

Generators of relative determinants for chains over an operation generate the lines of the runs
there.  So one line can be trivial near two chains and another one not, when the generators of the
first agree on a cover and those of the second do so up to a unit with a logarithmic differential
that is no sum of forms of the two chains and an exact one.

## Main definitions

* `SatakeTheory.chainRunLine`: the relative determinants of a run.
* `SatakeTheory.runGen`: the generators.

## Main results

* `SatakeTheory.exists_lineClass_runLine_ne_zero`: two lines near two chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral HopfAlgebra DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack SSet
open LanglandsTheory (exists_runPushMap)
open LanglandsTheory.Hecke
open SatakeTheory.OneLabel (chainsOver)
open SatakeTheory.RunGenerators
open KaehlerDifferential (D)

namespace SatakeTheory

section Elements

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ : FactorisationOperation.{u + 1}}

section General

variable {M : ∀ A : ChainPoint.{u, u + 1} X (hopfGroup k H),
    RootSet A.operation → ModuleCat.{u} A.algebra}
  (hM : ∀ A D, Module.Invertible A.algebra (M A D))
  (m : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation},
    RootSet.IsComap g.operation D E → (M A D →ₛₗ[g.map.hom.toRingHom] M B E))
  (hspan : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap g.operation D E),
    Submodule.span B.algebra (Set.range (m g h)) = ⊤)
  (hid : ∀ {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (x : M A D),
    m (ChainPoint.Hom.id A) h x = x)
  (hcomp : ∀ {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    (g' : ChainPoint.Hom B C) {D : RootSet A.operation} {E : RootSet B.operation}
    {F : RootSet C.operation} (h : RootSet.IsComap g.operation D E)
    (h' : RootSet.IsComap g'.operation E F)
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp g g').operation D F) (x : M A D),
    m (ChainPoint.Hom.comp g g') h'' x = m g' h' (m g h x)) (D : RootSet ρ)

/-- An element of the line of a run. -/
def fibreElt (b : ChainFibre k H X ρ) (x : M b.1 (runAt b D)) :
    (fibreLine hC hC' hM m hspan hid hcomp D).module b :=
  x

theorem span_fibreElt (b : ChainFibre k H X ρ) {x : M b.1 (runAt b D)}
    (hx : Submodule.span b.1.algebra {x} = ⊤) :
    Submodule.span ((operationFibre (chainBase k H X) hC hC' ρ).p.obj b)
      {fibreElt hC hC' hM m hspan hid hcomp D b x} = ⊤ :=
  hx

theorem smul_fibreElt (b : ChainFibre k H X ρ) (r : b.1.algebra) (x : M b.1 (runAt b D)) :
    (show (operationFibre (chainBase k H X) hC hC' ρ).p.obj b from r) •
        fibreElt hC hC' hM m hspan hid hcomp D b x =
      fibreElt hC hC' hM m hspan hid hcomp D b (r • x) :=
  rfl

end General

variable [Algebra.FiniteType k H]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap g.operation D E),
    ∃ p : A.RunDet D →ₛₗ[g.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed g h x y ↔ y = p x) (D : RootSet ρ)

/-- An element of the relative determinant of a run. -/
def runElt (b : ChainFibre k H X ρ) (x : b.1.RunDet (runAt b D)) :
    (runLine hinv hpush hC hC' D).module b :=
  fibreElt hC hC' (M := fun A D => A.RunDet D) hinv (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm) D b x

theorem span_runElt (b : ChainFibre k H X ρ) {x : b.1.RunDet (runAt b D)}
    (hx : Submodule.span b.1.algebra {x} = ⊤) :
    Submodule.span ((operationFibre (chainBase k H X) hC hC' ρ).p.obj b)
      {runElt hC hC' hinv hpush D b x} = ⊤ :=
  span_fibreElt hC hC' (M := fun A D => A.RunDet D) hinv
    (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm) D b hx

theorem smul_runElt (b : ChainFibre k H X ρ) (r : b.1.algebra) (x : b.1.RunDet (runAt b D)) :
    (show (operationFibre (chainBase k H X) hC hC' ρ).p.obj b from r) •
        runElt hC hC' hinv hpush D b x = runElt hC hC' hinv hpush D b (r • x) :=
  smul_fibreElt hC hC' (M := fun A D => A.RunDet D) hinv
    (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm) D b r x

theorem map_runElt {a b : ChainFibre k H X ρ} (φ : a ⟶ b) (x : a.1.RunDet (runAt a D)) :
    (runLine hinv hpush hC hC' D).map φ (runElt hC hC' hinv hpush D a x) =
      runElt hC hC' hinv hpush D b (runPush hpush φ.1 (isComap_runAt φ D) x) :=
  rfl

theorem RunGenerators.span_gen {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : RunGenerators A)
    (E : RootSet A.operation) : Submodule.span A.algebra {g.gen E} = ⊤ :=
  top_unique fun x _ => Submodule.mem_span_singleton.2 ((g.bijective_smul E).2 x)

end Elements

attribute [local instance] DivisionRing.toRatAlgebra RK1.preadditive_hoSheaves
  RK1.hasShift_hoSheaves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  {ρ ρ' : FactorisationOperation.{u + 1}}

/-- The relative determinants of a run. -/
abbrev chainRunLine (D : RootSet ρ) : StackLine (chainsOver k H X ρ) :=
  runLine (invertible_runDet_chainPoint hH) (exists_runPushMap hH) chainBase_exists_lift
    chainBase_existsUnique_factor D

section Generators

variable (D : RootSet ρ)

/-- The generator of a run. -/
abbrev runGen {b : ChainFibre k H X ρ} (x : b.1.RunDet (runAt b D)) :
    (chainRunLine hH D).module b :=
  runElt chainBase_exists_lift chainBase_existsUnique_factor (invertible_runDet_chainPoint hH)
    (exists_runPushMap hH) D b x

theorem span_runGen {b : ChainFibre k H X ρ} (g : RunGenerators b.1) :
    Submodule.span ((chainsOver k H X ρ).p.obj b) {runGen hH D (g.gen (runAt b D))} = ⊤ :=
  span_runElt chainBase_exists_lift chainBase_existsUnique_factor (invertible_runDet_chainPoint hH)
    (exists_runPushMap hH) D b (g.span_gen (runAt b D))

theorem smul_runGen {b : ChainFibre k H X ρ} (r : b.1.algebra) (x : b.1.RunDet (runAt b D)) :
    (show (chainsOver k H X ρ).p.obj b from r) • runGen hH D x = runGen hH D (r • x) :=
  smul_runElt chainBase_exists_lift chainBase_existsUnique_factor (invertible_runDet_chainPoint hH)
    (exists_runPushMap hH) D b r x

/-- Maps take the generator to its multiples. -/
theorem map_runGen {a b : ChainFibre k H X ρ} (φ : a ⟶ b) {g : RunGenerators a.1}
    {g' : RunGenerators b.1} {c : b.1.algebra} (h : IsScaledAt g g' φ.1 (runAt b D) c) :
    (chainRunLine hH D).map φ (runGen hH D (g.gen (runAt a D))) =
      runGen hH D (c • g'.gen (runAt b D)) := by
  have e := congrArg (runElt chainBase_exists_lift chainBase_existsUnique_factor
    (invertible_runDet_chainPoint hH) (exists_runPushMap hH) D b)
      ((isScaledAt_iff hH (isComap_runAt φ D) c).1 h)
  rw [map_runElt]
  exact e

end Generators

/-- **Near two points the line of one run is trivial and that of another one is not.** -/
theorem exists_lineClass_runLine_ne_zero {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    {c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L}
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (hc : c ≠ 0) {W : ClassicalPrestack k}
    (F : W.toBasedCategory ⥤ᵇ (chainsOver k H X ρ).toBasedCategory)
    (F' : W.toBasedCategory ⥤ᵇ (chainsOver k H X ρ').toBasedCategory) (E : RootSet ρ)
    (E' : RootSet ρ') {z₁ z₂ z : W.obj} [Algebra.Smooth k (W.p.obj z₁)]
    [Algebra.Smooth k (W.p.obj z₂)] [Algebra.Smooth k (W.p.obj z)] [IsDomain (W.p.obj z)]
    (d₁ : CoordinateSystem k (W.p.obj z₁) (Fin 1)) (d₂ : CoordinateSystem k (W.p.obj z₂) (Fin 1))
    (d : CoordinateSystem k (W.p.obj z) (Fin 1)) (m₁ : z₁ ⟶ z) (m₂ : z₂ ⟶ z)
    {g₁ : RunGenerators (F.obj z₁).1} {g₂ : RunGenerators (F.obj z₂).1}
    {g : RunGenerators (F.obj z).1} (h₁ : IsScaledAt g₁ g (F.map m₁).1 (runAt (F.obj z) E) 1)
    (h₂ : IsScaledAt g₂ g (F.map m₂).1 (runAt (F.obj z) E) 1) {g₁' : RunGenerators (F'.obj z₁).1}
    {g₂' : RunGenerators (F'.obj z₂).1} {g' : RunGenerators (F'.obj z).1}
    {a : (F'.obj z).1.algebra}
    (h₁' : IsScaledAt g₁' g' (F'.map m₁).1 (runAt (F'.obj z) E') 1)
    (h₂' : IsScaledAt g₂' g' (F'.map m₂).1 (runAt (F'.obj z) E') a) (v : (W.p.obj z)ˣ)
    (hv : (eqToHom (F'.w_obj z).symm).hom v.val = a)
    (hne : letI := (W.p.map m₁).hom.toRingHom.toAlgebra
      letI := (W.p.map m₂).hom.toRingHom.toAlgebra
      ∀ (η₁ : Ω[W.p.obj z₁⁄k]) (η₂ : Ω[W.p.obj z₂⁄k]) (q : W.p.obj z),
        (↑v⁻¹ : W.p.obj z) • D k (W.p.obj z) v ≠
          KaehlerDifferential.map k k (W.p.obj z₁) (W.p.obj z) η₁ +
            KaehlerDifferential.map k k (W.p.obj z₂) (W.p.obj z) η₂ + D k (W.p.obj z) q) :
    ∃ (Z : ClassicalPrestack k) (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory),
      ((chainRunLine hH E).pullback (G.comp F)).lineClass c = 0 ∧
        ((chainRunLine hH E').pullback (G.comp F')).lineClass c ≠ 0 ∧
          ∀ x : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ x), G.obj y = z₁ ∨ G.obj y = z₂ := by
  replace hv : (show (F'.obj z).1.algebra from (eqToHom (F'.w_obj z).symm).hom v.val) * 1 = a :=
    (mul_one _).trans hv
  refine StackLine.exists_lineClass_pullback_ne_zero i hc (chainRunLine hH E) (chainRunLine hH E')
    F F' d₁ d₂ d m₁ m₂ (span_runGen hH E g₁) (span_runGen hH E g₂) ?_ (span_runGen hH E' g₁')
    (span_runGen hH E' g₂') v ?_ hne
  · exact (map_runGen hH E (F.map m₁) h₁).trans (map_runGen hH E (F.map m₂) h₂).symm
  · rw [map_runGen hH E' (F'.map m₁) h₁', map_runGen hH E' (F'.map m₂) h₂']
    refine Eq.trans ?_ (smul_runGen hH E' _ _).symm
    exact congrArg (runGen hH E') ((congrArg (· • _) hv).symm.trans (mul_smul _ _ _))

end SatakeTheory

end
