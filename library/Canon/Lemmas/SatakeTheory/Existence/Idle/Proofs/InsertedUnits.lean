import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.InsertedRoots
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TupleColours
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitCrystal
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes

/-!
# The value of the unit at an inserted step

The sheaf over one step of a crystal on pairs of loops whose pullback to trivial loops is the
structure sheaf is a unit on the chains into which an idle step is inserted.

## Main results

* `SatakeTheory.nonempty_newStep_iso`: the crystal at the new step of a tuple.
* `SatakeTheory.isUnitVertex_insertedStep`: its pullback to the chains with an inserted step.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
  SSet InfinityCat Simplicial
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open LanglandsStatement.FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke

namespace SatakeTheory

/-- Sheaves isomorphic to the structure sheaf are units. -/
theorem isUnitVertex_of_iso {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (i : hoObj x ≅ hoObj (Prestack.structureSheaf Y)) :
    IsUnitVertex (Prestack.qcohProj Y) x.1 := by
  have hY := Prestack.isSymmetricMonoidal_qcoh Y
  obtain ⟨f, hf⟩ := Operators.exists_isInvertibleEdge_of_iso (C := ⟨_, _, hY⟩) i
  exact .of_isInvertibleEdge hY.isCoCartesianFibration.1 (Prestack.isUnitVertex_structureSheaf Y) hf

/-- Crystals whose pullback is the structure sheaf. -/
theorem isUnitVertex_pullback_of_iso {k : Type u} [Field k] [CharZero k]
    {A B C : ClassicalPrestack k} {T : SSet.{u + 1}}
    (G : T ⟶ (Prestack.QCoh C.deRham : SSet.{u + 1}))
    (φ : B.toBasedCategory ⥤ᵇ C.toBasedCategory) (ψ : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (x : T _⦋0⦌) {M : Crystals C} (e : hoObj (G.app _ x) ≅ M)
    (i : (crystalPullback (ψ.comp φ)).obj M ≅ hoObj (Prestack.structureSheaf A.deRham)) :
    IsUnitVertex (Prestack.qcohProj A.deRham)
      ((G ≫ dmodPullback φ ≫ dmodPullback ψ).app _ x).1 :=
  isUnitVertex_of_iso (eqToIso (congrArg (fun g => hoObj (g.app _ (G.app _ x)))
    (dmodPullback_comp_eq ψ φ)).symm ≪≫ (crystalPullback (ψ.comp φ)).mapIso e ≪≫ i)

instance (Y : FactorisationOperad.{u}) : Subsingleton ((addStep Y).colour (newStep Y)).Label :=
  inferInstanceAs (Subsingleton (Fin 1))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

include hq in
/-- **The crystal at the new step** of a sheaf with the value of a crystal on loops there. -/
theorem nonempty_newStep_iso {Y : FactorisationOperad.{u + 1}}
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (addStep Y))} {N : Crystals (loopPrestack k H (Fin 2))}
    {α : (fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (addStep Y)).obj A ⟶ (stepSheaf hH 𝒜 F hL).obj N}
    (hα : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (addedStep Y) α) :
    Nonempty ((colourCrystalHo hL hH (addStep Y) (newStep Y)).obj A ≅
      (rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity (Y := addStep Y) (r := newStep Y) rfl) hL
        (endNodes rfl)).obj N) := by
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  have := (chosenTransport hq (addedStep Y)).isStronglyCocartesian_arrowAt A
  obtain ⟨i₀, hi₀, -⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := indexFunctor q)
    (f := addedStep Y) ((chosenTransport hq (addedStep Y)).arrowAt A) α
  obtain ⟨i⟩ := (isFibreModel_fibreHo (p := q) (steps 1)).nonempty_iso i₀ hi₀
  have h₁ : ((steps.{u + 1} 1).colour (0 : Fin 1)).isHecke = true := rfl
  obtain ⟨j⟩ := nonempty_loopSheaf_colourCrystal_iso hH 𝒜 F hL (Y := steps 1) (r := (0 : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) h₁
  exact nonempty_colourCrystal_iso hH 𝒜 F hq (Y := addStep Y) (r := newStep Y)
    (hasOneLabel_colourIdentity rfl) (hasOneLabel_colourIdentity (Y := steps 1) h₁)
    ((colourCrystalHo hL hH (steps 1) (0 : Fin 1)).mapIso i ≪≫ j.app N)

variable {c : FactorisationColour.{u + 1}} {hc : c.isHecke = true} {j : c.Label}
  {p : Equiv.Perm (Fin 2)}
  (J : StepInsertion hL (follows_attachStep_output hc j p) (follows_attachStep_input hc j p))

include hq in
/-- **The value of the unit at an inserted step** is a unit. -/
theorem isUnitVertex_insertedStep {σ : MatrixRealisation k H}
    {N : Crystals (loopPrestack k H (Fin 2))} (hN : IsUnitCrystal σ 0 1 N)
    {A : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (addStep (single c))) :
        SSet.{u + 1}) _⦋0⦌}
    {α : (fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (addStep (single c))).obj (hoObj A) ⟶
        (stepSheaf hH 𝒜 F hL).obj N}
    (hα : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (addedStep (single c)) α) :
    IsUnitVertex (Prestack.qcohProj (localFibre hL (forgetOperation c)).deRham)
      ((colourCrystal hL hH (addStep (single c)) (newStep (single c)) ≫
        dmodPullback (localTransport hL (toInputIdentity (f := attachStep hc j p)
          (r := newStep (single c)) rfl)) ≫ dmodPullback (insertedStep J)).app _ A).1 := by
  have h := hasOneLabel_colourIdentity (Y := addStep (single c)) (r := newStep (single c)) rfl
  have hs := subsingleton_heckeInputs_colourIdentity (Y := addStep (single c))
    (a := newStep (single c))
  have := LocalHecke.subsingleton_rootSet hs
  have : Nonempty (RootSet (colourIdentity (addStep (single c)) (newStep (single c)))) :=
    ⟨inputRun (x := newStep (single c)) ⟨h.isHecke, rfl⟩⟩
  obtain ⟨e⟩ := nonempty_newStep_iso hH 𝒜 F hq hα
  obtain ⟨a⟩ := nonempty_idleRoots_attachStep hH J
  obtain ⟨i⟩ := hN.nonempty_pullback_iso hH 𝒜 F h hL (endNodes h.isHecke)
    (fun z q _ => (mem_agreeing_univ_iff hL).2 (fun D => (a.generators z).isIdleRun D) q trivial) a
  exact isUnitVertex_pullback_of_iso _ _ _ _ e i

end SatakeTheory

end
