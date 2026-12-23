import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.LineClasses
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FramesIn
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenSquare
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.PushClasses
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.StepCrystals

/-!
# Half-twisted sheaves over an open of the curve

The crystal of a half-twisted sheaf over one step restricts to the chains over an affine open of the
curve.  A crystal on these chains that is the product of such a restriction with the pullback of a
class of the open extends to the curve by the action of the direct image of the class.

## Main definitions and results

* `SatakeTheory.LocalHecke.crystalsIn`: the restriction to the chains over an open.
* `SatakeTheory.LocalHecke.curveIn`: the map from these chains to the open.
* `SatakeTheory.LocalHecke.exists_pushedClasses`: the extension to the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory.CrystalPoint (openDeRham)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)

noncomputable section

namespace SatakeTheory

/-- The left adjoint of a fully faithful functor inverts the units. -/
theorem _root_.CategoryTheory.Adjunction.isIso_map_unit_comp {C D : Type*} [Category* C]
    [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.Full] [R.Faithful] {A B : C}
    (e : B ≅ R.obj (L.obj A)) : IsIso (L.map (adj.unit.app A ≫ e.inv)) := by
  rw [Functor.map_comp]
  infer_instance

/-- Maps to the image of a fully faithful right adjoint are known after the left adjoint. -/
theorem _root_.CategoryTheory.Adjunction.bijective_map_of_iso {C D : Type*} [Category* C]
    [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.Full] [R.Faithful] {B : C} {N : D}
    (e : B ≅ R.obj N) (A : C) : Function.Bijective (L.map : (A ⟶ B) → (L.obj A ⟶ L.obj B)) := by
  have : IsIso (adj.unit.app B) := adj.isIso_unit_app_of_iso e
  have h (f : A ⟶ B) : adj.homEquiv A (L.obj B) (L.map f) = f ≫ adj.unit.app B := by
    simp [adj.homEquiv_unit]
  exact ⟨fun f f' e => (cancel_mono (adj.unit.app B)).1 ((h f).symm.trans
    ((congrArg _ e).trans (h f'))), fun φ => ⟨adj.homEquiv _ _ φ ≫ inv (adj.unit.app B),
      (adj.homEquiv _ _).injective (by rw [h]; simp)⟩⟩

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (U : X.left.Opens)

/-- The inclusion of the chains over an open. -/
@[reducible] def chainsInι : (chainsIn hL U).toBasedCategory ⥤ᵇ
    (localFibre hL (identity (heckeColour.{u} 0))).toBasedCategory :=
  restrictPointsι _ _ _

/-- The point of the curve of a chain of one step. -/
@[reducible] def stepPoint : (localFibre hL (identity (heckeColour.{u} 0))).toBasedCategory ⥤ᵇ
    (CrystalPoint.schemePrestack X).toBasedCategory :=
  curvePoint hL (σ := identity (heckeColour.{u} 0)) (0 : Fin 1)

variable {U} in
/-- The chains whose point lies in the open. -/
theorem liesIn_iff (a : (localFibre hL (identity (heckeColour.{u} 0))).obj) :
    liesIn hL U a ↔ Set.range ((stepPoint hL).obj a).2.left ⊆ (U : Set X.left) := by
  have hl : ∀ i j : FactorisationOperation.Label a.1.chain.operation, i = j := by
    rw [show a.1.chain.operation = identity (heckeColour.{u} 0) from a.2]
    exact fun i j => Subsingleton.elim (α := Fin 1) i j
  rw [Set.range_subset_iff]
  exact ⟨fun h y => h _ trivial, fun h i y _ => hl _ i ▸ h y⟩

theorem exists_curveIn :
    ∃ g : (chainsIn hL U).deRham ⟶ (CrystalPoint.schemePrestack (openOver U)).deRham,
      g ≫ openDeRham U = ClassicalPrestack.deRhamMap (chainsInι hL U) ≫
        ClassicalPrestack.deRhamMap (stepPoint hL) ∧
      IsPullback (Hom.points g) (Hom.points (ClassicalPrestack.deRhamMap (chainsInι hL U)))
        (Hom.points (openDeRham U)) (Hom.points (ClassicalPrestack.deRhamMap (stepPoint hL))) :=
  exists_isPullback_restrictPoints U (stepPoint hL) _ (liesIn_of_hom hL U) (liesIn_iff hL)

/-- The map from the chains over an open to the open, on de Rham prestacks. -/
def curveIn : (chainsIn hL U).deRham ⟶ (CrystalPoint.schemePrestack (openOver U)).deRham :=
  (exists_curveIn hL U).choose

theorem curveIn_comp : curveIn hL U ≫ openDeRham U =
    ClassicalPrestack.deRhamMap (chainsInι hL U) ≫ ClassicalPrestack.deRhamMap (stepPoint hL) :=
  (exists_curveIn hL U).choose_spec.1

/-- **The chains over an open** are the base change of the open, on de Rham prestacks. -/
theorem isPullback_curveIn :
    IsPullback (Hom.points (curveIn hL U))
      (Hom.points (ClassicalPrestack.deRhamMap (chainsInι hL U))) (Hom.points (openDeRham U))
      (Hom.points (ClassicalPrestack.deRhamMap (stepPoint hL))) :=
  (exists_curveIn hL U).choose_spec.2

variable [CharZero k] [InnerFibration (automorphicFamily.proj k H X)]

/-- **Half-twisted sheaves over an open**: the crystals on the chains over it. -/
def crystalsIn : (twistedIndex k H X).Fiber (steps 1) ⥤ HoCrystals (chainsIn hL U) :=
  stepCrystals hL ⋙ hoPullback (chainsInι hL U)

/-- The class of the crystal of a half-twisted sheaf over one step. -/
@[reducible] def stepClass (y : (twistedIndex k H X).Fiber (steps 1)) : KindClasses hL true :=
  crystalClass hL (Z := FactorisationOperad.single (FactorisationColour.whole.{u + 1} 0 true)) y.2
    (alone (FactorisationColour.whole.{u + 1} 0 true))

/-- Products with classes of the curve, as crystals. -/
theorem stepClass_eq_mul_iff {y z : (twistedIndex k H X).Fiber (steps 1)}
    {c : SheafClasses (LanglandsStatement.schemeDeRham X)} :
    stepClass hL y = pullbackClass (kindCurve hL true) c * stepClass hL z ↔
      sheafClass ((stepCrystals hL).obj y).as.as =
        pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c *
          sheafClass ((stepCrystals hL).obj z).as.as := by
  let A := (chainsIso hL (identity (heckeColour.{u} 0))).hom
  have hf : A ≫ kindCurve hL true = ClassicalPrestack.deRhamMap (stepPoint hL) :=
    Iso.hom_inv_id_assoc _ _
  rw [sheafClass_stepCrystals, sheafClass_stepCrystals, ← hf]
  refine (bijective_pullbackClass (f := A)
    (isPointwiseEquivalence_of_isIso _)).1.eq_iff.symm.trans (Eq.congr_right ?_)
  refine (map_mul (pullbackClass A) _ _).trans (congrArg (· * _) ?_)
  exact pullbackClass_pullbackClass _ _ _

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {U} (hU : IsAffineOpen U)

include hH hA hU in
/-- **Half-twisted sheaves over an affine open extend to the curve**, and products with classes of
the open go to products with their direct images. -/
theorem exists_pushedClasses :
    ∃ push : SheafClasses (CrystalPoint.schemePrestack (openOver U)).deRham →
        SheafClasses (LanglandsStatement.schemeDeRham X),
      (∀ c, pullbackClass (openDeRham U) (push c) = c) ∧
      ∀ y : (twistedIndex k H X).Fiber (steps 1), ∃ (L : (twistedIndex k H X).Fiber (steps 1))
        (u : y ⟶ L), IsIso ((crystalsIn hL U).map u) ∧
          (∀ y', Function.Bijective fun f : y' ⟶ L => (crystalsIn hL U).map f) ∧
          ∀ c (z : (twistedIndex k H X).Fiber (steps 1)),
            sheafClass ((crystalsIn hL U).obj y).as.as =
              pullbackClass (curveIn hL U) c * sheafClass ((crystalsIn hL U).obj z).as.as →
            stepClass hL L = pullbackClass (kindCurve hL true) (push c) * stepClass hL z := by
  obtain ⟨h₁, h₂, h₃⟩ := isAffineMorphism_openDeRham hU
  obtain ⟨push, hp, hR⟩ := exists_pushClass (openDeRham U) h₁ h₂ h₃
  obtain ⟨R, adj, hf, hf', hR⟩ := hR _ (curveIn_comp hL U) (isPullback_curveIn hL U)
  obtain ⟨a, -, hmul, ha⟩ := exists_baseObjects (k := k) (H := H) (X := X) hL hH hA
  refine ⟨push, hp, fun y => ?_⟩
  -- the extension is the action of the direct image of the structure sheaf
  obtain ⟨z, hz⟩ := exists_isAction (hasTuples_automorphicFamily hH hA)
    ((hmul (push 1) 1).obj_eq 0) y.2
  have hz' : (twistedIndex k H X).obj z = steps 1 := by
    obtain ⟨_, _, _, φ, -, hφ⟩ := hz
    exact @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ φ hφ.toIsHomLift
  let L : (twistedIndex k H X).Fiber (steps 1) := ⟨z, hz'⟩
  have hz := (stepClass_eq_mul_iff hL (y := L)).1 ((ha (push 1) y.1 z y.2 hz').1 hz)
  let M := ((stepCrystals hL).obj y).as.as
  let N := (ClassicalPrestack.dmodPullback (chainsInι hL U)).app _ M
  obtain ⟨e⟩ : Nonempty ((stepCrystals hL).obj L ≅ R.obj (hoObj N)) :=
    sheafClass_eq_iff.1 (hz.trans (hR 1 M N (by
      rw [map_one, one_mul]
      exact (pullbackClass_sheafClass _ _).symm)).symm)
  let R' : HoCrystals (chainsIn hL U) ⥤
    HoCrystals (localFibre hL (identity (heckeColour.{u} 0))) := R
  have : R'.Full := hf
  have : R'.Faithful := hf'
  have adj' : hoPullback (chainsInι hL U) ⊣ R' := adj
  let v : (stepCrystals hL).obj y ⟶ (stepCrystals hL).obj L := adj'.unit.app _ ≫ e.inv
  refine ⟨L, (stepCrystals hL).preimage v, ?_, fun y' => ?_, fun c z h => ?_⟩
  · change IsIso ((hoPullback (chainsInι hL U)).map ((stepCrystals hL).map _))
    rw [Functor.map_preimage]
    exact adj'.isIso_map_unit_comp e
  · exact (adj'.bijective_map_of_iso e _).comp
      ⟨(stepCrystals hL).map_injective, (stepCrystals hL).map_surjective⟩
  · exact (stepClass_eq_mul_iff hL).2 ((sheafClass_eq_iff.2 ⟨e⟩).trans
      (hR c _ N (h.trans (congrArg _ (pullbackClass_sheafClass _ _).symm))))

end LocalHecke

end SatakeTheory

end
