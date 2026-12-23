import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleDimension
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.OpenClassicalPoints

/-!
# Affine opens of powers of a curve as tuples of points

An affine open of a power of a scheme, in the part where the labels of different clusters of a
colour are disjoint, is a tuple of points of the colour.  It has at most one map to any other tuple.
A tuple that is smooth over the power of a curve has, near each of its points, smooth maps from such
opens with one coordinate for each label.

## Main definitions and results

* `SatakeTheory.MainEquivalence.tupleOpen`: an affine open as a tuple of points.
* `SatakeTheory.MainEquivalence.exists_tupleOpen`: smooth tuples come from them smooth locally.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
open AlgebraicGeometry.BeilinsonDrinfeld (power coord tuple coord_comp coord_tuple power_hom_ext)
open ClassicalLanglands (dimensionLocus_eq_top_of_smoothOfRelativeDimension exists_coordinateChart)
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open SatakeTheory.SmoothCrystalsLight (openPoint)

namespace SatakeTheory.MainEquivalence

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {c : FactorisationColour.{u + 1}}

section Opens

variable {V : (power X (ULift.{u} c.Label)).left.Opens} (hV : IsAffineOpen V)
  (h : V ≤ IsTupleChart.clusterOpen X c)

/-- An affine open of a power of a scheme as a tuple of points. -/
def tupleOpen : (ofFunctor (colourTuples X c)).obj :=
  ⟨.of k Γ((power X (ULift.{u} c.Label)).left, V), fun i => coord (openPoint hV) ⟨i⟩,
    IsTupleChart.isClusterDisjoint_iff.2 (by
      rw [show (tuple fun i : ULift.{u} c.Label => coord (openPoint hV) i) = openPoint hV from
        power_hom_ext fun i => coord_tuple _ i]
      exact hV.range_fromSpec.trans_subset h)⟩

/-- An affine open has at most one map to a tuple. -/
theorem subsingleton_tupleOpen_hom (v) : Subsingleton (tupleOpen hV h ⟶ v) := ⟨fun f g => by
  have key (f : tupleOpen hV h ⟶ v) : testHom f.1 ≫ openPoint hV =
      tuple fun i : ULift.{u} c.Label => v.2.1 i.down := power_hom_ext fun i =>
    (coord_comp _ _ i).trans ((congrFun (congrArg Subtype.val f.2) i.down).trans
      (coord_tuple (fun i : ULift.{u} c.Label => v.2.1 i.down) i).symm)
  exact CategoryOfElements.ext _ _ _ (Quiver.Hom.op_inj
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      ((cancel_mono (openPoint hV)).1 ((key f).trans (key g).symm))))⟩

end Opens

/-- **Smooth tuples of points of a curve** come, smooth locally, from affine opens of the power with
one coordinate for each label. -/
theorem exists_tupleOpen [SmoothOfRelativeDimension 1 X.hom]
    (w : (ofFunctor (colourTuples X c)).obj)
    (hw : Smooth (tuple fun i : ULift.{u} c.Label => w.2.1 i.down).left) (p : PrimeSpectrum w.1) :
    ∃ (V : (power X (ULift.{u} c.Label)).left.Opens) (hV : IsAffineOpen V)
      (hc : V ≤ IsTupleChart.clusterOpen X c) (y : (ofFunctor (colourTuples X c)).obj) (g : w ⟶ y)
      (m : tupleOpen hV hc ⟶ y), Algebra.Smooth k Γ((power X (ULift.{u} c.Label)).left, V) ∧
        Nonempty (CoordinateSystem k Γ((power X (ULift.{u} c.Label)).left, V) (Fin (c.size + 1))) ∧
          g.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap g.1.hom.toRingHom) ∧
            m.1.hom.toRingHom.Smooth := by
  let Y := power X (ULift.{u} c.Label)
  have hd : SmoothOfRelativeDimension (Nat.card (ULift.{u} c.Label)) Y.hom :=
    smoothOfRelativeDimension_power _
  rw [show Nat.card (ULift.{u} c.Label) = c.size + 1 by simp] at hd
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth (c.size + 1) _
  let t := tuple fun i : ULift.{u} c.Label => w.2.1 i.down
  obtain ⟨n, V, hVc, hpV, hV, ⟨s⟩⟩ := exists_coordinateChart (X := Y)
    (IsTupleChart.isClusterDisjoint_iff.1 w.2.2 ⟨p, rfl⟩)
  obtain rfl : n = c.size + 1 := coordinateSystem_card_eq hV s hpV
    ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (c.size + 1)).ge trivial)
  -- a small basic open around the given point goes to the affine open
  let W : TopologicalSpace.Opens (PrimeSpectrum w.1) := t.left ⁻¹ᵁ V
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hf⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (show p ∈ W from hpV) W.isOpen
  let l : w.1 ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k w.1 (Localization.Away f))
  have : IsOpenImmersion (testHom l).left :=
    IsOpenImmersion.of_isLocalization (R := w.1) (S := Localization.Away f) f
  have hr : Set.range (testHom l).left = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum w.1)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  have : IsOpenImmersion (openPoint hV).left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  obtain ⟨a, ha, -⟩ := Scheme.existsUnique_algSpec_lift (openPoint hV) (testHom l ≫ t) (by
    rintro _ ⟨q, rfl⟩
    exact hV.range_fromSpec.ge (hf (hr.le ⟨q, rfl⟩)))
  let y : (ofFunctor (colourTuples X c)).obj := ⟨_, (colourTuples X c).map l w.2⟩
  have hc := hVc.trans inf_le_left
  let m : tupleOpen hV hc ⟶ y := CategoryOfElements.homMk _ _ a (Subtype.ext (funext fun i =>
    (coord_comp _ _ (ULift.up.{u} i)).symm.trans
      ((congrArg (fun z => coord z (ULift.up.{u} i)) ha).trans
        ((coord_comp _ _ (ULift.up.{u} i)).trans
          (congrArg (testHom l ≫ ·) (coord_tuple _ (ULift.up.{u} i)))))))
  have h : Smooth ((testHom a).left ≫ (openPoint hV).left) := by
    rw [← Over.comp_left, show testHom a ≫ _ = _ from ha, Over.comp_left]
    infer_instance
  have : Smooth (testHom a).left :=
    (MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
      (P := @Smooth.{u})).of_postcomp _ _ (inferInstanceAs (Mono (openPoint hV).left)) h
  exact ⟨V, hV, hc, y, CategoryOfElements.homMk _ _ l rfl, m, SmoothCrystals.smooth_functions hV,
    ⟨s⟩, smooth_of_testHom l, hr.ge hpf, smooth_of_testHom a⟩

end SatakeTheory.MainEquivalence

end
