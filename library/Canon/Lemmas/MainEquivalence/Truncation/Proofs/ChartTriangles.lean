import Canon.Lemmas.MainEquivalence.TStructure.StableTruncations
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.ChartReflections
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OpenVanishing
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.SmoothOrthogonality

/-!
# Truncation along an open part, from charts

Let smooth charts with smooth coproducts reach every reduced point of a prestack in groupoids. If on
each chart every crystal is an extension of one that vanishes on an open part by one without maps to
such crystals, then the same is true on the prestack: the crystals that vanish on the open part are
those of degrees at least `n` of a t-structure, for all `n`.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_of_chart_triangles`.
-/

universe u

open CategoryTheory Pretriangulated Triangulated
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh preservesSmallColimits_underlyingPullback_field)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **The crystals that vanish on an open part belong to a t-structure** if they have reflections on
charts. -/
theorem exists_tStructure_of_chart_triangles {Λ : Type (u + 1)} (a : Λ → X.obj)
    [∀ i, Algebra.Smooth k (X.p.obj (a i))]
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (hpair : ∀ (i : Λ) (b : X.obj), Algebra.Smooth k (X.p.obj b) →
      ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), Algebra.Smooth k (X.p.obj c) ∧
        smoothPointMaps X n ∧
        ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {U : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (h : ∀ i (F : StableHomotopy (isStableCategory_qcoh X.deRham)),
      ∃ (A Z : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec (a i)))))
        (f : A ⟶ (chartRestriction (a i)).obj F) (g : (chartRestriction (a i)).obj F ⟶ Z)
        (δ : Z ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang _ ∧
          vanishingOn U (a i) Z ∧ (vanishingOn U (a i)).leftOrthogonal A) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)),
      ∀ n F, t.ge n F ↔ ZeroOver {a | U a} F := by
  let P : ObjectProperty (StableHomotopy (isStableCategory_qcoh X.deRham)) := fun F =>
    ∀ i, vanishingOn U (a i) ((chartRestriction (a i)).obj F)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hF i =>
    (vanishingOn U (a i)).prop_of_iso ((chartRestriction (a i)).mapIso e) (hF i)⟩
  have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun F hF i => by
    obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
      (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh _)
      (F := CoarseFunctor.Frame.pointRestriction X (a i))
      (preservesSmallColimits_underlyingPullback_field _)
    exact (vanishingOn U (a i)).prop_of_iso (((chartRestriction (a i)).commShiftIso n).app F).symm
      ((vanishingOn U (a i)).le_shift n _ (hF i))⟩⟩
  obtain ⟨t, ht⟩ := exists_tStructure_of_forall_triangle P fun F =>
    exists_distTriang_of_charts X a (fun b => Algebra.Smooth k (X.p.obj b)) ha inferInstance hpair
      (vanishingOn U) (fun g _ _ hg _ hM => vanishingOn_pointPullback hg hM) F fun i => by
        obtain ⟨A, Z, f, g, δ, hT, hZ, hA⟩ := h i F
        exact ⟨A, Z, f, g, δ, hT, hZ, fun g _ hg =>
          leftOrthogonal_vanishingOn_pointPullback hU.of_hom hg hA⟩
  exact ⟨t, fun n F => (iff_of_eq (congrFun (ht n).2 F)).trans
    (zeroOver_iff_vanishingOn a ha hU F).symm⟩

end SatakeTheory.MainEquivalence
