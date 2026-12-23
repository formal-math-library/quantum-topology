/-
Model: a diagram of `S² × S¹` that is strongly admissible for the structure of its crossings.
-/
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Models.FurtherTheory.SpinClass.SphereCircleBasepoints
import Canon.Models.FurtherNotions.KnotFloer.HandleUnknotHomology

/-!
# Strong admissibility of the diagram of `S² × S¹`

The two crossings of the diagram of genus one belong to one `Spin^c` structure.  A periodic domain
differs by a constant from the domain of a class from a crossing to itself, whose index is zero, so
the first Chern class of the structure pairs with it to twice its value outside the two bigons.  As
a domain that is not constant has a greater value in one of the bigons, the diagram is strongly
admissible, wherever the basepoint is.

## Main results

* `FurtherNotions.PlusHomology.hasChernPairing`: the pairing with a periodic domain.
* `FurtherNotions.PlusHomology.exists_isAdmissibleFor_infinity`: the structure of the crossings.
-/

open scoped Manifold ContDiff
open Set hiding inclusion
open HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis
open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle
open FurtherNotions.KnotFloer.HandleUnknot
open SphereCircleFinger (offCircles inclusion lowerCircle upperCircle)
open Manifold3.SphereCircle (lower upper)

noncomputable section

namespace FurtherNotions.PlusHomology

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

variable {z : AngleTorus} (hz : inclusion z ∈ offCircles)

/-- The measures of a periodic domain at a crossing add up to twice its value outside the bigons, as
the index of a class with that domain is zero. -/
theorem measures_eq (x : (diagram hz).Generator) {P : AngleTorus → ℤ}
    (hP : IsPeriodic (diagram hz) P) :
    eulerMeasure (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) P +
      2 * pointMeasure (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) P x.1 =
        2 * P SphereCircleFinger.torusBasepoint := by
  obtain ⟨hu, hl⟩ := FloerTheory.SphereCircleVertex.torusBasepoint_notMem
  have hv := basepoint_mem (D := diagram SphereCircleFinger.inclusion_torusBasepoint_mem)
  obtain ⟨φ, c, -, hφ⟩ := exists_class_of_isPeriodicDomain (genus_pos hz) x hP
  have hc : P SphereCircleFinger.torusBasepoint + c = 0 :=
    (isClassMultiplicity_iff (curves_eq hz).1 (curves_eq hz).2 hv hu hl x.2 x.2 φ _).1
      ((hφ _ hv _).2 rfl)
  let D := AnalyticBridge.pointed (diagram hz) Nat.one_pos
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R,
      P s + c = regionValue (fun p => P p + c) R := fun R hR s hs => hφ.eqOn_region
    (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
    (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed) hR hs
  have hμ := (isMaslovIndex_iff (curves_eq hz).1 (curves_eq hz).2 x.2 x.2 φ 0).2 (sub_self _).symm
  have h := D.maslovIndex_eq_measures x x hμ hφ
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have he := FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper hreg (-c)
  have hp := pointMeasure_add_const (a := range ∘ D.lower) (b := range ∘ D.upper)
    (fun p => P p + c) (-c) fun p => D.isCrossing_of_mem_points x
  rw [D.isOfType.eulerCharacteristic_eq_of_punctured, show D.genus = 1 from rfl] at he
  rw [show (D.d : ℚ) = 1 from Nat.cast_one] at hp
  simp only [add_neg_cancel_right] at he hp
  refine (congrArg₂ (fun u v => u + 2 * v) he hp).trans ?_
  rw [show (P SphereCircleFinger.torusBasepoint : ℚ) = -c by
    exact_mod_cast eq_neg_of_add_eq_zero_left hc]
  push_cast at h ⊢
  linear_combination -h

/-- The first Chern class of the structure of a crossing pairs with a periodic domain to twice its
value outside the bigons. -/
theorem hasChernPairing {s : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space}
    {x : (diagram hz).Generator} (hx : x ∈ (diagram hz).spinGenerators s)
    {φ : SphereCircleModel.Space → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
      (Manifold3.circleSet upperCircle) {inclusion z} φ) :
    HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle φ s
      (2 * φ SphereCircleFinger.outerPoint) := by
  have hD := (diagram hz).isDiagram
  have hι := hD.complexStructure
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses hD (a := (diagram hz).lower)
    (b := (diagram hz).upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨p, hp, hs⟩ := hx
  have hmem : ∀ c : Fin 1 → Set AngleTorus, SymmetricProductSpace.mk p ∈ torus c →
      ∀ k, p k ∈ c k := by
    rintro c ⟨p', hp', h⟩ k
    obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    show p' (τ k) ∈ c k
    rw [Subsingleton.elim (τ k) k]
    exact hp' k
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hs
  have hP : Manifold3.IsPeriodicDomain univ (⋃ k, range ((diagram hz).lower k))
      (⋃ k, range ((diagram hz).upper k)) {z} (φ ∘ inclusion) := by
    have h1 := (inclusion_comp_curves hz).1 ▸ Manifold3.circleSet_comp _ (diagram hz).lower
    have h2 := (inclusion_comp_curves hz).2 ▸ Manifold3.circleSet_comp _ (diagram hz).upper
    have h3 : inclusion '' univ = lower ∩ upper := image_univ.trans hι.range_eq
    refine Manifold3.IsPeriodicDomain.comp hι.isEmbedding ?_
    show Manifold3.IsPeriodicDomain (inclusion '' univ)
      (inclusion '' Manifold3.circleSet (diagram hz).lower)
      (inclusion '' Manifold3.circleSet (diagram hz).upper) (inclusion '' {z}) φ
    rw [h3, image_singleton]
    exact h1 ▸ h2 ▸ hφ
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := (diagram hz).genus)
    (o := SphereCircleModel.orientation) hD.isPointed SphereCircleModel.isLocalFrameOn_frame
    (fun _ => rfl) hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab
    (AnalyticBridge.pointed (diagram hz) Nat.one_pos).contMDiff_lower
    (AnalyticBridge.pointed (diagram hz) Nat.one_pos).contMDiff_upper hw (Equiv.refl _)
    (hmem _ (hp ▸ x.2.1)) (hmem _ (hp ▸ x.2.2)) hv hball hP
  have hK0 : K = 2 * φ SphereCircleFinger.outerPoint := by
    have h : (φ ∘ inclusion) SphereCircleFinger.torusBasepoint = φ SphereCircleFinger.outerPoint :=
      congrArg φ SphereCircleFinger.inclusion_torusBasepoint
    refine Int.cast_injective (α := ℚ) (hKe.trans (Eq.trans ?_ ((measures_eq hz x hP).trans
      ((congrArg (fun k : ℤ => 2 * (k : ℚ)) h).trans (by push_cast; rfl)))))
    rw [← hp, pointMeasure, SymmetricProductSpace.points_mk, Multiset.map_coe, List.map_ofFn,
      Multiset.sum_coe, List.sum_ofFn]
    rfl
  rw [(inclusion_comp_curves hz).1, (inclusion_comp_curves hz).2, hK0] at hK
  refine FurtherTheory.SpinClassSign.hasChernPairing_add_int 0 (fun y hy => ?_) hK
  obtain ⟨q, rfl⟩ := hι.range_eq.ge hy.1
  rw [hι.isEmbedding.injective.extend_apply, add_zero]
  rfl

/-- **Strong admissibility**: half of a pairing is the value of the periodic domain outside the
bigons, and a domain that is not constant has a greater value in one of the bigons. -/
theorem isAdmissibleFor_infinity {s : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space}
    {x : (diagram hz).Generator} (hx : x ∈ (diagram hz).spinGenerators s) :
    (diagram hz).IsAdmissibleFor .infinity s := by
  refine ⟨fun _ φ hφ hne n hk => ?_, fun h => (h (mem_univ _)).elim⟩
  rw [(inclusion_comp_curves hz).1, (inclusion_comp_curves hz).2] at hφ hne hk ⊢
  have hn := SphereCircleFinger.hasChernPairing_unique hz hk (hasChernPairing hz hx hφ)
  obtain ⟨a, m, hm⟩ := SphereCircleFinger.exists_eq_of_isPeriodicDomain hφ
  have h0 := hm _ SphereCircleFinger.bigons_outerPoint.1
  rw [SphereCircleFinger.bigons_outerPoint.2] at h0
  have ha := hm _ hz
  rw [show φ (inclusion z) = 0 from hφ.2.1 _ rfl] at ha
  have h1 := hm _ SphereCircleFinger.bigons_bigonPoint.1
  have h2 := hm _ SphereCircleFinger.bigons_lowPoint.1
  rw [SphereCircleFinger.bigons_bigonPoint.2] at h1
  rw [SphereCircleFinger.bigons_lowPoint.2] at h2
  obtain ⟨y, hy, hy0⟩ := hne
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hy0 (by rw [hm y hy]; omega)
  rcases hm0.lt_or_gt with h | h
  exacts [⟨_, SphereCircleFinger.bigons_bigonPoint.1, by omega⟩,
    ⟨_, SphereCircleFinger.bigons_lowPoint.1, by omega⟩]

/-- The two crossings belong to one structure, for which the diagram is strongly admissible. -/
theorem exists_isAdmissibleFor_infinity :
    ∃ s, (diagram hz).spinGenerators s = univ ∧ (diagram hz).IsAdmissibleFor .infinity s := by
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ hz
  exact ⟨s, hs, isAdmissibleFor_infinity hz (hs.ge (mem_univ (source hz)))⟩

end FurtherNotions.PlusHomology
