/-
A flat band and a band with one full twist about the same circle of the half-plane.
-/
import Canon.Lemmas.Skein.HalfPlaneEmptyLink
import Canon.Lemmas.Skein.Kink.Twist
import Canon.Lemmas.Skein.MarkedClosed
import Canon.Lemmas.Skein.MarkedRetraction

/-!
# A flat and a twisted band about one circle

About one circle of the half-plane there are a flat band and a band with one full twist.  They are
not isotopic: their classes in the skein module over `ℤ` at `A = 1` are `-2` and `2`.

## Main results

* `MixedLemmas.Skein.exists_flat_twisted`: the two bands.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.HalfPlaneBand _root_.Skein.Kink

noncomputable section

namespace MixedLemmas.Skein

/-- The homothety of `ℝ³` with the ratio `4 / 3`. -/
def enlarge (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  id (0 + (4 / 3 : ℝ) • p)

/-- The homothety is an oriented coordinate ball. -/
theorem isOrientedBall_enlarge : IsOrientedBall (Manifold.Orientation.euclidean 3) enlarge :=
  (isLatticeCover_id (V := EuclideanSpace ℝ (Fin 3))).isOrientedBall
    (Manifold.Orientation.Preserves.id _) 0 (l := 4 / 3) (by norm_num) fun _ hγ h0 =>
      absurd ((AddSubgroup.mem_bot).1 hγ) h0

/-- The flat band of `ℝ³` about the circle of radius `2`. -/
theorem isBandFamily_enlarge : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    fun (_ : Fin 1) p => enlarge (tiltedBand 0 p) := by
  refine (isBandFamily_tiltedBand 0).comp_of_preserves isOrientedBall_enlarge.1 (fun x y e => ?_)
    isOrientedBall_enlarge.2.1
  have h : (0 : EuclideanSpace ℝ (Fin 3)) + (4 / 3 : ℝ) • x = 0 + (4 / 3 : ℝ) • y := e
  rw [zero_add, zero_add] at h
  exact smul_right_injective _ (by norm_num : (4 / 3 : ℝ) ≠ 0) h

/-- The flat band about the circle of radius `2` is a trivial framed knot. -/
theorem mk_enlarge (R : Type*) [CommRing R] (A : Rˣ)
    {K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet fun (_ : Fin 1) p => enlarge (tiltedBand 0 p)) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  have h : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ K := by
    refine ⟨enlarge, isOrientedBall_enlarge, by simp, ?_⟩
    rw [hK, bandSet_comp enlarge fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
    simp
  rw [SkeinModule.mk_trivialUnion _ R A h, neg_smul]

/-- **A flat and a twisted band about one circle.**  On the half-plane there are a flat closed band
and a closed band with the same centre line that are not isotopic as links. -/
theorem exists_flat_twisted (B : Set (EuclideanHalfSpace 2)) :
    ∃ c c' : Fin 1 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ,
      IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c ∧ IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c' ∧
      (∀ p, (c 0 p).2 = 0) ∧ (∀ s, c' 0 (s, 0) = c 0 (s, 0)) ∧
      ∀ L L' : MarkedLink (𝓡∂ 2) B, L.1 = bandSet c → L'.1 = bandSet c' →
        MarkedLinkClass.mk L ≠ MarkedLinkClass.mk L' := by
  obtain ⟨ε, hε, H⟩ := exists_pos_forall_isotopic_curveRibbon (C := coilCurve)
    (V := fun _ => turnField) contDiff_coilCurve (contDiff_turnField.comp contDiff_snd)
    coilCurve_periodic (fun _ => turnField_periodic)
    (fun u hu s t h => coilCurve_injective hu.1 h)
    (fun u _ t => linearIndependent_coilCurve u t)
  obtain ⟨ε', hε', H'⟩ := exists_pos_forall_isotopic_kink
  set w := min ε ε' with hw
  have hw0 : 0 < w := lt_min hε hε'
  obtain ⟨hb, -, -⟩ := H w hw0 (min_le_left _ _)
  have hj := isOrientedBall_halfPlaneBall
  refine ⟨fun i p => halfPlaneBall (enlarge (tiltedBand 0 p)),
    fun i p => halfPlaneBall (curveBand (fun _ : Fin 1 => coilCurve 0) (fun _ => turnField) w i p),
    isBandFamily_enlarge.comp_of_preserves hj.1 injective_halfPlaneBall hj.2.1,
    hb.comp_of_preserves hj.1 injective_halfPlaneBall hj.2.1, fun p => ?_, fun s => ?_,
    fun L L' hL hL' he => ?_⟩
  · simp [halfPlaneBall_snd, enlarge, tiltedBand]
  · refine congrArg halfPlaneBall ?_
    ext k
    fin_cases k <;> simp [curveBand, coilCurve, enlarge, tiltedBand] <;> ring
  · -- the flat band is a trivial knot, the twisted one the kink
    have e1 : MarkedSkeinModule.mk halfPlaneOrientation ℤ 1 L =
        (-2 : ℤ) • (1 : MarkedSkeinModule halfPlaneOrientation B ℤ 1) :=
      mk_image_halfPlaneBall ℤ 1 (K := ⟨_, 1, _, isBandFamily_enlarge, rfl⟩)
        ((mk_enlarge ℤ 1 rfl).trans (by norm_num)) L
        (hL.trans (bandSet_comp halfPlaneBall fun (_ : Fin 1) p => enlarge (tiltedBand 0 p)))
    have e2 : MarkedSkeinModule.mk halfPlaneOrientation ℤ 1 L' =
        (2 : ℤ) • (1 : MarkedSkeinModule halfPlaneOrientation B ℤ 1) := by
      have hK := (H' w hw0 (min_le_right _ _)).2 ⟨_, 1, _, hb, rfl⟩
        ((bandSet_curveBand_eq_curveRibbon _ _ hw0).trans (twistRibbon_eq w).symm)
      exact mk_image_halfPlaneBall ℤ 1
        (((SkeinModule.mk_eq_of_isotopic _ ℤ 1 hK).trans (mk_kink ℤ 1)).trans (by norm_num)) L'
        (hL'.trans (bandSet_comp halfPlaneBall
          (curveBand (fun _ : Fin 1 => coilCurve 0) (fun _ => turnField) w)))
    have e3 : (-2 : ℤ) • (1 : MarkedSkeinModule halfPlaneOrientation B ℤ 1) = (2 : ℤ) • 1 :=
      e1.symm.trans ((congrArg (fun q => (Submodule.Quotient.mk (Finsupp.single q (1 : ℤ)) :
        MarkedSkeinModule halfPlaneOrientation B ℤ 1)) he).trans e2)
    obtain ⟨β, hβ⟩ := exists_functional_mk_empty ℤ 1
    obtain ⟨ρ, hρ, -⟩ := MarkedSkeinModule.exists_retraction halfPlaneOrientation ℤ 1 B
    have h1 : β (ρ 1) = 1 := by
      rw [MarkedSkeinModule.one_eq_mk, hρ (MarkedLink.empty (𝓡∂ 2) B) ∅ rfl]
      exact hβ
    have h2 : β (ρ ((-2 : ℤ) • 1)) = β (ρ ((2 : ℤ) • 1)) := by rw [e3]
    rw [map_smul, map_smul, map_smul, map_smul, h1] at h2
    norm_num at h2

end MixedLemmas.Skein
