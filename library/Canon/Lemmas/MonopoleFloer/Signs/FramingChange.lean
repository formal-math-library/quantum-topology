/-
The signed counts of monopole Floer homology for other framings of the critical points.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoOrientations
import Canon.Lemmas.Supplements.Monopole.OrientedTrajectories
import Canon.Lemmas.MonopoleFloer.Opposite.DecayingPaths
import Canon.Lemmas.MonopoleFloer.Push.SignedCounts
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Signs.LineSignExists
import Canon.Lemmas.MonopoleFloer.Signs.NormalPoints
import Canon.Lemmas.MonopoleFloer.Signs.SpareUnknowns
import Canon.Lemmas.AdditionalLemmas.MonopoleSigns.TrajectoryBorders

/-!
# Signed counts and framings

A framing of the operator of a critical point orients the point, and two framings give the same
orientation if their relative sign is one.  The signed counts of trajectories depend on the
orientations only: for other framings of the same critical points they change by the relative signs
of the framings at both ends.

## Main definition

* `MonopoleFloer.OrientationData.relSign d d'`: the relative signs of the framings.

## Main results

* `MonopoleFloer.OrientationData.natCard_orientations`: **two orientations** of a class.
* `MonopoleFloer.OrientationData.relSign_mul_self`: the relative signs are signs.
* `MonopoleFloer.OrientationData.counts_eq_mul`: **the counts.**
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Filter FurtherProofs.MonopoleKnot AdditionalLemmas
open Supplements (orientsTrajectory)
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

/-- Signed counts depend on the signs of the members only. -/
theorem signedCount_congr {α : Type*} {S : Set α} {R R' : α → ℤ → Prop}
    (h : ∀ P ∈ S, ∀ s, R P s ↔ R' P s) : signedCount S R = signedCount S R' := by
  classical
  rw [signedCount, signedCount]
  refine if_congr Iff.rfl (finsum_mem_congr rfl fun P hP => ?_) rfl
  simp only [h P hP]

/-- The relative sign of the framings of the class `a` in `d'` and in `d`: one if they give the same
orientation. Both are read as framings of the operator of the representative of `a` in `d`, so this
is meant for data with the same representatives only. -/
def OrientationData.relSign {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (d d' : OrientationData he u q)
    (a : CriticalClass he u q) : ℤ :=
  SingularInstanton.relSign (endOperator he u q (d.representative a)) (weightedPaths Y)
    (weightedPaths Y) (evalForms Y) (d'.framing a) (d.framing a)

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {d d' : D.OrientationData} (h : d'.representative = d.representative)

include hD h

/-- Relative signs are signs, and framings of one operator have the same parity. -/
private theorem relSign_spec (a : D.BlownUpClass) : d.relSign d' a * d.relSign d' a = 1 ∧
    borderParity (d'.framing a) = borderParity (d.framing a) := by
  obtain ⟨ρ, hρ⟩ := exists_isPointLine hD
  obtain ⟨μ, μ', -, -, hμ⟩ := exists_isGluingSign_point_relSign hD h hρ
  obtain ⟨h1, h2, h3⟩ := hμ a
  have h4 : d.relSign d' a * d.relSign d' a = 1 := by
    rw [OrientationData.relSign, ← h3, mul_mul_mul_comm, h1, h2, one_mul]
  refine ⟨h4, neg_one_pow_congr ?_⟩
  have h5 : d.relSign d' a ≠ 0 := fun h5 => by simp [h5] at h4
  have h6 : (d'.framing a).n + (d.framing a).m = (d.framing a).n + (d'.framing a).m :=
    by_contra fun h6 => h5 (if_neg fun h7 => h6 h7.2.2)
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- The signs of classes of trajectories for other framings. -/
private theorem isSignOf_iff {a b : D.BlownUpClass}
    {B : (ℝ → BlownUp D.Slice) → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop}
    {P : Set (ℝ → BlownUp D.Slice)} (hP : ∀ γ ∈ P, IsTrajectory _ _ _ a b γ)
    (hB : ∀ γ ∈ P, ∀ β, B γ β → IsLeastBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
      ∀ j, β.ψ j ∈ decayingPaths D.Slice) (s : ℤ) :
    d'.IsSignOf B a b P s ↔ d.IsSignOf B a b P (d.relSign d' a * d.relSign d' b * s) := by
  obtain ⟨ρ, hρ⟩ := exists_isPointLine hD
  obtain ⟨μ, μ', hd, hd', hμ⟩ := exists_isGluingSign_point_relSign hD h hρ
  refine exists_congr fun γ => and_congr_right fun hγ => exists_congr fun g =>
    and_congr_right fun hg => ?_
  rw [h]
  refine and_congr_right fun h₀ => and_congr_right fun h₁ => exists_congr fun β =>
    and_congr_right fun hβ => ?_
  obtain ⟨g, rfl⟩ : ∃ g' : D.turns, (fun y => (g'.1 y : ℂ)) = g :=
    ⟨⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩, rfl⟩
  let x : D.Point := ⟨d.representative a, (d.isOrientation a).1.choose⟩
  let y : D.Point := g • ⟨d.representative b, (d.isOrientation b).1.choose⟩
  obtain ⟨hl, hψ⟩ := hB γ hγ β hβ
  have hf := hl.1
  refine .trans ((orientsTrajectory D.isTame d' (hP γ hγ) (h ▸ h₀) hg (h ▸ h₁)
    hf).isTrajectorySign_iff hl) (.trans ?_
      ((orientsTrajectory D.isTame d (hP γ hγ) h₀ hg h₁ hf).isTrajectorySign_iff hl).symm)
  obtain ⟨r, hr⟩ := exists_hasLineSign hD (hP γ hγ) (x := x) (y := y) h₀ h₁ hψ hf
    (ρ (.inl y) (.inl x))
  have e1 := hd (hP γ hγ) (x := x) (y := y) (g := g) h₀ h₁ rfl rfl hf hr
    (d.relSign d' a * d.relSign d' b * s)
  have e2 := hd' (hP γ hγ) (x := x) (y := y) (g := g) h₀ h₁ (congrFun h a).symm
    (by rw [h]; rfl) hf hr s
  rw [e1, e2, (relSign_spec hD h a).2]
  obtain ⟨h1, h2, h3⟩ := hμ a
  obtain ⟨h4, h5, h6⟩ := hμ b
  rw [OrientationData.relSign, OrientationData.relSign, ← h3, ← h6]
  generalize borderParity (d.framing a) ^ β.m = c
  refine ⟨fun h7 => ?_, fun h7 => ?_⟩
  · linear_combination (μ' a * μ a * μ' b * μ b) * h7 + c * r * μ a * μ b * (μ' b * μ' b * h2 + h5)
  · linear_combination (μ' a * μ a * μ' b * μ b) * h7 +
      (c * r * μ' a * μ' b * μ b ^ 2 - s * μ' a ^ 2 * μ' b ^ 2 * μ b ^ 2) * h1 -
      s * μ' b ^ 2 * μ b ^ 2 * h2 - s * μ b ^ 2 * h5 + (c * r * μ' a * μ' b - s) * h4

/-- The signed counts of classes of trajectories for other framings. -/
private theorem signedCount_isSignOf {a b : D.BlownUpClass}
    {B : (ℝ → BlownUp D.Slice) → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop}
    {S : Set (Set (ℝ → BlownUp D.Slice))} (hS : ∀ P ∈ S, ∀ γ ∈ P, IsTrajectory _ _ _ a b γ)
    (hB : ∀ γ β, IsTrajectory _ _ _ a b γ → B γ β →
      IsLeastBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
        (β.m = 0 ∨ ∀ j, IsObstructingVector γ (β.ψ j))) :
    signedCount S (d'.IsSignOf B a b) =
      d.relSign d' a * d.relSign d' b * signedCount S (d.IsSignOf B a b) := by
  have h1 := (relSign_spec hD h a).1
  have h2 := (relSign_spec hD h b).1
  rw [← signedCount_mul S _ (by linear_combination d.relSign d' b * d.relSign d' b * h1 + h2)]
  refine signedCount_congr fun P hP => isSignOf_iff hD h (hS P hP) fun γ hγ β hβ => ?_
  obtain ⟨h3, h4 | h4⟩ := hB γ β (hS P hP γ hγ) hβ
  · exact ⟨h3, fun j => absurd j.2 (by simp [h4])⟩
  · exact ⟨h3, fun j => (h4 j).mem_decayingPaths (h3.1.1 j)⟩

omit hD h in
private theorem isTrajectory_of_mem_gaugeOrbit {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ) :
    ∀ γ' ∈ gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field γ, IsTrajectory _ _ _ a b γ' := by
  rintro _ ⟨g, hg, rfl⟩
  exact hγ.gauge D.contMDiff_field D.field_ne_zero D.isTame hg

omit hD h in
private theorem isTrajectory_of_mem_unparametrisedOrbit {a b : D.BlownUpClass}
    {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ) :
    ∀ γ' ∈ unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field γ,
      IsTrajectory _ _ _ a b γ' := by
  rintro γ' ⟨s, hs⟩
  exact isTrajectory_of_mem_gaugeOrbit (hγ.comp_add_const s) γ' hs

private theorem integralRigidReducible_eq_mul (a b : D.BlownUpClass) :
    integralRigidReducible d' a b =
      d.relSign d' a * d.relSign d' b * integralRigidReducible d a b := by
  have key {B} := signedCount_isSignOf hD h (a := a) (b := b) (B := B)
    (S := rigidReducibleTrajectories _ _ _ a b) fun P ⟨γ, hγ, _, _, _, hP⟩ =>
      hP ▸ isTrajectory_of_mem_unparametrisedOrbit hγ
  simp only [integralRigidReducible, (relSign_spec hD h a).2]
  split_ifs
  · rw [key fun γ β hγ hβ => ⟨isLeastBorder_of_isRigidBorder D.contMDiff_field D.field_ne_zero
      D.isTame hD.1 hγ hβ.1, .inr hβ.2.2⟩]
    ring
  · exact key fun γ β _ hβ => ⟨hasFewestUnknowns_of_m_eq_zero hβ.1 hβ.2.1, .inl hβ.2.1⟩
  · rw [key fun γ β _ hβ => ⟨hasFewestUnknowns_of_m_eq_zero hβ.1.1 hβ.2, .inl hβ.2⟩]
    ring
  · exact key fun γ β _ hβ => ⟨hasFewestUnknowns_of_m_eq_zero hβ.1.1 hβ.2, .inl hβ.2⟩

private theorem integralRigid_eq_mul (a b : D.BlownUpClass) :
    integralRigid d' a b = d.relSign d' a * d.relSign d' b * integralRigid d a b := by
  rw [integralRigid, integralRigid]
  split_ifs
  · exact integralRigidReducible_eq_mul hD h a b
  · exact signedCount_isSignOf hD h (fun P ⟨γ, hγ, _, _, hP⟩ =>
      hP ▸ isTrajectory_of_mem_unparametrisedOrbit hγ) fun γ β _ hβ =>
        ⟨hasFewestUnknowns_of_m_eq_zero hβ.1.1 hβ.2, .inl hβ.2⟩

variable {p : D.Slice} (σ : {σ : BlownUp D.Slice → ℂ //
  IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})

private theorem integralCutReducible_eq_mul (a b : D.BlownUpClass) :
    integralCutReducible d' σ a b =
      d.relSign d' a * d.relSign d' b * integralCutReducible d σ a b := by
  have key {B} := signedCount_isSignOf hD h (a := a) (b := b) (B := B)
    (S := cutReducibleTrajectories _ _ _ σ a b) fun P ⟨γ, hγ, _, _, _, hP⟩ =>
      hP ▸ isTrajectory_of_mem_gaugeOrbit hγ
  simp only [integralCutReducible, (relSign_spec hD h a).2]
  split_ifs
  · rw [key fun γ β hγ hβ => ⟨isLeastBorder_of_isPlaneBorder D.contMDiff_field D.field_ne_zero
      D.isTame hD.1 hγ hβ.1, .inr hβ.2.2⟩]
    ring
  · exact key fun γ β _ hβ => ⟨hasFewestUnknowns_of_m_eq_zero hβ.1 hβ.2.1, .inl hβ.2.1⟩
  · exact key fun γ β _ hβ => ⟨hasFewestUnknowns_of_m_eq_zero hβ.1.1 hβ.2, .inl hβ.2⟩

private theorem integralCut_eq_mul (a b : D.BlownUpClass) :
    integralCut d' σ a b = d.relSign d' a * d.relSign d' b * integralCut d σ a b := by
  rw [integralCut, integralCut]
  split_ifs
  · exact integralCutReducible_eq_mul hD h σ a b
  · exact signedCount_isSignOf hD h (fun P ⟨γ, hγ, _, _, hP⟩ =>
      hP ▸ isTrajectory_of_mem_gaugeOrbit hγ) fun γ β _ hβ =>
        ⟨hasFewestUnknowns_of_m_eq_zero hβ.1.1 hβ.2, .inl hβ.2⟩

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {d d' : OrientationData he u q}
  (h : d'.representative = d.representative)

include hq

/-- **A class of critical points has two orientations**, the framings of its representative modulo
relative sign one. -/
theorem OrientationData.natCard_orientations (d : OrientationData he u q)
    (a : CriticalClass he u q) :
    Nat.card (Quot fun f f' : {f : Border (ExtendedPath Y) (ExtendedPath Y) //
        f.IsFraming (endOperator he u q (d.representative a)) (weightedPaths Y) (weightedPaths Y)
          (evalForms Y)} =>
      SingularInstanton.relSign (endOperator he u q (d.representative a)) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) f.1 f'.1 = 1) = 2 := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain ⟨h1, h2⟩ := d.isOrientation a
  have hT := solvableOperator_of_isLocalFrameOn (he := he) hu hu0
    (SeibergWitten.contMDiff_direction he u hu hu0)
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  exact FloerAnalysis.Orientation.natCard_orientations (U0 := slowPaths Y 0) (T0 := slowPaths Y 0)
    (SliceDatum.isLinearMap_endOperator (D := D) hT ⟨_, h1.choose⟩)
    (SliceDatum.neg_mem_evalForms (D := D)) (SliceDatum.zero_mem_evalForms (D := D)) h2

include ha h

/-- Relative signs of framings are signs. -/
theorem OrientationData.relSign_mul_self (a : CriticalClass he u q) :
    d.relSign d' a * d.relSign d' a = 1 := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  exact (SliceDatum.relSign_spec (D := D) ha h a).1

/-- **The signed counts for other framings** of the same critical points change by the relative
signs of the framings at both ends. -/
theorem OrientationData.counts_eq_mul (a b : CriticalClass he u q) :
    integralRigid d' a b = d.relSign d' a * d.relSign d' b * integralRigid d a b ∧
    integralRigidReducible d' a b =
      d.relSign d' a * d.relSign d' b * integralRigidReducible d a b ∧
    ∀ (p : Y) (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}),
      integralCut d' σ a b = d.relSign d' a * d.relSign d' b * integralCut d σ a b ∧
      integralCutReducible d' σ a b =
        d.relSign d' a * d.relSign d' b * integralCutReducible d σ a b := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  exact ⟨SliceDatum.integralRigid_eq_mul (D := D) ha h a b,
    SliceDatum.integralRigidReducible_eq_mul (D := D) ha h a b, fun p σ =>
      ⟨SliceDatum.integralCut_eq_mul (D := D) ha h σ a b,
        SliceDatum.integralCutReducible_eq_mul (D := D) ha h σ a b⟩⟩

end MonopoleFloer
