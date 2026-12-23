/-
Lemmas only: the constant disc at a generator has the sign one for every joining of paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedPath
import Canon.Models.StatementNotions.SignedPerturbation.ConstantStrips

/-!
# The signs of constant discs

A constant disc at a generator solves the equation of every joining of two paths.  Along the
scalings of the joining to the complex structure its linearised operators are isomorphisms, so the
transport of the empty framing has the sign one, and the disc has the sign one for every coherent
system of orientations.

## Main results

* `RefinedNotions.SignedNaturality.memberSign_const`: the sign of a constant disc is one.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs SingularInstanton
open FloerAnalysis.Continuation (IsPathJoining discs)
open FloerAnalysis.Orientation (complexPath exists_framedTori familyScaling noBorder
  sectionSubmodule targetSubmodule)
open FloerAnalysis.TR (lowerTorus upperTorus)
open scoped Manifold ContDiff ENNReal

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- **The constant disc at a generator has the sign one**, for every joining of two paths. -/
theorem memberSign_const (A : AnalyticData D)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hI : complexPath D.d _ ∈ 𝒥)
    (hjoin : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) {x : D.Generator}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 x.1}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 x.1 φ) (hc : ∀ z, u z = x.1) :
    memberSign (a := x) (b := x) o K φ u = 1 := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨r, hmap, hst, hr⟩ :=
    StatementNotions.ConstantStrips.exists_static_rep A.toNearlySymmetricData x (hK 0)
  have hS := Degeneration.isStraightJoining_of_family A hjoin hK
  obtain rfl : u = ContinuousMap.const _ x.1 := ContinuousMap.ext hc
  obtain ⟨-, hW, rfl, -⟩ := id hu
  obtain ⟨hover, hlin, hfr⟩ := hr K T hS hK
  -- the operators of all scalings are isomorphisms
  have hsc : ∀ c ∈ Icc (0 : ℝ) 1, (noBorder D.d).IsFraming (familyScaling r K c)
      (stripSections D.d) (stripTargets D.d) (stripForms D.d) := fun c hc => by
    have hP := fun t => A.toNearlySymmetricData.isPath_scaledPath (hK t) hc
    exact (hr _ T ⟨hS.toIsTamedJoining.scaled hc,
      fun t _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData (hP t) hz,
      fun t _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData (hP t) hz⟩
        hP).2.2
  have hlm : ∀ c ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : sectionSubmodule D.d =>
      familyScaling r K c u := fun _ hc =>
    hS.toIsTamedJoining.isLinearMap_familyScaling hF (hover hW) hc
  obtain ⟨σ, hσ⟩ : ∃ σ, TransportSign (familyScaling r K) (sectionSubmodule D.d : Set _)
      (targetSubmodule D.d) (stripForms D.d) (noBorder D.d) (noBorder D.d) σ :=
    hS.toIsTamedJoining.exists_transportSign_familyScaling hF (hover hW) _ _
  have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
  have h1 := right_mem_Icc.2 (zero_le_one' ℝ)
  have hσ1 : σ = 1 := by
    have hone : ∀ c ∈ Icc (0 : ℝ) 1, relSign (familyScaling r K c)
        (sectionSubmodule D.d : Set _) (targetSubmodule D.d) (stripForms D.d) (noBorder D.d)
        (noBorder D.d) = 1 := fun c hc =>
      relSign_self (hsc c hc) (sectionSubmodule _).zero_mem (targetSubmodule _).zero_mem
        (hlm c hc).map_zero
    rw [FarFloer.Taubes.transportSign_eq_mul hlm hσ
      (hσ.isUnit hlm (hsc 0 h0) (hsc 1 h1)).ne_zero rfl hsc, hone 0 h0, hone 1 h1, one_mul]
  have hf := Orientation.familyScaling_zero r K ▸ hsc 0 h0
  have e : (fun t => K (t + 0)) = K := by simp
  rw [memberSign_eq hI hF hS.toIsTamedJoining (τ := 0)
    ⟨hover hW, fun p _ => by rw [hmap]; simp [stripForm, diskExtension], by simpa using hlin⟩
    (by rwa [e]), e,
    Orientation.familySign_eq hI hF hS.toIsTamedJoining (hover hW) hf hσ, hσ1, one_mul]
  exact Orientation.sign_noBorder o hI (hover hW) hst hf

end RefinedNotions.SignedNaturality
