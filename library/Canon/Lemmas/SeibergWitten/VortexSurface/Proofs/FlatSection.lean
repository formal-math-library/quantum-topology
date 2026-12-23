/-
The sections of the rigid currents of flat data.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSectionExists
import Canon.Lemmas.SeibergWitten.VortexLine.Multiplicities
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.OrbitSets
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortOrbits

/-!
# Sections of the currents of flat data

For the flat data of a contact form each rigid current between generators is the set of zeros of a
section with limits at the ends.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isOrbitSection`: the sections of the generators.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_isCurrentSection`: the sections of the currents.
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ} {L L₁ c : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- The multiplicities of a generator are those of a section over its orbits. -/
theorem IsFlatPath.exists_isOrbitSection (hP : IsFlatPath P o α α' v L₁ T)
    (hα : Manifold3.IsContactForm o α) (hL : L < L₁)
    (hL' : ∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L) (hc : IsZeroEnergy P α' v c)
    (hx : IsVortexFamily P α' v c T g x k) (m : GeneratorBelow α Γ L) :
    ∃ σ, IsOrbitSection (P.isLocalFrameOn 0) (P.datum 0).field v T
      (fun i => m.1.1 (T i).orbit) σ := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  borelize Y
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n y k • e k y
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y) :=
    (P.datum 0).contMDiff_field
  have hu0 : ∀ y, u y ≠ 0 := (P.datum 0).field_ne_zero
  have hR : IsReebFrame o he α' v := hP.isReebFrame
  have hv : IsStableField he v := ⟨hR.contMDiff, hR.dotProduct_self, hR.codifferential_eq_zero⟩
  have hper (r : ℝ) : perturbation v 0 r = (P.datum r).perturbation := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => sub_zero _) rfl
  have hd := hP.isFlatBelow.disjoint
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => α' y fun _ => e k y :=
    contMDiff_pi_space.2 hR.contMDiff_apply
  obtain ⟨W, hW, -⟩ := hc
  set μ : ι → ℕ := fun i => m.1.1 (T i).orbit
  have hμ : ∑ i, μ i * (T i).period < L := by
    refine lt_of_eq_of_lt (Eq.symm ?_) m.2
    conv_lhs => rw [eq_sum_single hd (q := m.1.1) fun C hC =>
      (hP.exists_orbit_eq_of_mem hα m.1.2.1.1 (m.2.trans hL) hC).imp fun i h => h.symm]
    rw [action_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (T i).range_core, action_single hα (hP.isReebOrbit i), (T i).range_core]
  -- bounds for the degrees
  obtain ⟨M, hM⟩ := (finite_setOf_sum_le (fun i => (T i).period_pos) L).bddAbove
  obtain ⟨N, hN⟩ := (finite_range M).bddAbove
  obtain ⟨δ, ρ₁, hδ, h1⟩ := exists_eq_of_hasVortexNorm T hx.isRadialVortex N
  obtain ⟨D, C, hD⟩ := hx.exists_isApproximate m
  obtain ⟨ρ₂, h2⟩ := D.exists_forall_isNear (l := fun y k => α' y fun _ => e k y) (W := W)
    (by norm_num) hx.isRadialVortex hu hu0 hv (b := 0) contMDiff_const hl hR.dotProduct_eq_one hW
    hP.isAdapted hd C (δ := min δ (L - ∑ i, μ i * (T i).period)) (lt_min hδ (sub_pos.2 hμ))
  obtain ⟨ρ₃, h3⟩ := exists_isOrbitMultiplicity (l := fun y k => α' y fun _ => e k y) (W := W)
    (by norm_num) hx.isRadialVortex hu hu0 hv (b := 0) contMDiff_const hl hR.dotProduct_eq_one
    (fun y k => hR.frameCurl_eq k y) hW hP.isAdapted hP.isFlatBelow hL hL' hδ
  obtain ⟨r, hr⟩ := ((hD.and (hx.eventually_isMonopole m)).and ((eventually_ge_atTop 0).and
    (Real.tendsto_sqrt_atTop.eventually ((eventually_ge_atTop ρ₁).and
      ((eventually_ge_atTop ρ₂).and (eventually_ge_atTop ρ₃)))))).exists
  obtain ⟨⟨h4, h5, -⟩, h0, hr1, hr2, hr3⟩ := hr
  have hsq : 2 * (1 / 2) * √r ^ 2 = r := by
    rw [Real.sq_sqrt h0]
    ring
  have h6 : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v 0 (2 * (1 / 2) * √r ^ 2))
      (x r m) := by
    rw [hsq, hper]
    exact h5
  obtain ⟨-, h7, h8⟩ := h2 _ hr2 _ h6 h4
  obtain ⟨μ', h9, h10⟩ := h3 _ hr3 _ h6
    (by linarith [(abs_le.1 h8).2, min_le_right δ (L - ∑ i, μ i * (T i).period)])
  have h11 {d : ι → ℕ} (h : ∑ i, d i * (T i).period ≤ L) (i : ι) : d i ≤ N :=
    (hM h i).trans (hN (mem_range_self i))
  rw [h1 _ hr1 _ μ μ' (fun i => ⟨h11 hμ.le i, h11 h9.sum_lt.le i⟩) (h7.mono (min_le_left _ _)) h10]
  exact h9.exists_isOrbitSection

/-- **The section of a rigid current** between generators. -/
theorem IsFlatPath.exists_isCurrentSection (hP : IsFlatPath P o α α' v L₁ T)
    (hα : Manifold3.IsContactForm o α) (hL : L < L₁)
    (hL' : ∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L) (hc : IsZeroEnergy P α' v c)
    (hx : IsVortexFamily P α' v c T g x k)
    {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
    {d : FarFloer.Taubes.OrientationData α J} {E : TangentBundle (𝓡 3) Y → Y}
    {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : GeneratorBelow α Γ L}
    (C : RigidCurrent d α' (leftMul (P.isLocalFrameOn 0) v) E T B η l p.1.1 m.1.1) :
    ∃ (ν : ι → ℝ) (a : (i : ι) → Fin (m.1.1 (T i).orbit) → ℂ → ℂ)
      (a' : (i : ι) → Fin (p.1.1 (T i).orbit) → ℂ → ℂ) (x x' : Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]),
      VortexEnd.IsCurrentSection (P.isLocalFrameOn 0) (P.datum 0).field v T
        (fun i => C.rest (T i).orbit) (fun i => m.1.1 (T i).orbit) (fun i => p.1.1 (T i).orbit) ν
        C.graphCurve.image a a' x x' σ := by
  obtain ⟨x₀, hx₀⟩ := hP.exists_isOrbitSection hα hL hL' hc hx m
  have hn := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero
  refine VortexEnd.exists_isCurrentSection hP.isReebFrame hP.isFlatBelow hP.isAdapted hn
    (fun y => dotProduct_direction_self _ _ ((P.datum 0).field_ne_zero y)) C (fun O hO => ?_)
    (fun i hi => ?_) hx₀
  · rcases Finset.mem_union.1 hO with hO | hO
    · exact hP.exists_orbit_eq_of_mem hα p.1.2.1.1 (p.2.trans hL) hO
    · exact hP.exists_orbit_eq_of_mem hα m.1.2.1.1 (m.2.trans hL) hO
  · have hi := (hP.isHyperbolicOrbit_iff i).2 hi
    exact ⟨p.1.2.1.2 _ hi, m.1.2.1.2 _ hi⟩

end SeibergWitten.VortexSurface
