/-
Monopoles of flat data of a contact form are determined by their vortices.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Generators
import Canon.Lemmas.SeibergWitten.VortexLine.ModelMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.FlatSection
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# The vortices of the monopoles

For the flat data of a contact form and a large perturbation, a monopole whose vortices are those of
a generator is a gauge transform of the monopole of this generator.

## Main result

* `SeibergWitten.VortexSurface.IsVortexFamily.exists_gaugeField_eq`
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {L L₁ c : ℝ} {ι : Type*} {T : ι → LinearTube (P.frame 0)}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} [ConnectedSpace Y] [Finite ι] {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- **Monopoles with the vortices of a generator** are gauge transforms of its monopole. -/
theorem IsVortexFamily.exists_gaugeField_eq (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k) :
    ∃ ε > 0, ∀ᶠ r in atTop, ∀ (m : GeneratorBelow α Γ L) (y : MonopoleFloer.Field Y),
      FurtherProofs.MonopoleKnot.IsMonopole (P.datum r).isLocalFrameOn (P.datum r).field
        (P.datum r).perturbation y → reebEnergy P α' c y ≤ L →
      HasVortexNorm T g (fun i => m.1.1 (T i).orbit) ε (√r) ((√r)⁻¹ •
        alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (fun _ => y) 0) →
      ∃ h ∈ gaugeGroup Y,
        gaugeField (P.datum r).isLocalFrameOn (P.datum r).field h (x r m) = y := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  have := Fintype.ofFinite ι
  borelize Y
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n y k • e k y
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y) :=
    (P.datum 0).contMDiff_field
  have hu0 : ∀ y, u y ≠ 0 := (P.datum 0).field_ne_zero
  have hR : IsReebFrame o he α' v := hP.isReebFrame
  have hvs : IsStableField he v := ⟨hR.contMDiff, hR.dotProduct_self, hR.codifferential_eq_zero⟩
  have hper (r : ℝ) : perturbation v 0 r = (P.datum r).perturbation := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => sub_zero _) rfl
  have hsq {r : ℝ} (hr : 0 ≤ r) : 2 * (1 / 2) * √r ^ 2 = r := by
    rw [Real.sq_sqrt hr]
    ring
  obtain ⟨W, hW, -⟩ := hc
  have := finite_generatorBelow (Γ := Γ) (L := L) hα hn
  -- the multiplicities are bounded
  let μ (m : GeneratorBelow α Γ L) (i : ι) : ℕ := m.1.1 (T i).orbit
  obtain ⟨N, hN⟩ := (finite_range fun a : GeneratorBelow α Γ L × ι => μ a.1 a.2).bddAbove
  have hN (m : GeneratorBelow α Γ L) (i : ι) : μ m i ≤ N := hN (mem_range_self (m, i))
  obtain ⟨ε, ρ₀, hε, h₆⟩ := exists_eq_of_hasVortexNorm (T := T) hx.isRadialVortex N
  refine ⟨ε, hε, ?_⟩
  have h₇ (m : GeneratorBelow α Γ L) : ∀ᶠ r in atTop, HasVortexNorm T g (μ m) ε (√r)
      ((√r)⁻¹ • alphaPath he u v (fun _ => x r m) 0) := by
    obtain ⟨D, C, hD⟩ := hx.exists_isApproximate m
    obtain ⟨ρ₁, h₇⟩ := D.exists_forall_isNear (by norm_num) hx.isRadialVortex hu hu0 hvs
      (b := 0) contMDiff_const (contMDiff_pi_space.2 hR.contMDiff_apply) hR.dotProduct_eq_one hW
      hP.isAdapted hP.isFlatBelow.disjoint C hε
    filter_upwards [hD, Real.tendsto_sqrt_atTop.eventually_ge_atTop ρ₁, eventually_ge_atTop 0,
      hx.eventually_isMonopole m] with r h₈ h₉ h₁₀ h₁₁
    have h₁₂ := (h₇ _ h₉ (x r m) (by rw [hsq h₁₀, hper]; exact h₁₁.1) h₈).2.1
    rwa [hsq h₁₀] at h₁₂
  filter_upwards [eventually_all.2 h₇, hx.eventually_existsUnique,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop ρ₀] with r h₈ h₉ h₁₀ m y hy hyL hym
  obtain ⟨m', ⟨h, hh, rfl⟩, -⟩ := h₉ y hy hyL
  suffices h : m = m' by
    subst h
    exact ⟨h, hh, rfl⟩
  have h₁₁ (y : Y) : ‖alphaPath he u v (fun _ => gaugeField he u h (x r m')) 0 y‖ =
      ‖alphaPath he u v (fun _ => x r m') 0 y‖ := by
    rw [alphaPath_gaugeField, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hh.2 y)]
  have h₁₁ := h₆ _ h₁₀ _ _ _ (fun i => ⟨hN m i, hN m' i⟩) hym ((h₈ m').congr fun y => by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul]
    exact congrArg _ (h₁₁ y))
  refine Subtype.ext (Subtype.ext (Finsupp.ext fun C => ?_))
  by_contra hC
  obtain ⟨i, rfl⟩ : ∃ i, (T i).orbit = C := by
    by_cases h0 : m.1.1 C = 0
    · exact hP.exists_orbit_eq_of_mem hα m'.1.2.1.1 (m'.2.trans hL)
        (Finsupp.mem_support_iff.2 fun h1 => hC (h0.trans h1.symm))
    · exact hP.exists_orbit_eq_of_mem hα m.1.2.1.1 (m.2.trans hL) (Finsupp.mem_support_iff.2 h0)
  exact hC (congrFun h₁₁ i)

end SeibergWitten.VortexSurface
