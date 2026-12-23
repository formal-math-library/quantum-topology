/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.AmpleSections.Points
import Canon.Lemmas.QuantumRep.AnalyticSections.AmpleCriterion
import Canon.Lemmas.QuantumRep.AnalyticSections.LineOfSections

/-!
# Ampleness on the moduli variety

Let the moduli space of flat connections be the space of complex points of a proper normal variety
`X`, with the complex structure of a point of Teichmüller space over the irreducible classes, and
let `L` be a line bundle on `X` whose analytic line bundle is that of the moduli space. Then the
holomorphic sections of the large powers embed the moduli space exactly when `L` is ample.

## Main results

* `QuantumRep.SUn.QuantumModuli.IsAnalyticLine.isAmple_iff_eventuallyEmbeds`: the criterion.
* `QuantumRep.SUn.QuantumModuli.IsAnalyticLine.exists_tensorPower`: the powers of `L` have the
  powers of its analytic line bundle.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter Topology
open StatementNotions StatementNotions.SchemePoints FlatConnection Supplements
open QuantumRep.AnalyticSections
open FurtherTheory.Faithful (isHolomorphicSectionAt_congr isHolomorphicSectionAt_pow)
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

/-- The sections of the power of exponent `lk` are those of the `k`-th power for the `l`-fold of the
connection form. -/
theorem isHolomorphicSectionAt_smul_iff {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
    {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ} {W : Type*} {dproj : E → W} {J : W → W} {l k : ℕ}
    {s : P → ℂ} {p : P} : IsHolomorphicSectionAt I (fun p => (l : ℝ) • θ p) k dproj J s p ↔
      IsHolomorphicSectionAt I θ (l * k) dproj J s p := by
  have h1 : covDeriv I (fun p => (l : ℝ) • θ p) k s p = covDeriv I θ (l * k) s p := by
    funext v
    have h2 : ((l : ℝ) • θ p) v = l * θ p v := rfl
    simp only [covDeriv, h2]
    push_cast
    ring
  rw [IsHolomorphicSectionAt, h1, IsHolomorphicSectionAt]

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X : Over (Spec (CommRingCat.of ℂ))} {L : X.left.Modules}
  {v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ}

/-- The analytic line bundles of the powers of `L` are the powers of its analytic line bundle. -/
theorem IsAnalyticLine.exists_tensorPower_mul (hL : L.IsInvertible)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh)) {l : ℕ+}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L l v) (k : ℕ+) :
    ∃ w : ∀ {W : X.left.Opens}, Γ(tensorPower L k, W) → Q.Total → ℂ,
      Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) (tensorPower L k) (l * k) w := by
  have hx : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  obtain ⟨w, hw, hwv⟩ := exists_tensorPower_values hL (fun p => Φ.symm (Q.proj p)) hv.smul k
  refine ⟨w, isAnalyticLine_of_exists Φ hΦ hw fun p => ?_⟩
  obtain ⟨U, hU, e, he⟩ := hL.exists_isGenerator (basePoint (Φ.symm (Q.proj p)))
  have hp : Φ.symm (Q.proj p) ∈ pointsIn U := mem_pointsIn_iff.2 hU
  have hpU := ((isOpen_pointsIn U).preimage hx).mem_nhds hp
  have h1 : ∀ᶠ q in 𝓝 p, w (powSection e k) q = v e q ^ (k : ℕ) := eventually_of_mem hpU (hwv e)
  refine ⟨U, _, he.powSection k, hp, ?_, fun c => ?_, ?_, fun hp' => ?_⟩
  · rw [hwv e p hp]
    exact pow_ne_zero _ (hv.ne_zero e he p hp)
  · have hcp : Q.proj (c • p) = Q.proj p := ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
    rw [hwv e p hp, hwv e (c • p) (by rwa [hcp]), PNat.mul_coe, pow_mul, ← mul_pow,
      hv.rotate e he c p hp]
  · exact (((hv.continuousOn e he).continuousAt hpU).pow k).congr (h1.mono fun _ => Eq.symm)
  · have h2 := hv.contMDiffAt e he ⟨p, hp'⟩ hp
    have h3 := (continuous_subtype_val.tendsto (⟨p, hp'⟩ : Q.CircleBundle)).eventually h1
    have h4 := hv.isHolomorphicAt e he ⟨p, hp'⟩ hp
    rw [QuantumModuli.IsHolomorphicAt, ← mul_one (l : ℕ), ← isHolomorphicSectionAt_smul_iff] at h4
    exact ⟨((contDiff_id.pow _).contMDiff.contMDiffAt.comp _ h2).congr_of_eventuallyEq h3,
      (isHolomorphicSectionAt_congr h3).2 (isHolomorphicSectionAt_smul_iff.1
        (isHolomorphicSectionAt_pow (h2.mdifferentiableAt (by simp)) h4 k).2)⟩

/-- The analytic line bundles of the powers of `L`, if that of `L` is the line bundle of the moduli
space. -/
theorem IsAnalyticLine.exists_tensorPower (hL : L.IsInvertible)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v) (k : ℕ+) :
    ∃ w : ∀ {W : X.left.Opens}, Γ(tensorPower L k, W) → Q.Total → ℂ,
      Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) (tensorPower L k) k w := by
  simpa only [one_mul] using hv.exists_tensorPower_mul hL Φ hΦ k

/-- A section has the value zero exactly at its zeros. -/
theorem IsAnalyticLine.apply_eq_zero_iff {N : X.left.Modules} {k : ℕ+}
    {x : Q.Total → analyticPoints X} {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh x N k v) (hN : N.IsInvertible) (s : Γ(N, ⊤)) (p : Q.Total) :
    v s p = 0 ↔ pullbackSec (x p).1 N ⊤ s = 0 := by
  obtain ⟨W, hW, e, he⟩ := hN.exists_isGenerator (basePoint (x p))
  have hp : x p ∈ pointsIn W := mem_pointsIn_iff.2 hW
  obtain ⟨a, ha⟩ := (he W le_rfl).2 (N.res le_top s)
  dsimp only at ha
  rw [value_eq_mul hv.smul le_top le_rfl ha hp, mul_eq_zero_iff_right (hv.ne_zero e he p hp)]
  rw [res_self] at ha
  exact (pullbackSec_eq_zero_iff_evalOrZero hN he ha hp).symm

/-- The sections of the line bundle are the holomorphic sections over the whole moduli space. -/
theorem IsAnalyticLine.range_eq_globalSections [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x))
    {N : X.left.Modules} (hN : N.IsInvertible) {k : ℕ+}
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {U : X.left.Opens} (hU₀ : (U : Set X.left).Nonempty)
    (hU : ∀ p ∈ pointsIn U, Φ p ∈ irreducibleModuli g n d)
    {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v) :
    Set.range (fun s : Γ(N, ⊤) => v s) = Q.globalSections k h hh := by
  have hx : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  refine Set.ext fun F => ⟨?_, fun hF => ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨hv.continuous_apply hN hx s, hv.mem_verlindeFibre hN Φ hΦ s⟩
  · obtain ⟨s, hs⟩ := exists_section_eq hX hN Φ hΦ hU₀ hU hv hF.2
    exact ⟨s, (hv.continuous_apply hN hx s).ext_on Q.dense_preimage_irreducibleModuli
      hF.1 fun p hp => hs ⟨p, hp⟩⟩

/-- **Ampleness on the moduli variety**: let the moduli space be the space of complex points of a
proper normal variety `X`, with the complex structure of `h` over the irreducible classes, and let
the line bundle `L` on `X` have the analytic line bundle of the moduli space. The holomorphic
sections of its large powers have no common zero and separate points exactly when `L` is ample. -/
theorem IsAnalyticLine.isAmple_iff_eventuallyEmbeds [IsProper X.hom] [IsIntegral X.left]
    (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) (hL : L.IsInvertible)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : @IsComplexStructure _ _ _ _ _ (𝓡 (moduliDim g n)) _ _ Q.charted _
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {U : X.left.Opens} (hU₀ : (U : Set X.left).Nonempty)
    (hU : ∀ p ∈ pointsIn U, Φ p ∈ irreducibleModuli g n d)
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v) :
    StatementNotions.IsAmple L ↔ EventuallyEmbeds Q.proj fun k => Q.globalSections k h hh := by
  choose w hw using hv.exists_tensorPower hL Φ hΦ
  have hN (k : ℕ+) : (tensorPower L k).IsInvertible := isInvertible_tensorPower hL k
  exact (Q.eventuallyEmbeds_iff_isAmple_of_range X hL Φ.toEquiv (e := fun k s => w k s)
    (fun k => (hw k).range_eq_globalSections hX (hN k) Φ hΦ hU₀ hU)
    fun k s p => (hw k).apply_eq_zero_iff (hN k) s p).symm

end QuantumRep.SUn.QuantumModuli
