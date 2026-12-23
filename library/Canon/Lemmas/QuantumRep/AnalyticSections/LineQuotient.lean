/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.AnalyticSections.LineOfSections

/-!
# Quotients of analytic line bundles

If the analytic line bundles of `N` and `N ⊗ L` are the powers of exponents `k` and `k + l` of the
line bundle of the moduli space, then that of `L` is the power of exponent `l`. So an ample line
bundle whose powers have the sections of the moduli space has its analytic line bundle.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_of_tensorObj`: the quotient.
* `QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_of_isAmple`: ample line bundles.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter Topology
open StatementNotions StatementNotions.SchemePoints FlatConnection Supplements
open QuantumRep.AnalyticSections
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn

/-- A section is holomorphic if its product with a holomorphic section without zero is. -/
theorem isHolomorphicSectionAt_of_mul {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
    {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ} {W : Type*} {dproj : E → W} {J : W → W} {k l : ℕ}
    {s t : P → ℂ} {p : P} (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s p)
    (ht : MDifferentiableAt I 𝓘(ℝ, ℂ) t p) (h0 : s p ≠ 0)
    (hsh : IsHolomorphicSectionAt I θ k dproj J s p)
    (h : IsHolomorphicSectionAt I θ (k + l) dproj J (s * t) p) :
    IsHolomorphicSectionAt I θ l dproj J t p := fun a b hab => by
  have h1 := h a b hab
  have h2 := FurtherTheory.Faithful.covDeriv_mul θ k l hs ht
  rw [h2, h2, hsh a b hab] at h1
  refine mul_left_cancel₀ h0 ?_
  linear_combination h1

namespace QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X : Over (Spec (CommRingCat.of ℂ))} {N L : X.left.Modules} {k l : ℕ+}

/-- **The quotient of two analytic line bundles**: the values of the sections of `L` are those of
their products with generators of `N`, divided by the values of these generators. -/
theorem exists_isAnalyticLine_of_tensorObj (hN : N.IsInvertible) (hL : L.IsInvertible)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {u : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    (hu : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k u)
    {v : ∀ {W : X.left.Opens}, Γ(tensorObj N L, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) (tensorObj N L) (k + l) v) :
    ∃ w : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ,
      Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L l w := by
  let x (p : Q.Total) : analyticPoints X := Φ.symm (Q.proj p)
  have hx : Continuous x := Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  have hU (p : Q.Total) : ∃ (U : X.left.Opens) (e : Γ(N, U)) (e' : Γ(L, U)), x p ∈ pointsIn U ∧
      IsGenerator N e ∧ IsGenerator L e' := by
    obtain ⟨U, hU, e, he⟩ := hN.exists_isGenerator (basePoint (x p))
    obtain ⟨U', hU', e', he'⟩ := hL.exists_isGenerator (basePoint (x p))
    exact ⟨U ⊓ U', _, _, mem_pointsIn_iff.2 ⟨hU, hU'⟩, he.res inf_le_left, he'.res inf_le_right⟩
  choose U e e' hxU he he' using hU
  obtain ⟨w, hw, hwe⟩ := exists_values_of_isGenerator he' hxU fun p =>
    v (tmul (e p) (e' p)) p / u (e p) p
  -- the value of any generator
  have hwv {W : X.left.Opens} {a : Γ(N, W)} (ha : IsGenerator N a) {b : Γ(L, W)}
      (hb : IsGenerator L b) {p : Q.Total} (hp : x p ∈ pointsIn W) :
      w b p = v (tmul a b) p / u a p := by
    have hpV : x p ∈ pointsIn (U p ⊓ W) := by
      rw [pointsIn_inf]
      exact ⟨hxU p, hp⟩
    obtain ⟨f, hf⟩ := (he p _ (inf_le_left : U p ⊓ W ≤ U p)).2 (N.res inf_le_right a)
    obtain ⟨f', hf'⟩ := (he' p _ (inf_le_left : U p ⊓ W ≤ U p)).2 (L.res inf_le_right b)
    dsimp only at hf hf'
    have h1 : (f * f') • (tensorObj N L).res (inf_le_left : U p ⊓ W ≤ U p) (tmul (e p) (e' p)) =
        (tensorObj N L).res (inf_le_right : U p ⊓ W ≤ W) (tmul a b) := by
      refine Eq.trans ?_ (res_tmul inf_le_right a b).symm
      refine Eq.trans ?_ (congrArg₂ tmul hf hf')
      rw [smul_tmul_left, tmul_smul_right, smul_smul]
      exact congrArg _ (res_tmul inf_le_left (e p) (e' p))
    have h2 := hu.ne_zero a ha p hp
    have h3 := value_eq_mul hu.smul inf_le_right inf_le_left hf hpV
    rw [h3, mul_ne_zero_iff] at h2
    rw [value_eq_mul hw inf_le_right inf_le_left hf' hpV, hwe, h3,
      value_eq_mul hv.smul inf_le_right inf_le_left h1 hpV, evalOrZero_mul _ _ hpV]
    have h4 : evalOrZero f (x p) ≠ 0 := h2.1
    have h5 := h2.2
    change evalOrZero f' (x p) * (v (tmul (e p) (e' p)) p / u (e p) p) =
      evalOrZero f (x p) * evalOrZero f' (x p) * v (tmul (e p) (e' p)) p /
        (evalOrZero f (x p) * u (e p) p)
    field_simp
  refine ⟨w, isAnalyticLine_of_exists Φ hΦ hw fun p => ?_⟩
  have hg := (he p).tmul (he' p)
  have h0 := hu.ne_zero _ (he p) p (hxU p)
  have hW := ((isOpen_pointsIn _).preimage hx).mem_nhds (hxU p)
  have h1 : ∀ᶠ q in 𝓝 p, w (e' p) q = v (tmul (e p) (e' p)) q / u (e p) q :=
    eventually_of_mem hW fun q hq => hwv (he p) (he' p) hq
  refine ⟨U p, e' p, he' p, hxU p, ?_, fun c => ?_, ?_, fun hp => ?_⟩
  · rw [hwe]
    exact div_ne_zero (hv.ne_zero _ hg p (hxU p)) h0
  · have hcp : x (c • p) = x p := congrArg Φ.symm ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
    have hc := pow_ne_zero (k : ℕ) c.coe_ne_zero
    have h2 := hu.rotate _ (he p) c p (hxU p)
    have h3 := hv.rotate _ hg c p (hxU p)
    rw [PNat.add_coe, pow_add] at h3
    have h4 : u (e p) (c • p) ≠ 0 := fun h4 => h0 (by rw [← h2, h4, zero_mul])
    rw [hwe, hwv (he p) (he' p) (hcp ▸ hxU p : x (c • p) ∈ pointsIn (U p)), ← h2, ← h3]
    field_simp
  · exact (((hv.continuousOn _ hg).continuousAt hW).div ((hu.continuousOn _ (he p)).continuousAt hW)
      h0).congr (h1.mono fun _ => Eq.symm)
  · have h2 := hu.contMDiffAt _ (he p) ⟨p, hp⟩ (hxU p)
    have h3 := hv.contMDiffAt _ hg ⟨p, hp⟩ (hxU p)
    have hp' := continuous_subtype_val.continuousAt (x := (⟨p, hp⟩ : Q.CircleBundle))
    have h0' : (fun q : Q.CircleBundle => u (e p) q.1) ⟨p, hp⟩ ≠ 0 := h0
    have h4 : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Q.CircleBundle => w (e' p) q.1)
        ⟨p, hp⟩ :=
      ContMDiffAt.congr_of_eventuallyEq (contDiff_mul.contMDiff.contMDiffAt.comp _ (h3.prodMk_space
        ((contDiffAt_inv ℝ h0').contMDiffAt.comp (⟨p, hp⟩ : Q.CircleBundle) h2)))
          (hp'.eventually h1)
    refine ⟨h4, isHolomorphicSectionAt_of_mul (h2.mdifferentiableAt (by simp))
      (h4.mdifferentiableAt (by simp)) h0 (hu.isHolomorphicAt _ (he p) ⟨p, hp⟩ (hxU p))
        ((FurtherTheory.Faithful.isHolomorphicSectionAt_congr ?_).1
          (hv.isHolomorphicAt _ hg ⟨p, hp⟩ (hxU p)))⟩
    filter_upwards [hp'.eventually (eventually_of_mem hW fun q hq => And.intro
      (hwv (he p) (he' p) hq) (hu.ne_zero _ (he p) q hq))] with q hq
    exact (mul_div_cancel₀ _ hq.2).symm.trans (congrArg _ hq.1.symm)

/-- **An ample line bundle with sections on the moduli space.** If the sections of the powers of an
ample line bundle `L` are holomorphic sections of the powers of the line bundle of the moduli space,
with the same zeros, then the latter is the analytic line bundle of `L`. -/
theorem exists_isAnalyticLine_of_isAmple [IsProper X.hom] (hL : L.IsInvertible)
    (hLa : StatementNotions.IsAmple L) (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {E : ∀ k : ℕ+, Γ(tensorPower L k, ⊤) → Q.Total → ℂ}
    (hE : ∀ k s, E k s ∈ Q.globalSections k h hh)
    (hlin : ∀ (k : ℕ+) (s t : Γ(tensorPower L k, ⊤)) (c : ℂ),
      E k (s + constHom (X := X) ⊤ c • t) = E k s + c • E k t)
    (hzero : ∀ k s p, E k s p = 0 ↔ pullbackSec (Φ.symm (Q.proj p)).1 _ ⊤ s = 0) :
    ∃ v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ,
      Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((Checks.AmpleSections.isAmple_iff_analyticPoints X hL).1 hLa)
  have hN (k : ℕ+) := isInvertible_tensorPower hL k
  have H (k : ℕ+) (hk : m ≤ k) := exists_isAnalyticLine_of_sections Φ hΦ (hN k) (hE k) (hlin k)
    (hzero k) (hm k hk).1
  obtain ⟨u, hu, -⟩ := H m.succPNat (Nat.le_succ m)
  obtain ⟨v, hv, -⟩ := H (m.succPNat + 1) ((Nat.le_succ m).trans (Nat.le_succ _))
  exact exists_isAnalyticLine_of_tensorObj (hN _) hL Φ hΦ hu hv

end QuantumModuli

end QuantumRep.SUn
