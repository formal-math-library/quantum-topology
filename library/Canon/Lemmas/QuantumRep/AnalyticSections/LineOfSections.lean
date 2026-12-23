/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.AmpleSections.Points
import Canon.Lemmas.QuantumRep.AnalyticSections.ModuliSections
import Canon.Lemmas.QuantumRep.AnalyticSections.PowerValues
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointRatios

/-!
# A line bundle whose sections are those of the moduli space

Let the moduli space of flat connections be the space of complex points of a variety, with the
complex structure of a point of Teichmüller space over the irreducible classes. If the sections of a
line bundle on it have no common zero and are holomorphic sections of a power of the line bundle of
the moduli space, with the same zeros, then this power is its analytic line bundle.

## Main results

* `QuantumRep.SUn.QuantumModuli.isAnalyticLine_of_exists`: one generator near every point suffices.
* `QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_of_sections`: the analytic line bundle.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter Topology
open StatementNotions StatementNotions.SchemePoints FlatConnection Supplements
open QuantumRep.AnalyticSections
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.AnalyticSections

variable {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules}

/-- The image of the closed point under a complex point. -/
theorem apply_closedPoint (x : analyticPoints X) : x.1 (IsLocalRing.closedPoint ℂ) = basePoint x :=
  congrArg x.1 (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)

/-- A section has a zero at a complex point exactly when its coefficient there has the value
zero. -/
theorem pullbackSec_eq_zero_iff_evalOrZero (hN : N.IsInvertible) {W : X.left.Opens} {e : Γ(N, W)}
    (he : IsGenerator N e) {s : Γ(N, ⊤)} {a : Γ(X.left, W)} (ha : a • e = N.res le_top s)
    {x : analyticPoints X} (hx : x ∈ pointsIn W) :
    pullbackSec x.1 N ⊤ s = 0 ↔ evalOrZero a x = 0 := by
  obtain ⟨V, hV, hxV, (hVW : V ≤ W)⟩ :=
    exists_isAffineOpen_mem_and_subset (mem_pointsIn_iff.1 hx)
  have hx' : x ∈ pointsIn V := mem_pointsIn_iff.2 hxV
  have ha' : N.res le_top s = X.left.presheaf.map (homOfLE hVW).op a • N.res hVW e := by
    rw [← res_smul, ha, res_res]
  rw [← evalOrZero_res hVW a hx', evalOrZero_of_mem _ hx', ← not_iff_not, ← ne_eq (evalHom _ _ _),
    ← mem_pointsIn_basicOpen hV _ _ hx', mem_pointsIn_iff,
    Checks.AmpleSections.pullbackSec_eq_zero_iff hN x.1 s, not_not]
  exact (iff_of_eq (congrArg (· ∈ N.nonvanishingLocus s) (apply_closedPoint x))).trans
    (mem_nonvanishingLocus_iff (he.res hVW) ha' hxV)

end QuantumRep.AnalyticSections

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules} {k : ℕ+}
  (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
  (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
    (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
include hΦ

/-- The values of one generator near every point tell whether the analytic line bundle is a power of
that of the moduli space. -/
theorem isAnalyticLine_of_exists {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    (hv : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(N, W)) (f : Γ(X.left, W')) (p : Q.Total),
      Φ.symm (Q.proj p) ∈ pointsIn W' →
        v (f • N.res hW s) p = evalOrZero f (Φ.symm (Q.proj p)) * v s p)
    (H : ∀ p : Q.Total, ∃ (W : X.left.Opens) (e : Γ(N, W)), IsGenerator N e ∧
      Φ.symm (Q.proj p) ∈ pointsIn W ∧ v e p ≠ 0 ∧
        (∀ c : Circle, v e (c • p) * (c : ℂ) ^ (k : ℕ) = v e p) ∧ ContinuousAt (v e) p ∧
          ∀ hp : Q.proj p ∈ irreducibleModuli g n d,
            ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Q.CircleBundle => v e q.1)
              ⟨p, hp⟩ ∧ Q.IsHolomorphicAt h hh k (fun q : Q.CircleBundle => v e q.1) ⟨p, hp⟩) :
    Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v := by
  let _ := Q.charted
  have hx : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  -- the values of a generator near a point
  have hloc {W' : X.left.Opens} (e' : Γ(N, W')) (he' : IsGenerator N e') {p : Q.Total}
      (hp : Φ.symm (Q.proj p) ∈ pointsIn W') {W : X.left.Opens} {e : Γ(N, W)} (he : IsGenerator N e)
      (hpW : Φ.symm (Q.proj p) ∈ pointsIn W) :
      ∃ u : Γ(X.left, W ⊓ W'), Φ.symm (Q.proj p) ∈ pointsIn (W ⊓ W') ∧
        evalOrZero u (Φ.symm (Q.proj p)) ≠ 0 ∧ ∀ q, Φ.symm (Q.proj q) ∈ pointsIn (W ⊓ W') →
          v e' q = evalOrZero u (Φ.symm (Q.proj q)) * v e q := by
    have hpV : Φ.symm (Q.proj p) ∈ pointsIn (W ⊓ W') := by
      rw [pointsIn_inf]
      exact ⟨hpW, hp⟩
    obtain ⟨u, hu⟩ := (he _ (inf_le_left : W ⊓ W' ≤ W)).2 (N.res inf_le_right e')
    obtain ⟨u', hu'⟩ := (he' _ (inf_le_right : W ⊓ W' ≤ W')).2 (N.res inf_le_left e)
    dsimp only at hu hu'
    refine ⟨u, hpV, fun h0 => ?_, fun q hq => value_eq_mul hv inf_le_right inf_le_left hu hq⟩
    have h1 : u' * u = 1 := (he _ inf_le_left).1 (by
      dsimp only
      rw [mul_smul, hu, hu', one_smul])
    have h2 := evalOrZero_mul u' u hpV
    rw [h1, h0, mul_zero, evalOrZero_of_mem _ hpV, map_one] at h2
    exact one_ne_zero h2
  have hhol {W' : X.left.Opens} (e' : Γ(N, W')) (he' : IsGenerator N e') (p : Q.CircleBundle)
      (hp : Φ.symm (Q.proj p.1) ∈ pointsIn W') :
      ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Q.CircleBundle => v e' q.1) p ∧
        Q.IsHolomorphicAt h hh k (fun q : Q.CircleBundle => v e' q.1) p := by
    obtain ⟨W, e, he, hpW, -, -, -, h3⟩ := H p.1
    obtain ⟨u, hpV, -, hu⟩ := hloc e' he' hp he hpW
    refine isHolomorphicAt_of_eq_mul (φ := fun m => evalOrZero u (Φ.symm m.1)) (h3 p.2).1 (h3 p.2).2
      (hΦ.contMDiffAt u hpV) ((hΦ.2.1 u).2 _ hpV) ?_
    filter_upwards [((isOpen_pointsIn _).preimage
      (hx.comp continuous_subtype_val)).mem_nhds hpV] with q hq
    exact hu q.1 hq
  refine ⟨hv, fun e' he' p hp => ?_, fun e' he' c p hp => ?_, fun e' he' p hp => ?_,
    fun e' he' p hp => (hhol e' he' p hp).1, fun e' he' p hp => (hhol e' he' p hp).2⟩
  · obtain ⟨W, e, he, hpW, h0, -⟩ := H p
    obtain ⟨u, hpV, hu0, hu⟩ := hloc e' he' hp he hpW
    exact (hu p hpV).trans_ne (mul_ne_zero hu0 h0)
  · obtain ⟨W, e, he, hpW, -, h1, -⟩ := H p
    obtain ⟨u, hpV, -, hu⟩ := hloc e' he' hp he hpW
    have hcp : Q.proj (c • p) = Q.proj p := ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
    change v e' (c • p) * (c : ℂ) ^ (k : ℕ) = v e' p
    rw [hu p hpV, hu (c • p) (by rwa [hcp]), hcp, mul_assoc, h1]
  · obtain ⟨W, e, he, hpW, -, -, h2, -⟩ := H p
    obtain ⟨u, hpV, -, hu⟩ := hloc e' he' hp he hpW
    have hu' : ContinuousOn (evalOrZero u) (pointsIn (W ⊓ _)) :=
      continuousOn_iff_continuous_domRestrict.2 ((continuous_evalHom u).congr fun q =>
        (evalOrZero_of_mem u q.2).symm)
    refine (((ContinuousAt.comp (f := fun p => Φ.symm (Q.proj p)) (hu'.continuousAt
      ((isOpen_pointsIn _).mem_nhds hpV)) hx.continuousAt).mul h2).congr ?_).continuousWithinAt
    filter_upwards [((isOpen_pointsIn _).preimage hx).mem_nhds hpV] with q hq
    exact (hu q hq).symm

/-- **A line bundle with sections on the moduli space.** If the sections of a line bundle without
common zero are holomorphic sections of the `k`-th power of the line bundle of the moduli space,
with the same zeros, then its analytic line bundle is that power. -/
theorem exists_isAnalyticLine_of_sections (hN : N.IsInvertible) {E : Γ(N, ⊤) → Q.Total → ℂ}
    (hE : ∀ s, E s ∈ Q.globalSections k h hh)
    (hlin : ∀ (s t : Γ(N, ⊤)) (c : ℂ), E (s + constHom (X := X) ⊤ c • t) = E s + c • E t)
    (hzero : ∀ s p, E s p = 0 ↔ pullbackSec (Φ.symm (Q.proj p)).1 N ⊤ s = 0)
    (hgen : ∀ x : analyticPoints X, ∃ s : Γ(N, ⊤), pullbackSec x.1 N ⊤ s ≠ 0) :
    ∃ v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ,
      Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v ∧ ∀ s : Γ(N, ⊤), v s = E s := by
  choose σ hσ using hgen
  let x (p : Q.Total) : analyticPoints X := Φ.symm (Q.proj p)
  have he (p : Q.Total) := isGenerator_res_nonvanishingLocus hN (σ (x p))
  have hU (p : Q.Total) : x p ∈ pointsIn (nonvanishingLocus N (σ (x p))) := by
    refine mem_pointsIn_iff.2 ?_
    have h1 := (Checks.AmpleSections.pullbackSec_eq_zero_iff hN (x p).1 (σ (x p))).not.1 (hσ (x p))
    rw [not_not] at h1
    exact apply_closedPoint (x p) ▸ h1
  obtain ⟨v, hv, hva⟩ := exists_values_of_isGenerator he hU fun p => E (σ (x p)) p
  -- the values of the sections over the whole space
  have hvE (s : Γ(N, ⊤)) (p : Q.Total) : v s p = E s p := by
    obtain ⟨f, hf⟩ := (he p _ le_rfl).2 (N.res le_top s)
    dsimp only at hf
    rw [value_eq_mul hv le_top le_rfl hf (hU p), hva]
    rw [res_self] at hf
    let c := evalOrZero f (x p)
    let W := nonvanishingLocus N (σ (x p))
    let r : Γ(X.left, W) := X.left.presheaf.map (homOfLE le_top).op (constHom (X := X) ⊤ (-c))
    have h1 : (f + r) • N.res (le_top : W ≤ ⊤) (σ (x p)) =
        N.res (le_top : W ≤ ⊤) (s + constHom (X := X) ⊤ (-c) • σ (x p)) := by
      rw [add_smul, hf, ← res_smul]
      exact (map_add (N.presheaf.map (homOfLE le_top).op).hom s _).symm
    have h2 : evalOrZero r (x p) = -c := by
      have h0 := pointsIn_mono le_top (hU p)
      rw [evalOrZero_res _ _ (hU p), evalOrZero_of_mem _ h0]
      exact RingHom.congr_fun (evalHom_comp_constHom (x p) h0) (-c)
    have h3 := (hzero _ p).2 ((pullbackSec_eq_zero_iff_evalOrZero hN (he p) h1 (hU p)).2 (by
      have h4 : evalOrZero (f + r) (x p) = evalOrZero f (x p) + evalOrZero r (x p) := by
        rw [evalOrZero_of_mem _ (hU p), evalOrZero_of_mem _ (hU p), evalOrZero_of_mem _ (hU p),
          map_add]
      rw [h4, h2, add_neg_cancel]))
    rw [hlin] at h3
    exact (eq_of_sub_eq_zero (by
      rw [← h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)).symm
  refine ⟨v, isAnalyticLine_of_exists Φ hΦ hv fun p => ?_, fun s => funext (hvE s)⟩
  have hx : Continuous x := Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  have h0 (q : Q.Total) (hq : x q ∈ pointsIn (nonvanishingLocus N (σ (x p)))) :
      v (N.res (le_top : nonvanishingLocus N (σ (x p)) ≤ ⊤) (σ (x p))) q = E (σ (x p)) q := by
    have h1 := hv le_top (σ (x p)) 1 q hq
    rwa [one_smul, evalOrZero_of_mem _ hq, map_one, one_mul, hvE] at h1
  have hW := ((isOpen_pointsIn _).preimage hx).mem_nhds (hU p)
  refine ⟨_, _, he p, hU p, ?_, fun c => ?_, ?_, fun hp => ?_⟩
  · rw [h0 p (hU p), ne_eq, hzero]
    exact hσ _
  · have hcp : x (c • p) = x p := congrArg Φ.symm ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
    rw [h0 p (hU p), h0 (c • p) (hcp ▸ hU p)]
    exact apply_smul_mul_pow (hE _) c p
  · exact (hE _).1.continuousAt.congr (eventually_of_mem hW fun q hq => (h0 q hq).symm)
  · have h1 := (continuous_subtype_val.continuousAt (x := (⟨p, hp⟩ : Q.CircleBundle))).eventually
      (eventually_of_mem hW h0)
    exact ⟨((hE (σ (x p))).2.1.1 ⟨p, hp⟩).congr_of_eventuallyEq h1,
      (FurtherTheory.Faithful.isHolomorphicSectionAt_congr h1).2 ((hE _).2.2.1 ⟨p, hp⟩)⟩

end QuantumRep.SUn.QuantumModuli
