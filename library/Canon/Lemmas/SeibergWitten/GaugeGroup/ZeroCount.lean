/-
Monopoles of all fields up to conjugation, counted through representatives.
-/
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.SeibergWitten.Reduction.GaugeInvariance

/-!
# Monopoles up to conjugation on a closed manifold

On a closed framed three-manifold the monopoles of all fields up to conjugation lie over the
spin-c structures: two fields carry conjugate monopoles only if they are homologous, and the
monopoles of the fields homologous to one field `u` correspond to the points of the moduli space
of `u`.  So a sum of signs over the former is a sum of counts.

## Main results

* `SeibergWitten.Cylinder.finite_and_finsum_eq_sum_monopoleCount`: the sum of counts.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {u₀ : (x : M) → TangentSpace I x}
  {η : ((x : M) → TangentSpace I x) → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {R : M → C₇}

/-- On a compact manifold the smooth solutions of a smooth field are the monopoles. -/
theorem isEndMonopole_of_compactSpace [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {u : (x : M) → TangentSpace I x} {ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hR : ContMDiff I 𝓘(ℝ, C₇) ∞ R)
    (h : ∀ x, seibergWittenAt he u ζ x (f x, fun i => frameDeriv e i f x) = 0) :
    IsEndMonopole he u ζ R f := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hd : ∀ {p : M → C₇}, ContMDiff I 𝓘(ℝ, C₇) ∞ p → ∀ i,
      Continuous fun x => frameDeriv e i p x := fun hp i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hp).continuous
  exact ⟨hf, h, (hf.continuous.sub hR.continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), fun i => ((hd hf i).sub
      (hd hR i)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

end Compact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u₀ : (x : M) → TangentSpace (𝓡 3) x}
  {η : ((x : M) → TangentSpace (𝓡 3) x) → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
  {R : M → C₇}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Perturbations which conjugate pairs share are shared by fields of one structure. -/
theorem perturbation_eq_of_homologous
    (hη : ∀ p q, IsConjugate he p q → η p.1 = η q.1) {u v : (x : M) → TangentSpace (𝓡 3) x}
    (hu : IsEndField he u₀ u) (hv : IsEndField he u₀ v)
    (h : SmoothEulerStructure.Homologous (𝓡 3) v u) : η v = η u := by
  obtain ⟨g, hg, hg1, hgc⟩ := exists_conjugating_of_homologous he hv.contMDiff hv.ne_zero
    hu.contMDiff hu.ne_zero h
  exact hη (v, fun _ => 0) (u, fun x => ((0 : ℍ[ℝ]) * g x, 0 + conjugationForm he v g x))
    ⟨g, hg, hg1, hgc, fun x => rfl⟩

/-- A smooth solution of a field is conjugate to a smooth solution of each homologous field. -/
theorem exists_endSolution_of_homologous
    (hη : ∀ p q, IsConjugate he p q → η p.1 = η q.1)
    (hηs : ∀ v i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => η v x ![e i x, e j x])
    (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : IsEndField he u₀ u) (p : EndSolution he u₀ η R)
    (h : SmoothEulerStructure.Homologous (𝓡 3) p.1.1 u) :
    ∃ f, ∃ hf : IsEndMonopole he u (η u) R f,
      IsConjugate he p.1 (⟨(u, f), hu, hf⟩ : EndSolution he u₀ η R).1 := by
  obtain ⟨g, hg, hg1, hgc⟩ := exists_conjugating_of_homologous he p.2.1.contMDiff p.2.1.ne_zero
    hu.contMDiff hu.ne_zero h
  have hdir := contMDiff_direction he p.1.1 p.2.1.contMDiff p.2.1.ne_zero
  have hn : ∀ x, direction he p.1.1 x ⬝ᵥ direction he p.1.1 x = 1 := fun x =>
    dotProduct_direction_self he p.1.1 (p.2.1.ne_zero x)
  set f : M → C₇ := fun x => ((p.1.2 x).1 * g x, (p.1.2 x).2 + conjugationForm he p.1.1 g x)
    with hfdef
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f :=
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp p.2.2.contMDiff) hg).prodMk_space
      (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp p.2.2.contMDiff).add
        (contMDiff_conjugationForm hdir hg))
  obtain ⟨Φ, hΦ⟩ := exists_configurationEquiv_of_conjugation hdir hn hg hg1 hgc
  obtain ⟨c, hc⟩ := exists_configuration_of_contMDiff he p.2.2.contMDiff
  obtain ⟨d, hd⟩ := exists_configuration_of_contMDiff he hf
  have hcd : Φ c = d := configuration_ext_fst (by
    filter_upwards [(hΦ c).1, hc, hd] with x h1 h2 h3
    rw [h1, h2, h3])
  have hm : IsMonopole he u (η u) d := hcd ▸ ((hΦ c).2 (η u)).1 (by
    filter_upwards [hc] with x hx
    rw [hx, ← perturbation_eq_of_homologous hη hu p.2.1 h]
    exact p.2.2.equation x)
  have := isOpenPosMeasure_frameVolume he
  refine ⟨f, isEndMonopole_of_compactSpace hf hR fun x => congrFun
    (((continuous_seibergWittenAt_jet ⟨hu.contMDiff, hu.ne_zero⟩ (hηs u) hf).ae_eq_iff_eq
      (frameVolume e) continuous_const).1 ?_) x, g, hg, hg1, hgc, fun x => rfl⟩
  filter_upwards [hm, hd] with x h1 h2
  rw [← h2, h1]

/-- **The sum of counts.**  The fields `u i` stand for the structures of a set `A` of zeros:
they are pairwise non-homologous, and a zero lies in `A` exactly when its field is homologous to
one of them.  If a sign of zeros is `ε` times the sign of the monopole, the set is finite and
its signed size is `ε` times the sum of the counts. -/
theorem finite_and_finsum_eq_sum_monopoleCount {ι : Type*} [Fintype ι]
    (hη : ∀ p q, IsConjugate he p q → η p.1 = η q.1)
    (hηs : ∀ v i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => η v x ![e i x, e j x])
    (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
    (u : ι → (x : M) → TangentSpace (𝓡 3) x) (hu : ∀ i, IsEndField he u₀ (u i))
    (hdis : Pairwise fun i j => ¬ SmoothEulerStructure.Homologous (𝓡 3) (u i) (u j))
    {A : Set (EndZero he u₀ η R)}
    (hA : ∀ p : EndSolution he u₀ η R, (Quot.mk _ p : EndZero he u₀ η R) ∈ A ↔
      ∃ i, SmoothEulerStructure.Homologous (𝓡 3) p.1.1 (u i))
    {sgn : EndZero he u₀ η R → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution he u₀ η R) (c : Configuration he),
      (∀ᵐ x ∂frameVolume e, c.1 x = (p.1.2 x, fun i => frameDeriv e i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign he p.1.1 c)
    {n : ι → ℤ} (hn : ∀ i, IsMonopoleCount he (u i) (η (u i)) (n i)) :
    A.Finite ∧ ∑ᶠ z ∈ A, sgn z = ε * ∑ i, n i := by
  classical
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  choose S hS hSu using fun i => (hn i).2.1
  -- a smooth representative for each element of the representatives
  have hsm : ∀ i (r : S i), ∃ (p : EndSolution he u₀ η R) (c : Configuration he),
      p.1.1 = u i ∧ (∀ᵐ x ∂frameVolume e, c.1 x = (p.1.2 x, fun j => frameDeriv e j p.1.2 x)) ∧
        GaugeEquivalent he (u i) r.1 c := fun i r => by
    obtain ⟨f, c, hf, heq, hc, hrc⟩ := exists_smooth_gaugeEquivalent hE
      ⟨(hu i).contMDiff, (hu i).ne_zero⟩ (hηs (u i)) (hS i r.1 r.2)
    exact ⟨⟨(u i, f), hu i, isEndMonopole_of_compactSpace hf hR heq⟩, c, rfl, hc, hrc⟩
  choose P C hP hC hPC using hsm
  set Φ : (Σ i, S i) → EndZero he u₀ η R := fun s => Quot.mk _ (P s.1 s.2) with hΦ
  have hinj : Function.Injective Φ := by
    rintro ⟨i, r⟩ ⟨j, r'⟩ h
    have hc := (endZero_mk_eq_iff _ _).1 h
    obtain ⟨g, hg, hg1, hgc, hgf⟩ := id hc
    have hij : i = j := by_contra fun hij => hdis hij <| by
      simp only [hP] at hgc
      exact homologous_of_conjugation he (hu j).contMDiff (hu j).ne_zero (hu i).contMDiff
        (hu i).ne_zero (contMDiff_star_quaternion hg).continuous
        (fun x => by rw [Quaternion.normSq_star, hg1]) fun x => by
          have h1 : g x * star (g x) = 1 := by
            rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
          rw [hgc x, star_star, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
    subst hij
    have hgauge : GaugeEquivalent he (u i) (C i r) (C i r') := by
      refine (isConjugate_iff_gaugeEquivalent hE ⟨(hu i).contMDiff, (hu i).ne_zero⟩
        (P i r).2.2.contMDiff (P i r').2.2.contMDiff (hC i r) (hC i r')).1 ?_
      rw [← hP i r]
      convert hc using 1
      exact Prod.ext ((hP i r).trans (hP i r').symm) rfl
    have hrr : GaugeEquivalent he (u i) r.1 r'.1 :=
      ((hPC i r).trans hE hgauge).trans hE (hPC i r').symm
    have := (hSu i r.1 (hS i r.1 r.2)).unique
      ⟨r.2, gaugeEquivalent_refl_of_compactSpace ⟨(hu i).contMDiff, (hu i).ne_zero⟩ _⟩ ⟨r'.2, hrr⟩
    exact congrArg (Sigma.mk i) (Subtype.ext this)
  have hrange : A = Set.range Φ := by
    ext z
    induction z using Quot.ind with | mk p => ?_
    refine (hA p).trans ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      obtain ⟨f, hf, hpf⟩ := exists_endSolution_of_homologous hη hηs hR (hu i) p hi
      obtain ⟨c, hc⟩ := exists_configuration_of_contMDiff he hf.contMDiff
      have hm : IsMonopole he (u i) (η (u i)) c := by
        filter_upwards [hc] with x hx
        rw [hx]
        exact hf.equation x
      obtain ⟨r, ⟨hr, hcr⟩, -⟩ := hSu i c hm
      refine ⟨⟨i, r, hr⟩, (endZero_mk_eq_iff _ _).2 ?_⟩
      refine IsConjugate.trans ?_ hpf.symm
      have h1 := (isConjugate_iff_gaugeEquivalent hE ⟨(hu i).contMDiff, (hu i).ne_zero⟩
        (P i ⟨r, hr⟩).2.2.contMDiff hf.contMDiff (hC i ⟨r, hr⟩) hc).2
        ((hPC i ⟨r, hr⟩).symm.trans hE hcr.symm)
      convert h1 using 1
      exact Prod.ext (hP i ⟨r, hr⟩) rfl
    · rintro ⟨⟨i, r⟩, hr⟩
      obtain ⟨g, hg, hg1, hgc, -⟩ := (endZero_mk_eq_iff _ _).1 hr
      simp only [hP] at hgc
      exact ⟨i, homologous_of_conjugation he (hu i).contMDiff (hu i).ne_zero p.2.1.contMDiff
        p.2.1.ne_zero hg.continuous hg1 hgc⟩
  refine ⟨hrange ▸ Set.finite_range Φ, ?_⟩
  rw [hrange, finsum_mem_range hinj, finsum_eq_sum_of_fintype, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hn i).2.2 (S i) (hS i) (hSu i), Finset.mul_sum, ← Finset.sum_coe_sort (S i)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hΦ, hsgn _ _ (hC i r), hP i r, (hPC i r).monopoleSign_eq hE]

end SeibergWitten.Cylinder

end
