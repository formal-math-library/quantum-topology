/-
A generic family joining two paths inside an open set of structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.Supplements.StructureJoinings.Joined

/-!
# Generic joining families inside an open set

A smooth family of structures depends continuously on its parameter in the `C^∞` topology.  So a
joining family of paths with structures in an open set keeps them there under all small
perturbations, and one of these is generic.

## Main results

* `Supplements.StructureJoinings.continuousOn_fields`: smooth families are continuous.
* `Supplements.StructureJoinings.eventually_perturbed_mem`: small perturbations stay inside.
* `Supplements.StructureJoinings.exists_genericFamily_mem`: the generic family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric FloerAnalysis FloerAnalysis.Continuation HeegaardFloer
  HeegaardFloer.PathCoefficients

noncomputable section

namespace Supplements.StructureJoinings

section Fields

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- A family of fields with smooth coefficients in every chart, over a set of parameters with
unique differentials, depends continuously on its parameter for the `C^∞` topology. -/
theorem continuousOn_fields {U : Set P} (hU : UniqueDiffOn ℝ U)
    {F : P → EndomorphismField 𝓘(ℝ, E) X}
    (hF : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : P × E => coefficients (fun _ => F a.1) x₀ (0, a.2))
      (U ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) : ContinuousOn F U := by
  have hind : Topology.IsInducing (X := EndomorphismField 𝓘(ℝ, E) X)
      (Y := EndomorphismPath 𝓘(ℝ, E) X) fun F _ => F := ⟨rfl⟩
  refine hind.continuousOn_iff.2 fun a₀ ha₀ => PathSpace.tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_
  have hT : UniqueDiffOn ℝ (PathSpace.chartDomain E x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  set G : P × (ℝ × E) → E →L[ℝ] E := fun a => coefficients (fun _ => F a.1) x₀ a.2
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ PathSpace.chartDomain E x₀) :=
    (hF x₀).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun a ha => ⟨ha.1, ha.2.2⟩
  have hc : ContinuousOn (Function.uncurry fun a q =>
      (iteratedFDerivWithin ℝ k G (U ×ˢ PathSpace.chartDomain E x₀) (a, q)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ P (ℝ × E)) (U ×ˢ K) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ : Fin k => ContinuousLinearMap.inr ℝ P (ℝ × E)).continuous.comp_continuousOn
      ((hG.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) (hU.prod hT)).mono
        (prod_mono Subset.rfl hKs))
  intro u hu
  obtain ⟨v, hv, hv'⟩ := hK.mem_uniformity_of_prod hc ha₀ (tendsto_swap_uniformity hu)
  filter_upwards [hv, self_mem_nhdsWithin] with a hav haU q hq
  have h := hv' a hav q hq
  rw [← iteratedFDerivWithin_section hU hT hG k ha₀ (hKs hq),
    ← iteratedFDerivWithin_section hU hT hG k haU (hKs hq)] at h
  exact h

end Fields

variable {D : PointedDiagram} {m : ℕ} {A : NearlySymmetricData D}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}

/-- The perturbed structures depend continuously on the parameters and the point of the strip. -/
theorem continuousOn_perturbed (H : IsPerturbation A J T Y δ h O) :
    ContinuousOn (Y := EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (fun b : (Fin m → ℝ) × (ℝ × ℝ) => perturbed Y b.1 (J b.2.2 b.2.1))
      (ball 0 (2 * δ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  have hu : UniqueDiffOn ℝ (ball (0 : Fin m → ℝ) (2 * δ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    isOpen_ball.uniqueDiffOn.prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
  refine continuousOn_fields hu fun x₀ => ?_
  have hf : ContDiff ℝ ∞ fun a : ((Fin m → ℝ) × (ℝ × ℝ)) × (Fin D.d → ℂ) =>
      (a.1.1, (a.1.2, a.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact ((H.contDiffOn_perturbed x₀).comp hf.contDiffOn fun a ha =>
    ⟨ha.1.1, ha.1.2, ha.2⟩).congr fun a _ => rfl

/-- For small parameters the perturbed structures lie in an open set that has the family. -/
theorem eventually_perturbed_mem (H : IsPerturbation A J T Y δ h O)
    {W : Set (EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hW : IsOpen W) (hJW : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, J t s ∈ W) :
    ∀ᶠ β in 𝓝 (0 : Fin m → ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-T) T,
      perturbed Y β (J z.2 z.1) ∈ W := by
  have hpos : 0 < 2 * δ := by linarith [H.delta_pos]
  have hev := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T)).eventually_forall_of_forall_eventually
    (x₀ := (0 : Fin m → ℝ)) (P := fun β z => z.1 ∈ Icc (0 : ℝ) 1 →
      perturbed Y β (J z.2 z.1) ∈ W) fun z hz => by
      have h0 : perturbed Y 0 (J z.2 z.1) = J z.2 z.1 :=
        funext fun x => perturbed_eq_self fun i => Or.inl rfl
      have hmem := (continuousOn_perturbed H ((0 : Fin m → ℝ), z) ⟨mem_ball_self hpos, hz.1,
        mem_univ _⟩).preimage_mem_nhdsWithin (hW.mem_nhds (h0.symm ▸ hJW z.2 z.1 hz.1))
      filter_upwards [mem_nhdsWithin_iff_eventually.1 hmem,
        continuousAt_fst.preimage_mem_nhds (ball_mem_nhds _ hpos)] with b hb hb' hbz
      exact hb ⟨hb', hbz, mem_univ _⟩
  exact hev.mono fun β hβ z hz => hβ z hz hz.1

/-- The perturbations may be taken smaller. -/
theorem exists_isPerturbation_le (H : IsPerturbation A J T Y δ h O) {δ' : ℝ} (hδ' : 0 < δ')
    (hle : δ' ≤ δ) : ∃ h', IsPerturbation A J T Y δ' h' O := by
  obtain ⟨h', hh'⟩ := exists_isBumpFamily (V := ℝ × ℝ)
    ((isOpen_univ (X := ℝ)).prod (isOpen_Ioo (a := -T) (b := T))) hδ'
  exact ⟨h', { H with
    bumps := hh'
    isInvertible := fun β hβ => H.isInvertible β (by linarith)
    tame := fun β hβ => H.tame β (by linarith)
    delta_pos := hδ' }⟩

/-- **A generic joining family inside an open set.**  Two paths that are joined in the open set
`W` are joined there by a family all of whose non-constant discs are regular. -/
theorem exists_genericFamily_mem (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {W : Set (EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hW : IsOpen W) (h : IsJoinedIn A.nearDiagonal A.metric W J₀ J₁) :
    ∃ K, IsPathJoining K J₀ J₁ 1 ∧ (∀ t, A.IsPath (K t)) ∧
      (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, K t s ∈ W) ∧
      ∀ (x y : D.Generator) (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1),
        ∀ u ∈ discs K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ, (∃ z z', u z ≠ u z') →
          IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨J, hjoin, hJ⟩ := h.exists_isPathJoining_one
  obtain ⟨m, Y, δ, h, O, H⟩ := exists_isPerturbation one_pos (fun t => (hJ t).1) hjoin
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_perturbed_mem H hW fun t => (hJ t).2)
  obtain ⟨h', H'⟩ := exists_isPerturbation_le H (δ' := min δ (r / 2))
    (lt_min H.delta_pos (half_pos hr)) (min_le_left _ _)
  obtain ⟨c, hc⟩ := (H'.dense_regularParameters hp hp' (H'.hasFredholmMembers hp hp')
    (H'.hasNullSingularMoves hp hp')).nonempty
  refine ⟨member J Y h' c, ?_, H'.isPath_member c, fun t s hs => ?_, hc⟩
  · have hK := H'.isPathJoining_member c
    rwa [hjoin.eq_bot (-1) le_rfl, hjoin.eq_top 1 le_rfl] at hK
  · by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · refine hball ?_ (s, t) ⟨hs, Ioo_subset_Icc_self ht⟩
      rw [dist_zero_right]
      linarith [H'.norm_series_lt c (s, t), min_le_right δ (r / 2)]
    · rw [H'.member_eq_self c ht]
      exact (hJ t).2 s hs

end Supplements.StructureJoinings
