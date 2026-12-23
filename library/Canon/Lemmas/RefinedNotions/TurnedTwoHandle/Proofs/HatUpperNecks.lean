/-
Short necks at every point off a finite set, with changes of the upper circles for hat complexes.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatNeckMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReversedNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionBounds
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinAdmissible
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelAdmissible

/-!
# Changes of the upper circles near necks, for hat complexes

Let a triple of families of circles with one basepoint be admissible.  The long necks with a thin
triple at the points off a finite set, in the region of the basepoint, are short necks for the third
and first and for the third and second family, and changes of the upper circles of the hat complexes
commute with the inclusion.  Only the generators of the first two families have to be torsion.

## Main results

* `RefinedNotions.connectedComponentIn_eq_point`: the disc of a place is in one region.
* `RefinedNotions.exists_finite_upperNecks_hat`: the necks and the changes of the upper circles.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (isPreconnected_coord_source)
open FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions

/-- The points of a disc off the circles are in the region of its centre. -/
theorem connectedComponentIn_eq_point {n : ℕ} {D : MultiDiagram n} (N : MultiPlace D)
    {x : D.Surface} (hx : x ∈ (N.coord.coord 0).source) :
    connectedComponentIn (circleUnion D)ᶜ x =
      connectedComponentIn (circleUnion D)ᶜ (N.coord.point 0) :=
  (connectedComponentIn_eq ((isPreconnected_coord_source N.target).subset_connectedComponentIn
    (N.coord.point_mem 0) (fun _ hy h => disjoint_left.1 N.disjoint hy (.inl h)) hx)).symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {P Q : D.PathOn}

/-- **Changes of the upper circles of hat complexes near necks off a finite set** commute with the
inclusion. -/
theorem exists_finite_upperNecks_hat (hk : D.k = 1) (hD : D.IsAdmissible) {m : Fin D.k}
    {S₁ : Set (D.Generator 2 0)} {S₃ : Set (D.Generator 2 1)}
    (H : IsProductSetting D m .hat .minus .hat S₁ (torsionGenerators D m 0 1) S₃)
    (htop : ∀ R, Δ.IsRegularPath 3 0 1 (by decide) R → ∃ θ,
      IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) R θ)
    (hP : Δ.IsRegularPath 3 2 0 (by decide) P) (hQ : Δ.IsRegularPath 3 2 1 (by decide) Q) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ N : MultiPlace D,
      (N.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)) →
      N.coord.point 0 ∉ F →
      (∀ m, D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (N.coord.point 0)) →
      ∃ (T : MarkedCircles) (N₁ : MultiPlace D), T.IsThinTriple ∧
        (∃ r ∈ Ioc (0 : ℝ) 1, IsShrunkCoordinate N₁.coord N.coord r) ∧
        ∀ Δ₂ : MultiAnalyticData D, IsSameOff Δ Δ₂ →
        ∀ (σ₁ σ₀ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
          (hσ₁ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₁ y = y)
          (hσ₀ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₀ y = y),
          σ₁ '' range torusLower = range (T.circle 2) →
          σ₁ '' range torusUpper = range (T.circle 0) →
          σ₀ '' range torusLower = range (T.circle 2) →
          σ₀ '' range torusUpper = range (T.circle 1) →
          ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ l ≤ b,
            ∃ (c : BoundaryCoordinates D.Surface 1) (hc : IsShrunkCoordinate c N₁.coord l)
              (Δ' : MultiAnalyticData (N₁.model hc T.isTorusSystem))
              (P' Q' : (N₁.model hc T.isTorusSystem).PathOn),
              (∃ A', IsShortNeck (N₁.pair (show (2 : Fin 3) ≠ 0 by decide)) hc
                (Δ₂.pairData 2 0 (by decide)) P U K b (pulledStructure σ₁)
                (torusMarking (D := D.pair 2 0 (by decide)) hc.target hσ₁) A' P') ∧
              (∃ A', IsShortNeck (N₁.pair (show (2 : Fin 3) ≠ 1 by decide)) hc
                (Δ₂.pairData 2 1 (by decide)) Q U K b (pulledStructure σ₀)
                (torusMarking (D := D.pair 2 1 (by decide)) hc.target hσ₀) A' Q') ∧
              (Δ'.pairData 2 0 (by decide)).IsPath P' ∧ (Δ'.pairData 2 1 (by decide)).IsPath Q' ∧
              ∀ {S₁' : Set ((N₁.model hc T.isTorusSystem).Generator 2 0)}
                {S₃' : Set ((N₁.model hc T.isTorusSystem).Generator 2 1)}
                (h₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem
                  S₁ S₁')
                (h₃ : AreAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem
                  S₃ S₃') {q r : AngleTorus}
                (hq : q ∈ range (T.circle 2) ∩ range (T.circle 0))
                (hr : r ∈ range (T.circle 2) ∩ range (T.circle 1)),
                IsProductSetting (N₁.model hc T.isTorusSystem) m .hat .minus .hat S₁'
                  (torsionGenerators (N₁.model hc T.isTorusSystem) m 0 1) S₃' →
                ∀ᶠ R in nearPaths Δ' (i := 2) (j := 0) (by decide) P' ×ˢ
                    nearPaths Δ' (i := 2) (j := 1) (by decide) Q',
                  Δ'.IsRegularPath 3 2 0 (by decide) R.1 → Δ'.IsRegularPath 3 2 1 (by decide) R.2 →
                  ∀ φ φ', IsUpperMap Δ m .hat H.ne.2.1 P Q φ →
                    IsUpperMap Δ' m .hat H.ne.2.1 R.1 R.2 φ' →
                    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S₁ Flavour.hat.levels)
                      (pathDifferential m .hat S₁ P) (lowerLevel (ZMod 2) S₃' Flavour.hat.levels)
                      (pathDifferential (D := N₁.model hc T.isTorusSystem) m .hat S₃' R.2)
                      (φ' ∘ₗ chainsOn (ZMod 2) Flavour.hat.levels (h₁.lift hq))
                      (chainsOn (ZMod 2) Flavour.hat.levels (h₃.lift hr) ∘ₗ φ) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨V, hVm, n, hn, hn'⟩ : ∃ V : ∀ i j, Set (D.Generator i j),
      V 0 1 = torsionGenerators D m 0 1 ∧ ∃ n, HasLowTriangleBound D V n ∧
        ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n :=
    ⟨fun i j => {x | j = 1 ∧ x ∈ torsionGenerators D m i j},
      Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨rfl, hx⟩⟩,
      exists_lowBounds_of_guards hk ⟨0, fun _ _ _ hy => absurd hy.1 (by decide)⟩ fun i j hij =>
        hasDomainGuard_multiPeriodicDomains hk m hij.ne hD fun _ hx => hx.2⟩
  obtain ⟨F, hF, h⟩ := exists_finite_splitNecks hk hn hn' (isRegularPath_reverse hQ)
    (isRegularPath_reverse hP)
  refine ⟨F, hF, fun N hN hNF hw => ?_⟩
  obtain ⟨T, N₁, J, K, hT, ⟨r, hr, hr₁⟩, hJ₁, hJ₀, hS⟩ := h N hN hNF
  refine ⟨T, N₁, hT, ⟨r, hr, hr₁⟩, fun Δ₂ hΔ σ₁ σ₀ hσ₁ hσ₀ h1l h1u h0l h0u => ?_⟩
  obtain ⟨S, hNS, B, C, O, hev⟩ := hS Δ₂ hΔ
  have hw' : ∀ m, D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0) := by
    rw [← hNS, connectedComponentIn_eq_point N ((hr₁.mem_source _).1 (N₁.coord.point_mem 0)).1]
    exact hw
  obtain ⟨U₁, hU₁, K₁, hK₁⟩ := exists_isShortNeck_of_isNeckTriple S hT.range_circle_subset h02.symm
    hσ₁ h1l h1u (N₁.pair h02.symm) hNS
  obtain ⟨U₀, hU₀, K₀, hK₀⟩ := exists_isShortNeck_of_isNeckTriple S hT.range_circle_subset h12.symm
    hσ₀ h0l h0u (N₁.pair h12.symm) hNS
  obtain ⟨ρ, hev⟩ := hev.exists
  refine ⟨U₁ ∩ U₀, inter_mem hU₁ hU₀, max K₁ K₀, ?_⟩
  have hlim : Tendsto (fun b : ℝ => √√b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto' 0 0 (by simp)),
      eventually_mem_nhdsWithin.mono fun b hb => Real.sqrt_pos.2 (Real.sqrt_pos.2 hb)⟩
  filter_upwards [hlim.eventually hev, self_mem_nhdsWithin] with b
    ⟨hρ, χ, c, hc, hdis, β, Δ', J', K', Θ, hneck, hd, _⟩ hb
  have hb4 : √√b ^ 4 = b := by
    rw [show √√b ^ 4 = (√√b ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg b), Real.sq_sqrt hb.le]
  have hs : IsShrunkCoordinate c N₁.coord (√√b ^ 20) := hNS ▸ hneck.shrunk
  obtain ⟨A₁, -, hA₁⟩ := hK₁ B C O ρ _ χ c hc hdis β Δ' J' K' Θ hρ.le hneck hs
  obtain ⟨A₀, -, hA₀⟩ := hK₀ B C O ρ _ χ c hc hdis β Δ' J' K' Θ hρ.le hneck hs
  replace hA₁ := hA₁ (by decide)
  replace hA₀ := hA₀ (by decide)
  simp only [hJ₀, hJ₁, sub_sub_cancel, hb4] at hA₁ hA₀
  obtain ⟨θ, hθ⟩ := htop (J 0 1) (hΔ.isRegularPath_iff.1 (S.regular_path 0 1 (by decide)))
  have hD' : (modelMultiDiagram D c hc hdis T.isTorusSystem).IsAdmissible := by
    obtain ⟨h, R, q, hh, hh', hq, rfl⟩ := hT.exists_eq
    exact isAdmissible_modelMultiDiagram hc hdis _ hD (isAdmissible_thinDiagram hh hh' hq)
  refine ⟨√√b ^ 20, (pow_le_pow_of_le_one hneck.pos.le (hneck.lt_half.le.trans (by norm_num))
    (by norm_num : 4 ≤ 20)).trans hb4.le, c, hs, Δ', fun s => J' 0 2 (1 - s),
    fun s => J' 1 2 (1 - s),
    ⟨A₁, { hA₁.mono inter_subset_left with
      toIsNeckData := hA₁.toIsNeckData.mono (le_max_left K₁ K₀) }⟩,
    ⟨A₀, { hA₀.mono inter_subset_right with
      toIsNeckData := hA₀.toIsNeckData.mono (le_max_right K₁ K₀) }⟩,
    isNearlySymmetricPathFor_comp (hneck.path 0 2 (by decide)) (.inr rfl),
    isNearlySymmetricPathFor_comp (hneck.path 1 2 (by decide)) (.inr rfl), ?_⟩
  intro S₁' S₃' h₁ h₃ q r hq hr H'
  have key := eventually_upper_comp_hat hneck hT hk hρ hw' hD' hd hD hn' hVm hθ hr.symm hq.symm h₁
    h₃ H H'
  filter_upwards [(((tendsto_reverse_nearPaths Δ' h12 (J' 1 2)).comp tendsto_snd).prodMk
    ((tendsto_reverse_nearPaths Δ' h02 (J' 0 2)).comp tendsto_fst)).eventually key]
    with R hR hR₁ hR₀ φ φ' hφ hφ'
  have := hR (isRegularPath_reverse hR₀) (isRegularPath_reverse hR₁) φ φ'
  simp only [hJ₀, hJ₁, Function.comp, sub_sub_cancel] at this
  exact this (hΔ.isUpperMap hφ) hφ'

end RefinedNotions

end
