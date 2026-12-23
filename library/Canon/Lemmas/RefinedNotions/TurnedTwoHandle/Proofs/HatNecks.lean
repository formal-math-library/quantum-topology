/-
Short necks whose changes of upper circles commute with the inclusions of hat complexes.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatExchanges
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatUpperNecks
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ComplexStructure
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThinMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedSurface

/-!
# Necks with changes of the upper circles, for hat complexes

An admissible triple with one basepoint has a disc in the region of the basepoint, which a marked
surface keeps.  It may be moved to almost every point near it, and then all small necks there have a
thin triple of circles for which a change of the upper circles of the hat complexes commutes with
the inclusions of the generators.  Nothing is asked of the domains of discs and triangles.

## Main result

* `RefinedNotions.frequently_exists_upperNecks_hat`: the necks.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles FurtherProofs.ContactClass
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {m : Fin D.k}
  {V : ∀ i j, Set (D.Generator i j)} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2))

/-- **Necks with changes of the upper circles** of hat complexes. -/
theorem frequently_exists_upperNecks_hat (hk : D.k = 1) (hD : D.IsAdmissible)
    (hw : ∀ m, D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (N.coord.point 0))
    (hV : ∀ i j (hij : i < j), IsClassClosed (D.pair i j hij.ne) (V i j))
    {M : MultiPlace D} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {Δ : MultiAnalyticData D}
    (hΔ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)))
    {Z : MarkedSurface D.Surface} (hZ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsKeptBy Z)
    (htop : ∀ R, (markedMultiData Z Δ).IsRegularPath 3 1 2 (by decide) R → ∃ θ,
      IsTopGenerator (range ∘ (markedMulti D Z).curve 1) (range ∘ (markedMulti D Z).curve 2)
        ((markedMulti D Z).w m) R θ)
    {P Q : MarkedPath (M := D) Z} (hP : (markedMultiData Z Δ).IsRegularPath 3 0 1 (by decide) P)
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 0 2 (by decide) Q) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
      (hδ : IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper]),
      IsTorusMotion σ ∧ σ '' range torusLower = range torusLower ∧
      IsThinSystem ![torusLower, torusUpper, σ ∘ torusUpper] ![1, 2, 0] ∧
      ∀ (τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc hδ).Surface) (Δ' : MultiAnalyticData (N.model hc hδ))
            (P' Q' : MarkedPath (M := N.model hc hδ) X),
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 1 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) P U K l S₁ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X P' ∧
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Q U K l S₀ b hσ X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric Q' ∧
            HasUpperSquare N hc hδ m .hat V Δ P Q Δ' P' Q' := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have he : Injective ![(1 : Fin 3), 2, 0] := by decide
  have hE : (turnedTriple (markedMulti D Z)).IsAdmissible :=
    isAdmissible_face (isAdmissible_markedMulti hD Z) he D.two_le
  obtain ⟨F, hF, key⟩ := exists_finite_upperNecks_hat (D := turnedTriple (markedMulti D Z)) (m := m)
    (S₁ := markedPoint D Z 0 1 '' V 0 1) (S₃ := markedPoint D Z 0 2 '' V 0 2)
    (Δ := (markedMultiData Z Δ).face _ he D.two_le) hk hE
    (isProductSetting_of_isClassClosed (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 0)
      (l := 1) (hij := by decide) (hil := by decide) hk hE m (by decide)
      (isClassClosed_image_markedPoint (hV 0 1 (by decide)) Z)
      (isClassClosed_image_markedPoint (hV 0 2 (by decide)) Z) (by simp [Flavour.hat]))
    (fun R hR => htop R ((isRegularPath_face he _ (a := 0) (b := 1) (by decide)).1 hR))
    ((isRegularPath_face he _ (a := 2) (b := 0) (by decide)).2 hP)
    ((isRegularPath_face he _ (a := 2) (b := 1) (by decide)).2 hQ)
  refine ((eventually_centre_notMem M Z hF).frequently.filter_mono nhdsWithin_le_nhds).mono
    fun p ⟨hp1, hpF⟩ => ?_
  obtain ⟨N', hp', hsrc, hN'⟩ := exists_movedPlace hM hZ hp1
  have hwE : ∀ m, (turnedTriple (markedMulti D Z)).w m ∈
      connectedComponentIn (circleUnion (turnedTriple (markedMulti D Z)))ᶜ
        (N'.turn.coord.point 0) := fun m => by
    have hp₀ : (M.coord.coord 0).symm p ∈ (M.coord.coord 0).source :=
      (M.coord.coord 0).map_target (M.target ▸ mem_ball_zero_iff.2 (by linarith))
    have hm : D.w m ∈ connectedComponentIn (circleUnion D)ᶜ ((M.coord.coord 0).symm p) := by
      rw [connectedComponentIn_eq_point M hp₀, ← connectedComponentIn_eq_point M
        ((hM.mem_source _).1 (N.coord.point_mem 0)).1]
      exact hw m
    have hp₁ : (M.coord.coord 0).symm p ∈ (circleUnion D)ᶜ := fun h =>
      disjoint_left.1 M.disjoint hp₀ (.inl h)
    have hoff : Z.map '' connectedComponentIn (circleUnion D)ᶜ ((M.coord.coord 0).symm p) ⊆
        (circleUnion (markedMulti D Z))ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ h
      obtain ⟨i, k, t, ht⟩ := mem_iUnion₂.1 h
      exact connectedComponentIn_subset _ _ hx (mem_iUnion₂.2 ⟨i, k, t, Z.map.injective ht⟩)
    rw [circleUnion_turnedTriple]
    exact hp' ▸ (isPreconnected_connectedComponentIn.image Z.map
      Z.map.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hp₁)) hoff (mem_image_of_mem _ hm)
  obtain ⟨T, N₁, hT, ⟨r, hr, hr₁⟩, key⟩ := key N'.turn (isQuiet_moved hΔ hsrc) (hp' ▸ hpF) hwE
  obtain ⟨σ, ρ, hσ, hδ, hσl, hρ, h0, h1, h2⟩ := exists_upperMotion hT
  have hρσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ.trans ρ y = y := fun y hy =>
    (congrArg ρ (hσ.eq_self y hy)).trans (hρ y hy)
  refine ⟨σ, hσ.eq_self, hδ, hσ, hσl, ⟨T, ρ, hT, hρ, fun i => ?_⟩, fun τ hτ => ?_⟩
  · fin_cases i
    exacts [h0, h1, h2]
  have hfix : ∀ x ∈ circleUnion D ∪ range D.w, τ x = x := fun x hx =>
    hτ.eq_self x (.inl fun h => disjoint_left.1 M.disjoint h hx)
  obtain ⟨Δ₂, hΔ₂, hΔ₂'⟩ := exists_movedData hΔ hτ Z
  obtain ⟨U, hU, K, key⟩ := key (Δ₂.face _ he D.two_le) (hΔ₂.face he _) ρ (σ.trans ρ) hρ hρσ h2 h0
    ((image_comp ρ σ _).trans (hσl.symm ▸ h2))
    ((image_comp ρ σ _).trans (range_comp σ torusUpper ▸ h1))
  refine ⟨_, _, isTorusStructure_pulledStructure hρ, isTorusStructure_pulledStructure hρσ, U, hU, K,
    r, hr, ?_⟩
  filter_upwards [key, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with b ⟨l, hl, c', hc₁,
    Δ₁, P₁, Q₁, ⟨A₁, h₁⟩, ⟨A₀, h₀⟩, hP₁, hQ₁, hsq⟩ hb
  obtain ⟨Φ, hΦ, hold, hnew, hX⟩ := exists_turnedSurface N hc hδ hτ.1 hfix (hN' τ hτ)
    (N₁ := N₁.unturn) hr₁ hc₁ (hl.trans hb.2) hρ
  have hρδ : ∀ i, ρ '' range ((![torusLower, torusUpper, σ ∘ torusUpper] :
      Fin 3 → Circle → AngleTorus) i) = range (T.circle (![2, 0, 1] i)) := fun i => by
    fin_cases i
    exacts [h2, h0, h1]
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  have hcar : IsCarriedMulti D (turnedTriple (markedMulti D Z)) ![2, 0, 1] Z.map :=
    ⟨by decide, rfl, hk, hk, fun i => by fin_cases i <;> rfl, fun m m' => congrArg (Z.map ∘ D.w)
      (Subsingleton.elim m m')⟩
  obtain ⟨Δ', e, H⟩ := (hcar.model (hc := hc.target) (hc' := hc₁.target)
    (hdis := disjoint_source_of_shrunk hc N.disjoint)
    (hdis' := disjoint_source_of_shrunk hc₁ N₁.disjoint) (hδ := hδ) (hδ' := T.isTorusSystem) hold
    hnew hρδ).exists_isReadAs hΦ (by decide) Δ₁
  exact ⟨⟨ModelSurface c', Φ, hΦ⟩, Δ', P₁, Q₁,
    hX h01 _ hρ h₁ (fun _ => rfl) hl (hΔ₂' 0 1 _).1 (hΔ₂' 0 1 _).2,
    hX h02 _ hρσ h₀ (fun _ => rfl) hl (hΔ₂' 0 2 _).1 (hΔ₂' 0 2 _).2,
    (H.isPath_iff h01 (by decide) P₁).2 hP₁, (H.isPath_iff h02 (by decide) Q₁).2 hQ₁,
    hasUpperSquare_of_isReadAs (N₁ := N₁) H (ρ := ρ.toEquiv) hρδ hold hnew hsq⟩

end RefinedNotions

end
