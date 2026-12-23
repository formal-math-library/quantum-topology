import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Exists
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowOrder
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CurveCovers
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime

/-!
# The dotted ball of a handle order at its lower level

The lower level of a handle order is crossed once by each orbit of the surgery that a dotted ball
exhibits. The crossings of the cores and of the orbit through the pole are a closed set covered by
countably many curves, the same for every field that agrees with the given one off the band
between the levels.

## Main results

* `Canon.IsHandleOrder.exists_dottedLevel`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

open FlowHandle SphereThree

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

namespace FlowHandle

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {κ : SphereThree → M} {s : Fin L.numComponents → ℝ × ℂ → M}

/-- The new cores are smooth curves. -/
theorem IsFlowSurgery.contMDiff_core (h : IsFlowSurgery φ L τ κ s) (hφ : IsFlowOf φ X)
    (i : Fin L.numComponents) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ fun t => s i (t, 0) := fun t => by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞ (fun t : ℝ => ((0 : ℝ), t, (0 : ℂ))) t :=
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
  exact ((h.solid_localDiffeomorph i (0, t, 0)).contMDiffAt.comp t hc).congr_of_eventuallyEq
    (.of_forall fun u => (hφ.map_zero _).symm)

/-- The new cores are compact. -/
theorem IsFlowSurgery.isCompact_range_core (h : IsFlowSurgery φ L τ κ s) (hφ : IsFlowOf φ X)
    (i : Fin L.numComponents) : IsCompact (range fun t => s i (t, 0)) :=
  Periodic.compact_of_continuous (c := 1) (fun t => h.solid_periodic i t 0) one_ne_zero
    (h.contMDiff_core hφ i).continuous

end FlowHandle

variable [T2Space M] [CompactSpace M]

/-- A handle order has a dotted ball in the points coming from the zeros of index at most one,
one component for each saddle of index one, whose orbits of surgery cross the lower level once,
and a closed set on the level covered by curves off which these orbits meet the section off the
link and off the pole; link, discs, tubes and closed set serve every field agreeing with the given
one off the band. -/
theorem IsHandleOrder.exists_dottedLevel {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {a b : ℝ} (h : IsHandleOrder f X φ a b)
    (o : ManifoldOrientation (𝓡 4) M) :
    ∃ (U : SpatialFramedLink) (Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
      (τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (A : Set M),
      U.numComponents = {q | IsLinearZero X q 1}.ncard ∧
      IsClosed A ∧ CoveredByCurves (𝓡 4) A ∧ A ⊆ f ⁻¹' {a} ∧
      ∀ X' φ', IsHandleOrder f X' φ' a b → (∀ x, f x ∉ Ioo a b → X' x = X x) →
        ∃ Ψ κ s,
          IsDottedData o φ' {x | ∃ q i, i ≤ 1 ∧ IsLinearZero X' q i ∧
            Tendsto (fun t => φ' t x) atBot (𝓝 q)} U Δ τ Ψ κ s ∧
          surgeryOrbits φ' U.toLink κ s ⊆ levelReach f φ' a ∧
          f ⁻¹' {a} ⊆ surgeryOrbits φ' U.toLink κ s ∧
          ∀ x, f x = a → x ∉ A → ∃ (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
            toSphereThree y ∉ U.toLink.sphereImage ∧ φ' t x = κ (toSphereThree y) := by
  obtain ⟨p, hp, -⟩ := h.existsUnique_source
  have := h.finite_saddles
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin {q // IsLinearZero X q 1}
  set v : Fin k → M := fun u => e.symm u
  have hv : ∀ {q}, IsLinearZero X q 1 → ∃ u, v u = q :=
    fun {q} hq => ⟨e ⟨q, hq⟩, by simp [v]⟩
  have hsys : IsLowSystem X φ p v :=
    { isFlow := h.isFlow
      contMDiff_field := h.isGradientLike.1
      source := hp
      saddle := fun u => (e.symm u).2
      injective := Subtype.val_injective.comp e.symm.injective
      branch := fun u => (h.isLowSystem hp).branch (e.symm u) }
  have hlow : lowBasin φ p v = sublevelOrbits f φ a := by
    rw [sublevelOrbits, ← h.lowBasin_eq hp]
    ext x
    exact or_congr_right
      ⟨fun ⟨u, hu⟩ => ⟨e.symm u, hu⟩, fun ⟨q, hq⟩ => ⟨e q, by simpa [v] using hq⟩⟩
  obtain ⟨U, Δ, τ, Ψ, κ, s, hk, D, hiff⟩ := hsys.exists_isDottedData o
  rw [hlow] at D hiff
  set S := surgeryOrbits φ U.toLink κ s
  -- the orbits of the surgery are those of the low part crossing the level
  have hreach : S ⊆ levelReach f φ a := fun x hx => by
    have hxl : x ∈ sublevelOrbits f φ a := by
      obtain ⟨y, hy, t, rfl⟩ := hx
      rcases hy with ⟨q, hq, rfl⟩ | hy
      · obtain ⟨c, hc⟩ := D.image_union.subset (.inr ⟨q, hq, 0, le_rfl, rfl⟩)
        exact ⟨c - t, by rwa [← h.isFlow.map_add, sub_add_cancel, ← h.isFlow.map_zero (κ q)]⟩
      · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨c, hc⟩ := D.core_mem i u
        exact ⟨c - t, by rwa [← h.isFlow.map_add, sub_add_cancel]⟩
    obtain ⟨hne, hnot⟩ := (hiff x hxl).1 hx
    rcases h.tendsto_saddle_or_existsUnique_level hp hxl with rfl | ⟨-, q, hq, hlim⟩ | hlev
    · exact absurd rfl hne
    · obtain ⟨u, rfl⟩ := hv hq
      exact absurd hlim (hnot u)
    · exact hlev.exists
  have hlevel : ∀ x, f x = a → x ∈ sublevelOrbits f φ a ∧ x ∈ S := fun x hx => by
    have hnc : ¬ IsCriticalPoint (𝓡 4) f x := fun hc => h.ne_low hc hx
    have hxl : x ∈ sublevelOrbits f φ a := ⟨-1, by
      simpa [h.isFlow.map_zero, hx] using h.isGradientLike.strictMono_height h.isFlow h.isMorse.1
        hnc (show (-1 : ℝ) < 0 by norm_num)⟩
    refine ⟨hxl, (hiff x hxl).2 ⟨fun e => ?_, fun u hlim => ?_⟩⟩
    · exact (h.index_low p 0 hp zero_le_one).ne (e ▸ hx)
    · have h1 : a ≤ f (v u) := hx ▸ ge_of_tendsto ((h.isMorse.1.continuous.tendsto _).comp hlim)
        (eventually_atTop.2 ⟨0, fun t ht => by
          simpa [h.isFlow.map_zero] using
            h.isGradientLike.monotone_height h.isFlow h.isMorse.1 x ht⟩)
      exact h1.not_gt (h.index_low _ 1 (e.symm u).2 le_rfl)
  -- the crossings
  set P : M → M := fun z => φ (levelTime f φ a z) z
  set K : Set M := (⋃ i, range fun t => s i (t, 0)) ∪ {κ northPole}
  have hpole : northPole ∉ U.toLink.sphereImage := fun ⟨y, _, e⟩ =>
    toSphereThree_ne_northPole y e
  have hKS : K ⊆ levelReach f φ a := fun x hx => hreach <| by
    rcases hx with hx | rfl
    exacts [⟨x, .inr hx, 0, h.isFlow.map_zero x⟩,
      ⟨_, .inl ⟨_, hpole, rfl⟩, 0, h.isFlow.map_zero _⟩]
  have hPs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (levelReach f φ a) :=
    h.isFlow.contMDiff.comp_contMDiffOn ((h.isGradientLike.contMDiffOn_levelTime h.isFlow
      h.isMorse.1 fun _ hc => h.ne_low hc).prodMk contMDiffOn_id)
  have hKc : IsCompact K := (isCompact_iUnion fun i =>
    D.surgery.isCompact_range_core h.isFlow i).union isCompact_singleton
  have hKcov : CoveredByCurves (𝓡 4) K :=
    (CoveredByCurves.iUnion fun i =>
      coveredByCurves_range (D.surgery.contMDiff_core h.isFlow i)).union
      ((coveredByCurves_range (γ := fun _ : ℝ => κ northPole) contMDiff_const).mono
        (singleton_subset_iff.2 ⟨0, rfl⟩))
  refine ⟨U, Δ, τ, P '' K, hk.trans ((Nat.card_eq_of_equiv_fin e).symm.trans
    (Nat.card_coe_set_eq {q | IsLinearZero X q 1})),
    (hKc.image_of_continuousOn (hPs.continuousOn.mono hKS)).isClosed,
    (hKcov.image (h.isGradientLike.isOpen_levelReach h.isFlow h.isMorse.1
      fun _ hc => h.ne_low hc) hPs).mono (by rw [inter_eq_left.2 hKS]),
    image_subset_iff.2 fun z hz => apply_levelTime (hKS hz), fun X' φ' h' hXX' => ?_⟩
  have H : IsFlowPairBelow f X X' φ φ' a :=
    ⟨h.isMorse.1, h.isGradientLike, h'.isGradientLike, h.isFlow, h'.isFlow,
      fun x hx => hXX' x fun hI => hI.1.not_ge hx⟩
  set G := lowTransfer f φ φ' a
  have hlow' : {x | ∃ q i, i ≤ 1 ∧ IsLinearZero X' q i ∧
      Tendsto (fun t => φ' t x) atBot (𝓝 q)} = sublevelOrbits f φ' a := by
    obtain ⟨p', hp', -⟩ := h'.existsUnique_source
    ext x
    constructor
    · rintro ⟨q, i, hi, hq, hlim⟩
      exact (((h'.isMorse.1.continuous.tendsto _).comp hlim).eventually_lt_const
        (h'.index_low q i hq hi)).exists
    · intro hx
      rcases (h'.lowBasin_eq hp').ge hx with hlim | ⟨u, hlim⟩
      exacts [⟨p', 0, zero_le_one, hp', hlim⟩, ⟨u, 1, le_rfl, u.2, hlim⟩]
  refine ⟨G ∘ Ψ, G ∘ κ, fun i => G ∘ s i, hlow' ▸ H.isDottedData D, ?_, fun x hx => ?_,
    fun x hx hxA => ?_⟩
  · rw [H.image_surgeryOrbits D]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := hreach hy
    exact ⟨t, by rw [H.lowTransfer_eq ht.le, h'.isFlow.apply_neg]; exact ht⟩
  · rw [H.image_surgeryOrbits D]
    exact ⟨x, (hlevel x hx).2, H.lowTransfer_of_le (le_of_eq hx)⟩
  obtain ⟨hxl, y, hy, t, rfl⟩ := hlevel x hx
  -- the crossing of a core or of the orbit of the pole is in the closed set
  have hcross : y ∈ K → φ t y ∈ P '' K := fun hyK => ⟨y, hyK, by
    simp only [P, h.isGradientLike.levelTime_eq h.isFlow h.isMorse.1
      (fun _ hc => h.ne_low hc) hx]⟩
  rcases hy with ⟨q, hq, rfl⟩ | hy
  · obtain ⟨z, rfl⟩ : q ∈ range toSphereThree := range_toSphereThree.symm ▸
      fun e => hxA (hcross (.inr (congrArg κ e)))
    refine ⟨-t, z, hq, ?_⟩
    have := H.lowTransfer_flow hxl (-t)
    rw [h.isFlow.neg_apply, H.lowTransfer_of_le (le_of_eq hx)] at this
    exact this.symm
  · exact absurd (hcross (.inl hy)) hxA

end Canon
