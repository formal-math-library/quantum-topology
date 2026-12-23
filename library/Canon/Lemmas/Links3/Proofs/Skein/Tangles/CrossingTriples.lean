import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CrossingStrips
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Represents
import Canon.Lemmas.Skein.Bridge.Triple

/-!
# Kauffman triples thicken to skein triples

Three stated tangles which differ by a crossing and its two smoothings in a column are thickened to
a skein triple of stated tangles of bands.

## Main results

* `Published3.Links.Tangles.exists_isSkeinTriple`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The column over a positive plane chart is an oriented ball. -/
theorem isOrientedBall_column (o : Manifold.Orientation (𝓡∂ 2) F)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : IsPositivePlaneChart o.toOther ψ) (c : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    Skein.IsOrientedBall (Skein.thickenedOrientation o) (column (ψ ∘ planePoint) c ρ) := by
  have h := (isVerticalChart_column o hψ c hρ).1
  refine ⟨h.2.1, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_, h.1.injective.injOn⟩
  rw [Manifold.Orientation.toOther_euclidean]
  exact h.isOrientationPreserving

variable [T2Space F] {ψ : EuclideanSpace ℝ (Fin 2) → F} {c ρ κ : ℝ} {P Q : ℝ → ℝ}
  {f g : ℝ × ℝ → ℝ} {K : Set (FramedPoint F)} {e : Set ((F × ℝ) × ℤˣ)}
  {α : Canon.Skein.StatedTangle F}

/-- A tangle with one profile of a smoothing in a column is isotopic to a tangle with any other
profile there. -/
theorem exists_profile (hψ : IsPlaneChartMap ψ) (hK : IsColumn (ψ ∘ planePoint) modelBox c ρ K)
    (hκ : κ = 1 ∨ κ = -1) (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e (profileModel κ P f) ∅ α) :
    ∃ β, AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e (profileModel κ Q g) ∅ β ∧
      α.IsIsotopic β := by
  have hm := hP.isMove_flow hQ hκ hψ hK hα
  have hβ : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e (profileModel κ Q g) ∅
      (hm 1).tangle :=
    ⟨(hm 1).support_tangle.trans (hP.image_flow_support hQ hκ hψ hK hα),
      (hm 1).statedEnds_tangle.trans hα.2⟩
  exact ⟨_, hβ, isIsotopic_of_profiles hψ hK hκ hP hQ hα hβ⟩

/-- **A Kauffman triple of stated tangles thickens to a skein triple.** -/
theorem exists_isSkeinTriple (o : Manifold.Orientation (𝓡∂ 2) F)
    {α αA αB : Canon.Skein.StatedTangle F} (h : IsStatedKauffmanTriple o.toOther α αA αB) :
    ∃ T TA TB : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ,
      Represents α T ∧ Represents αA TA ∧ Represents αB TB ∧
        Skein.StatedTangle.IsSkeinTriple o T TA TB := by
  obtain ⟨ψ, c, ρ, K, e, hψ, hK, h0, hA, hB⟩ := h
  have hm := hψ.isPlaneChartMap
  rw [Skein.OtherBridge.smoothingModelA_eq, smoothingModel_eq_profileModel] at hA
  rw [Skein.OtherBridge.smoothingModelB_eq, smoothingModel_eq_profileModel] at hB
  have hcube := isProfile_cube (k := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨δA, hδA, iA⟩ := exists_profile hm hK (.inl rfl) isProfile_bendExcess hcube hA
  obtain ⟨δB, hδB, iB⟩ := exists_profile hm hK (.inr rfl) isProfile_bendExcess hcube hB
  have hX := isAxialOutside_crossingModel
  have hXA : IsAxialOutside (profileModel 1 (cubeExcess (1 / 4)) (cubePlane (1 / 4))) :=
    isAxialOutside_profileModel (.inl rfl) (by norm_num) (by norm_num)
  have hXB : IsAxialOutside (profileModel (-1) (cubeExcess (1 / 4)) (cubePlane (1 / 4))) :=
    isAxialOutside_profileModel (.inr rfl) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, s₀⟩ := exists_isCompact_support α
  obtain ⟨C₁, hC₁, s₁⟩ := exists_isCompact_support δA
  obtain ⟨C₂, hC₂, s₂⟩ := exists_isCompact_support δB
  obtain ⟨w, E, hE, hw⟩ := exists_isFlowOut (hC₀.union (hC₁.union hC₂))
  have w₀ : ∀ p ∈ α.support, w p.proj.1 = 1 := fun p hp => hw _ (.inl (s₀ p hp))
  obtain ⟨hemb, -⟩ := isOpenEmbedding_columnChart (c := c) hm hK.1.ne'
  set χ := column (ψ ∘ planePoint) c ρ with hχ
  have hball := isOrientedBall_column o hψ c hK.1
  have hQ : IsClosed (χ '' midCube) := (isCompact_midCube.image hemb.continuous).isClosed
  have hU : IsOpen (χ '' modelBox) := hemb.isOpenMap _ (by
    have : modelBox = ⋂ i : Fin 3, {p : EuclideanSpace ℝ (Fin 3) | |p i| < 1} := by
      ext; simp [modelBox]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨r, ⟨T, hT, eT⟩, ⟨TA, hTA, eTA⟩, ⟨TB, hTB, eTB⟩, ⟨c', a', hP, hset, hstrips⟩, hdisj, hr⟩ :=
    ((hE.eventually_isThickening α w₀).and ((hE.eventually_isThickening δA
      fun p hp => hw _ (.inr (.inl (s₁ p hp)))).and ((hE.eventually_isThickening δB
      fun p hp => hw _ (.inr (.inr (s₂ p hp)))).and ((exists_crossStrips hE hm hK h0 w₀).and
      ((hE.eventually_disjoint_ribbon α w₀ hU hQ (image_mono midCube_subset_modelBox)).and
        (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 128 by norm_num))))))).exists
  have hKU : K ⊆ {p ∈ α.support | p.proj ∉ χ '' modelBox} := fun p hp =>
    ⟨h0.1.symm.subset (.inl hp), fun hq => Set.disjoint_left.1 hK.2.2.2 (mem_image_of_mem _ hp) hq⟩
  have hKd : Disjoint (ribbon E r K) (χ '' midCube) := hdisj.mono_left (ribbon_mono E r hKU)
  obtain ⟨Θ, hΘ, hΘm, hΘo, hΘu, hΘ0, hΘA, hΘB⟩ :=
    exists_uprightMap (k := 1 / 4) (by norm_num) hr.1 hr.2
  have hbox : {q : EuclideanSpace ℝ (Fin 3) | ∀ i, |q i| ≤ 3 * (1 / 4)} = midCube := by
    norm_num [midCube]
  rw [hbox] at hΘm hΘ0 hΘA hΘB
  refine ⟨T, TA, TB, hT.represents, .of_isIsotopic iA hTA.represents,
    .of_isIsotopic iB hTB.represents, ?_⟩
  have hends : ∀ {β : Canon.Skein.StatedTangle F} {M : Set (EuclideanSpace ℝ (Fin 3))},
      AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e M ∅ β →
        ribbonEnds E r α.support α.statedEnds = ribbonEnds E r β.support β.statedEnds :=
    fun hβ => funext fun l =>
      (ribbonEnds_of_agrees hm h0 l).trans (ribbonEnds_of_agrees hm hβ l).symm
  have hsm : ∀ {β : Canon.Skein.StatedTangle F} {M : Set (EuclideanSpace ℝ (Fin 3))},
      IsAxialOutside M → AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e M ∅ β →
        ribbon E r β.support = ribbon E r α.support \ χ '' midCube ∪
          χ '' (upright r M ∩ midCube) := fun hM hβ => by
    rw [ribbon_sdiff_midCube hE hm hK.1 hX hM h0 hβ hr.1 hr.2, ← hχ,
      ← ribbon_inter_midCube hE hm hK.1 hM hβ hKd, sdiff_union_inter]
  refine Skein.StatedTangle.isSkeinTriple_of_box (ψ := χ ∘ Θ) (Q := χ '' midCube)
    (hball.comp_euclidean hΘ ?_) ?_ ⟨_, _, c', a', hP, ?_, hstrips Θ hΘo hΘu⟩ ?_ ?_ ?_ ?_ ?_
  · exact hΘm.image_subset.trans fun q hq i => (hq i).trans (by norm_num)
  · rw [image_comp]
    exact image_mono hΘm.image_subset
  · rw [eT, hset]
  · rw [eT, image_comp, hΘ0]
    exact ribbon_inter_midCube hE hm hK.1 hX h0 hKd
  · rw [eT, eTA, image_comp, hΘA]
    exact hsm hXA hδA
  · rw [eT, eTB, image_comp, hΘB]
    exact hsm hXB hδB
  · rw [eT, eTA]
    exact hends hδA
  · rw [eT, eTB]
    exact hends hδB

end Published3.Links.Tangles
