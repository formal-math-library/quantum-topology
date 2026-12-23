import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockPictures
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStage
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStereoChord

/-!
# The map onto the last waypoint

When the stereographic stage is carried to the stage of the last waypoint, the stereographic picture
followed by the final map of the isotopy takes the boundary of the simplex onto the sphere, the
charts of the graph of centres exactly to those of the last waypoint.

## Main results

* `Canon.CraneYetter.exists_waypointMap_of_carried`.
-/

open Set Filter Function
open scoped Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An eventuality near the axis of a tube holds for all short vectors across it, uniformly. -/
theorem exists_forall_of_eventually_nhdsSet_axis {P : E → Prop}
    (h : ∀ᶠ p in 𝓝ˢ (tubeAxis '' Icc 0 stageLength), P p) :
    ∃ r > 0, ∀ x ∈ Icc 0 stageLength, ∀ w : ℂ, ‖w‖ < r → P !₂[x, w.re, w.im] := by
  have hc : Continuous fun q : ℝ × ℂ => (!₂[q.1, q.2.re, q.2.im] : E) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have key : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ x ∈ Icc 0 stageLength, P !₂[x, w.re, w.im] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have ht : Tendsto (fun q : ℂ × ℝ => (!₂[q.2, q.1.re, q.1.im] : E)) (𝓝 ((0 : ℂ), x))
        (𝓝 (tubeAxis x)) :=
      (hc.comp (continuous_snd.prodMk continuous_fst)).tendsto' _ _ (by simp [tubeAxis])
    exact ht.eventually (eventually_nhdsSet_iff_forall.1 h _ ⟨x, hx, rfl⟩)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 key
  exact ⟨r, hr, fun x hx w hw => hr' (by simpa using hw) x hx⟩

/-- **The map onto the last waypoint** from an isotopy carrying the stereographic stage to it. -/
theorem exists_waypointMap_of_carried (B : AffineBasis (Fin 4) ℝ E) {S T : BlockStage}
    (hST : S.Carried T) {κ : ℝ} (hκ : 0 < κ) {σ ρ τ : ℝ → ℝ}
    (hσc : ContinuousOn σ (Icc 0 stageLength)) (hσm : StrictMonoOn σ (Icc 0 stageLength))
    (hρc : ContinuousOn ρ (Icc 0 stageLength)) (hρ : ∀ x ∈ Icc 0 stageLength, 0 < ρ x)
    (hτc : Continuous τ) (hτm : StrictMono τ)
    (hclose : ∀ x ∈ Icc (0 : ℝ) 1, σ x = 8 * κ * x / (1 + 10 * κ * x) ∧
      σ (stageLength - x) = 1 - 8 * κ * x / (1 + 10 * κ * x) ∧
      ρ x = 20 * κ / (1 + 10 * κ * x) ∧ ρ (stageLength - x) = 20 * κ / (1 + 10 * κ * x) ∧
      τ x = x ∧ τ (stageLength - x) = endLength - x)
    (hSnode : ∀ k, ∀ᶠ x in 𝓝 (0 : E), S.node k x =
      stereoMap B fun u => nodePoint (fingerFace true k) (κ • x) u - 1 / 5)
    (hStube : ∀ j, ∀ᶠ p in 𝓝ˢ (tubeAxis '' Icc 0 stageLength), S.tube j p =
      stereoMap B (chordDir (fingerFace true (arcEnd true j false).1)
        (fingerFace true (arcEnd true j true).1) (arcTriangle j)
        (σ (p 0), ρ (p 0) • tubeAcross p)))
    (hTnode : ∀ k, ∀ᶠ x in 𝓝 (0 : E), T.node k x = endNode k x)
    (hTtube : ∀ j, ∀ᶠ p in 𝓝ˢ (tubeAxis '' Icc 0 stageLength),
      T.tube j p = endTube j (τ (p 0), tubeAcross p)) :
    ∃ (Φ : (Fin 5 → ℝ) → SphereThree) (κ η : ℝ) (σ ρ : Fin 10 → ℝ → ℝ),
      0 < κ ∧ 0 < η ∧
      ContinuousOn Φ {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} ∧
      BijOn Φ {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} univ ∧
      (∀ k x, ‖x‖ < η →
        Φ (nodePoint (fingerFace true k) (κ • x)) = toSphereThree (endNode k x)) ∧
      (∀ j, ContinuousOn (σ j) (Icc 0 endLength) ∧ StrictMonoOn (σ j) (Icc 0 endLength) ∧
        σ j 0 = 0 ∧ σ j endLength = 1 ∧ ContinuousOn (ρ j) (Icc 0 endLength) ∧
        (∀ u ∈ Icc 0 endLength, 0 < ρ j u) ∧
        ∀ u ∈ Icc 0 η, σ j u = 8 * κ * u / (1 + 10 * κ * u) ∧
          σ j (endLength - u) = 1 - 8 * κ * u / (1 + 10 * κ * u) ∧
          ρ j u = 20 * κ / (1 + 10 * κ * u) ∧ ρ j (endLength - u) = 20 * κ / (1 + 10 * κ * u)) ∧
      ∀ j, ∀ u ∈ Icc 0 endLength, ∀ w : ℂ, ‖w‖ < η →
        Φ (tubePoint (fingerFace true (arcEnd true j false).1)
            (fingerFace true (arcEnd true j true).1) (arcTriangle j) (σ j u, ρ j u • w)) =
          toSphereThree (endTube j (u, w)) := by
  obtain ⟨ψ, -, -, -, hn, ht⟩ := hST
  let G : E ≃ₜ E :=
    { toFun := ψ.toFun 1
      invFun := ψ.invFun 1
      left_inv := ψ.left_inv 1
      right_inv := ψ.right_inv 1
      continuous_toFun := ψ.smooth.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := ψ.smooth_inv.continuous.comp (continuous_const.prodMk continuous_id) }
  obtain ⟨G', hG'⟩ := exists_sphereThree_extension G
  obtain ⟨hc, hbij⟩ := continuousOn_stereoSphere_and_bijOn (B := B)
  -- the parameter of a stage at a time of the last waypoint
  have hL : (0 : ℝ) ≤ stageLength := by norm_num [stageLength]
  obtain ⟨-, -, -, -, hτ0, hτL⟩ := hclose 0 (by norm_num)
  rw [sub_zero] at hτL
  rw [sub_zero] at hτL
  set inv : ℝ → ℝ := invFunOn τ (Icc 0 stageLength)
  have himg : τ '' Icc 0 stageLength = Icc 0 endLength := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hτ0 ▸ hτm.monotone hx.1, hτL ▸ hτm.monotone hx.2⟩
    · have := intermediate_value_Icc hL hτc.continuousOn
      rwa [hτ0, hτL] at this
  have hinv : ∀ u ∈ Icc 0 endLength, inv u ∈ Icc 0 stageLength ∧ τ (inv u) = u := fun u hu => by
    have hu' : u ∈ τ '' Icc 0 stageLength := himg ▸ hu
    exact ⟨invFunOn_mem hu', invFunOn_eq hu'⟩
  have hinvτ : ∀ x ∈ Icc 0 stageLength, inv (τ x) = x := fun x hx =>
    hτm.injective (hinv _ (himg ▸ mem_image_of_mem τ hx)).2
  have hinvm : StrictMonoOn inv (Icc 0 endLength) := fun u hu v hv huv =>
    hτm.lt_iff_lt.1 (by rwa [(hinv u hu).2, (hinv v hv).2])
  have hinvc : ContinuousOn inv (Icc 0 endLength) := by
    let e : Icc (0 : ℝ) stageLength ≃ Icc (0 : ℝ) endLength :=
      { toFun := fun x => ⟨τ x, himg ▸ mem_image_of_mem τ x.2⟩
        invFun := fun u => ⟨inv u, (hinv u u.2).1⟩
        left_inv := fun x => Subtype.ext (hinvτ x x.2)
        right_inv := fun u => Subtype.ext (hinv u u.2).2 }
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp
      (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e)
        ((hτc.comp continuous_subtype_val).subtype_mk _)))
  -- the radius
  have hnode : ∀ k, ∀ᶠ x in 𝓝 (0 : E),
      G' (stereoSphere B (nodePoint (fingerFace true k) (κ • x))) =
        toSphereThree (endNode k x) := fun k => by
    have hd : ∀ᶠ x in 𝓝 (0 : E), ‖κ • x‖ < 1 / 4 :=
      ((continuous_norm.comp (continuous_const_smul κ)).tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [hd, hSnode k, hTnode k, hn k] with x h1 h2 h3 h4
    rw [stereoSphere_nodePoint B (stereoDepth_nodePoint_pos _ h1), hG', ← h2]
    show toSphereThree (ψ.toFun 1 _) = _
    rw [h4, h3]
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hnode)
  have htube : ∀ j, ∃ r > 0, ∀ x ∈ Icc 0 stageLength, ∀ w : ℂ, ‖w‖ < r →
      G' (stereoSphere B (tubePoint (fingerFace true (arcEnd true j false).1)
        (fingerFace true (arcEnd true j true).1) (arcTriangle j) (σ x, ρ x • w))) =
        toSphereThree (endTube j (τ x, w)) := fun j => by
    obtain ⟨r, hr, hall⟩ := exists_forall_of_eventually_nhdsSet_axis
      ((hStube j).and ((hTtube j).and (ht j)))
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hρc).bddAbove
    refine ⟨min r (1 / (max C 0 + 1)), lt_min hr (by positivity), fun x hx w hw => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall x hx w (lt_of_lt_of_le hw (min_le_left _ _))
    have hρx : ρ x ≤ max C 0 + 1 := by
      linarith [hC (mem_image_of_mem ρ hx), le_max_left C 0]
    have hw1 : ‖ρ x • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hρ x hx).le]
      calc ρ x * ‖w‖ ≤ (max C 0 + 1) * (1 / (max C 0 + 1)) :=
            mul_le_mul hρx (le_of_lt (lt_of_lt_of_le hw (min_le_right _ _))) (norm_nonneg _)
              (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have hcomb : fingerFace true (arcEnd true j false).1 ≠ fingerFace true (arcEnd true j true).1 ∧
        Injective (arcTriangle j) := by clear * -; revert j; decide
    have ha := fun (e : Bool) (⟨i, hi⟩ : fingerFace true (arcEnd true j e).1 ∈
      range (arcTriangle j)) => fingerFace_arcEnd true j e i hi.symm
    simp only [tubeAcross, Matrix.cons_val, Complex.eta] at h1 h2
    rw [stereoSphere_tubePoint B hcomb.2
      (stereoDepth_chordDir_pos hcomb.1 (ha false) (ha true) hcomb.2 _ hw1), hG', ← h1]
    show toSphereThree (ψ.toFun 1 _) = _
    rw [h3, h2]
  choose r hr htube using htube
  set η := min (min r₀ 1) (Finset.univ.inf' Finset.univ_nonempty r) with hηdef
  have hη : 0 < η := lt_min (lt_min hr₀ one_pos) ((Finset.lt_inf'_iff _).2 fun j _ => hr j)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hend : ∀ u ∈ Icc 0 η, inv u = u ∧ inv (endLength - u) = stageLength - u := fun u hu => by
    have h := hclose u ⟨hu.1, hu.2.trans hη1⟩
    have hm : u ∈ Icc 0 stageLength :=
      ⟨hu.1, by simp only [stageLength]; linarith [hu.2, hη1]⟩
    have hm' : stageLength - u ∈ Icc 0 stageLength := ⟨by linarith [hm.2], by linarith [hm.1]⟩
    constructor
    · conv_lhs => rw [← h.2.2.2.2.1]
      exact hinvτ u hm
    · rw [← h.2.2.2.2.2]
      exact hinvτ _ hm'
  refine ⟨fun y => G' (stereoSphere B y), κ, η, fun _ => σ ∘ inv, fun _ => ρ ∘ inv, hκ, hη,
    G'.continuous.comp_continuousOn hc, G'.bijective.bijOn_univ.comp hbij, fun k x hx => ?_,
    fun j => ⟨hσc.comp hinvc fun u hu => (hinv u hu).1, ?_, ?_, ?_,
      hρc.comp hinvc fun u hu => (hinv u hu).1, fun u hu => hρ _ (hinv u hu).1,
      fun u hu => ?_⟩, fun j u hu w hw => ?_⟩
  · exact hr₀' (by simpa using lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))) k
  · exact fun u hu v hv huv => hσm (hinv u hu).1 (hinv v hv).1 (hinvm hu hv huv)
  · show σ (inv 0) = 0
    rw [(hend 0 ⟨le_rfl, hη.le⟩).1]
    simpa using (hclose 0 (by norm_num)).1
  · show σ (inv endLength) = 1
    have := (hend 0 ⟨le_rfl, hη.le⟩).2
    rw [sub_zero, sub_zero] at this
    rw [this]
    simpa using (hclose 0 (by norm_num)).2.1
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := hclose u ⟨hu.1, hu.2.trans hη1⟩
    simp only [comp_apply, (hend u hu).1, (hend u hu).2]
    exact ⟨h1, h2, h3, h4⟩
  · have := htube j (inv u) (hinv u hu).1 w
      (lt_of_lt_of_le hw ((min_le_right _ _).trans (Finset.inf'_le r (Finset.mem_univ j))))
    rwa [(hinv u hu).2] at this

end Canon.CraneYetter

end
