/-
Moving the root to a bubble at a point of the edge.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleExists
import Canon.Lemmas.Symplectic.GromovCompactness.Root.BubbleSeq
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Exists

/-!
# Recentring

At a point of the edge of a root limit the first bubble is taken as the new root, read from a
point of the edge that is none of its points, so that no energy is lost there.  The new root is
non-constant, or its points weigh at least two, and at least three if the old root had a second
point, which then sits at the old infinity.

## Main results

* `IsCurveSetting.mem_points_of_eventually_energy_le`: where energy concentrates there is a point.
* `IsCurveSetting.exists_recentre`: the new root.
-/

open Set Filter Metric Matrix MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- Smooth convergence gives convergence in the space of the embedding at each point. -/
theorem TendstoSmoothlyOn.tendsto_embedding_apply {S U : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    {w : ℝ × ℝ → X} (h : TendstoSmoothlyOn e S U v w) {x : ℝ × ℝ} (hx : x ∈ U ∩ S) :
    Tendsto (fun n => e (v n x)) atTop (𝓝 (e (w x))) := by
  have h1 := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
    ((h 0).tendsto_at hx)
  simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h1

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- An amount of at least `ħ` shows as half of it in every square, where energies are finite. -/
theorem HasMassAt.eventually_half_le {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {z : ℝ × ℝ} {m ħ : ℝ}
    (h : HasMassAt Ω e S v z m) (hħ : 0 < ħ) (hm : ħ ≤ m) {r : ℝ} (hr : 0 < r)
    (hfin : ∀ᶠ n in atTop, energyOn Ω e S (v n) (closedBall z r) ≠ ⊤) :
    ∀ᶠ n in atTop, ħ / 2 ≤ (energyOn Ω e S (v n) (closedBall z r)).toReal := by
  obtain ⟨δ, hδ, hball⟩ := h (ħ / 2) (half_pos hħ)
  filter_upwards [hball (min r δ) ⟨lt_min hr hδ, min_le_right _ _⟩, hfin] with n hn hf
  refine le_trans ?_ (ENNReal.toReal_mono hf
    (energyOn_mono (closedBall_subset_closedBall (min_le_left r δ))))
  linarith [(abs_le.1 hn).1]

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {κ : ℕ → ℕ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {C : ℝ} {w w' : ℝ × ℝ → X}
  {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- Where half a quantum stays in every square there is a point of the root limit. -/
theorem IsCurveSetting.mem_points_of_eventually_energy_le (h : IsCurveSetting L e Ω J)
    (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hroot : IsRootLimit L e Ω (J none) ħ F E₀ w w' B mass) (hħ : 0 < ħ) {x : ℝ × ℝ}
    (hbig : ∀ r > 0, ∀ᶠ n in atTop,
      ħ / 2 ≤ (energyOn Ω e halfPlane (halfReading (F n) 1) (closedBall x r)).toReal) : x ∈ B := by
  by_contra hx
  have hH : IsCurveSide halfPlane := Or.inr rfl
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (B.finite_toSet.isClosed.isOpen_compl.mem_nhds (show x ∈ (B : Set (ℝ × ℝ))ᶜ from hx))
  obtain ⟨r, hr, hrle, hrE⟩ := exists_small_setLIntegral_closedBall hr₀
    (show ∫⁻ y in halfPlane ∩ closedBall x r₀,
        ENNReal.ofReal (energyDensity Ω e halfPlane w y) ≠ ⊤ from
      energyOn_ne_top_of_isCompact hroot.holomorphic h.target.contMDiff h.continuous_form
        hH.isSideSet (isCompact_closedBall _ _) (subset_univ _))
    (ENNReal.ofReal_pos.2 (show 0 < ħ / 4 by linarith)).ne'
  have hsmall := (tendsto_energyOn h hH.isSideSet
    (fun n => hF.holomorphic n 1 preservesHalfSphere_one) hroot.holomorphic hroot.tendsto
    (isCompact_closedBall x r) (subset_univ _) ((closedBall_subset_closedBall hrle).trans hsub)
    (Eventually.of_forall fun _ => subset_univ _) measurableSet_closedBall
    Subset.rfl).eventually_lt_const
      ((ENNReal.toReal_le_of_le_ofReal (by linarith) hrE.le).trans_lt
        (show ħ / 4 < ħ / 2 by linarith))
  obtain ⟨n, hn1, hn2⟩ := ((hbig r hr).and hsmall).exists
  linarith

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Recentring at a point of the edge.** -/
theorem IsCurveSetting.exists_recentre (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ∈ Ioc 0 ħ₀, ∀ (κ : ℕ → ℕ) (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) (C : ℝ)
      (w w' : ℝ × ℝ → X) (B : Finset (ℝ × ℝ)) (mass : ℝ × ℝ → ℝ),
      IsDiscSequence L e Ω J κ F E₀ C → IsRootLimit L e Ω (J none) ħ F E₀ w w' B mass →
      ∀ z ∈ B, z.1 = 0 →
      ∃ (ψ : ℕ → ℕ) (A : ℕ → GL (Fin 2) ℂ) (w₂ w₂' : ℝ × ℝ → X) (B₂ : Finset (ℝ × ℝ))
        (mass₂ : ℝ × ℝ → ℝ), StrictMono ψ ∧ (∀ n, PreservesHalfSphere (A n)) ∧
        IsRootLimit L e Ω (J none) ħ (fun n x => F (ψ n) (A n • x)) (E₀ ∘ ψ) w₂ w₂' B₂ mass₂ ∧
        (energyOn Ω e halfPlane w₂ univ ≠ 0 ∨
          (2 ≤ nodeWeight B₂ ∧ (2 ≤ B.card → 3 ≤ nodeWeight B₂))) := by
  classical
  obtain ⟨ħ₁, hħ₁, hnode⟩ := h.exists_bubbleNode
  obtain ⟨ħ₂, hħ₂, hflip⟩ := h.exists_isRootLimit_edgeFlip
  refine ⟨min ħ₁ ħ₂, lt_min hħ₁ hħ₂, fun ħ hħ κ F E₀ C w w' B mass hF hroot z hz hz0 => ?_⟩
  have hH : IsCurveSide halfPlane := Or.inr rfl
  -- the bubble at the point
  obtain ⟨ρ, hseq⟩ := hroot.exists_isBubbleSeq hF hħ.1 hz
  obtain ⟨ψ, p, δ, u, B₁, mass₁, hψ, hnd⟩ := hnode ħ ⟨hħ.1, hħ.2.trans (min_le_left _ _)⟩ κ
    hF.index _ _ _ _ _ hseq (hroot.le_mass z hz)
  rw [nodeSide_of_eq_zero hz0] at hnd
  have hp : ∀ k, (p k).1 = 0 := fun k => by
    simpa [scalingCentres_halfPlane] using hnd.centre_mem k
  set c : ℕ → ℝ × ℝ := fun k => affineMap z 1 (p k) with hcdef
  set A₁ : ℕ → GL (Fin 2) ℂ := fun k => planeFrame (c k) (δ k) with hA₁def
  have hc0 : ∀ k, (c k).1 = 0 := fun k => by simp [c, affineMap, hz0, hp k]
  have hA₁ : ∀ k, PreservesHalfSphere (A₁ k) := fun k =>
    preservesHalfSphere_planeFrame (hc0 k) (hnd.scale_pos k)
  set F₁ : ℕ → OnePoint ℂ → X := fun k x => F (ψ k) (A₁ k • x) with hF₁def
  have hF₁ : IsDiscSequence L e Ω J (κ ∘ ψ) F₁ (E₀ ∘ ψ) C :=
    (hF.comp hψ.tendsto_atTop).comp_smul hA₁
  have hread₁ : (fun k => halfReading (F₁ k) 1) =
      fun k => (halfReading (F (ψ k)) 1 ∘ affineMap z 1) ∘ affineMap (p k) (δ k) := by
    funext k x
    simp only [hF₁def, halfReading_comp, mul_one, Function.comp_apply]
    simp [halfReading, A₁, c, planeFrame_smul_planePoint (hnd.scale_pos k).ne', affineMap,
      add_assoc]
  have hconv₁ : TendstoSmoothlyOn e halfPlane (B₁ : Set (ℝ × ℝ))ᶜ
      (fun k => halfReading (F₁ k) 1) u := hread₁ ▸ hnd.tendsto
  have hmass₁ : ∀ b ∈ B₁, HasMassAt Ω e halfPlane (fun k => halfReading (F₁ k) 1) b (mass₁ b) :=
    hread₁ ▸ hnd.hasMassAt
  -- read from a good point of the edge
  obtain ⟨t, ht⟩ := exists_edge_notMem B₁
  set τ : ℝ × ℝ := ((0 : ℝ), t) with hτdef
  obtain ⟨ψ₂, w₂, w₂', B₂, mass₂, hψ₂, hroot₂⟩ := hflip ħ (hħ.2.trans (min_le_right _ _)) _ F₁ _ C
    hF₁ B₁ u t hnd.holomorphic hconv₁ ht
  set G : ℕ → OnePoint ℂ → X := fun n x => F₁ (ψ₂ n) (edgeFlip t • x) with hGdef
  have hG : IsDiscSequence L e Ω J (κ ∘ ψ ∘ ψ₂) G (E₀ ∘ ψ ∘ ψ₂) C :=
    (hF₁.comp hψ₂.tendsto_atTop).comp_smul fun _ => preservesHalfSphere_edgeFlip t
  have hinv : ∀ n, halfReading (G n) invGL = halfReading (F₁ (ψ₂ n)) 1 ∘ affineMap τ 1 := fun n => by
    rw [← halfReading_mul_planeFrame _ _ one_ne_zero, one_mul]
    simp only [hGdef, halfReading_comp, edgeFlip, mul_assoc, invGL_mul_invGL, mul_one, τ]
  have hoff : ∀ n x, x ≠ 0 → halfReading (G n) invGL x = halfReading (G n) 1 (planeInv x) :=
    fun n x hx => by simpa using halfReading_mul_invGL_apply (G n) 1 hx
  -- the energy of the new readings through the inversion
  have henergy : ∀ n (A A' : Set (ℝ × ℝ)), MeasurableSet A → A' ⊆ planeInv '' (A \ {0}) →
      (energyOn Ω e halfPlane (halfReading (G n) invGL) A').toReal ≤
        (energyOn Ω e halfPlane (halfReading (G n) 1) A).toReal := fun n A A' hA hAA' => by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (hG.energy_ne_top n preservesHalfSphere_one)
      (energyOn_mono (subset_univ _))) ?_
    rw [energyOn_planeInv (w := halfReading (G n) 1) hH (hG.holomorphic n invGL
      preservesHalfSphere_invGL) h.target.contMDiff h.form_self
      (fun x hx => by rw [hoff n _ fun hx' => hx (planeInv_eq_zero.1 hx'), planeInv_planeInv])
      hA fun _ _ _ => mem_univ _]
    exact energyOn_mono hAA'
  -- the points of the bubble are points of the new root
  have hpoints : ∀ b ∈ B₁, planeInv (b - τ) ∈ B₂ := by
    intro b hb
    have hb0 : b - τ ≠ 0 := sub_ne_zero.2 fun hbt => ht (hbt ▸ hb)
    refine h.mem_points_of_eventually_energy_le hG hroot₂ hħ.1 fun r hr => ?_
    have hnhds : planeInv '' (closedBall (planeInv (b - τ)) r \ {0}) ∈ 𝓝 (b - τ) := by
      have hcont : ContinuousAt planeInv (b - τ) :=
        (contDiffOn_planeInv (n := 0)).continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hb0)
      filter_upwards [hcont (closedBall_mem_nhds _ hr),
        isOpen_compl_singleton.mem_nhds hb0] with y hy hy0
      exact ⟨planeInv y, ⟨hy, fun h0 => hy0 (planeInv_eq_zero.1 h0)⟩, planeInv_planeInv y⟩
    obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
    filter_upwards [hψ₂.tendsto_atTop.eventually ((hmass₁ b hb).eventually_half_le hħ.1
      (hnd.le_mass b hb) hs (Eventually.of_forall fun k => ne_top_of_le_ne_top
        (hF₁.energy_ne_top k preservesHalfSphere_one) (energyOn_mono (subset_univ _))))] with n hn
    refine le_trans ?_ (henergy n _ _ measurableSet_closedBall hsub)
    rw [hinv, energyOn_comp_affine one_pos isOpen_univ
      (fun ζ _ => affineMap_mem_halfPlane_iff rfl one_pos ζ) hH.isSideSet.uniqueDiffOn
      hH.isSideSet.uniqueDiffOn hH.isSideSet.isClosed.measurableSet measurableSet_closedBall
      (subset_univ _), affineMap_image_closedBall one_pos, one_mul,
      show affineMap τ 1 (b - τ) = b by simp [affineMap]]
    exact hn
  -- another point of the old root is at the new origin
  have horigin : ∀ z' ∈ B, z' ≠ z → (0 : ℝ × ℝ) ∈ B₂ := by
    intro z' hz' hne
    refine h.mem_points_of_eventually_energy_le hG hroot₂ hħ.1 fun r hr => ?_
    set q : ℕ → ℝ × ℝ := fun k => affineMap (c k) (δ k) τ with hqdef
    have hqz : Tendsto q atTop (𝓝 z) := by
      have hcont : Continuous fun a : (ℝ × ℝ) × ℝ => affineMap (affineMap z 1 a.1) a.2 τ := by
        simp only [affineMap]
        fun_prop
      simpa [q, c, affineMap, Function.comp_def] using
        (hcont.tendsto _).comp (hnd.tendsto_centre.prodMk_nhds hnd.tendsto_scale)
    set d := dist z' z / 3 with hddef
    have hd : 0 < d := div_pos (dist_pos.2 hne) (by norm_num)
    have hev : ∀ᶠ k in atTop, dist (q k) z < d ∧ δ k * r⁻¹ < d :=
      (Metric.tendsto_nhds.1 hqz d hd).and
        ((by simpa using hnd.tendsto_scale.mul_const r⁻¹ :
          Tendsto (fun k => δ k * r⁻¹) atTop (𝓝 0)).eventually_lt_const hd)
    have hσ : Tendsto (fun n => ψ (ψ₂ n)) atTop atTop := (hψ.comp hψ₂).tendsto_atTop
    filter_upwards [hψ₂.tendsto_atTop.eventually hev, hσ.eventually
      (hroot.eventually_half_quantum_le hF hħ.1 hz' hd)] with n ⟨hq1, hq2⟩ hn
    set T : Set (ℝ × ℝ) := {y | r⁻¹ ≤ ‖y‖}
    have hTsub : T ⊆ planeInv '' (closedBall 0 r \ {0}) := fun y hy => by
      have hy0 : y ≠ 0 := fun h0 => by
        simp only [T, h0, mem_setOf_eq, norm_zero] at hy
        linarith [inv_pos.2 hr]
      exact ⟨planeInv y, ⟨mem_closedBall_zero_iff.2 ((norm_planeInv_le y).trans
        (inv_le_of_inv_le₀ hr hy)), fun h0 => hy0 (planeInv_eq_zero.1 h0)⟩, planeInv_planeInv y⟩
    refine le_trans ?_ (henergy n _ _ measurableSet_closedBall hTsub)
    have hread : halfReading (G n) invGL =
        halfReading (F (ψ (ψ₂ n))) 1 ∘ affineMap (q (ψ₂ n)) (δ (ψ₂ n)) := by
      rw [hinv]
      funext x
      simp [halfReading, hF₁def, A₁, q, planeFrame_smul_planePoint (hnd.scale_pos _).ne',
        affineMap, smul_add, add_assoc]
    rw [hread, energyOn_comp_affine (hnd.scale_pos _) isOpen_univ
      (fun ζ _ => affineMap_mem_halfPlane_iff (by simp [q, affineMap, hc0, τ]) (hnd.scale_pos _) ζ)
      hH.isSideSet.uniqueDiffOn hH.isSideSet.uniqueDiffOn hH.isSideSet.isClosed.measurableSet
      (isClosed_le continuous_const continuous_norm).measurableSet (subset_univ _)]
    refine hn.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top
      (hF.energy_ne_top _ preservesHalfSphere_one) (energyOn_mono (subset_univ _)))
      (energyOn_mono fun y hy => ?_))
    have hδ := hnd.scale_pos (ψ₂ n)
    refine ⟨(δ (ψ₂ n))⁻¹ • (y - q (ψ₂ n)), ?_, by simp [affineMap, smul_inv_smul₀ hδ.ne']⟩
    show r⁻¹ ≤ ‖(δ (ψ₂ n))⁻¹ • (y - q (ψ₂ n))‖
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, le_inv_mul_iff₀ hδ, ← dist_eq_norm]
    have hy' : dist y z' ≤ d := hy
    linarith [dist_triangle4 z' y (q (ψ₂ n)) z, dist_comm z' y]
  -- weights
  set P : Finset (ℝ × ℝ) := B₁.image fun b => planeInv (b - τ)
  have hPsub : P ⊆ B₂ := Finset.image_subset_iff.2 hpoints
  have hPw : nodeWeight P = nodeWeight B₁ := by
    rw [nodeWeight, Finset.sum_image fun a _ b _ hab => sub_left_injective (injective_planeInv hab),
      nodeWeight]
    refine Finset.sum_congr rfl fun b hb => if_congr ?_ rfl rfl
    have hb0 : b - τ ≠ 0 := sub_ne_zero.2 fun hbt => ht (hbt ▸ hb)
    have hden : (b - τ).1 ^ 2 + (b - τ).2 ^ 2 ≠ 0 := fun h0 => by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      exact hb0 (Prod.ext (sq_eq_zero_iff.1 h1) (sq_eq_zero_iff.1 h2))
    rw [planeInv, div_eq_zero_iff, or_iff_left hden]
    simp [τ]
  refine ⟨ψ ∘ ψ₂, fun n => A₁ (ψ₂ n) * edgeFlip t, w₂, w₂', B₂, mass₂, hψ.comp hψ₂,
    fun n => (hA₁ _).mul (preservesHalfSphere_edgeFlip t), ?_, ?_⟩
  · simpa only [hGdef, hF₁def, Function.comp_def, ← mul_smul] using hroot₂
  by_cases hE : energyOn Ω e halfPlane w₂ univ = 0
  · refine Or.inr ?_
    have hE₁ : energyOn Ω e halfPlane u univ = 0 := by
      set u' : ℝ × ℝ → X := u ∘ affineMap τ 1
      have hu' : IsHolomorphicOn L (J none) halfPlane univ u' :=
        hnd.holomorphic.comp_affine one_ne_zero isOpen_univ (mapsTo_univ _ _)
          fun ζ _ => affineMap_mem_halfPlane_iff rfl one_pos ζ
      have heq : EqOn w₂ (u' ∘ planeInv) (halfPlane \ ↑(insert (0 : ℝ × ℝ) (B₂ ∪ P))) := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_union, Set.mem_sdiff, mem_insert_iff, mem_union,
          not_or] at hx
        obtain ⟨hxS, hx0, hxB₂, hxP⟩ := hx
        refine h.target.isClosedEmbedding.injective (tendsto_nhds_unique
          (hroot₂.tendsto.tendsto_embedding_apply ⟨hxB₂, hxS⟩) ?_)
        have hT : affineMap τ 1 (planeInv x) ∈ ((B₁ : Set (ℝ × ℝ))ᶜ ∩ halfPlane) :=
          ⟨fun hT => hxP (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hT, by simp [affineMap]⟩)),
            (affineMap_mem_halfPlane_iff rfl one_pos _).2 ((planeInv_mem_iff hH x).2 hxS)⟩
        refine ((hconv₁.tendsto_embedding_apply hT).comp hψ₂.tendsto_atTop).congr fun n => ?_
        simp only [Function.comp_apply, hGdef, halfReading_comp, mul_one]
        exact congrArg e (halfReading_edgeFlip_apply (F₁ (ψ₂ n)) t hx0).symm
      rw [energyOn_congr_compl hH.isSideSet.isClosed.measurableSet MeasurableSet.univ heq,
        energyOn_planeInv (w := u' ∘ planeInv) hH hu' h.target.contMDiff h.form_self
          (fun _ _ => rfl) MeasurableSet.univ (fun _ _ _ => mem_univ _),
        show planeInv '' ((univ : Set (ℝ × ℝ)) \ {0}) = univ \ {0} by
          ext y
          exact ⟨fun ⟨x, hx, hxy⟩ => ⟨mem_univ y, fun hy => hx.2 (planeInv_eq_zero.1 (hxy.trans hy))⟩,
            fun hy => ⟨planeInv y, ⟨mem_univ _, fun h0 => hy.2 (planeInv_eq_zero.1 h0)⟩,
              planeInv_planeInv y⟩⟩,
        energyOn_sdiff_singleton, energyOn_comp_affine one_pos isOpen_univ
          (fun ζ _ => affineMap_mem_halfPlane_iff rfl one_pos ζ) hH.isSideSet.uniqueDiffOn
          hH.isSideSet.uniqueDiffOn hH.isSideSet.isClosed.measurableSet MeasurableSet.univ
          Subset.rfl, image_univ,
        show range (affineMap τ 1) = univ by
          rw [← coe_affineHomeomorph (c := τ) one_ne_zero]
          exact (affineHomeomorph τ one_ne_zero).surjective.range_eq] at hE
      exact hE
    have h2 : 2 ≤ nodeWeight B₁ := by
      rcases hnd.stable with hs | hs | ⟨b, hb, hb'⟩
      · exact absurd hE₁ hs
      · exact hs.trans (card_le_nodeWeight B₁)
      · rw [scalingCentres_halfPlane] at hb'
        refine le_trans ?_ (Finset.single_le_sum (f := fun y : ℝ × ℝ => if y.1 = 0 then 1 else 2)
          (fun y _ => Nat.zero_le _) hb)
        rw [if_neg (show ¬b.1 = 0 from hb')]
    refine ⟨h2.trans (hPw ▸ nodeWeight_mono hPsub), fun hcard => ?_⟩
    obtain ⟨z', hz', hne⟩ := Finset.exists_mem_ne hcard z
    have h0P : (0 : ℝ × ℝ) ∉ P := fun h0 => by
      obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 h0
      exact ht (by rw [← sub_eq_zero.1 (planeInv_eq_zero.1 hb')] at *; exact hb)
    have hins : insert (0 : ℝ × ℝ) P ⊆ B₂ :=
      Finset.insert_subset (horigin z' hz' hne) hPsub
    refine le_trans ?_ (nodeWeight_mono hins)
    rw [nodeWeight, Finset.sum_insert h0P, ← nodeWeight, hPw, if_pos (show (0 : ℝ × ℝ).1 = 0 from rfl)]
    omega
  · exact Or.inl hE

end Symplectic.GromovCompactness
