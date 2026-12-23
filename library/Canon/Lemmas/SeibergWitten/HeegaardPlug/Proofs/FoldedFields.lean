/-
Fields of a plug for longer and longer orbits.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Box
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MoveBox
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.AreaPrimitive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.CoordinateFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.EllipsoidSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsPlug
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsThinning
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedVariant

/-!
# Fields of a plug for longer and longer orbits

The plug of a Heegaard diagram is put into ellipsoids with longer and longer orbits. The exact
fields on them are joined by paths along which the one-form grows less than the length of the long
orbit.

## Main result

* `SeibergWitten.HeegaardPlug.exists_plugFields`
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Module Set Topology
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {c : OpenPartialHomeomorph S ℂ}

/-- **Fields of the plug for longer and longer orbits**, and growing paths between them. -/
theorem exists_plugFields [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {H₁ H₂ : Set M} {a b : Fin (g + 1 - 1) → Circle → S} {z : S} {ι : S → M}
    (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι)
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => ι ∘ a i) (fun i => ι ∘ b i) {ι z})
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : c.symm 0 = z)
    (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) :
    ∃ (κ : ℝ) (T : ℕ → ℝ) (thin : ℕ → ℕ → Set (S × ℝ))
      (A : ∀ k n, PlugField o ι a b c (thin k n) (T k) (T k / 2 - 2)),
      κ < 1 ∧ (∀ k, 6 < T k ∧ Irrational (T k)) ∧ Tendsto T atTop atTop ∧
      (∀ k, 0 ≤ κ * Real.log (T (k + 1) / T k)) ∧
      Tendsto (fun k => T (k + 1) / T k) atTop (𝓝 1) ∧ (∀ k, IsThinning (A k)) ∧
      (∀ k n, (A k n).HasTime ∧ (A k n).HasClasses H₁ H₂) ∧
      (∀ k n t, (A k n).density ((A k n).short (t, 0)) = 1) ∧
      (∀ k, ∀ᶠ n in atTop,
        (A k n).IsVariant (A k n).handles (A k n).toExactField (T k / 2 - 2) 0) ∧
      (∃ l : S → ℝ, ∀ k n, ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b,
        (A k n).lineLength p = l p) ∧ ∀ k n n', ∃ F m,
        IsGrowing F m ∧ F 0 = (A k n).toExactField ∧ F 1 = (A (k + 1) n').toExactField ∧
          ∫ s in 0..1, m s = κ * Real.log (T (k + 1) / T k) := by
  have : CompactSpace S := (hD.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hD.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hD.complexStructure.range_eq)).symm)).compactSpace
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have ha (i) : Continuous (a i) := hD.complexStructure.isEmbedding.isInducing.continuous_iff.2
    (hD.lower_isSmoothEmbedding i).isEmbedding.continuous
  have hb (i) : Continuous (b i) := hD.complexStructure.isEmbedding.isInducing.continuous_iff.2
    (hD.upper_isSmoothEmbedding i).isEmbedding.continuous
  obtain ⟨o', κ, T, E, H, hκ, hT, hlim, hquot, hE, hH, hgrow⟩ := exists_ellipsoids
  obtain ⟨μ, hμ⟩ := exists_isAreaPrimitive hD hA hc hz hct hca hcb
  obtain ⟨β₁, hβ₁⟩ := (E 0).exists_isBox (hT 0).1.1 (s := 1 / 16) (by norm_num)
  have hX : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨Diffeomorph.refl _ _ _⟩
  have hβ₁s := hβ₁.cylinder_subset (by norm_num) (by norm_num)
  obtain ⟨P₁, K, w, hP₁, hK, hw⟩ := exists_plug hD hc hct hca hcb hμ hX hβ₁.isSmoothChart hβ₁s
  obtain ⟨C, hC⟩ := P₁.exists_abs_form_le hβ₁s
  obtain ⟨s, ⟨hs, hss⟩, hsC⟩ : ∃ s ∈ Ioo (0 : ℝ) (1 / 16), s ^ 2 / (4 * π) * C < 1 := by
    have h1 : Tendsto (fun s : ℝ => s ^ 2 / (4 * π) * C) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun s : ℝ => s ^ 2 / (4 * π) * C := by fun_prop
      exact (h2.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h2 : Ioo (0 : ℝ) (1 / 16) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
    exact ((Filter.eventually_of_mem h2 fun _ h => h).and (h1.eventually_lt_const one_pos)).exists
  have hs1 : s < 1 / 8 := by linarith
  choose β hβ using fun k => (E k).exists_isBox (hT k).1.1 hs
  have hβs (k) := (hβ k).cylinder_subset hs hs1
  obtain ⟨P₀, hstrip₀, -, -, htime₀, hform₀, hcore₀⟩ := P₁.exists_box hX hβ₁.isSmoothChart hβ₁s
    (hβ 0).isSmoothChart (hβs 0)
  rw [← hform₀, ← htime₀, ← hcore₀] at hC
  have hbox (k : ℕ) {q : ℂ × ℝ} (hq : q ∈ (β 0).source) : β k q = H k (β 0 q) := by
    have h1 : q ∈ (β k).source := by rwa [(hβ k).source_eq, ← (hβ 0).source_eq]
    rw [(hβ k).apply q h1, (hβ 0).apply q hq, hH]
    rw [(hβ 0).source_eq] at hq
    refine ⟨?_, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have h2 := mem_ball_zero_iff.1 hq.1
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hs.le]
    linarith
  have hmove (k : ℕ) : ∀ᶠ q in 𝓝ˢ (cylinder 1 0 3), (H k).symm (β k q) = β 0 q := by
    filter_upwards [(β 0).open_source.mem_nhdsSet.2 (hβs 0)] with q hq
    rw [hbox k hq, (H k).symm_apply_apply]
  choose P houter hstrip hlower hupper htime hform hcore using fun k => P₀.exists_move (hmove k)
  have hdisj {a : Fin (g + 1 - 1) → Circle → S} (i j) (h : Disjoint (range (ι ∘ a i))
      (range (ι ∘ a j))) : Disjoint (range (a i)) (range (a j)) := by
    rw [range_comp, range_comp] at h
    exact h.of_image
  obtain ⟨e, he, hecoord⟩ := P₀.exists_isCoordinateFrame hca hcb
    (hD.isPointed.lower_disjoint.mono hdisj) (hD.isPointed.upper_disjoint.mono hdisj)
  have hex (k : ℕ) := exists_isThinning (hT k).1.1 hs hs1 (hβ k) (P k) hc hct hca hcb ha hb hμ he
    (fun i => by rw [hlower k]; exact (hecoord i).1)
    (fun i => by rw [hupper k]; exact (hecoord i).2) (C := C)
    (by rw [hform k, htime k, hcore k]; exact hC) hsC
  choose thin R A hA hAR using hex
  have hu : 0 < s ^ 2 / (4 * π) := by positivity
  have hP (k) : (P k).IsOver K := by
    refine ⟨(htime k).trans (htime₀.trans hP₁.time_eq), ?_, ?_, ?_, ?_⟩
    · rw [hstrip k, hstrip₀]
      exact hP₁.strip_lower
    · rw [hstrip k, hstrip₀]
      exact hP₁.strip_upper
    · rw [hcore k, hcore₀]
      exact hP₁.time_mem
    · rw [hcore k, hcore₀]
      exact hP₁.line_notMem
  have hAe (k n) : (A k n).toExactField = (R k n).toExactField := (hAR k n).1
  have hformA (k n) (x : M) (hx : x ∈ core (β 0) P₀.outer) (v : EuclideanSpace ℝ (Fin 3)) :
      (A k n).form x (fun _ => v) = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P₀.time x v) +
        s ^ 2 / (4 * π) * P₀.form x (fun _ => v) := by
    rw [hAe, (R k n).form_core x (by rwa [hcore]), htime, hform]
  refine ⟨κ, T, thin, A, hκ, fun k => (hT k).1, hlim, fun k => (hT k).2, hquot, hA, fun k n => ?_,
    fun k n t => ((hAR k n).2.2.2.2.1 t).trans (hE k t), fun k => ?_,
    ⟨(A 0 0).lineLength, fun k n p hp => ?_⟩, fun k n n' => ?_⟩
  · refine ⟨(hAR k n).2.2.2.2.2.2.2, ?_⟩
    exact (R k n).hasClasses hu hX (hβ k).isSmoothChart (hβs k) hct hca hcb (hP k) hK hw
      hD.complexStructure.isHeegaardSplitting.union_eq_univ hD.complexStructure.range_eq
      hD.complexStructure.isEmbedding.injective
      (fun i => (hD.lower_isSmoothEmbedding i).isEmbedding.continuous)
      (fun i => (hD.upper_isSmoothEmbedding i).isEmbedding.continuous) (hAR k n).1 (hAR k n).2.2.1
      (hAR k n).2.2.2.1
  · exact Realisation.eventually_isVariant (hT k).1.1 hs hs1 (hβ k) hc hct hca hcb
      (hD.isPointed.lower_disjoint.mono hdisj) (hD.isPointed.upper_disjoint.mono hdisj) hμ (C := C)
      (by rw [hform k, htime k, hcore k]; exact hC) hsC (R k) (hA k) (hAe k)
      (fun n => (hAR k n).2.2.1) (fun n => (hAR k n).2.2.2.2.2.1) (fun n => (hAR k n).2.2.2.2.2.2.1)
      (by simp [(hAR k 0).2.2.2.2.1, hE])
  · refine intervalIntegral.integral_congr_Ioo_of_le one_le_two fun t ht => ?_
    have hq : (p, t) ∈ P₀.strip.source := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      rw [P₀.strip_source]
      exact ⟨fun h => disjoint_left.1 (hca i) hi
        (image_mono (closedBall_subset_closedBall one_le_two) h),
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => (h.not_gt ht.1).elim,
        fun h => (h.not_gt ht.2).elim⟩
    have h1 (k n) : (A k n).page =ᶠ[𝓝 (p, t)] P₀.strip := by
      filter_upwards [P₀.strip.open_source.mem_nhds hq,
        continuousAt_snd (Ioo_mem_nhds ht.1 ht.2)] with q h2 h3
      rw [← hstrip k] at h2 ⊢
      exact (hAR k n).2.2.1 q h2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have h2 (k n) := (congrArg (· fun _ => ((0 : ℂ), (1 : ℝ))) (pullback_congr
      (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (h1 k n) (A k n).form)).trans
        (hformA k n _ (interior_subset (P₀.strip_target (P₀.strip.map_source hq))) _)
    exact (h2 k n).trans (h2 0 0).symm
  have hzero (k n) (x : M) (hx : (A k n).field x = 0) :
      x ∈ range (P₀.lower · 0) ∪ range (P₀.upper · 0) := by
    rw [hAe] at hx
    obtain ⟨i, h | h⟩ := (R k n).eq_of_field_eq_zero hu (hβs k) hx
    · exact .inl ⟨i, by rw [h, (R k n).lower_zero, hlower]⟩
    · exact .inr ⟨i, by rw [h, (R k n).upper_zero, hupper]⟩
  have heq (x : M) (hx : x ∈ interior (core (β 0) P₀.outer)) :
      ∀ᶠ y in 𝓝 x, (A (k + 1) n').form y = (A k n).form y := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    have h1 : (![v] : Fin 1 → TangentSpace (𝓡 3) y) = fun _ => v := by
      funext i
      fin_cases i
      rfl
    rw [h1]
    exact (hformA _ _ y hy v).trans (hformA _ _ y hy v).symm
  have hdens (k n) (x : M) (hx : (A k n).field x ≠ 0) : 0 < (A k n).density x := by
    rw [hAe] at hx ⊢
    refine (R k n).density_pos hu (by rw [hform, htime, hcore]; exact hC) hsC (fun i h => hx ?_)
      fun i h => hx ?_
    · rw [h, ((R k n).isFlatZero_lower i).field_zero]
    · rw [h, ((R k n).isFlatZero_upper i).field_zero]
  refine exists_isGrowing ?_ ?_ (fun x hx => heq x ?_) fun x hx => ?_
  · refine ExactField.hasMildZeros_of_isFlatZero (J := Fin (g + 1 - 1) ⊕ Fin (g + 1 - 1))
      (σ := Sum.elim 1 (-1)) (f := Sum.elim (A k n).lower (A k n).upper) ?_ ?_ (A k n).scale_pos
      (fun x hx => ?_) fun x hx => hdens k n x fun h => ?_
    · rintro (i | i)
      exacts [(A k n).isFlatZero_lower i, (A k n).isFlatZero_upper i]
    · rintro (i | i) <;> simp
    · obtain ⟨i, h | h⟩ := (A k n).eq_of_field_eq_zero x hx
      exacts [⟨.inl i, h⟩, ⟨.inr i, h⟩]
    · obtain ⟨i, h | h⟩ := (A k n).eq_of_field_eq_zero x h
      exacts [hx (.inl i) h, hx (.inr i) h]
  · have h1 (k n) : JoinedFrames (range (P₀.lower · 0) ∪ range (P₀.upper · 0)) e (A k n).frame := by
      have h := (hAR k n).2.1
      rw [hlower, hupper] at h
      rwa [hAe]
    exact ((h1 k n).symm.trans (h1 (k + 1) n')).mono fun x hx => hzero k n x hx
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hzero k n x hx
    · exact interior_maximal (P₀.lower_target i) (P₀.lower i).open_target
        ((P₀.lower i).map_source (P₀.lower_source i))
    · exact interior_maximal (P₀.upper_target i) (P₀.upper i).open_target
        ((P₀.upper i).map_source (P₀.upper_source i))
  · by_cases hxc : x ∈ interior (core (β 0) P₀.outer)
    · exact ((A k n).isGrowthAt_self (hdens k n x hx).ne' (hT k).2).congr
        (Eventually.of_forall fun _ => rfl) (heq x hxc)
    · obtain ⟨x', hx', -, rfl⟩ := P₀.exists_of_notMem_interior_core (hβs 0) hxc
      rw [← isGrowthAt_pullback_iff (P₀.isSmoothChart_outer.isLocalDiffeomorphAt hx')
        (A k n).isSmoothForm (A (k + 1) n').isSmoothForm]
      have h1 (k n) : ∀ᶠ y in 𝓝 x', pullback (𝓡 3) (𝓡 3) P₀.outer (A k n).form y =
          pullback (𝓡 3) (𝓡 3) (H k) (E k).form y := by
        filter_upwards [P₀.outer.open_source.mem_nhds hx'] with y hy
        have h2 : (P k).outer ∘ H k = P₀.outer := by
          rw [houter]
          exact funext fun z => congrArg P₀.outer ((H k).symm_apply_apply z)
        have h3 : H k y ∈ (P k).outer.source := by
          rw [houter]
          change (H k).symm (H k y) ∈ P₀.outer.source
          rwa [(H k).symm_apply_apply]
        rw [hAe, ← h2, ← pullback_pullback_apply ((H k).mdifferentiable (by simp) y)
          ((P k).isSmoothChart_outer.mdifferentiable.mdifferentiableAt h3)]
        exact congrArg (ContinuousAlternatingMap.compContinuousLinearMap · _)
          ((R k n).pullback_outer hs hs1 (hβ k) h3)
      exact (hgrow k x').congr (h1 k n) (h1 (k + 1) n')

end SeibergWitten.HeegaardPlug
