/-
Coordinates near a stratum as functions of the blown-up configuration.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.FromCloseUps
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Embedding

/-!
# Coordinates from blown-up configurations

Let a closed three-manifold lie in a Euclidean space.  Every limit of blown-up configurations is a
point of a stratum of the compactification of Axelrod and Singer, and near it positions, screens and
scales are smooth functions of the blown-up configuration.

## Main results

* `QuantisationTheory.BVBFV.exists_closeUp_blowup`: the points of a cluster seen from near.
* `QuantisationTheory.BVBFV.exists_coordinates_blowup`
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV _root_.Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ} {N : Type} [TopologicalSpace N]

section CloseUp

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [CompactSpace N]
  [T2Space N] {ε : N → EuclideanSpace ℝ (Fin D)}

/-- **The points of a cluster seen from near**: in a chart their differences are the scale of the
cluster times smooth functions of the blown-up configuration, which do not all vanish at the
limit. -/
theorem exists_closeUp_blowup (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}))
    {S : Finset (Fin m)} (hS : 1 < S.card) {c : N} (hc : ∀ i ∈ S, ε c = z₀.1 i) {l : Fin m}
    (hl : l ∈ S) :
    ∃ (O : Set (BlowupSpace D m)) (W : BlowupSpace D m → Fin m → EuclideanSpace ℝ (Fin n)),
      IsOpen O ∧ z₀ ∈ O ∧ ContDiff ℝ ∞ W ∧ (∃ j ∈ S, W z₀ j ≠ 0) ∧
        ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ O → ∀ j ∈ S,
          extChartAt (𝓡 n) c (y j) =
            extChartAt (𝓡 n) c (y l) + clusterScale (ε ∘ y) S • W (blowupMap (ε ∘ y)) j := by
  obtain ⟨P, O, V, HP, Hg, hO, hcO, hP, -, -, hHP, hHg, hPε, hPV, hP1, hg1, hP2, hg2⟩ :=
    exists_localData h₁ h₂ h₃ c
  let W : BlowupSpace D m → Fin m → EuclideanSpace ℝ (Fin n) := fun z j =>
    HP (z.1 l, clusterPairing z.1 (z.2 S) S, z.2 S j - z.2 S l)
  have hW : ContDiff ℝ ∞ W := contDiff_pi.2 fun j => hHP.comp
    ((show ContDiff ℝ ∞ fun z : BlowupSpace D m => z.1 l by fun_prop).prodMk
      ((contDiff_clusterPairing contDiff_fst (by fun_prop) S).prodMk (by fun_prop)))
  have hO' : IsOpen (⋂ i ∈ S, (fun z : BlowupSpace D m => z.1 i) ⁻¹' O) :=
    isOpen_biInter_finset fun i _ => hO.preimage (by fun_prop)
  have hz : z₀ ∈ ⋂ i ∈ S, (fun z : BlowupSpace D m => z.1 i) ⁻¹' O := mem_iInter₂.2 fun i hi => by
    rw [mem_preimage, ← hc i hi]
    exact hcO
  have key : ∀ y : Fin m → N, Injective y →
      blowupMap (ε ∘ y) ∈ ⋂ i ∈ S, (fun z : BlowupSpace D m => z.1 i) ⁻¹' O → ∀ j ∈ S,
        extChartAt (𝓡 n) c (y j) =
          extChartAt (𝓡 n) c (y l) + clusterScale (ε ∘ y) S • W (blowupMap (ε ∘ y)) j := by
    intro y hy hyO j hj
    have hx : Injective (ε ∘ y) := h₂.injective.comp hy
    have hl' : ε (y l) ∈ O := mem_iInter₂.1 hyO l hl
    have hj' : ε (y j) ∈ O := mem_iInter₂.1 hyO j hj
    have hsplit : ε (y l) + clusterScale (ε ∘ y) S • _ = ε (y j) :=
      add_smul_sub_blowupMap_snd hx hS hl hj
    have hd := hP1 (ε (y l)) (clusterScale (ε ∘ y) S) _ hl' (by rw [hsplit]; exact hj')
    rw [hsplit, (hPε _ hj').2, (hPε _ hl').2] at hd
    simp only [W, clusterPairing_blowupMap hx hS]
    exact hd
  refine ⟨_, W, hO', hz, hW, ?_, key⟩
  by_contra! h0
  have hlim : IsBlowupLimit z₀ := isBlowupLimit_of_mem_closure (closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ε ∘ y, h₂.injective.comp hy, rfl⟩) hz₀)
  have hconst : ∀ j ∈ S, z₀.2 S j = z₀.2 S l := by
    intro j hj
    have hlO : z₀.1 l ∈ O := mem_iInter₂.1 hz l hl
    have h : z₀.2 S j - z₀.2 S l = Hg (P (z₀.1 l), clusterPairing z₀.1 (z₀.2 S) S, W z₀ j) := by
      refine eq_of_mem_closure_image (b := fun y => blowupMap (ε ∘ y)) hz₀ hO' hz
        (F := fun z => z.2 S j - z.2 S l)
        (G := fun z => Hg (P (z.1 l), clusterPairing z.1 (z.2 S) S, W z j))
        (Continuous.continuousOn (by fun_prop)) ?_ fun y hy hyO => ?_
      · exact hHg.continuous.comp_continuousOn ((hP.continuousOn.comp
          (show Continuous fun z : BlowupSpace D m => z.1 l by fun_prop).continuousOn
            fun z hz => mem_iInter₂.1 hz l hl).prodMk
          ((contDiff_clusterPairing contDiff_fst (by fun_prop) S).continuous.prodMk
            (contDiff_pi.1 hW j).continuous).continuousOn)
      · have hx : Injective (ε ∘ y) := h₂.injective.comp hy
        have hl' : ε (y l) ∈ O := mem_iInter₂.1 hyO l hl
        have hj' : ε (y j) ∈ O := mem_iInter₂.1 hyO j hj
        have hsplit : ε (y l) + clusterScale (ε ∘ y) S • _ = ε (y j) :=
          add_smul_sub_blowupMap_snd hx hS hl hj
        have hk := key y hy hyO j hj
        have hg := hg1 (extChartAt (𝓡 n) c (y l)) (clusterScale (ε ∘ y) S)
          (W (blowupMap (ε ∘ y)) j) ((hPε _ hl').2 ▸ hPV hl') (hk ▸ (hPε _ hj').2 ▸ hPV hj')
        rw [← hk] at hg
        simp only [chartImmersion, comp_apply, (extChartAt (𝓡 n) c).left_inv (hPε _ hl').1,
          (extChartAt (𝓡 n) c).left_inv (hPε _ hj').1] at hg
        refine smul_right_injective _ (clusterScale_pos hS hx).ne' (add_left_cancel
          (a := ε (y l)) ?_)
        refine hsplit.trans (hg.trans ?_)
        simp only [clusterPairing_blowupMap hx hS]
        exact congrArg (fun v => ε (y l) + clusterScale (ε ∘ y) S • Hg (v, clusterScale (ε ∘ y) S,
          W (blowupMap (ε ∘ y)) j)) (hPε _ hl').2.symm
    rw [h0 j hj] at h
    rw [← sub_eq_zero, h]
    by_cases ht : clusterPairing z₀.1 (z₀.2 S) S = 0
    · rw [ht, hg2 _ _ (hPV hlO), map_zero]
    · have h1 := hg1 (P (z₀.1 l)) (clusterPairing z₀.1 (z₀.2 S) S) 0 (hPV hlO)
        (by simpa using hPV hlO)
      rw [smul_zero, add_zero, left_eq_add] at h1
      exact (smul_eq_zero.1 h1).resolve_left ht
  obtain ⟨i, hi, j, hj, hij⟩ := hlim.exists_ne hS
  exact hij ((hconst i hi).trans (hconst j hj).symm)

end CloseUp

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
  [T2Space N] {ε : N → EuclideanSpace ℝ (Fin D)}

/-- **Every limit of blown-up configurations is a point of a stratum**, and near it positions,
screens and scales are smooth functions of the blown-up configuration. -/
theorem exists_coordinates_blowup (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y})) :
    ∃ (𝒮 : Finset (Finset (Fin m))) (x : Fin m → N) (u : ↥𝒮 → Fin m → EuclideanSpace ℝ (Fin 3))
      (h : IsStratumPoint 𝒮 x u) (O : Set (BlowupSpace D m))
      (Q : BlowupSpace D m → StratumParameters 𝒮), IsOpen O ∧ z₀ ∈ O ∧ ContDiffOn ℝ ∞ Q O ∧
        Q z₀ = (fun i => extChartAt (𝓡 3) (x i) (x i), u, 0) ∧
          ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ O →
            h.screenFamily.IsCoordinates (Q (blowupMap (ε ∘ y))) ∧
              (∀ i, y i ∈ (extChartAt (𝓡 3) (x i)).source ∧
                placement (Q (blowupMap (ε ∘ y))) i = extChartAt (𝓡 3) (x i) (y i)) ∧
                  ∀ S, 0 < (Q (blowupMap (ε ∘ y))).2.2 S := by
  -- configurations that tend to the limit
  obtain ⟨b, hb, hbz⟩ := mem_closure_iff_seq_limit.1 hz₀
  choose y hy hyb using hb
  obtain rfl : (fun k => blowupMap (ε ∘ y k)) = b := funext hyb
  let 𝓕 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hz𝓕 : Tendsto (fun k => blowupMap (ε ∘ y k)) 𝓕 (𝓝 z₀) := hbz.mono_left (Ultrafilter.of_le _)
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝓕.map y) (by simp)
  have hyx : Tendsto y 𝓕 (𝓝 x) := hx
  have hεx : ∀ i, ε (x i) = z₀.1 i := fun i => tendsto_nhds_unique
    ((h₁.continuous.tendsto _).comp ((continuous_apply i).tendsto _ |>.comp hyx))
      (((continuous_apply i).comp continuous_fst).tendsto _ |>.comp hz𝓕)
  have hyi : ∀ i, Tendsto (fun k => y k i) 𝓕 (𝓝 (x i)) := fun i =>
    ((continuous_apply i).tendsto x).comp hyx
  -- their coordinates near a stratum
  let v : ℕ → Fin m → EuclideanSpace ℝ (Fin 3) := fun k i => extChartAt (𝓡 3) (x i) (y k i)
  have hv : Tendsto v 𝓕 (𝓝 fun i => extChartAt (𝓡 3) (x i) (x i)) := tendsto_pi_nhds.2 fun i =>
    (continuousAt_extChartAt (x i)).tendsto.comp (hyi i)
  have hsrc : ∀ i, ∀ᶠ k in 𝓕, y k i ∈ (extChartAt (𝓡 3) (x i)).source := fun i =>
    (hyi i).eventually (extChartAt_source_mem_nhds (x i))
  obtain ⟨u, h, Q₀, hQ₀, hQ₀v⟩ := exists_tendsto_coordinates (𝓕 := 𝓕) (x := x) (y := v)
    (fun i j hij hxij => by
      filter_upwards [hsrc i, hsrc j] with k hi hj e
      have e' : extChartAt (𝓡 3) (x i) (y k i) = extChartAt (𝓡 3) (x j) (y k j) := e
      rw [hxij] at hi e'
      exact hij (hy k ((extChartAt (𝓡 3) (x j)).injOn hi hj e'))) hv fun i j hij => by rw [hij]
  let F := h.screenFamily
  choose l hl using fun S : ↥(clusters 𝓕 x v) => (Finset.card_pos.1
    (two_pos.trans_le (h.two_le_card S.1 S.2)) : S.1.Nonempty)
  have hxS : ∀ (S : ↥(clusters 𝓕 x v)), ∀ i ∈ S.1, x i = x (l S) := fun S i hi =>
    (h.eq_iff i (l S)).2 (Or.inr ⟨S.1, S.2, hi, hl S⟩)
  choose O W hO hzO hW hW0 hWy using fun S : ↥(clusters 𝓕 x v) =>
    exists_closeUp_blowup h₁ h₂ h₃ hz₀ (h.two_le_card S.1 S.2) (c := x (l S))
      (fun i hi => by rw [← hxS S i hi, hεx i]) (hl S)
  -- the points of a set in their charts
  have hWx : ∀ (S : ↥(clusters 𝓕 x v)) (y : Fin m → N), Injective y → blowupMap (ε ∘ y) ∈ O S →
      ∀ j ∈ S.1, extChartAt (𝓡 3) (x j) (y j) = extChartAt (𝓡 3) (x (l S)) (y (l S)) +
        clusterScale (ε ∘ y) S.1 • W S (blowupMap (ε ∘ y)) j := fun S y hy hyO j hj => by
    rw [hxS S j hj]
    exact hWy S y hy hyO j hj
  have hσ : ∀ S : ↥(clusters 𝓕 x v), 0 < F.scale S (W S z₀) := by
    intro S
    have hk : ∀ᶠ k in 𝓕, 0 < F.scale S (W S (blowupMap (ε ∘ y k))) ∧ ∀ j ∈ S.1,
        W S (blowupMap (ε ∘ y k)) j = F.scale S (W S (blowupMap (ε ∘ y k))) •
          (closeUp S.1 (Q₀ k) j - closeUp S.1 (Q₀ k) (l S)) := by
      filter_upwards [hz𝓕.eventually ((hO S).mem_nhds (hzO S)), hQ₀v] with k hkO ⟨hq, hqv, hqpos⟩
      have hr := clusterScale_pos (h.two_le_card S.1 S.2) (h₂.injective.comp (hy k))
      have h1 : F.scale S (v k) = clusterScale (ε ∘ y k) S.1 *
          F.scale S (W S (blowupMap (ε ∘ y k))) := F.scale_of_eq_add (hWx S (y k) (hy k) hkO)
      have h2 : F.scale S (v k) = scaleProduct (Q₀ k).2.2 S := by
        rw [← hqv]
        exact ScreenFamily.scale_placement hq S
      refine ⟨pos_of_mul_pos_right (h1 ▸ h2 ▸ commonScale_pos hqpos S.1) hr.le, fun j hj => ?_⟩
      have h3 : v k j - v k (l S) = (clusterScale (ε ∘ y k) S.1 *
          F.scale S (W S (blowupMap (ε ∘ y k)))) •
            (closeUp S.1 (Q₀ k) j - closeUp S.1 (Q₀ k) (l S)) := by
        rw [← h1, h2, ← hqv]
        exact ScreenFamily.placement_sub_placement_of_mem hq S hj (hl S)
      rw [mul_smul] at h3
      exact smul_right_injective _ hr.ne'
        ((sub_eq_iff_eq_add'.2 (hWx S (y k) (hy k) hkO j hj)).symm.trans h3)
    have hWk : ∀ j, Tendsto (fun k => W S (blowupMap (ε ∘ y k)) j) 𝓕 (𝓝 (W S z₀ j)) := fun j =>
      ((contDiff_pi.1 (hW S) j).continuous.tendsto z₀).comp hz𝓕
    have hFk : Tendsto (fun k => F.scale S (W S (blowupMap (ε ∘ y k)))) 𝓕
        (𝓝 (F.scale S (W S z₀))) :=
      (((F.scale S).continuous.comp (hW S).continuous).tendsto z₀).comp hz𝓕
    refine (ge_of_tendsto hFk (hk.mono fun k hk => hk.1.le)).lt_of_ne fun h0 => ?_
    obtain ⟨j, hj, hne⟩ := hW0 S
    have hcl : ∀ i, Tendsto (fun k => closeUp S.1 (Q₀ k) i) 𝓕 (𝓝 (u S i)) := fun i => by
      have := (((continuous_apply i).comp (contDiff_closeUp S.1).continuous).tendsto _).comp hQ₀
      rwa [comp_apply, closeUp_zero] at this
    refine hne (tendsto_nhds_unique (hWk j) ?_)
    have := hFk.smul ((hcl j).sub (hcl (l S)))
    rw [← h0, zero_smul] at this
    exact this.congr' (hk.mono fun k hk => (hk.2 j hj).symm)
  -- the points as functions of the blown-up configuration
  choose P OP _ _ _ hOP hcOP hP _ _ _ _ hPε _ using exists_localData h₁ h₂ h₃
  let ψ : BlowupSpace D m → Fin m → EuclideanSpace ℝ (Fin 3) := fun z i => P (x i) (z.1 i)
  let U : Set (BlowupSpace D m) := ((⋂ S, O S) ∩ ⋂ i, (fun z => z.1 i) ⁻¹' OP (x i)) ∩
    ⋂ S : ↥(clusters 𝓕 x v), {z | 0 < F.scale S (W S z)}
  have hU : IsOpen U := ((isOpen_iInter_of_finite hO).inter (isOpen_iInter_of_finite fun i =>
    (hOP (x i)).preimage (by fun_prop))).inter (isOpen_iInter_of_finite fun S =>
      isOpen_lt continuous_const ((F.scale S).continuous.comp (hW S).continuous))
  have hzU : z₀ ∈ U := ⟨⟨mem_iInter.2 hzO, mem_iInter.2 fun i => by
    rw [mem_preimage, ← hεx i]
    exact hcOP _⟩, mem_iInter.2 hσ⟩
  obtain ⟨Q, hQ, hQv⟩ := ScreenFamily.exists_coordinates_of_similar (F := F) (O := U) (ψ := ψ)
    (contDiffOn_pi.2 fun i => (hP (x i)).comp (show ContDiff ℝ ∞ fun z : BlowupSpace D m => z.1 i by
      fun_prop).contDiffOn fun z hz => mem_iInter.1 hz.1.2 i) (fun S => (hW S).contDiffOn)
    fun z hz S => mem_iInter.1 hz.2 S
  have hQy : ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ U →
      F.IsCoordinates (Q (blowupMap (ε ∘ y))) ∧ (∀ i, y i ∈ (extChartAt (𝓡 3) (x i)).source ∧
        placement (Q (blowupMap (ε ∘ y))) i = extChartAt (𝓡 3) (x i) (y i)) ∧
          ∀ S, 0 < (Q (blowupMap (ε ∘ y))).2.2 S := by
    intro y hy hyU
    have hψy : ∀ i, y i ∈ (extChartAt (𝓡 3) (x i)).source ∧
        ψ (blowupMap (ε ∘ y)) i = extChartAt (𝓡 3) (x i) (y i) := fun i =>
      hPε (x i) (y i) (mem_iInter.1 hyU.1.2 i)
    obtain ⟨h1, h2, h3⟩ := hQv _ hyU fun S => ⟨extChartAt (𝓡 3) (x (l S)) (y (l S)),
      clusterScale (ε ∘ y) S.1, clusterScale_pos (h.two_le_card S.1 S.2) (h₂.injective.comp hy),
        fun j hj => (hψy j).2.trans (hWx S y hy (mem_iInter.1 hyU.1.1 S) j hj)⟩
    exact ⟨h1, fun i => ⟨(hψy i).1, (congrFun h2 i).trans (hψy i).2⟩, h3⟩
  refine ⟨clusters 𝓕 x v, x, u, h, U, Q, hU, hzU, hQ, ?_, hQy⟩
  have hQz : Tendsto (fun k => Q (blowupMap (ε ∘ y k))) 𝓕 (𝓝 (Q z₀)) :=
    (hQ.continuousOn.continuousAt (hU.mem_nhds hzU)).tendsto.comp hz𝓕
  have ht : T2Space (StratumParameters (clusters 𝓕 x v)) := inferInstance
  refine @tendsto_nhds_unique _ _ _ ht _ _ _ _ _ hQz (hQ₀.congr' ?_)
  filter_upwards [hz𝓕.eventually (hU.mem_nhds hzU), hQ₀v] with k hkU ⟨hq, hqv, hqpos⟩
  obtain ⟨h1, h2, -⟩ := hQy (y k) (hy k) hkU
  exact ScreenFamily.eq_of_placement_eq hq h1 hqpos (hqv.trans (funext fun i => (h2 i).2.symm))

end QuantisationTheory.BVBFV

end
