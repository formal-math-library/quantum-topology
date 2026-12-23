/-
Convergence of configurations in the pieces of the compactification.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Central
import Canon.Lemmas.Manifold.CompactConfigurations.Limit

/-!
# Convergence of configurations in the pieces

Configurations of distinct points that run along an ultrafilter and converge in the power of the
manifold converge in a piece of the compactified configurations, to a point of a stratum: the family
of the stratum consists of the clusters of colliding points, and the screens are the limits of their
normalised screens.

## Main results

* `Manifold.exists_tendsto_coordinates`: the coordinates converge.
* `Manifold.exists_piece_of_ultrafilter`: the configurations converge in a piece.
-/

open Set Filter Asymptotics Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))}

/-! ### Scales and their products -/

/-- The product of the scales down to a set is its scale, times the product of the scales down to
the next larger set if there is one. -/
theorem scaleProduct_eq_or (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) {S : ↥𝒮}
    (hS : S.1.Nonempty) : (∀ t : ↥𝒮 → ℝ, scaleProduct t S = t S) ∨
      ∃ R : ↥𝒮, S.1 ⊂ R.1 ∧ ∀ t : ↥𝒮 → ℝ, scaleProduct t S = scaleProduct t R * t S := by
  rcases (Finset.univ.filter fun T : ↥𝒮 => S.1 ⊂ T.1).eq_empty_or_nonempty with h0 | h0
  · refine Or.inl fun t => (Finset.prod_eq_single S (fun T _ hT => if_neg fun h => ?_)
      fun e => absurd (Finset.mem_univ _) e).trans (if_pos subset_rfl)
    exact Finset.notMem_empty T (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      h.ssubset_of_ne fun e => hT (Subtype.ext e.symm)⟩)
  · obtain ⟨R, hR, hmin⟩ := Finset.exists_min_image _ (fun T : ↥𝒮 => T.1.card) h0
    have hSR := (Finset.mem_filter.1 hR).2
    refine Or.inr ⟨R, hSR, fun t => (commonScale_mul_scaleRatio t
      fun T _ hRT => hSR.subset.trans hRT).symm.trans (congrArg _ ?_)⟩
    refine (Finset.prod_eq_single S (fun T _ hT => if_neg fun h => h.2 ?_)
      fun e => absurd (Finset.mem_univ _) e).trans (if_pos ⟨subset_rfl, hSR.not_subset⟩)
    have hST := h.1.ssubset_of_ne fun e => hT (Subtype.ext e.symm)
    obtain ⟨i, hi⟩ := hS
    rcases hn R.1 R.2 T.1 T.2 with h1 | h1 | h1
    · exact h1
    · exact (Finset.eq_of_subset_of_card_le h1
        (hmin T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hST⟩))).ge
    · exact absurd (hST.subset hi) (Finset.disjoint_left.1 h1 (hSR.subset hi))

/-! ### Convergence -/

section Coordinates

variable {α X : Type*} {𝓕 : Ultrafilter α} {x : Fin m → X} {y : α → Fin m → E3} {p : Fin m → E3}

/-- **The coordinates of configurations converge** along an ultrafilter to a point of a stratum. -/
theorem exists_tendsto_coordinates (hne : ∀ i k, i ≠ k → x i = x k → ∀ᶠ w in 𝓕, y w i ≠ y w k)
    (hy : Tendsto y 𝓕 (𝓝 p)) (hp : ∀ i k, x i = x k → p i = p k) :
    ∃ (u : ↥(clusters 𝓕 x y) → Fin m → E3) (h : IsStratumPoint (clusters 𝓕 x y) x u)
      (Q : α → StratumParameters (clusters 𝓕 x y)), Tendsto Q 𝓕 (𝓝 (p, u, 0)) ∧
        ∀ᶠ w in 𝓕, h.screenFamily.IsCoordinates (Q w) ∧ placement (Q w) = y w ∧
          ∀ S, 0 < (Q w).2.2 S := by
  obtain ⟨u, h, hu⟩ := exists_isStratumPoint_of_tendsto hne
  have hn := h.nested
  have hnon : ∀ S ∈ clusters 𝓕 x y, S.Nonempty := fun S hS =>
    Finset.card_pos.1 (two_pos.trans_le (h.two_le_card S hS))
  -- the components along the limits of the screens
  let s : ↥(clusters 𝓕 x y) → (Fin m → E3) →L[ℝ] ℝ := h.screenFamily.scale
  have hs : ∀ (S : ↥(clusters 𝓕 x y)) v, s S (screenProjection (clusters 𝓕 x y) S.1 v) = s S v :=
    h.screenFamily.scale_screenProjection
  let a : ↥(clusters 𝓕 x y) → α → ℝ := fun S w =>
    s S (normalisedScreen (clusters 𝓕 x y) S.1 (y w))
  have ha : ∀ S, Tendsto (a S) 𝓕 (𝓝 1) := fun S => by
    have h1 := ((s S).continuous.tendsto (u S)).comp (hu S)
    rwa [show s S (u S) = 1 from h.screenFamily.scale_screen S] at h1
  have hρ : ∀ S : ↥(clusters 𝓕 x y), ∀ᶠ w in 𝓕,
      screenSize (clusters 𝓕 x y) S.1 (y w) * a S w = s S (y w) := fun S => by
    filter_upwards [eventually_screenSize_pos hne S.2] with w hw
    rw [← hs, ← screenSize_smul_normalisedScreen hw.ne', map_smul, smul_eq_mul]
  have hpos : ∀ᶠ w in 𝓕, ∀ S, 0 < s S (y w) := eventually_all.2 fun S => by
    filter_upwards [hρ S, eventually_screenSize_pos hne S.2,
      (ha S).eventually_const_lt one_pos] with w h1 h2 h3
    rw [← h1]
    exact mul_pos h2 h3
  obtain ⟨σ, -, hσpos, hσ⟩ := exists_scaleProduct_eq hn hnon
    (N := {r : ↥(clusters 𝓕 x y) → ℝ | ∀ S, 0 < r S}) (ρ := fun S r => r S)
    (fun S => (contDiff_apply ℝ ℝ S).contDiffOn) fun S r hr => hr S
  refine ⟨u, h, fun w => (fun i => blockMean (nestedBlock (clusters 𝓕 x y) i) (y w),
    fun S => (s S (y w))⁻¹ • screenProjection (clusters 𝓕 x y) S.1 (y w),
    fun S => σ S fun T => s T (y w)), ?_, ?_⟩
  · refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun S => ?_) (tendsto_pi_nhds.2 fun S => ?_))
    · have h1 := ((contDiff_blockMean (nestedBlock (clusters 𝓕 x y) i)).continuous.tendsto p).comp
        hy
      rwa [blockMean_nestedBlock (𝒮 := clusters 𝓕 x y) fun S hS i hi j hj =>
        hp i j ((mem_clusters.1 hS).eq i hi j hj)] at h1
    · have h1 := ((ha S).inv₀ one_ne_zero).smul (hu S)
      rw [inv_one, one_smul] at h1
      refine h1.congr' ?_
      filter_upwards [hρ S, eventually_screenSize_pos hne S.2] with w h1 h2
      rw [← h1, ← screenSize_smul_normalisedScreen h2.ne', smul_smul, mul_inv, mul_comm _ (a S w)⁻¹,
        mul_assoc, inv_mul_cancel₀ h2.ne', mul_one]
    · rcases scaleProduct_eq_or hn (hnon S.1 S.2) with h1 | ⟨R, hSR, h1⟩
      · have h2 : s S p = 0 := (h.screenFamily.scale_apply S p).trans
          ((h.isScreen S).sum_inner_eq_zero_of_const fun i hi j hj =>
            hp i j ((mem_clusters.1 S.2).eq i hi j hj))
        have h3 := ((s S).continuous.tendsto p).comp hy
        rw [h2] at h3
        exact h3.congr' (hpos.mono fun w hw => (hσ S _ hw).symm.trans (h1 _))
      · have hS := mem_clusters.1 S.2
        have hR := mem_clusters.1 R.2
        obtain ⟨i, hi, k, hk, hik, h2⟩ := exists_pair_of_mem_clusters hne S.2
        obtain ⟨i', hi', k', hk', hik', h2'⟩ := exists_pair_of_mem_clusters hne R.2
        obtain ⟨l, hlR, hlS⟩ := Finset.exists_of_ssubset hSR
        have h3 : (fun w => screenSize (clusters 𝓕 x y) S.1 (y w)) =o[𝓕]
            fun w => screenSize (clusters 𝓕 x y) R.1 (y w) :=
          ((screenSize_isBigO hS hi hk hik h2).trans_isLittleO (hS.isLittleO i hi k hk k hk l hlS
            (hR.eq l hlR k (hSR.subset hk)))).trans_isBigO ((hR.isBigO hi' hk' hik'
              (fun T hT => h2' T (mem_clusters.2 hT)) (hSR.subset hk) hlR).trans
                (dist_isBigO_screenSize hR hi' hk' hik' h2'))
        have h4 := (h3.tendsto_div_nhds_zero.mul (ha S)).mul ((ha R).inv₀ one_ne_zero)
        rw [zero_mul, zero_mul] at h4
        refine h4.congr' ?_
        filter_upwards [hρ S, hρ R, hpos] with w h5 h6 h7
        have h8 := (hσ S _ h7).symm.trans (h1 _)
        rw [hσ R _ h7] at h8
        rw [eq_div_of_mul_eq (h7 R).ne' ((mul_comm _ _).trans h8.symm), ← h5, ← h6,
          div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
  · filter_upwards [hpos] with w hw
    refine ⟨⟨fun S hS i hi j hj => congrArg (blockMean · (y w)) (nestedBlock_congr hn hS hi hj),
      fun S => (isScreen_screenProjection hn S.1 (y w)).smul _, fun S => ?_⟩, funext fun i => ?_,
      fun S => hσpos S _ hw⟩
    · refine (map_smul (s S) _ _).trans ?_
      rw [hs S, smul_eq_mul, inv_mul_cancel₀ (hw S).ne']
    · refine Eq.trans (congrArg (blockMean (nestedBlock (clusters 𝓕 x y) i) (y w) + ·) ?_)
        (eq_blockMean_add_sum (y w) hn i).symm
      rw [← Finset.sum_coe_sort (clusters 𝓕 x y) fun S => screenProjection _ S (y w) i]
      refine Finset.sum_congr rfl fun S _ => ?_
      show scaleProduct (fun S => σ S fun T => s T (y w)) S •
        ((s S (y w))⁻¹ • screenProjection (clusters 𝓕 x y) S.1 (y w) i) = _
      rw [hσ S _ hw, smul_inv_smul₀ (hw S).ne']

end Coordinates

section Pieces

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E3 M] {x : Fin m → M}

/-- **Configurations converge in a piece**: an ultrafilter of configurations of distinct points that
converges in the power of the manifold converges, in the piece of a point of a stratum, to this
point. -/
theorem exists_piece_of_ultrafilter {𝓕 : Ultrafilter (Fin m → M)}
    (hinj : ∀ᶠ w : Fin m → M in 𝓕, Function.Injective w) (hx : ↑𝓕 ≤ 𝓝 x) :
    ∃ (𝒮 : Finset (Finset (Fin m))) (u : ↥𝒮 → Fin m → E3) (h : IsStratumPoint 𝒮 x u)
      (χ : h.screenFamily.Chart), ∃ z ∈ (h.piece (c := x) (fun _ _ e => e) χ).domain,
        χ.toFun z = (fun i => extChartAt (𝓡 3) (x i) (x i), u, 0) ∧
          ↑𝓕 ≤ map (h.piece (c := x) (fun _ _ e => e) χ).points (𝓝[{z | ∀ k, 0 < z k}] z) := by
  let y : (Fin m → M) → Fin m → E3 := fun w i => extChartAt (𝓡 3) (x i) (w i)
  have hsrc : ∀ᶠ w : Fin m → M in 𝓕, ∀ i, w i ∈ (extChartAt (𝓡 3) (x i)).source :=
    eventually_all.2 fun i => hx ((continuous_apply i).continuousAt.eventually
      (extChartAt_source_mem_nhds (I := 𝓡 3) (x i)))
  have hy : Tendsto y 𝓕 (𝓝 fun i => extChartAt (𝓡 3) (x i) (x i)) := tendsto_pi_nhds.2 fun i =>
    ((continuousAt_extChartAt (I := 𝓡 3) (x i)).comp (f := fun w : Fin m → M => w i) (x := x)
      (continuous_apply i).continuousAt).tendsto.mono_left hx
  have hne : ∀ i k, i ≠ k → x i = x k → ∀ᶠ w in 𝓕, y w i ≠ y w k := fun i k hik hxik => by
    filter_upwards [hsrc, hinj] with w h1 h2 e
    have h3 := h1 i
    simp only [y, hxik] at e h3
    exact hik (h2 ((extChartAt (𝓡 3) (x k)).injOn h3 (h1 k) e))
  obtain ⟨u, h, Q, hQ, hQ'⟩ := exists_tendsto_coordinates hne hy fun i k e => by rw [e]
  obtain ⟨χ, z, hz, hχ, hzx⟩ := h.exists_mem_domain_piece (c := x) (fun _ _ e => e)
    fun i => mem_chart_source E3 (x i)
  refine ⟨clusters 𝓕 x y, u, h, χ, z, hz, hχ, ?_⟩
  have h1 : Tendsto (fun w => χ.invFun (Q w)) 𝓕 (𝓝 z) := by
    have h2 : Tendsto (fun w => χ.invFun (Q w)) 𝓕 (𝓝 (χ.invFun (χ.toFun z))) := by
      rw [hχ]
      exact (χ.contDiff_invFun.continuous.tendsto _).comp hQ
    rwa [χ.left_inv] at h2
  have h2 : Tendsto (fun w => χ.invFun (Q w)) 𝓕 (𝓝[{z | ∀ k, 0 < z k}] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h1, eventually_all.2 fun k => ?_⟩
    by_cases hk : k ∈ range χ.face
    · obtain ⟨S, rfl⟩ := hk
      filter_upwards [hQ'] with w hw
      rw [← χ.scale_toFun, χ.right_inv _ hw.1]
      exact hw.2.2 S
    · have h3 : Tendsto (fun w => χ.invFun (Q w) k) 𝓕 (𝓝 (z k)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto z).comp h1
      exact h3.eventually_const_lt (hz.1 k hk)
  refine le_trans (le_of_eq ?_) (map_mono (m := (h.piece (c := x) (fun _ _ e => e) χ).points) h2)
  rw [map_map]
  refine map_id.symm.trans (Filter.map_congr ?_)
  filter_upwards [hsrc, hQ'] with w h3 h4
  refine funext fun i => ?_
  show w i = (extChartAt (𝓡 3) (x i)).symm (placement (χ.toFun (χ.invFun (Q w))) i)
  rw [χ.right_inv _ h4.1]
  exact ((extChartAt (𝓡 3) (x i)).left_inv (h3 i)).symm.trans
    (congrArg (extChartAt (𝓡 3) (x i)).symm (congrFun h4.2.1 i).symm)

end Pieces

end Manifold

end
