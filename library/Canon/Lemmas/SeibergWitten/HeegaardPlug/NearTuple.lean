/-
The points of a limit at times near a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Limits near a generator

The zeros of a sequence of solutions on a manifold with a plug tend to a holomorphic curve. At the
times at which the solutions are near a generator, the curve has one point near each point of the
tuple of this generator, over the middle of the strip, and no others away from the basepoint.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.eq_zero_of_isNearLabel`
* `SeibergWitten.HeegaardPlug.PathSequence.exists_tuple`
* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_tuple`
* `SeibergWitten.HeegaardPlug.PlugField.IsFine.eq_mk_of_mem_closure`: no other tuple of crossings is
  near the tuple.
-/

open Complex EmbeddedContact Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold MeasureTheory
open Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {ε : ℝ} {p : Fin g → S}

/-- Tuples near the points of a tuple lie near the tuple. -/
theorem eventually_image_pi_chartDisc_subset (p : Fin g → S) {U : Set (SymmetricProductSpace S g)}
    (hU : U ∈ 𝓝 (SymmetricProductSpace.mk p)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SymmetricProductSpace.mk '' univ.pi (fun i => chartDisc (p i) (2 * ε)) ⊆ U := by
  have h1 := SymmetricProductSpace.mk.continuous.tendsto p hU
  rw [nhds_pi, Filter.mem_map] at h1
  obtain ⟨I, -, V, hV, h2⟩ := Filter.mem_pi.1 h1
  filter_upwards [eventually_all.2 fun i => eventually_chartDisc_subset (hV i) 2] with ε hε
  exact image_subset_iff.2 ((pi_mono fun i _ => hε i).trans ((pi_mono' (fun _ _ => subset_rfl)
    (subset_univ I)).trans h2))

section IsFine

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}

/-- The points of the discs about the crossings do not lie near the basepoint. -/
theorem PlugField.IsFine.notMem_basepoint (hε : F.IsFine ε) {p q : S}
    (hp : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) (hq : q ∈ chartDisc p (3 * ε)) :
    q ∉ c.symm '' closedBall 0 1 :=
  fun h => disjoint_left.1 (hε.disjoint_basepoint p hp) hq h

/-- No other tuple of crossings lies near a tuple of crossings. -/
theorem PlugField.IsFine.eq_mk_of_mem_closure [T2Space S] (hε : F.IsFine ε)
    (hp : ∀ i, p i ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) {w : SymmetricProductSpace S g}
    (hw : w ∈ closure (SymmetricProductSpace.mk '' univ.pi fun i => chartDisc (p i) (2 * ε)))
    (h : ∀ y ∈ points w, y ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) :
    w = SymmetricProductSpace.mk p := by
  have h0 := hε.pos
  have h1 (i : Fin g) : closedBall (chartAt ℂ (p i) (p i)) (2 * ε) ⊆
      ball (chartAt ℂ (p i) (p i)) (3 * ε) := closedBall_subset_ball (by linarith)
  have hK : IsCompact (SymmetricProductSpace.mk '' univ.pi fun i =>
      (chartAt ℂ (p i)).symm '' closedBall (chartAt ℂ (p i) (p i)) (2 * ε)) :=
    (isCompact_univ_pi fun i => (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ (p i)).continuousOn_symm.mono ((h1 i).trans (hε.ball_subset _ (hp i))))).image
        SymmetricProductSpace.mk.continuous
  obtain ⟨q, hq, rfl⟩ := hK.isClosed.closure_subset_iff.2
    (image_mono (pi_mono fun i _ => image_mono ball_subset_closedBall)) hw
  congr 1
  funext i
  by_contra hi
  have h2 := h (q i) (mem_points_mk.2 ⟨i, rfl⟩)
  refine disjoint_left.1 (hε.disjoint _ _ h2 (hp i) hi) ⟨_, mem_ball_self (by linarith), ?_⟩
    (image_mono (h1 i) (hq i trivial))
  exact (chartAt ℂ (q i)).left_inv (mem_chart_source ℂ _)

/-- Over the middle of the strip all points of the surface but the basepoint are seen. -/
theorem PlugField.mk_mem_source (F : PlugField o ι a b c thin T L) {y : S} (hy : y ≠ c.symm 0)
    {t : ℝ} (ht : t ∈ Ioo 1 2) : (y, t) ∈ F.page.source := by
  rw [F.page_source]
  exact ⟨hy, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd h (not_le.2 ht.1),
    fun h => absurd h (not_le.2 ht.2)⟩

variable {D : ℝ} {P : PathSequence o} {N : ℂ → S → ℕ∞} {k : ℕ} {t : ℝ} [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [T2Space S]

/-- Off the discs about the points of the tuple, and away from the basepoint, there are no zeros. -/
theorem PathSequence.eq_zero_of_isNearLabel (hε : F.IsFine ε)
    (hp : ∀ i, p i ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) {y : S} (hy : y ≠ c.symm 0)
    (hL : P.IsSteadyAt D (F.pageMap (1 / 2 + t * I, y)).2 ∧ P.IsBoxAt F.pageMap (1 / 2 + t * I, y) ∧
      P.TendstoAt F.pageMap N (1 / 2 + t * I, y))
    (hn : ∀ᶠ n in atTop, IsNearLabel P F ε (SymmetricProductSpace.mk p) k n (t - F.height y))
    (hyε : ε < ‖F.winding (F.page (y, 3 / 2))‖)
    (hyp : ∀ i, y ∉ (chartAt ℂ (p i)).symm '' closedBall (chartAt ℂ (p i) (p i)) ε) :
    N (1 / 2 + t * I) y = 0 := by
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℂ × S, q = (1 / 2 + t * I, y) := ⟨_, rfl⟩
  have hre : 2 - q₀.1.re = 3 / 2 := by norm_num [hq₀]
  have hq : (q₀.2, 2 - q₀.1.re) ∈ F.page.source := by
    rw [hre, hq₀]
    exact F.mk_mem_source hy ⟨by norm_num, by norm_num⟩
  have hmap := hL.2.1.map_nhds
  have h0 := hL.2.2.eq_zero_iff hL.1 hmap
  refine h0.2 ?_
  rw [← hq₀] at hmap ⊢
  rw [← hmap, prod_map_right, eventually_map]
  have hd (i : Fin g) :
      IsCompact ((chartAt ℂ (p i)).symm '' closedBall (chartAt ℂ (p i) (p i)) ε) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((chartAt ℂ (p i)).continuousOn_symm.mono
      ((closedBall_subset_ball (by linarith [hε.pos])).trans (hε.ball_subset _ (hp i))))
  have h1 : ∀ᶠ q : ℂ × S in 𝓝 q₀, (q.2, 2 - q.1.re) ∈ F.page.source ∧
      (∀ i, q.2 ∉ (chartAt ℂ (p i)).symm '' closedBall (chartAt ℂ (p i) (p i)) ε) ∧
      2 - q.1.re ∈ Ioo (11 / 8 : ℝ) (13 / 8) := by
    have h2 : Tendsto Prod.snd (𝓝 q₀) (𝓝 q₀.2) := continuousAt_snd
    have h3 : Tendsto (fun q : ℂ × S => 2 - q.1.re) (𝓝 q₀) (𝓝 (3 / 2)) :=
      hre ▸ Continuous.tendsto (by fun_prop) q₀
    refine .and ((h2.prodMk_nhds (hre ▸ h3)).eventually (F.page.open_source.mem_nhds hq))
      (.and (eventually_all.2 fun i => h2.eventually ((hd i).isClosed.isOpen_compl.mem_nhds ?_))
        (h3 (Ioo_mem_nhds (by norm_num) (by norm_num))))
    rw [hq₀]
    exact hyp i
  have h2 : ∀ᶠ q : ℂ × S in 𝓝 q₀, |(F.pageMap q).1 - (t - F.height y)| < 1 ∧
      ε < ‖F.winding (F.pageMap q).2‖ := by
    have h3 : Tendsto F.pageMap (𝓝 q₀) (𝓝 (F.pageMap q₀)) := hmap.le
    refine .and (h3 (ContinuousAt.preimage_mem_nhds
      (f := fun z : ℝ × M => |z.1 - (t - F.height y)|) (by fun_prop) (Iio_mem_nhds ?_)))
      (h3 (ContinuousAt.preimage_mem_nhds (f := fun z : ℝ × M => ‖F.winding z.2‖)
        (F.contMDiff_winding.continuous.comp continuous_snd).norm.continuousAt
          (Ioi_mem_nhds ?_)))
    · rw [hq₀]
      simp [PlugField.pageMap, discMap]
    · change ε < ‖F.winding (F.page (q₀.2, 2 - q₀.1.re))‖
      rwa [hre, hq₀]
  refine (hn.prod_mk (h1.and h2)).mono ?_
  rintro ⟨n, q⟩ ⟨hn, ⟨hs, hqp, hq1⟩, hq2, hq3⟩
  refine hn.notMem _ hq2.le _ (.inl (.inl (mem_iUnion₂.2
    ⟨2 - q.1.re, Ioo_subset_Icc_self hq1, ?_⟩))) hq3.le ?_
  · refine ⟨Real.exp (2 * π / T * F.height q.2), (Real.exp_pos _).le, ?_⟩
    refine (F.winding_page _ hs).trans ?_
    push_cast
    rw [← exp_add]
    ring_nf
  · intro p' hp' q' hq' t' ht' he
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp'
    have hs' := F.mk_mem_source (fun h => hε.notMem_basepoint (hp i)
      (image_mono (ball_subset_ball (by linarith [hε.pos])) hq') ⟨0, by simp, h.symm⟩) ht'
    obtain rfl : q.2 = q' := congrArg Prod.fst (F.page.injOn hs hs' he)
    exact hqp i (image_mono ball_subset_closedBall hq')

variable [IsManifold 𝓘(ℂ) ω S]

open Classical in
/-- **The tuple at a time near a generator**: over the middle of the strip the limit has one point
near each point of the tuple. -/
theorem PathSequence.exists_tuple (hε : F.IsFine ε)
    (hL : ∀ y ≠ c.symm 0, P.IsSteadyAt D (F.pageMap (1 / 2 + t * I, y)).2 ∧
      P.IsBoxAt F.pageMap (1 / 2 + t * I, y) ∧ P.TendstoAt F.pageMap N (1 / 2 + t * I, y))
    (hp : ∀ i, p i ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) (hpi : Function.Injective p)
    (hn : ∀ᶠ n in atTop, IsNearLabel P F ε (SymmetricProductSpace.mk p) k n t)
    (h0 : ∀ y ∈ c.symm '' closedBall 0 1, N (1 / 2 + t * I) y = 0) :
    ∃ w ∈ SymmetricProductSpace.mk '' univ.pi fun i => chartDisc (p i) (2 * ε),
      ∀ y, N (1 / 2 + t * I) y = (points w).count y := by
  set ζ : ℂ := 1 / 2 + t * I with hζ
  have hε0 := hε.pos
  have hN0 (y : S) (hyp : ∀ i, y ∉ (chartAt ℂ (p i)).symm '' closedBall (chartAt ℂ (p i) (p i)) ε) :
      N ζ y = 0 := by
    by_cases hy : y ∈ c.symm '' closedBall 0 1
    · exact h0 y hy
    have hy0 : y ≠ c.symm 0 := fun h => hy ⟨0, by simp, h.symm⟩
    refine PathSequence.eq_zero_of_isNearLabel (k := k) hε hp hy0 (hL y hy0) ?_ ?_ hyp
    · rwa [F.height_eq_zero _ hy, sub_zero]
    · rw [F.winding_page _ (F.mk_mem_source hy0 (by norm_num)), F.height_eq_zero _ hy,
        norm_exp]
      simpa using hε.lt_one
  have h1 (i : Fin g) : ∃ q ∈ ball (chartAt ℂ (p i) (p i)) (2 * ε),
      ∀ w ∈ closedBall (chartAt ℂ (p i) (p i)) (2 * ε),
        N ζ ((chartAt ℂ (p i)).symm w) = if w = q then 1 else 0 := by
    set κ := chartAt ℂ (p i)
    have hκ : closedBall (κ (p i)) (2 * ε) ⊆ ball (κ (p i)) (3 * ε) :=
      closedBall_subset_ball (by linarith)
    have hs (w) (hw : w ∈ ball (κ (p i)) (3 * ε)) : κ.symm w ∉ c.symm '' closedBall 0 1 :=
      hε.notMem_basepoint (hp i) (mem_image_of_mem _ hw)
    have hs' (w) (hw : w ∈ closedBall (κ (p i)) (2 * ε)) :=
      hL (κ.symm w) fun h => hs w (hκ hw) ⟨0, by simp, h.symm⟩
    have hS (w) (hw : w ∈ sphere (κ (p i)) (2 * ε)) : N ζ (κ.symm w) = 0 := by
      have hw' := hκ (sphere_subset_closedBall hw)
      refine hN0 _ fun j => ?_
      rintro ⟨w', hw2, he⟩
      have hw3 := closedBall_subset_ball (by linarith : ε < 3 * ε) hw2
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hε.disjoint _ _ (hp i) (hp j) (hpi.ne hij))
          (mem_image_of_mem _ hw') (he ▸ mem_image_of_mem _ hw3)
      obtain rfl := κ.symm.injOn (hε.ball_subset _ (hp i) hw3) (hε.ball_subset _ (hp i) hw') he
      linarith [mem_closedBall.1 hw2, mem_sphere.1 hw]
    obtain ⟨hQN, Q, hQ, hQi⟩ := PathSequence.exists_eventually_discDensity_eq (D := D) (P := P)
      (N := N) (ζ := ζ) (Φ := F.pageMap)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p i)) (mul_pos two_pos hε0)
      (hκ.trans (hε.ball_subset _ (hp i)))
      (fun w hw => (hs' w hw).1) (fun w hw => (hs' w hw).2.1) (fun w hw => (hs' w hw).2.2) hS
    obtain ⟨n, hn', hn⟩ := ((hQi.curry.mono fun n h => h.self_of_nhds).and hn).exists
    replace hQi : ∑ w ∈ Q, (N ζ (κ.symm w)).toNat = 1 := by
      refine Nat.cast_injective (R := ℝ) ?_
      rw [Nat.cast_sum, Nat.cast_one]
      refine hn'.symm.trans (Eq.trans ?_ (hn.integral_page (p i) (mem_points_mk.2 ⟨i, rfl⟩)))
      refine setIntegral_congr_fun measurableSet_ball fun w hw => discDensity_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      have h5 : κ (p i) + (2 * ε : ℝ) * v ∈ ball (κ (p i)) (3 * ε) := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
          Real.norm_of_nonneg (by positivity)]
        nlinarith [mem_ball_zero_iff.1 hv]
      refine Prod.ext ?_ ?_
      · change ζ.im - F.height _ = t
        rw [F.height_eq_zero _ (hs _ h5)]
        simp [hζ]
      · change F.page (κ.symm (κ (p i) + (2 * ε : ℝ) * v), 2 - ζ.re) = _
        norm_num [hζ]
        rfl
    obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hQi.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hq] at hQi
    have h3 (w) (hw : w ∈ Q) : (N ζ (κ.symm w)).toNat ≠ 0 := by
      have h4 := (hQ w).1 hw
      exact fun h5 => (ENat.toNat_eq_zero.1 h5).elim h4.2 (hQN w (ball_subset_closedBall h4.1))
    have h4 : ∑ w ∈ Q.erase q, (N ζ (κ.symm w)).toNat = 0 := by
      have := h3 q hq
      omega
    refine ⟨q, ((hQ q).1 hq).1, fun w hw => ?_⟩
    split_ifs with hwq
    · subst hwq
      rw [← ENat.natCast_toNat (hQN w hw), show (N ζ (κ.symm w)).toNat = 1 by omega]
      rfl
    · by_contra hw0
      have hwQ := (hQ w).2 ⟨(mem_closedBall.1 hw).lt_of_ne fun h => hw0 (hS w h), hw0⟩
      exact h3 w hwQ (Finset.sum_eq_zero_iff.1 h4 w (Finset.mem_erase.2 ⟨hwq, hwQ⟩))
  choose w hw hwN using h1
  set q := fun i => (chartAt ℂ (p i)).symm (w i)
  refine ⟨_, mem_image_of_mem _ (fun i _ => mem_image_of_mem _ (hw i) : q ∈ _), fun y => ?_⟩
  have hq (i) (v) (hv : v ∈ closedBall (chartAt ℂ (p i) (p i)) (2 * ε)) (j)
      (h : q j = (chartAt ℂ (p i)).symm v) : j = i ∧ v = w i := by
    have h2 (i) {v} (hv : v ∈ closedBall (chartAt ℂ (p i) (p i)) (2 * ε)) :=
      closedBall_subset_ball (by linarith : 2 * ε < 3 * ε) hv
    have hwj := h2 j (ball_subset_closedBall (hw j))
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (hε.disjoint _ _ (hp j) (hp i) (hpi.ne hij)) (mem_image_of_mem _ hwj)
        (h.symm ▸ mem_image_of_mem _ (h2 i hv) : q j ∈ _)
    exact ⟨rfl, (chartAt ℂ (p j)).symm.injOn (hε.ball_subset _ (hp j) (h2 j hv))
      (hε.ball_subset _ (hp j) hwj) h.symm⟩
  have hqi : Function.Injective q := fun i j h => (hq j (w j) (ball_subset_closedBall (hw j)) i h).1
  rw [Multiset.count_eq_of_nodup (by rw [points_mk]; exact List.nodup_ofFn.2 hqi)]
  by_cases hy : ∃ i, ∃ v ∈ closedBall (chartAt ℂ (p i) (p i)) (2 * ε), (chartAt ℂ (p i)).symm v = y
  · obtain ⟨i, v, hv, rfl⟩ := hy
    rw [hwN i v hv]
    by_cases h : v = w i
    · rw [if_pos h, if_pos (mem_points_mk.2 ⟨i, by rw [h]⟩)]
      rfl
    · rw [if_neg h, if_neg fun h' => ?_]
      · rfl
      · obtain ⟨j, hj⟩ := mem_points_mk.1 h'
        exact h (hq i v hv j hj).2
  · rw [if_neg fun h' => ?_]
    · refine hN0 y fun i => ?_
      rintro ⟨v, hv, rfl⟩
      exact hy ⟨i, v, closedBall_subset_closedBall (by linarith) hv, rfl⟩
    · obtain ⟨j, rfl⟩ := mem_points_mk.1 h'
      exact hy ⟨j, w j, ball_subset_closedBall (hw j), rfl⟩

open Classical in
/-- The tuple for a sequence on a manifold with a plug. -/
theorem IsPlugSequence.exists_tuple {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} (h : IsPlugSequence F A D P)
    (hε : (F 0).IsFine ε)
    (hN : ∀ q : ℂ × S, (q.2, 2 - q.1.re) ∈ (F 0).page.source → P.TendstoAt (F 0).pageMap N q)
    (hp : ∀ i, p i ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) (hpi : Function.Injective p)
    (hn : ∀ᶠ n in atTop, IsNearLabel P (F 0) ε (SymmetricProductSpace.mk p) k n t)
    (h0 : ∀ y ∈ c.symm '' closedBall 0 1, N (1 / 2 + t * I) y = 0) :
    ∃ w ∈ SymmetricProductSpace.mk '' univ.pi fun i => chartDisc (p i) (2 * ε),
      ∀ y, N (1 / 2 + t * I) y = (points w).count y :=
  PathSequence.exists_tuple hε (fun y hy => by
    have h1 : (y, 2 - (1 / 2 + t * I : ℂ).re) ∈ (F 0).page.source :=
      (F 0).mk_mem_source hy (by norm_num)
    exact ⟨h.isSteadyAt (.inl (.inl ((F 0).page.map_source h1))), h.isBoxAt_pageMap h1, hN _ h1⟩)
    hp hpi hn h0

end IsFine

end SeibergWitten.HeegaardPlug
