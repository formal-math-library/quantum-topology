/-
Change of coordinates between pieces of the compactified configurations.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.SetGap

/-!
# Change of coordinates between pieces

Two points of pieces which are limits of the same configurations of distinct points have smooth
changes of coordinates between neighbourhoods of them, also where scales vanish.

## Main results

* `Manifold.ConfigurationPiece.exists_transition`: the change of coordinates.
-/

open Set Filter Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.ConfigurationPiece

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {P P' : ConfigurationPiece m M} {z₀ w₀ : EuclideanSpace ℝ (Fin (3 * m))}

/-- The points depend continuously on the coordinates of a piece. -/
theorem continuousAt_points (hz : z₀ ∈ P.domain) : ContinuousAt P.points z₀ :=
  continuousAt_pi.2 fun i => (contMDiffAt_points (hz.2.1 i)).continuousAt

/-- The coordinates that belong to a piece are an open set. -/
theorem isOpen_domain [T2Space M] (P : ConfigurationPiece m M) : IsOpen P.domain := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ k ∉ range P.chart.face, 0 < z' k := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k ∈ range P.chart.face
    · exact Eventually.of_forall fun _ h => absurd hk h
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).eventually
        (lt_mem_nhds (hz.1 k hk))).mono fun _ h _ => h
  have hp : ∀ i, Continuous fun z => placement (P.chart.toFun z) i := fun i =>
    ((contDiff_placement i).comp P.chart.contDiff_toFun).continuous
  have hg : ∀ i k, Continuous fun z => placementGap (P.chart.toFun z) i k := fun i k =>
    ((contDiff_placementGap i k).comp P.chart.contDiff_toFun).continuous
  have h2 : ∀ᶠ z' in 𝓝 z, ∀ i,
      placement (P.chart.toFun z') i ∈ (extChartAt (𝓡 3) (P.base i)).target :=
    eventually_all.2 fun i => (hp i).continuousAt.eventually
      ((isOpen_extChartAt_target _).mem_nhds (hz.2.1 i))
  have h3 : ∀ᶠ z' in 𝓝 z, ∀ i k, i ≠ k →
      (P.base i = P.base k → placementGap (P.chart.toFun z') i k ≠ 0) ∧
        (P.base i ≠ P.base k → P.points z' i ≠ P.points z' k) := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h => absurd hik h
    by_cases hb : P.base i = P.base k
    · exact ((hg i k).continuousAt.eventually_ne ((hz.2.2 i k hik).1 hb)).mono fun z' h _ =>
        ⟨fun _ => h, fun h' => absurd hb h'⟩
    · have h4 := ((contMDiffAt_points (hz.2.1 i)).continuousAt.prodMk
        (contMDiffAt_points (hz.2.1 k)).continuousAt).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds ((hz.2.2 i k hik).2 hb))
      exact h4.mono fun z' h _ => ⟨fun h' => absurd h' hb, fun _ => h⟩
  filter_upwards [h1, h2, h3] with z' h1 h2 h3
  exact ⟨h1, h2, h3⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of a piece lie in the charts of the piece. -/
theorem points_mem_source (hz : z₀ ∈ P.domain) (i : Fin m) :
    P.points z₀ i ∈ (chartAt E3 (P.base i)).source := by
  rw [← extChartAt_source (𝓡 3)]
  exact (extChartAt (𝓡 3) (P.base i)).map_target (hz.2.1 i)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of a piece read in its charts. -/
theorem extChartAt_points (hz : z₀ ∈ P.domain) (i : Fin m) :
    extChartAt (𝓡 3) (P.base i) (P.points z₀ i) = placement (P.chart.toFun z₀) i :=
  (extChartAt (𝓡 3) (P.base i)).right_inv (hz.2.1 i)

section Limit

variable {l : Filter (EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin (3 * m)))} [l.NeBot]

/-- **Scales of one piece in the coordinates of another.**  For a set of the second family the
differences of its points, divided by their common scales in the first piece, have a positive
component along the screen of the set. -/
theorem scale_setGap_pos [T2Space M] (hw : w₀ ∈ P'.domain)
    (h1 : Tendsto Prod.fst l (𝓝 z₀)) (h2 : Tendsto Prod.snd l (𝓝 w₀))
    (h3 : ∀ᶠ p in l, (∀ k, 0 < p.1 k) ∧ (∀ k, 0 < p.2 k) ∧ P.points p.1 = P'.points p.2)
    {S : ↥P'.family.sets} {k : Fin m} (hk : k ∈ S.1)
    {g : EuclideanSpace ℝ (Fin (3 * m)) → Fin m → E3} (hg0 : ∃ i ∈ S.1, g z₀ i ≠ 0)
    (hg : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ g z ∧ ∀ i ∈ S.1,
      extChartAt (𝓡 3) (P'.base k) (P.points z i) = extChartAt (𝓡 3) (P'.base k) (P.points z k) +
        commonScale (P.chart.toFun z).2.2 S.1 • g z i) :
    0 < P'.family.scale S (g z₀) := by
  have hb : ∀ i ∈ S.1, P'.base i = P'.base k := fun i hi => P'.base_eq S.1 S.2 i hi k hk
  obtain ⟨g', -, hg'⟩ := exists_setGap (P := P') (P'.family.two_le_card S.1 S.2) hk (c := P'.base k)
    hw fun i hi => hb i hi ▸ points_mem_source hw i
  have h4 : ∀ᶠ p in l, 0 < P'.family.scale S (g p.1) ∧
      ∀ i ∈ S.1, g p.1 i = P'.family.scale S (g p.1) • g' p.2 i := by
    filter_upwards [h1.eventually hg, h2.eventually hg', h3,
      h2.eventually (P'.isOpen_domain.mem_nhds hw)] with p hp hp' ⟨hpos, hpos', he⟩ hd
    set a := commonScale (P.chart.toFun p.1).2.2 S.1
    set a' := commonScale (P'.chart.toFun p.2).2.2 S.1
    have ha : 0 < a := commonScale_pos (fun T => by
      rw [P.chart.scale_toFun]
      exact hpos _) _
    have ha' : 0 < a' := commonScale_pos (fun T => by
      rw [P'.chart.scale_toFun]
      exact hpos' _) _
    have h5 : a * P'.family.scale S (g p.1) = a' := by
      rw [← ScreenFamily.scale_eq_mul hp.2, he]
      refine Eq.trans ?_ (ScreenFamily.scale_placement (P'.chart.isCoordinates p.2) S)
      refine (ScreenFamily.scale_eq_mul (a := 0) (κ := 1) fun i hi => ?_).trans (one_mul _)
      rw [zero_add, one_smul, ← extChartAt_points hd, hb i hi]
    have h6 : 0 < P'.family.scale S (g p.1) := pos_of_mul_pos_right (h5 ▸ ha') ha.le
    refine ⟨h6, fun i hi => ?_⟩
    have h7 : a • g p.1 i = a' • g' p.2 i := by
      refine add_left_cancel ((hp.2 i hi).symm.trans ?_)
      rw [he]
      exact hp'.2 i hi
    rw [← h5, mul_smul] at h7
    exact smul_right_injective E3 ha.ne' h7
  have hgc : Tendsto (fun p => g p.1) l (𝓝 (g z₀)) :=
    hg.self_of_nhds.1.continuousAt.tendsto.comp h1
  have hgc' : Tendsto (fun p => g' p.2) l (𝓝 (g' w₀)) :=
    hg'.self_of_nhds.1.continuousAt.tendsto.comp h2
  have hs : Tendsto (fun p => P'.family.scale S (g p.1)) l (𝓝 (P'.family.scale S (g z₀))) :=
    (P'.family.scale S).continuous.continuousAt.tendsto.comp hgc
  refine (ge_of_tendsto hs (h4.mono fun p hp => hp.1.le)).lt_of_ne fun h0 => ?_
  obtain ⟨i, hi, hne⟩ := hg0
  refine hne (tendsto_nhds_unique (tendsto_pi_nhds.1 hgc i) ?_)
  refine (Tendsto.congr' (h4.mono fun p hp => (hp.2 i hi).symm)
    (hs.smul (tendsto_pi_nhds.1 hgc' i))).trans (le_of_eq ?_)
  rw [← h0, zero_smul]

/-- **The change of coordinates between two pieces** near points that are limits of the same
configurations. -/
theorem exists_transition [T2Space M] (hz : z₀ ∈ P.domain) (hw : w₀ ∈ P'.domain)
    (h1 : Tendsto Prod.fst l (𝓝 z₀)) (h2 : Tendsto Prod.snd l (𝓝 w₀))
    (h3 : ∀ᶠ p in l, (∀ k, 0 < p.1 k) ∧ (∀ k, 0 < p.2 k) ∧ P.points p.1 = P'.points p.2) :
    ∃ G : EuclideanSpace ℝ (Fin (3 * m)) → EuclideanSpace ℝ (Fin (3 * m)), G z₀ = w₀ ∧
      ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ G z ∧ G z ∈ P'.domain ∧ P'.points (G z) = P.points z ∧
        ((∀ k, 0 ≤ z k) → ∀ k, 0 ≤ G z k) ∧ ((∀ k, 0 < z k) → ∀ k, 0 < G z k) := by
  have hx : P.points z₀ = P'.points w₀ :=
    tendsto_nhds_unique ((continuousAt_points hz).tendsto.comp h1)
      (((continuousAt_points hw).tendsto.comp h2).congr' (h3.mono fun p hp => hp.2.2.symm))
  have hsrc : ∀ i, P.points z₀ i ∈ (chartAt E3 (P'.base i)).source := fun i =>
    hx ▸ points_mem_source hw i
  set f : EuclideanSpace ℝ (Fin (3 * m)) → Fin m → E3 := fun z i =>
    extChartAt (𝓡 3) (P'.base i) (P.points z i)
  -- the differences of the points of the sets of the second family
  have hne : ∀ S : ↥P'.family.sets, ∃ k, k ∈ S.1 := fun S =>
    Finset.card_pos.1 (two_pos.trans_le (P'.family.two_le_card S.1 S.2))
  choose k hk using hne
  have hb : ∀ S : ↥P'.family.sets, ∀ i ∈ S.1, P'.base i = P'.base (k S) := fun S i hi =>
    P'.base_eq S.1 S.2 i hi (k S) (hk S)
  have hgap := fun S : ↥P'.family.sets => exists_setGap (P'.family.two_le_card S.1 S.2) (hk S)
    (c := P'.base (k S)) hz fun i hi => hb S i hi ▸ hsrc i
  choose g hg0 hg using hgap
  have hpos : ∀ S, 0 < P'.family.scale S (g S z₀) := fun S =>
    scale_setGap_pos hw h1 h2 h3 (hk S) (hg0 S) (hg S)
  -- an open set on which everything is smooth
  have hN : ∀ᶠ z in 𝓝 z₀, (∀ i, ContDiffAt ℝ ∞ (fun z => f z i) z ∧
      P.points z i ∈ (chartAt E3 (P'.base i)).source) ∧
        ∀ S, (ContDiffAt ℝ ∞ (g S) z ∧ ∀ i ∈ S.1, extChartAt (𝓡 3) (P'.base (k S)) (P.points z i) =
          extChartAt (𝓡 3) (P'.base (k S)) (P.points z (k S)) +
            commonScale (P.chart.toFun z).2.2 S.1 • g S z i) ∧ 0 < P'.family.scale S (g S z) := by
    refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun S => (hg S).and ?_)
    · exact (eventually_contDiffAt_extChartAt_points (hz.2.1 i) (hsrc i)).and
        ((contMDiffAt_points (hz.2.1 i)).continuousAt.eventually
          ((chartAt E3 (P'.base i)).open_source.mem_nhds (hsrc i)))
    · exact ((P'.family.scale S).continuous.continuousAt.comp
        (hg S).self_of_nhds.1.continuousAt).eventually (lt_mem_nhds (hpos S))
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 hN
  -- positions, screens and scales for the second piece
  set Q : EuclideanSpace ℝ (Fin (3 * m)) → StratumParameters P'.family.sets := fun z =>
    (fun i => blockMean (nestedBlock P'.family.sets i) (f z),
      fun S => screenProjection P'.family.sets S.1 (g S z),
      transferredScale (P.chart.toFun z).2.2)
  have ht : ContDiff ℝ ∞ fun z => (P.chart.toFun z).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp P.chart.contDiff_toFun)
  have hQ : ContDiffOn ℝ ∞ Q N := fun z hz => by
    have hf : ContDiffAt ℝ ∞ f z := contDiffAt_pi.2 fun i => ((hN z hz).1 i).1
    have hs : ContDiffAt ℝ ∞ (fun z => fun S : ↥P'.family.sets =>
        screenProjection P'.family.sets S.1 (g S z)) z := contDiffAt_pi.2 fun S =>
      contDiffAt_pi.2 fun i => (contDiff_screenProjection S.1 i).contDiffAt.comp z
        ((hN z hz).2 S).1.1
    have htr : ContDiffAt ℝ ∞ (fun z => (transferredScale (P.chart.toFun z).2.2 :
        ↥P'.family.sets → ℝ)) z := contDiffAt_pi.2 fun S =>
      (contDiff_prod_ite _).contDiffAt.comp z ht.contDiffAt
    exact ((contDiffAt_pi.2 fun i => (contDiff_blockMean _).contDiffAt.comp z hf).prodMk
      (hs.prodMk htr)).contDiffWithinAt
  obtain ⟨Q', σ, hQ', hQ'N⟩ := ScreenFamily.exists_isCoordinates_of_screens hQ
    (fun z _ S hS i hi j hj => congrArg (blockMean · (f z))
      (nestedBlock_congr P'.family.nested hS hi hj))
    (fun z _ S => isScreen_screenProjection P'.family.nested S.1 (g S z))
    fun z hz S => by
      rw [P'.family.scale_screenProjection]
      exact ((hN z hz).2 S).2
  have hQf : ∀ z ∈ N, placement (Q' z) = f z := fun z hz => by
    refine (hQ'N z hz).2.1.trans (funext fun i => ?_)
    refine Eq.trans (congrArg (blockMean (nestedBlock P'.family.sets i) (f z) + ·) ?_)
      (eq_blockMean_add_sum (f z) P'.family.nested i).symm
    rw [← Finset.sum_coe_sort P'.family.sets fun S => screenProjection P'.family.sets S (f z) i]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [scaleProduct_transferredScale P'.family.nested _ ⟨k S, hk S⟩]
    refine (screenProjection_smul (a := f z (k S)) (fun j hj => ?_) i).symm
    exact (congrArg (fun c => extChartAt (𝓡 3) c (P.points z j)) (hb S j hj)).trans
      (((hN z hz).2 S).1.2 j hj)
  -- the change of coordinates
  set G : EuclideanSpace ℝ (Fin (3 * m)) → EuclideanSpace ℝ (Fin (3 * m)) := fun z =>
    P'.chart.invFun (Q' z)
  have hG : ∀ z ∈ N, P'.chart.toFun (G z) = Q' z := fun z hz =>
    P'.chart.right_inv _ (hQ'N z hz).1
  have hGc : ∀ z ∈ N, ContDiffAt ℝ ∞ G z := fun z hz =>
    P'.chart.contDiff_invFun.contDiffAt.comp z (hQ'.contDiffAt (hNo.mem_nhds hz))
  have hGp : ∀ z ∈ N, P'.points (G z) = P.points z := fun z hz => funext fun i => by
    rw [points, hG z hz, hQf z hz]
    exact (extChartAt (𝓡 3) (P'.base i)).left_inv (by
      rw [extChartAt_source]
      exact ((hN z hz).1 i).2)
  have hGs : ∀ z ∈ N, ∀ S, G z (P'.chart.face S) =
      transferredScale (P.chart.toFun z).2.2 S * σ S z := fun z hz S => by
    rw [← P'.chart.scale_toFun, hG z hz]
    exact ((hQ'N z hz).2.2.2 S).2
  have hGz : G z₀ = w₀ := by
    refine tendsto_nhds_unique ((hGc z₀ hzN).continuousAt.tendsto.comp h1) (h2.congr' ?_)
    filter_upwards [h1.eventually (hNo.mem_nhds hzN), h3,
      h2.eventually (P'.isOpen_domain.mem_nhds hw)] with p hp ⟨_, hpos', he⟩ hd
    have h4 : P'.chart.toFun p.2 = Q' p.1 := by
      refine ScreenFamily.eq_of_placement_eq (P'.chart.isCoordinates p.2) (hQ'N p.1 hp).1
        (fun S => ?_) ?_
      · rw [P'.chart.scale_toFun]
        exact hpos' _
      · rw [hQf p.1 hp]
        exact funext fun i => by rw [← extChartAt_points hd, ← he]
    show p.2 = P'.chart.invFun (Q' p.1)
    rw [← h4, P'.chart.left_inv]
  refine ⟨G, hGz, ?_⟩
  filter_upwards [hNo.mem_nhds hzN, (hGc z₀ hzN).continuousAt.eventually
    (hGz.symm ▸ P'.isOpen_domain.mem_nhds hw)] with z hz hd
  refine ⟨hGc z hz, hd, hGp z hz, fun h k => ?_, fun h k => ?_⟩
  · by_cases hk : k ∈ range P'.chart.face
    · obtain ⟨S, rfl⟩ := hk
      rw [hGs z hz]
      refine mul_nonneg (Finset.prod_nonneg fun T _ => ?_) ((hQ'N z hz).2.2.2 S).1.le
      split_ifs
      · rw [P.chart.scale_toFun]
        exact h _
      · exact zero_le_one
    · exact (hd.1 k hk).le
  · by_cases hk : k ∈ range P'.chart.face
    · obtain ⟨S, rfl⟩ := hk
      rw [hGs z hz]
      refine mul_pos (Finset.prod_pos fun T _ => ?_) ((hQ'N z hz).2.2.2 S).1
      split_ifs
      · rw [P.chart.scale_toFun]
        exact h _
      · exact one_pos
    · exact hd.1 k hk

end Limit

end Manifold.ConfigurationPiece

end
