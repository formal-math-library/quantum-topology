import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullLoopsDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.CoreEdge

/-!
# The edge of a core in a lowered piece

Let the piece be lowered to the side of a function that misses the squares, and let each removed
point of the edge of a core reach the edge of the piece through removed points. A component of the
edge of the core in the lowered side has a connected complement in its closed surface, and its loops
are null there: pushed off the core and the edge of the piece they lie in a region. So it is a
disc.

## Main results

* `Canon.Sutured.Frame.nonempty_homeomorph_edge_lowered`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {O : Set N} {P : Piece N}
  (F : Frame O P) {l : N → ℝ} {i : Fin F.card}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The edge of a core in the lowered side misses the discs. -/
private theorem notMem_discSet (hsq : ∀ D ∈ F.squares, ∀ x ∈ D, l x < 0) {x : N}
    (hk : F.core i x = 0) (hl : 0 ≤ l x) : x ∉ discSet P F.core F.disc := fun hx =>
  (hsq _ ⟨mem_image_of_mem _ hx, i, x, mem_connectedComponentIn hx, hk⟩ x
    (mem_connectedComponentIn hx)).not_ge hl

/-- Loops in the edge of a core in the lowered side are null-homotopic in the piece. -/
private theorem nullhomotopic_side (hlP : ∀ x, 0 ≤ l x → 0 ≤ P.height x)
    (hsq : ∀ D ∈ F.squares, ∀ x ∈ D, l x < 0) {K : Set N} (hK : IsCompact K)
    (hKc : IsPreconnected K) (hKA : K ⊆ {x | F.core i x = 0 ∧ 0 ≤ l x}) (γ : C(Circle, K))
    (γP : C(Circle, P.side)) (he : ∀ z, (γP z : N) = γ z) : γP.Nullhomotopic := by
  obtain ⟨Φ, hΦ, hΦ0, hΦh, -, -, hΦk⟩ := F.exists_coreFlow
  obtain ⟨Ψ, hΨ, hΨ0, hΨmono, hΨh, hΨk⟩ := F.exists_edgeFlow
  have hD : IsClosed (discSet P F.core F.disc) := F.isCompact_discSet.isClosed
  have hpush : ∀ {Θ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}, (Continuous fun p : ℝ × N => Θ p.1 p.2) →
      (∀ x, Θ 0 x = x) → ∀ {L : Set N}, IsCompact L → Disjoint L (discSet P F.core F.disc) →
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ L, Θ s x ∉ discSet P F.core F.disc := fun hΘ hΘ0 L hL hLD =>
    hL.eventually_forall_of_forall_eventually fun x hx => hΘ.continuousAt.preimage_mem_nhds
      (hD.isOpen_compl.mem_nhds (by simpa [hΘ0] using disjoint_left.1 hLD hx))
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.1 (hpush hΨ hΨ0 hK
    (disjoint_left.2 fun x hx => F.notMem_discSet hsq (hKA hx).1 (hKA hx).2))
  have hK' : IsCompact (Ψ (a / 2) '' K) := hK.image (Ψ (a / 2)).continuous
  obtain ⟨b, hb, hball'⟩ := Metric.eventually_nhds_iff.1 (hpush hΦ hΦ0 hK' (disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos ha)]; linarith) x hx))
  set f : N → N := fun x => Φ (-(b / 2)) (Ψ (a / 2) x)
  have hmem : MapsTo f K F.regionSet := fun x hx => by
    obtain ⟨hk, hl⟩ := hKA hx
    have h0 : 0 < P.height (Ψ (a / 2) x) := hΨh _ _ (half_pos ha) (hlP x hl)
    have hneg : ∀ j, F.core j (f x) < 0 := fun j => by
      refine hΦk _ _ (by linarith) (fun j => ?_) j
      rcases eq_or_ne j i with rfl | hne
      · exact ((hΨk j (a / 2) x).2.2 hk).le
      · exact le_of_not_gt fun hj =>
          (F.disjoint hne).le_bot ⟨hj.le, ((hΨk i (a / 2) x).2.2 hk).ge⟩
    refine ⟨(hΦh _ _).1.2 h0, hneg, fun h => ?_⟩
    refine hball' (y := -(b / 2)) ?_ _ (mem_image_of_mem _ hx)
      ⟨⟨((hΦh _ _).1.2 h0).le, fun j => (hneg j).le⟩, h⟩
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hb)]
    linarith
  have hfc : Continuous f := (Φ (-(b / 2))).continuous.comp (Ψ (a / 2)).continuous
  set R := connectedComponentIn F.regionSet (f (γ 1))
  have hR : MapsTo f K R := fun x hx =>
    (hKc.image f hfc.continuousOn).subset_connectedComponentIn (mem_image_of_mem f (γ 1).2)
      hmem.image_subset (mem_image_of_mem f hx)
  obtain ⟨hr1, hr2, hr3⟩ := hmem (γ 1).2
  have : SimplyConnectedSpace R := F.simplyConnected _ hr1 hr2 hr3
  let γR : C(Circle, R) := ⟨fun z => ⟨f (γ z), hR (γ z).2⟩, by fun_prop⟩
  have hRP : R ⊆ P.side := fun x hx =>
    (connectedComponentIn_subset F.regionSet (f (γ 1)) hx).1.le
  let ι : C(R, P.side) := ⟨inclusion hRP, continuous_inclusion hRP⟩
  have hmove : ∀ (t : ℝ) x, 0 ≤ t → x ∈ P.side → Φ (-(t * (b / 2))) (Ψ (t * (a / 2)) x) ∈ P.side :=
    fun t x ht hx => by
      have h : 0 ≤ P.height (Ψ (t * (a / 2)) x) :=
        (show 0 ≤ P.height x from hx).trans (hΨmono _ _ (mul_nonneg ht (half_pos ha).le))
      rcases h.eq_or_lt with h' | h'
      exacts [((hΦh _ _).2.2 h'.symm).ge, ((hΦh _ _).1.2 h').le]
  obtain ⟨y, hy⟩ := (nullhomotopic_of_simplyConnectedSpace γR).comp_right ι
  refine ⟨y, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun q =>
      ⟨Φ (-((q.1 : ℝ) * (b / 2))) (Ψ ((q.1 : ℝ) * (a / 2)) (γP q.2)), hmove _ _ q.1.2.1 (γP q.2).2⟩
    continuous_toFun := by
      refine (hΦ.comp (Continuous.prodMk ?_ (hΨ.comp (Continuous.prodMk ?_ ?_)))).subtype_mk _ <;>
        fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [hΦ0, hΨ0])
    map_one_left := fun z => Subtype.ext (by simp [ι, γR, f, he]) }⟩ hy⟩

/-- A component of the edge of a core in a lowered side that misses the squares, in which each
point taken away reaches the edge of the piece through such points, is a disc. -/
theorem nonempty_homeomorph_edge_lowered (hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l)
    (hlP : ∀ x, 0 ≤ l x → 0 ≤ P.height x) (hsq : ∀ D ∈ F.squares, ∀ x ∈ D, l x < 0)
    (htr : ∀ x, F.core i x = 0 → l x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (l y, F.core i y)) x))
    (hpath : ∀ y, F.core i y = 0 → 0 ≤ P.height y → l y < 0 → ∃ C : Set N, IsPreconnected C ∧
      y ∈ C ∧ C ⊆ {z | F.core i z = 0 ∧ l z < 0} ∧ ∃ z ∈ C, P.height z = 0)
    {x : N} (hx : F.core i x = 0) (hxl : 0 ≤ l x) :
    Nonempty (connectedComponentIn {y | F.core i y = 0 ∧ 0 ≤ l y} x ≃ₜ
      closedBall (0 : ℂ) 1) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := (F.isStage i).isCompactSide.contMDiff
  have hreg := (F.isStage i).isCompactSide.regular
  set Z : Set N := {y | F.core i y = 0}
  set A : Set N := {y | F.core i y = 0 ∧ 0 ≤ l y}
  set Y := connectedComponentIn Z x
  have hA : IsClosed A := (isClosed_eq hk.continuous continuous_const).inter
    (isClosed_le continuous_const hl.continuous)
  have hYZ : Y ⊆ Z := connectedComponentIn_subset Z x
  have hxY : x ∈ Y := mem_connectedComponentIn hx
  have hEY : {y | 0 ≤ P.height y ∧ F.core i y = 0} ⊆ Y :=
    (F.isConnected_edge_core i).2.subset_connectedComponentIn ⟨hlP x hxl, hx⟩ fun y hy => hy.2
  have hAY : A ⊆ Y := fun y hy => hEY ⟨hlP y hy.2, hy.1⟩
  have hcomp : ∀ y ∈ A, connectedComponentIn A y ⊆ Y ∧ IsClosed (connectedComponentIn A y) :=
    fun y hy => ⟨(connectedComponentIn_subset A y).trans hAY, isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hy))
        (closure_minimal (connectedComponentIn_subset A y) hA))⟩
  -- near a point of the edge of the core what is left is connected
  have hlocA : ∀ z ∈ A, ∀ᶠ y in 𝓝 z, y ∈ A → y ∈ connectedComponentIn A z := by
    intro z hz
    rcases hz.2.eq_or_lt with h | h
    · obtain ⟨W, hW, hzW, -, -, -, hbox⟩ := exists_submersion_box (hl.prodMk_space hk)
        (htr z hz.1 h.symm) (U := univ) univ_mem
      filter_upwards [hW.mem_nhds hzW] with y hy hyA
      exact (hbox (Ici 0 ×ˢ {0}) ((convex_Ici 0).prod (convex_singleton 0))).1
        |>.subset_connectedComponentIn ⟨hzW, hz.2, hz.1⟩
          (show W ∩ _ ⊆ A from fun w hw => ⟨hw.2.2, hw.2.1⟩)
        ⟨hy, hyA.2, hyA.1⟩
    · obtain ⟨W, hW, hzW, hWU, hconn⟩ := exists_preconnected_zeros hk (hreg z hz.1)
        ((isOpen_lt continuous_const hl.continuous).mem_nhds h)
      filter_upwards [hW.mem_nhds hzW] with y hy hyA
      exact hconn.subset_connectedComponentIn ⟨hzW, hz.1⟩
        (show W ∩ _ ⊆ A from fun w hw => ⟨hw.2, (show 0 < l w from hWU hw.1).le⟩) ⟨hy, hyA.1⟩
  -- each of its components has a point of the lowered edge
  have hexit : ∀ y ∈ A, ∃ w ∈ connectedComponentIn A y, l w = 0 := by
    intro y hy
    by_contra! hne
    set Q := connectedComponentIn A y
    obtain ⟨hQY, hQc⟩ := hcomp y hy
    have hlocal : ∀ z ∈ Q, ∀ᶠ w in 𝓝 z, w ∈ Z → w ∈ Q := fun z hz => by
      have hzA := connectedComponentIn_subset A y hz
      filter_upwards [hlocA z hzA, hl.continuous.continuousAt.eventually_const_lt
        (hzA.2.lt_of_ne (hne z hz).symm)] with w hw hw0 hwZ
      rw [show Q = connectedComponentIn A z from connectedComponentIn_eq hz]
      exact hw ⟨hwZ, hw0.le⟩
    choose! U hUQ hU hzU using fun z (hz : z ∈ Q) => mem_nhds_iff.1 (hlocal z hz)
    obtain ⟨w₀, hw₀, hk₀⟩ := (F.isConnected_rim i).1
    have hw₀Y : w₀ ∈ Y := hEY ⟨hw₀.ge, hk₀⟩
    have hout : w₀ ∈ closure {w | P.height w < 0 ∧ F.core i w = 0} :=
      mem_closure_preimage_of_surjective
        (P.isCompactSide.contMDiff.prodMk_space hk) (F.core_transverse i w₀ hw₀ hk₀)
        ((convex_Iio 0).prod (convex_singleton 0)) (by simp [closure_prod_eq, hw₀, hk₀])
    obtain ⟨w, hwY, hw, hwk⟩ := mem_closure_iff_nhds.1 hout _
      (eventually_mem_component_zeros hk hw₀Y (hreg w₀ hk₀))
    have hYQ : Y ⊆ Q := by
      intro v hv
      by_contra hvQ
      obtain ⟨u, hu, huU, huQ⟩ := isPreconnected_connectedComponentIn
        (⋃ z ∈ Q, U z) Qᶜ (isOpen_biUnion hU) hQc.isOpen_compl
        (fun u hu => (em (u ∈ Q)).imp (fun h => mem_biUnion h (hzU u h)) id)
        ⟨y, hQY (mem_connectedComponentIn hy),
          mem_biUnion (mem_connectedComponentIn hy) (hzU y (mem_connectedComponentIn hy))⟩
        ⟨v, hv, hvQ⟩
      obtain ⟨z, hz, huz⟩ := mem_iUnion₂.1 huU
      exact huQ (hUQ z hz huz (hYZ hu))
    exact hw.not_ge (hlP w (connectedComponentIn_subset A y (hYQ (hwY hwk))).2)
  obtain ⟨hY, hYi, hYc, hns⟩ := F.isSurface_core_component i hx
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc
  have : ConnectedSpace Y :=
    isConnected_iff_connectedSpace.1 ⟨⟨x, hxY⟩, isPreconnected_connectedComponentIn⟩
  set Q := connectedComponentIn A x
  have hxA : x ∈ A := ⟨hx, hxl⟩
  obtain ⟨hQY, hQc⟩ := hcomp x hxA
  have hQA : Q ⊆ A := connectedComponentIn_subset A x
  obtain ⟨hQm, hQb⟩ := isTopologicalManifoldWithBoundary_corneredLevel (A := Q) (ι := Unit)
    (σ := fun _ => l) hk (fun _ => hl) (fun z hz => by
      have hz' := hQA hz
      have heq : Q = connectedComponentIn A z := connectedComponentIn_eq hz
      rcases hz'.2.eq_or_lt with h | h
      · filter_upwards [hlocA z hz'] with y hy
        exact ⟨fun hyQ => ⟨(hQA hyQ).1, fun _ _ => (hQA hyQ).2⟩,
          fun hy' => heq ▸ hy ⟨hy'.1, hy'.2 () h.symm⟩⟩
      · filter_upwards [hlocA z hz', hl.continuous.continuousAt.eventually_const_lt h] with y hy hy0
        exact ⟨fun hyQ => ⟨(hQA hyQ).1, fun _ _ => (hQA hyQ).2⟩,
          fun hy' => heq ▸ hy ⟨hy'.1, hy0.le⟩⟩)
    fun z hz c v => by
      have hz' := hQA hz
      by_cases h : l z = 0
      · obtain ⟨w, h1, h2⟩ := exists_mfderiv_pair ((hl z).mdifferentiableAt (by simp))
          ((hk z).mdifferentiableAt (by simp)) (htr z hz'.1 h) (v ()) c
        exact ⟨w, h2, fun _ _ => h1⟩
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (hreg z hz'.1) c
        exact ⟨w, hw, fun _ h' => absurd h' h⟩
  -- the closed surface less the component is connected
  set R : Set N := Y \ Q
  set Out : Set N := Y ∩ {y | P.height y < 0}
  have hOut : IsPreconnected Out := F.isPreconnected_core_out i hx (hlP x hxl)
  have hOutR : Out ⊆ R := fun y hy => ⟨hy.1, fun h => hy.2.not_ge (hlP y (hQA h).2)⟩
  have hlow : ∀ y ∈ Y, l y < 0 → ∃ T ⊆ R, IsPreconnected T ∧ y ∈ T ∧ (T ∩ Out).Nonempty := by
    intro y hy hly
    by_cases h0 : P.height y < 0
    · exact ⟨{y}, singleton_subset_iff.2 ⟨hy, fun h => hly.not_ge (hQA h).2⟩,
        isPreconnected_singleton, rfl, y, rfl, hy, h0⟩
    obtain ⟨C, hC, hyC, hCsub, z, hzC, hz0⟩ := hpath y (hYZ hy) (not_lt.1 h0) hly
    have hCY : C ⊆ Y := by
      rw [show Y = connectedComponentIn Z y from connectedComponentIn_eq hy]
      exact hC.subset_connectedComponentIn hyC fun v hv => (hCsub hv).1
    obtain ⟨W, hW, hzW, hWl, hB⟩ := exists_preconnected_zeros hk (hreg z (hCsub hzC).1)
      ((isOpen_lt hl.continuous continuous_const).mem_nhds (hCsub hzC).2)
    have hBY : W ∩ Z ⊆ Y := by
      rw [show Y = connectedComponentIn Z z from connectedComponentIn_eq (hCY hzC)]
      exact hB.subset_connectedComponentIn ⟨hzW, (hCsub hzC).1⟩ inter_subset_right
    refine ⟨C ∪ W ∩ Z, union_subset (fun w hw => ⟨hCY hw, fun h => ?_⟩)
      (fun w hw => ⟨hBY hw, fun h => ?_⟩), hC.union z hzC ⟨hzW, (hCsub hzC).1⟩ hB, .inl hyC, ?_⟩
    · exact (hCsub hw).2.not_ge (hQA h).2
    · exact (show l w < 0 from hWl hw.1).not_ge (hQA h).2
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (mem_closure_preimage_of_surjective
        (P.isCompactSide.contMDiff.prodMk_space hk) (F.core_transverse i z hz0 (hCsub hzC).1)
        ((convex_Iio 0).prod (convex_singleton 0))
        (by simp [closure_prod_eq, hz0, (hCsub hzC).1]) :
          z ∈ closure {w | P.height w < 0 ∧ F.core i w = 0}) W hW hzW
      exact ⟨w, .inr ⟨hw, hw'.2⟩, hBY ⟨hw, hw'.2⟩, hw'.1⟩
  have hreach : ∀ y ∈ R, ∃ T ⊆ R, IsPreconnected T ∧ y ∈ T ∧ (T ∩ Out).Nonempty := by
    rintro y ⟨hy, hyQ⟩
    rcases lt_or_ge (l y) 0 with hly | hly
    · exact hlow y hy hly
    have hyA : y ∈ A := ⟨hYZ hy, hly⟩
    have hdis : ∀ v ∈ connectedComponentIn A y, v ∉ Q := fun v hv hv' => hyQ (by
      rw [show Q = connectedComponentIn A y from
        (connectedComponentIn_eq hv').trans (connectedComponentIn_eq hv).symm]
      exact mem_connectedComponentIn hyA)
    obtain ⟨w, hw, hw0⟩ := hexit y hyA
    have hwk : F.core i w = 0 := (connectedComponentIn_subset A y hw).1
    obtain ⟨W, hW, hwW, hWQ, hB⟩ := exists_preconnected_zeros hk (hreg w hwk)
      (hQc.isOpen_compl.mem_nhds (hdis w hw))
    have hBY : W ∩ Z ⊆ Y := by
      rw [show Y = connectedComponentIn Z w from connectedComponentIn_eq ((hcomp y hyA).1 hw)]
      exact hB.subset_connectedComponentIn ⟨hwW, hwk⟩ inter_subset_right
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 (mem_closure_preimage_of_surjective
      (hl.prodMk_space hk) (htr w hwk hw0)
      ((convex_Iio 0).prod (convex_singleton 0)) (by simp [closure_prod_eq, hw0, hwk]) :
        w ∈ closure {v | l v < 0 ∧ F.core i v = 0}) W hW hwW
    obtain ⟨T, hTR, hT, hvT, hTo⟩ := hlow v (hBY ⟨hv, hv'.2⟩) hv'.1
    refine ⟨connectedComponentIn A y ∪ W ∩ Z ∪ T, union_subset (union_subset
      (fun u hu => ⟨(hcomp y hyA).1 hu, hdis u hu⟩) fun u hu => ⟨hBY hu, hWQ hu.1⟩) hTR,
      (isPreconnected_connectedComponentIn.union w hw (show w ∈ W ∩ Z from ⟨hwW, hwk⟩) hB).union v
        (.inr ⟨hv, hv'.2⟩) hvT hT, .inl (.inl (mem_connectedComponentIn hyA)), ?_⟩
    obtain ⟨u, hu, huo⟩ := hTo
    exact ⟨u, .inr hu, huo⟩
  have hR : IsPreconnected R := isPreconnected_of_forall_pair fun a ha b hb => by
    obtain ⟨T, hTR, hT, haT, u, hu, huo⟩ := hreach a ha
    obtain ⟨T', hTR', hT', hbT', v, hv, hvo⟩ := hreach b hb
    exact ⟨T ∪ Out ∪ T', union_subset (union_subset hTR hOutR) hTR', .inl (.inl haT), .inr hbT',
      (hT.union u hu huo hOut).union v (.inr hvo) hv hT'⟩
  -- read in the closed surface
  set Q' : Set Y := Subtype.val ⁻¹' Q
  let e : Q' ≃ₜ Q :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y, hQY y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have himg : Subtype.val '' Q' = Q := image_preimage_eq_of_subset fun y hy => ⟨⟨y, hQY hy⟩, rfl⟩
  have hRimg : Subtype.val '' Q'ᶜ = R := by
    ext y
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
  obtain ⟨d⟩ := nonempty_homeomorph_closedBall_of_loops_nullhomotopic hYi hns (Q := Q')
    (hQc.preimage continuous_subtype_val) (hQm.of_homeomorph e.symm)
    ⟨⟨⟨x, hxY⟩, mem_connectedComponentIn hxA⟩,
      IsInducing.subtypeVal.isPreconnected_image.1
        (himg.symm ▸ isPreconnected_connectedComponentIn)⟩
    (by
      obtain ⟨w, hw, hw0⟩ := hexit x hxA
      exact ⟨e.symm ⟨w, hw⟩, (mem_manifoldBoundary_iff_of_isOpenEmbedding
        e.symm.isOpenEmbedding ⟨w, hw⟩).2 (hQb.ge ⟨(), hw0⟩)⟩)
    (IsInducing.subtypeVal.isPreconnected_image.1 (hRimg.symm ▸ hR))
    fun γ => by
      have hQs : ∀ y : Q', (y.1 : N) ∈ P.side ∧ F.core i y.1 = 0 := fun y =>
        ⟨hlP _ (hQA y.2).2, (hQA y.2).1⟩
      let γQ : C(Circle, Q) := ⟨fun z => e (γ z), by fun_prop⟩
      let γP : C(Circle, P.side) := ⟨fun z => ⟨(γ z).1, (hQs (γ z)).1⟩, by fun_prop⟩
      let γC : C(Circle, {y | 0 ≤ P.height y ∧ 0 ≤ F.core i y}) :=
        ⟨fun z => ⟨(γ z).1, (hQs (γ z)).1, (hQs (γ z)).2.ge⟩, by fun_prop⟩
      let ι : C({y | 0 ≤ P.height y ∧ 0 ≤ F.core i y}, {y | 0 ≤ F.core i y}) :=
        ⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩
      exact ((F.isStage i).hasInjectiveEdge.discsRetreat.component ⟨x, rfl⟩).nullhomotopic
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(Q', Y)).comp γ) (ι.comp γC) (fun z => rfl)
        (((F.discsRetreat i).nullhomotopic γC γP (fun z => rfl) (F.nullhomotopic_side hlP hsq
          (P.isCompact_side.of_isClosed_subset hQc fun y hy => hlP y (hQA hy).2)
          isPreconnected_connectedComponentIn hQA γQ γP fun z => rfl)).comp_right ι)
  exact ⟨e.symm.trans d⟩

end Canon.Sutured.Frame

end
