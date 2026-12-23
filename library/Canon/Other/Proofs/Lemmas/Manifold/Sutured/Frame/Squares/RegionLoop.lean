import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Regions
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.BottomLoop
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.GateWords
import Canon.Other.Proofs.Lemmas.Topology.LoopsFromSide

/-!
# Paths in the discs beside a region

A path in the discs off the edge and the cores and one in the regions with the same ends lie in the
closure of one region, if the second starts and arrives on one side of the first. The region is
simply connected, so they are homotopic in the piece.

## Main results

* `Canon.Sutured.Frame.homotopic_of_beside`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} (F : Frame O P)

/-- A path in the discs is homotopic in the piece to one in the regions with the same ends that
starts and arrives on the same side of it. -/
theorem homotopic_of_beside {p q : P.side} (γ c : Path p q)
    (hγ : ∀ t, (γ t : N) ∈ discSet P F.core F.disc ∧ 0 < P.height (γ t : N) ∧
      ∀ i, F.core i (γ t : N) < 0)
    (hc : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → (c t : N) ∈ F.regionSet)
    {τ : ℝ} (h0 : ∀ᶠ t in 𝓝[≠] (0 : I), 0 < τ * (F.disc (c t : N)).im)
    (h1 : ∀ᶠ t in 𝓝[≠] (1 : I), 0 < τ * (F.disc (c t : N)).im) : γ.Homotopic c := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := P.isCompactSide.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace P.side := this
  have hγc : Continuous fun t => (γ t : N) := continuous_subtype_val.comp γ.continuous
  have hcc : Continuous fun t => (c t : N) := continuous_subtype_val.comp c.continuous
  have hpos : IsOpen {y : N | 0 < τ * (F.disc y).im} := isOpen_lt continuous_const
    (continuous_const.mul (Complex.continuous_im.comp F.contMDiff.continuous))
  set U₀ : Set N := {y | 0 < P.height y ∧ ∀ i, F.core i y < 0}
  have hU₀ : IsOpen U₀ := by
    rw [show U₀ = {y | 0 < P.height y} ∩ ⋂ i, {y | F.core i y < 0} by ext; simp [U₀]]
    exact (isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const)
  -- the middle of the second path
  obtain ⟨δ, hδ, hδ0⟩ := Metric.mem_nhdsWithin_iff.1 h0
  obtain ⟨ε, hε, hε1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set J : Set I := {t | δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - ε}
  have hJ : IsCompact J := ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)).isCompact
  obtain ⟨A, B, hA, hB, hγA, hJB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range hγc) (hJ.image hcc) <| disjoint_left.2 <| by
      rintro _ ⟨s, rfl⟩ ⟨t, ht, hst⟩
      exact (hc t (hδ.trans_le ht.1) (by linarith [ht.2])).2.2
        ((congrArg F.disc hst).trans (hγ s).1.2)
  set ρ := connectedComponentIn F.regionSet (c ⟨1 / 2, by norm_num, by norm_num⟩ : N)
  have hρsub : ρ ⊆ F.regionSet := connectedComponentIn_subset _ _
  have hρP : ρ ⊆ P.side := fun y hy => (hρsub hy).1.le
  set R : Set N := ρ ∩ ({y | 0 < τ * (F.disc y).im} ∪ B)
  have hR : IsOpen R := F.isOpen_regionSet.connectedComponentIn.inter (hpos.union hB)
  have hcρ : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → (c t : N) ∈ ρ := fun t ht0 ht1 => by
    have hI : IsPreconnected {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        show Subtype.val '' {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < 1} = Ioo (0 : ℝ) 1 by
          ext u
          exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv,
            fun hu => ⟨⟨u, hu.1.le, hu.2.le⟩, hu, rfl⟩⟩]
      exact isPreconnected_Ioo
    exact (hI.image _ hcc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem (fun t => (c t : N))
        (show (⟨1 / 2, by norm_num, by norm_num⟩ : I) ∈ {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < 1} from
          ⟨by norm_num, by norm_num⟩))
      (show _ ⊆ F.regionSet from image_subset_iff.2 fun s hs => hc s hs.1 hs.2)
      (mem_image_of_mem (fun t => (c t : N)) ⟨ht0, ht1⟩)
  -- boxes along the first path
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hhalf : Convex ℝ {a : ℝ | 0 < τ * a} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ τ)
  have hτ : τ ≠ 0 := by
    obtain ⟨t, ht⟩ := h0.exists
    exact left_ne_zero_of_mul ht.ne'
  have hcl : (0 : ℝ) ∈ closure {a : ℝ | 0 < τ * a} := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    rcases hτ.lt_or_gt with hτ' | hτ'
    · exact ⟨-(r / 2), hrV (by simp [abs_of_pos hr, hr]),
        mul_pos_of_neg_of_neg hτ' (by linarith)⟩
    · exact ⟨r / 2, hrV (by simp [abs_of_pos hr, hr]), mul_pos hτ' (by linarith)⟩
  have hbox : ∀ t, ∀ V ∈ 𝓝 (γ t : N), ∃ W, IsOpen W ∧ (γ t : N) ∈ W ∧ W ⊆ V ∩ (A ∩ U₀) ∧
      IsPreconnected (W ∩ {y | 0 < τ * (F.disc y).im}) ∧
      ∀ s, (γ s : N) ∈ W → (γ s : N) ∈ closure (W ∩ {y | 0 < τ * (F.disc y).im}) := by
    intro t V hV
    obtain ⟨W, hW, htW, hWV, -, -, hbox⟩ := exists_submersion_box hd
      (surjective_mfderiv_of_ne_zero (F.regular _ (hγ t).1))
      (inter_mem hV ((hA.inter hU₀).mem_nhds ⟨hγA ⟨t, rfl⟩, (hγ t).2⟩))
    exact ⟨W, hW, htW, hWV, (hbox _ hhalf).1, fun s hs => (hbox _ hhalf).2 _ hs (by
      simpa [show F.disc (γ s) = 1 from (hγ s).1.2] using hcl)⟩
  have hreg : ∀ {W : Set N}, W ⊆ A ∩ U₀ →
      W ∩ {y | 0 < τ * (F.disc y).im} ⊆ F.regionSet := fun hW y hy =>
    ⟨(hW hy.1).2.1, (hW hy.1).2.2, fun h => by simpa [h] using hy.2⟩
  choose W hW htW hWU hWc hWcl using fun t => hbox t univ univ_mem
  have hWU' : ∀ t, W t ⊆ A ∩ U₀ := fun t => (hWU t).trans inter_subset_right
  have hin : ∀ {t : I} {y : N}, y ∈ W t → 0 < τ * (F.disc y).im → y ∈ ρ →
      W t ∩ {y | 0 < τ * (F.disc y).im} ⊆ ρ := fun {t y} hy hyτ hyρ => by
    rw [show ρ = connectedComponentIn F.regionSet y from connectedComponentIn_eq hyρ]
    exact (hWc t).subset_connectedComponentIn ⟨hy, hyτ⟩ (hreg (hWU' t))
  have hside : ∀ t, W t ∩ {y | 0 < τ * (F.disc y).im} ⊆ ρ := by
    have hconst : IsLocallyConstant fun t => W t ∩ {y | 0 < τ * (F.disc y).im} ⊆ ρ := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      filter_upwards [hγc.continuousAt.preimage_mem_nhds ((hW t).mem_nhds (htW t))] with s hs
      obtain ⟨y, ⟨hys, -⟩, hyt, hyτ⟩ := mem_closure_iff.1 (hWcl t s hs) (W s ∩ W t)
        ((hW s).inter (hW t)) ⟨htW s, hs⟩
      exact propext ⟨fun h => hin hyt hyτ (h ⟨hys, hyτ⟩), fun h => hin hys hyτ (h ⟨hyt, hyτ⟩)⟩
    have hp : W 0 ∩ {y | 0 < τ * (F.disc y).im} ⊆ ρ := by
      have hnear : ∀ᶠ t in 𝓝[≠] (0 : I), (c t : N) ∈ W 0 :=
        ((hcc.tendsto 0).eventually ((hW 0).mem_nhds (show (c 0 : N) ∈ W 0 by
          rw [c.source, ← γ.source]
          exact htW 0))).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ⟨ht, htτ⟩, hne, hlt⟩ := ((hnear.and h0).and
        (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
          (Iio_mem_nhds (show (0 : I) < 1 from zero_lt_one))))).exists
      exact hin ht htτ (hcρ t (lt_of_le_of_ne t.2.1 fun h => hne (Subtype.ext h.symm)) hlt)
    exact fun t => (hconst.apply_eq_of_preconnectedSpace 0 t).mp hp
  -- the loop
  have hend : ∀ t : I, t = 0 ∨ t = 1 ∨ (0 < (t : ℝ) ∧ (t : ℝ) < 1) := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · exact .inl (Subtype.ext h.symm)
    rcases t.2.2.eq_or_lt with h' | h'
    exacts [.inr (.inl (Subtype.ext h')), .inr (.inr ⟨h, h'⟩)]
  have hrange : ∀ x ∈ range (γ.trans c.symm), (∃ t, γ t = x) ∨
      ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ c t = x := by
    intro x hx
    rw [Path.trans_range, Path.symm_range] at hx
    rcases hx with h | ⟨t, rfl⟩
    · exact .inl h
    rcases hend t with rfl | rfl | h
    exacts [.inl ⟨0, by simp⟩, .inl ⟨1, by simp⟩, .inr ⟨t, h.1, h.2, rfl⟩]
  have hU₀x : ∀ x ∈ range (γ.trans c.symm), (x : N) ∈ U₀ := fun x hx => by
    rcases hrange x hx with ⟨t, rfl⟩ | ⟨t, h0', h1', rfl⟩
    exacts [(hγ t).2, ⟨(hc t h0' h1').1, (hc t h0' h1').2.1⟩]
  have hmid := hc ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hnull := homotopic_refl_of_localSide (R := Subtype.val ⁻¹' R) (fun y η hη =>
    Path.Homotopic.Quotient.eq.1 <| IsSimplyConnected.mk_eq_mk
      (isSimplyConnected_preimage_side (F.simplyConnected _ hmid.1 hmid.2.1 hmid.2.2) hρP)
      η (Path.refl y)
      (hη.trans (preimage_mono inter_subset_left))
      (range_subset_iff.2 fun _ => (η.source ▸ hη ⟨0, rfl⟩).1)) (γ.trans c.symm)
    (fun x hx V hV => by
    rw [nhds_subtype, mem_comap] at hV
    obtain ⟨V', hV', hVV⟩ := hV
    suffices h : ∃ W' ∈ 𝓝 (x : N), W' ⊆ V' ∧ IsPathConnected (W' ∩ R) by
      obtain ⟨W', hW', hW'V, hW'R⟩ := h
      refine ⟨Subtype.val ⁻¹' W', by rw [nhds_subtype]; exact preimage_mem_comap hW',
        (preimage_mono hW'V).trans hVV, ?_⟩
      rw [← preimage_inter]
      refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.2 ?_
      rwa [image_preimage_eq_of_subset]
      exact (inter_subset_right.trans inter_subset_left).trans
        (hρP.trans Subtype.range_coe.superset)
    rcases hrange x hx with ⟨t, rfl⟩ | ⟨t, h0', h1', rfl⟩
    · obtain ⟨W', hW', htW', hW'U, hW'c, hW'cl⟩ := hbox t (V' ∩ W t)
        (inter_mem hV' ((hW t).mem_nhds (htW t)))
      refine ⟨W', hW'.mem_nhds htW', fun y hy => (hW'U hy).1.1, ?_⟩
      rw [show W' ∩ R = W' ∩ {y | 0 < τ * (F.disc y).im} from Subset.antisymm
        (fun y hy => ⟨hy.1, hy.2.2.resolve_right (disjoint_left.1 hAB (hW'U hy.1).2.1)⟩)
        fun y hy => ⟨hy.1, hside t ⟨(hW'U hy.1).1.2, hy.2⟩, .inl hy.2⟩]
      exact (hW'.inter hpos).isConnected_iff_isPathConnected.1
        ⟨closure_nonempty_iff.1 ⟨_, hW'cl t htW'⟩, hW'c⟩
    · have htR : (c t : N) ∈ R := ⟨hcρ t h0' h1', by
        by_cases hδt : δ ≤ (t : ℝ)
        · by_cases hεt : (t : ℝ) ≤ 1 - ε
          · exact .inr (hJB (mem_image_of_mem _ ⟨hδt, hεt⟩))
          · exact .inl <| hε1 ⟨by
              rw [Metric.mem_ball, Subtype.dist_eq, Icc.coe_one, Real.dist_eq,
                abs_of_neg (by linarith)]
              linarith, fun h => h1'.ne (congrArg Subtype.val h)⟩
        · exact .inl <| hδ0 ⟨by
            rw [Metric.mem_ball, Subtype.dist_eq, Icc.coe_zero, Real.dist_eq,
              abs_of_pos (by linarith)]
            linarith, fun h => h0'.ne' (congrArg Subtype.val h)⟩⟩
      obtain ⟨W', hW's, hW', htW', hW'c⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance (c t : N) _
          (inter_mem hV' (hR.mem_nhds htR))
      refine ⟨W', hW'.mem_nhds htW', fun y hy => (hW's hy).1, ?_⟩
      rw [inter_eq_left.2 fun y hy => (hW's hy).2]
      exact hW'.isConnected_iff_isPathConnected.1 hW'c)
    (fun x hx => by
      obtain ⟨B', hB'U, hB', hxB', hs⟩ :=
        exists_isOpen_isSimplyConnected_subset (𝓡 3) (x : N) U₀ (hU₀.mem_nhds (hU₀x x hx))
      exact ⟨Subtype.val ⁻¹' B', (hB'.preimage continuous_subtype_val).mem_nhds hxB',
        fun u v η η' hη hη' => Path.Homotopic.Quotient.eq.1 <| IsSimplyConnected.mk_eq_mk
          (isSimplyConnected_preimage_side hs fun y hy => (hB'U hy).1.le) η η' hη hη'⟩)
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h := congrArg (fun z => z.trans (Path.Homotopic.Quotient.mk c))
    (Path.Homotopic.Quotient.eq.2 hnull)
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans] using h

end Canon.Sutured.Frame

end
