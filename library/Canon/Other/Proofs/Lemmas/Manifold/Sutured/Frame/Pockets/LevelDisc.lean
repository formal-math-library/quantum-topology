import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Basic

/-!
# The disc at a level of a pocket

In a taut child with sutures the rim of what of the piece of a pocket is in a thin cut bounds a
disc in the edge off the sutures. It lies on the side of the pocket, so in its closure, and takes
along the connected parts of the pocket at this level that come to it.

## Main results

* `Canon.Sutured.Frame.IsPocket.frequently_exists_levelDisc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsPocket

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include h hφ hpos

/-- At arbitrarily small widths the rim of the piece bounds a disc in the level in the closure of
the pocket, which holds each connected part of the pocket at this level that comes to it. -/
theorem frequently_exists_levelDisc (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) :
    ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ g D : ℂ → N, IsDiscMap g ∧
      g '' closedBall 0 1 = F.openPiece φ z ∩ {y | 0 ≤ P.cutHeight φ δ y} ∧
      g '' sphere 0 1 = F.openPiece φ z ∩ {y | P.cutHeight φ δ y = 0} ∧
      IsDiscMap D ∧ D '' sphere 0 1 = g '' sphere 0 1 ∧
      D '' closedBall 0 1 ⊆ closure R ∩ {y | P.cutHeight φ δ y = 0} ∧
      ∀ Y, IsPreconnected Y → Y ⊆ R ∩ {y | P.cutHeight φ δ y = 0} →
        (closure Y ∩ D '' closedBall 0 1).Nonempty → Y ⊆ D '' closedBall 0 1 := by
  obtain ⟨ε, -, hε⟩ := hφ.exists_isAdmissibleWidth one_pos
  obtain ⟨η, hη, hreg⟩ := hpos.exists_regular hφ
  have hzU := h.mem.2
  have hzδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ P.cutHeight φ δ z := by
    filter_upwards [Ioc_mem_nhdsGT (show 0 < Piece.cutGauge φ z * P.height z from hzU)] with δ hδ
    exact sub_nonneg.2 hδ.2
  refine ((h.frequently_filling.and_eventually ((Filter.Eventually.and
    (Ioc_mem_nhdsGT (lt_min hε.1 hη) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (min ε η))
    ((hpos.eventually_exists_rim hφ).and ((hpos.eventually_component_eq hφ).and hzδ))))).mono ?_)
  rintro δ ⟨⟨W, hW, hWR⟩, hδ, hrim, hcomp, hz0⟩
  have hw : P.IsAdmissibleWidth φ δ :=
    ⟨hδ.1, fun d hd => hε.2 d ⟨hd.1, hd.2.trans (hδ.2.trans (min_le_left _ _))⟩⟩
  have := Manifold.metrizableSpace (𝓡 3) N
  set K := F.openPiece φ z
  have hzK : z ∈ K := mem_openPiece h.mem
  have hKS : K ⊆ discSet P F.core F.disc ∩ P.openCut φ := connectedComponentIn_subset _ _
  obtain ⟨g, hg, hgi, hgr⟩ := hrim z h.mem h.core_free ⟨z, hzK, hz0⟩
  obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hw hz0
  obtain ⟨hQt, hQne⟩ := hchild Q ⟨δ, hQ⟩
  rw [hcomp z hz0] at hQs
  obtain ⟨U, hU, hQU, hUe⟩ := hQ.2.2.1
  have hKC : K ⊆ connectedComponentIn (P.openCut φ) z :=
    (F.isPreconnected_openPiece φ z).subset_connectedComponentIn hzK fun y hy => (hKS hy).2
  have hWQ : ∀ y ∈ W, y ∈ Q.side := fun y hy =>
    hQs ▸ ⟨hW.subset_component z hzK hy, hW.subset_cut hy⟩
  have hWe : ∀ y ∈ W, P.cutHeight φ δ y = 0 → y ∈ Q.edge := fun y hy hy0 =>
    hQ.edge_eq ▸ ⟨hWQ y hy, hy0⟩
  have hgQ : MapsTo g (closedBall 0 1) Q.side := fun w hw' =>
    hWQ _ (hW.subset (hgi.subset (mem_image_of_mem g hw')))
  have hnosut : ∀ y ∈ W, y ∉ Q.sutures := fun y hy hs => by
    have h1 : y ∈ Q.edge ∩ _ := hQ.sutures_eq ▸ hs
    have h2 : y ∈ Q.side ∩ _ := hQ.edge_eq ▸ h1.1
    simpa [show P.cutSign φ y = 0 from h1.2] using hW.sign_pos y hy h2.2
  have hrimQ : MapsTo g (sphere 0 1) (Q.edge \ Q.sutures) := fun w hw' => by
    have hk := hgr.subset (mem_image_of_mem g hw')
    have hkW := hW.subset ⟨hk.1, hk.2.ge⟩
    exact ⟨hWe _ hkW hk.2, hnosut _ hkW⟩
  obtain ⟨D, hD, hDm, hDrim⟩ := hQt.exists_disc_edge hN hQne hg.continuousOn hgQ
    (hg.injOn.mono sphere_subset_closedBall) hrimQ
  have hDe : MapsTo D (closedBall 0 1) Q.edge := fun w hw' => (hDm hw').1
  have hrimK : D '' sphere 0 1 = K ∩ {y | P.cutHeight φ δ y = 0} := hDrim.trans hgr
  have hQ0 : ∀ y ∈ Q.edge, P.cutHeight φ δ y = 0 ∧ y ∈ Q.side := fun y hy => by
    rw [hQ.edge_eq] at hy
    exact ⟨hy.2, hy.1⟩
  have hKedge : ∀ y ∈ Q.edge, y ∈ K ↔ y ∈ D '' sphere 0 1 := fun y hy => by
    rw [hrimK]
    exact ⟨fun hyK => ⟨hyK, (hQ0 y hy).1⟩, fun hy => hy.1⟩
  set E₀ := Q.edge \ D '' sphere 0 1
  set B := D '' ball 0 1
  obtain ⟨V₀, hV₀, hV₀e⟩ := hD.exists_isOpen_inter_eq Q.hasPlaneCharts_edge hDe
  have hBE : B ⊆ E₀ := by
    rintro _ ⟨w, hw', rfl⟩
    refine ⟨hDe (ball_subset_closedBall hw'), fun hs => ?_⟩
    obtain ⟨v, hv, hvw⟩ := hs
    have := hD.injOn (sphere_subset_closedBall hv) (ball_subset_closedBall hw') hvw
    exact (mem_ball_zero_iff.1 hw').ne (this ▸ mem_sphere_zero_iff_norm.1 hv)
  -- a connected part of the edge off the rim that meets the open disc lies in it
  have hclopen : ∀ S, IsPreconnected S → S ⊆ E₀ → (S ∩ B).Nonempty → S ⊆ B := by
    intro S hS hSE ⟨a, haS, haB⟩ b hb
    by_contra hbB
    have hbD : b ∉ D '' closedBall 0 1 := fun hm => hbB <| by
      rw [← ball_union_sphere, image_union] at hm
      exact hm.resolve_right (hSE hb).2
    obtain ⟨v, hvS, hv1, hv2⟩ := hS V₀ (D '' closedBall 0 1)ᶜ hV₀
      hD.isCompact_image.isClosed.isOpen_compl
      (fun v hv => by
        by_cases hvD : v ∈ D '' closedBall 0 1
        · rw [← ball_union_sphere, image_union] at hvD
          exact .inl (hV₀e.ge (hvD.resolve_right (hSE hv).2)).2
        · exact .inr hvD)
      ⟨a, haS, (hV₀e.ge haB).2⟩ ⟨b, hb, hbD⟩
    exact hv2 (image_mono ball_subset_closedBall (hV₀e.subset ⟨(hSE hvS).1, hv1⟩))
  -- the two sides of the piece near the rim
  have hbox : ∀ x ∈ D '' sphere 0 1, ∃ V ∈ 𝓝 x,
      (∀ c : ℝ, c ≠ 0 → IsPreconnected (V ∩ E₀ ∩ {y | 0 < c * (F.disc y).im})) ∧
      ∀ y ∈ V, y ∈ E₀ → (F.disc y).im ≠ 0 ∧ (y ∈ W ↔ 0 < s * (F.disc y).im) := by
    intro x hx
    rw [hrimK] at hx
    obtain ⟨hxK, hx0⟩ := hx
    have hxu : Piece.cutGauge φ x * P.height x = δ := sub_eq_zero.1 hx0
    have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞
        fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im) :=
      ((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff).prodMk_space
        (Complex.imCLM.contMDiff.comp F.contMDiff)
    have hsurj := (hreg x (hKS hxK).1.1.1 (hxu ▸ hδ.1)
      (hxu.le.trans (hδ.2.trans (min_le_right _ _)))).2.2.1 (hKS hxK).1
    have hxQ : x ∈ Q.side := hWQ x (hW.subset ⟨hxK, hx0.ge⟩)
    obtain ⟨V, hV, hxV, hVU, -, -, hb⟩ := exists_submersion_box hu hsurj
      (inter_mem (inter_mem (hW.eventually_near x hxK hx0.ge)
        (eventually_mem_openPiece hφ.contMDiff.continuous hxK h.core_free))
        (hU.mem_nhds (hQU hxQ)))
    have hE₀ : ∀ y ∈ V, y ∈ E₀ ↔
        Piece.cutGauge φ y * P.height y = δ ∧ (F.disc y).im ≠ 0 := by
      intro y hy
      constructor
      · rintro ⟨hye, hyr⟩
        exact ⟨sub_eq_zero.1 (hQ0 y hye).1,
          fun h0 => hyr ((hKedge y hye).1 ((hVU hy).1.2.2 h0))⟩
      · rintro ⟨hyu, hyd⟩
        have hye : y ∈ Q.edge := hQ.edge_eq ▸
          ⟨show 0 ≤ Q.height y from (hUe (hVU hy).2).symm ▸ (sub_eq_zero.2 hyu).ge,
            sub_eq_zero.2 hyu⟩
        exact ⟨hye, fun hr => hyd (by simp [show F.disc y = 1 from
          (hKS ((hKedge y hye).2 hr)).1.2])⟩
    refine ⟨V, hV.mem_nhds hxV, fun c hc => ?_, fun y hy hye => ⟨((hE₀ y hy).1 hye).2, ?_⟩⟩
    · have hhalf : Convex ℝ {a : ℝ | 0 < c * a} :=
        (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)
      convert (hb _ ((convex_singleton δ).prod hhalf)).1 using 1
      ext y
      constructor
      · rintro ⟨⟨hy, hye⟩, hyc⟩
        exact ⟨hy, ((hE₀ y hy).1 hye).1, hyc⟩
      · rintro ⟨hy, hyu, hyc⟩
        exact ⟨⟨hy, (hE₀ y hy).2 ⟨hyu, fun h0 => by simp [h0] at hyc⟩⟩, hyc⟩
    · have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
      exact ((hVU hy).1.1 (hQ0 y hye.1).1.ge).trans
        ⟨fun h' => h'.lt_of_ne (mul_ne_zero hs ((hE₀ y hy).1 hye).2).symm, le_of_lt⟩
  -- the open disc is on the side of the pocket
  have hnearball : ∀ x ∈ D '' sphere 0 1, ∀ V ∈ 𝓝 x, (V ∩ B).Nonempty := fun x hx V hV => by
    obtain ⟨w, hw', rfl⟩ := hx
    exact mem_closure_iff_nhds.1
      (hD.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hw').le) V hV
  have hW0 : ∀ y ∈ E₀, ∀ᶠ v in 𝓝 y, v ∈ Q.edge → (v ∈ W ↔ y ∈ W) := fun y hy => by
    have hyK : y ∉ K := fun hyK => hy.2 ((hKedge y hy.1).1 hyK)
    exact (hW.eventually_off y (hQ0 y hy.1).1.ge hyK).mono fun v hv hve => hv (hQ0 v hve).1.ge
  have hBW : B ⊆ W := by
    by_contra hno
    have hBW' : ∀ y ∈ B, y ∉ W := by
      intro y hy hyW
      refine hno fun b hb => ?_
      by_contra hbW
      obtain ⟨v, hvB, hv1, hv2⟩ := (isPreconnected_ball.image D
        (hD.continuousOn.mono ball_subset_closedBall))
        (interior {v | v ∈ Q.edge → v ∈ W}) Wᶜ isOpen_interior hW.isClosed.isOpen_compl
        (fun v hv => (em (v ∈ W)).imp (fun hvW => mem_interior_iff_mem_nhds.2
          ((hW0 v (hBE hv)).mono fun u hu hue => (hu hue).2 hvW)) id)
        ⟨y, hy, mem_interior_iff_mem_nhds.2 ((hW0 y (hBE hy)).mono fun u hu hue => (hu hue).2 hyW)⟩
        ⟨b, hb, hbW⟩
      exact hv2 (interior_subset (s := {v | v ∈ Q.edge → v ∈ W}) hv1 (hBE hvB).1)
    -- else the disc and the filling would be all of the edge of the child
    have hopen : ∀ y ∈ Q.edge, y ∈ D '' closedBall 0 1 ∪ W →
        ∀ᶠ v in 𝓝 y, v ∈ Q.edge → v ∈ D '' closedBall 0 1 ∪ W := by
      intro y hye hy
      by_cases hyr : y ∈ D '' sphere 0 1
      · obtain ⟨V, hV, hVc, hVs⟩ := hbox y hyr
        obtain ⟨b, hbV, hbB⟩ := hnearball y hyr V hV
        filter_upwards [hV] with v hv hve
        by_cases hvr : v ∈ D '' sphere 0 1
        · exact .inl (image_mono sphere_subset_closedBall hvr)
        refine (em (0 < s * (F.disc v).im)).elim (fun hp => .inr ((hVs v hv ⟨hve, hvr⟩).2.2 hp))
          fun hn => .inl (image_mono ball_subset_closedBall ?_)
        have hneg : ∀ u ∈ V, u ∈ E₀ → ¬ 0 < s * (F.disc u).im →
            0 < -s * (F.disc u).im := fun u hu hue hnp => by
          have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
          have := mul_ne_zero hs (hVs u hu hue).1
          rw [neg_mul]
          exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hnp) this)
        have hs : -s ≠ 0 := neg_ne_zero.2 fun hs => by simpa [hs] using h.mul_self_sign
        exact hclopen _ (hVc (-s) hs) (fun u hu => hu.1.2)
          ⟨b, ⟨⟨hbV, hBE hbB⟩, hneg b hbV (hBE hbB) fun hp =>
            hBW' b hbB ((hVs b hbV (hBE hbB)).2.2 hp)⟩, hbB⟩
          ⟨⟨hv, hve, hvr⟩, hneg v hv ⟨hve, hvr⟩ hn⟩
      rcases hy with hy | hy
      · rw [← ball_union_sphere, image_union] at hy
        filter_upwards [hV₀.mem_nhds (hV₀e.ge (hy.resolve_right hyr)).2] with v hv hve
        exact .inl (image_mono ball_subset_closedBall (hV₀e.subset ⟨hve, hv⟩))
      · exact (hW0 y ⟨hye, hyr⟩).mono fun v hv hve => .inr ((hv hve).2 hy)
    obtain ⟨x, hx⟩ := hQne
    set Z := D '' closedBall 0 1 ∪ W
    have hxn : x ∉ Z := fun hxZ => hxZ.elim
      (fun ⟨w, hw', hwx⟩ => (hDm hw').2 (hwx ▸ hx)) fun hxW => hnosut x hxW hx
    obtain ⟨w, hwS, hw1, hw2⟩ := (hQ.isConnected_edge hφ hm hE).isPreconnected
      (interior {v | v ∈ Q.edge → v ∈ Z}) Zᶜ isOpen_interior
      (hD.isCompact_image.isClosed.union hW.isClosed).isOpen_compl
      (fun v hv => (em (v ∈ Z)).imp
        (fun hvZ => mem_interior_iff_mem_nhds.2 (hopen v hv hvZ)) id)
      ⟨D 0, hDe (mem_closedBall_self zero_le_one), mem_interior_iff_mem_nhds.2
        (hopen _ (hDe (mem_closedBall_self zero_le_one))
          (.inl (mem_image_of_mem D (mem_closedBall_self zero_le_one))))⟩
      ⟨x, hx.1, hxn⟩
    exact hw2 (interior_subset (s := {v | v ∈ Q.edge → v ∈ Z}) hw1 hwS)
  have hBR : B ⊆ R := fun y hy =>
    (hWR.le (show y ∈ W \ K from ⟨hBW hy, fun hyK => (hBE hy).2
      ((hKedge y (hBE hy).1).1 hyK)⟩)).1
  refine ⟨g, D, hg, hgi, hgr, hD, hDrim, ?_, fun Y hY hYR ⟨x, hxY, hxD⟩ => ?_⟩
  · rintro _ ⟨w, hw', rfl⟩
    exact ⟨closure_mono hBR (hD.mem_closure_image_ball (mem_closedBall_zero_iff.1 hw')),
      (hQ0 _ (hDe hw')).1⟩
  have hYE : Y ⊆ E₀ := fun y hy => by
    have hyR := hYR hy
    have hyW : y ∈ W \ K := hWR.ge ⟨hyR.1, hyR.2.ge⟩
    exact ⟨hWe y hyW.1 hyR.2, fun hr => hyW.2 (hrimK ▸ hr).1⟩
  refine (hclopen Y hY hYE ?_).trans (image_mono ball_subset_closedBall)
  rw [← ball_union_sphere, image_union] at hxD
  rcases hxD with hxB | hxr
  · obtain ⟨y, hy, hyY⟩ := mem_closure_iff.1 hxY _ hV₀ (hV₀e.ge hxB).2
    exact ⟨y, hyY, hV₀e.subset ⟨(hYE hyY).1, hy⟩⟩
  · obtain ⟨V, hV, hVc, hVs⟩ := hbox x hxr
    obtain ⟨b, hbV, hbB⟩ := hnearball x hxr V hV
    obtain ⟨y, hyV, hyY⟩ := mem_closure_iff_nhds.1 hxY V hV
    have hpos : ∀ u ∈ V, u ∈ E₀ → u ∈ W → 0 < s * (F.disc u).im :=
      fun u hu hue huW => (hVs u hu hue).2.1 huW
    have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
    exact ⟨y, hyY, hclopen _ (hVc s hs) (fun u hu => hu.1.2)
      ⟨b, ⟨⟨hbV, hBE hbB⟩, hpos b hbV (hBE hbB) (hBW hbB)⟩, hbB⟩
      ⟨⟨hyV, hYE hyY⟩, hpos y hyV (hYE hyY)
        (hWR.ge ⟨(hYR hyY).1, (hYR hyY).2.ge⟩).1⟩⟩

end Canon.Sutured.Frame.IsPocket

end
