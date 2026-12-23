import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Local
import Canon.Other.Proofs.Lemmas.Topology.SidedPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Basic

/-!
# Sides at crossings, and pockets that stay

At a crossing each side of the sheet is one component of the discs off the sheet, so whether a
union of such components holds a side is the same along an arc. What moves in a rerouting can be
left only at the arcs of the patches. A pocket stays one in a frame with the same discs near its
piece.

## Main results

* `Canon.Sutured.Frame.IsTransversal.exists_side`
* `Canon.Sutured.Frame.IsReroute.subset_or_disjoint_moved`
* `Canon.Sutured.Frame.IsPocket.congr`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

omit [T2Space N] in
/-- Near a crossing each side of the sheet in the discs is not empty and lies in one component of
the discs off the sheet. -/
theorem IsTransversal.exists_side (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) {x : N}
    (hx : x ∈ discSet P F.core F.disc) (h1 : φ x = 1) {c : ℝ} (hc : c ≠ 0) :
    ∃ W ∈ 𝓝 x, x ∈ closure {y ∈ discSet P F.core F.disc | 0 < c * (φ y).im} ∧
      ∀ y ∈ W ∩ discSet P F.core F.disc, ∀ y' ∈ W ∩ discSet P F.core F.disc,
        0 < c * (φ y).im → 0 < c * (φ y').im →
          y' ∈ connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) y := by
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hdx : (F.disc x).im = 0 := by simp [show F.disc x = 1 from hx.2]
  have hneg : ∀ i, F.core i x < 0 := fun i => lt_of_le_of_ne (hx.1.2 i) fun h0 =>
    hpos.off_cores i x hx.1.1 h0.ge h1
  obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox (hφ.contMDiff_im.prodMk_space hd) hx.1.1
    (fun _ => hpos.transverse x hx h1) (fun h0 => hpos.transverse_edge x hx h0 h1)
    (F.eventually_mem_discSet_iff hx)
  have hC : Convex ℝ ({a : ℝ | 0 < c * a} ×ˢ ({0} : Set ℝ)) :=
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)).prod (convex_singleton 0)
  have h0 : (0 : ℝ) ∈ closure {a : ℝ | 0 < c * a} := by
    refine mem_closure_of_tendsto (f := fun t => t * c) (b := 𝓝[>] (0 : ℝ))
      (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul c)).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show 0 < c * (t * c)
    nlinarith [mul_pos ht (mul_self_pos.2 hc)]
  obtain ⟨hH, hHcl⟩ := hbox _ hC
  set H := {y | y ∈ W ∧ 0 < P.height y ∧
    ((φ y).im, (F.disc y).im) ∈ {a : ℝ | 0 < c * a} ×ˢ ({0} : Set ℝ)}
  have hHS : ∀ y ∈ H, y ∈ discSet P F.core F.disc ∧ 0 < c * (φ y).im := fun y hy =>
    ⟨(hWU hy.1).2 ⟨hy.2.1.le, fun i hi => absurd hi (hneg i).ne, hy.2.2.2⟩, hy.2.2.1⟩
  refine ⟨W, hW.mem_nhds hxW, closure_mono hHS (hHcl x hxW
    hx.1.1 (by rw [closure_prod_eq, closure_singleton, h1]; exact ⟨by simpa using h0, hdx⟩)), ?_⟩
  intro y hy y' hy' hyc hyc'
  have hmem : ∀ v ∈ W ∩ discSet P F.core F.disc, 0 < c * (φ v).im → v ∈ closure H :=
    fun v hv hvc => hHcl v hv.1 hv.2.1.1 (by
      rw [closure_prod_eq, closure_singleton]
      exact ⟨subset_closure hvc, by simp [show F.disc v = 1 from hv.2.2]⟩)
  have hoff : ∀ v, v ∈ discSet P F.core F.disc → 0 < c * (φ v).im →
      v ∈ discSet P F.core F.disc \ φ ⁻¹' {1} := fun v hv hvc =>
    ⟨hv, fun h => by simp [show φ v = 1 from h] at hvc⟩
  refine (hH.subset_closure (t := insert y (insert y' H))
    ((subset_insert y' H).trans (subset_insert y _))
    (insert_subset (hmem y hy hyc) (insert_subset (hmem y' hy' hyc') subset_closure)))
    |>.subset_connectedComponentIn (mem_insert y _)
      (insert_subset (hoff y hy.2 hyc) (insert_subset (hoff y' hy'.2 hyc') fun v hv =>
        hoff v (hHS v hv).1 (hHS v hv).2)) (mem_insert_of_mem y (mem_insert y' H))

variable {b : N → ℝ} {s : ℝ} {D B G X : Set N}

/-- The part that goes can be left in the discs only at the arcs of the patches. -/
theorem IsReroute.eventually_mem_moved_iff (h : F.IsReroute b s D B G X) {x : N}
    (hxBG : x ∉ B ∩ G) :
    ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → (y ∈ D \ B ↔ x ∈ D \ B) := by
  by_cases hxD : x ∈ D
  · by_cases hxB : x ∈ B
    · filter_upwards [F.eventually_mem_of_mem_discs h.mem_discs hxD,
        h.eventually_kept x ⟨hxB, fun hG => hxBG ⟨hxB, hG⟩⟩] with y hyD hy hyd
      exact iff_of_false (fun hm => hm.2 (hy (hyD hyd))) fun hm => hm.2 hxB
    · filter_upwards [F.eventually_mem_of_mem_discs h.mem_discs hxD,
        h.isClosed_kept.isOpen_compl.mem_nhds hxB] with y hyD hyB hyd
      exact iff_of_true ⟨hyD hyd, hyB⟩ ⟨hxD, hxB⟩
  · filter_upwards [(F.isCompact_of_mem_discs h.mem_discs).isClosed.isOpen_compl.mem_nhds hxD]
      with y hy _
    exact iff_of_false (fun hm => hy hm.1) fun hm => hxD hm.1

/-- A connected part of the discs off the arcs of the patches goes or stays. -/
theorem IsReroute.subset_or_disjoint_moved (h : F.IsReroute b s D B G X) {C : Set N}
    (hC : IsPreconnected C) (hCd : C ⊆ discSet P F.core F.disc) (hCG : Disjoint C (B ∩ G)) :
    C ⊆ D \ B ∨ Disjoint C (D \ B) := by
  refine or_iff_not_imp_right.2 fun hn y hy => ?_
  obtain ⟨x, hx, hxm⟩ := not_disjoint_iff.1 hn
  refine (hC.mem_iff_of_eventually (fun v hv => ?_) hx hy).1 hxm
  filter_upwards [nhdsWithin_le_nhds (h.eventually_mem_moved_iff
    (disjoint_left.1 hCG hv)), self_mem_nhdsWithin] with w hw hwC
  exact hw (hCd hwC)

/-- With the same discs near its closure a piece stays a piece. -/
theorem openPiece_congr {F' : Frame O P} (hφ : Continuous φ) {z : N}
    (hz : z ∈ discSet P F.core F.disc ∩ P.openCut φ)
    (hfree : ∀ i, Disjoint (F.openPiece φ z) {y | F.core i y = 0})
    (hag : ∀ x ∈ closure (F.openPiece φ z), ∀ᶠ y in 𝓝 x,
      y ∈ discSet P F'.core F'.disc ↔ y ∈ discSet P F.core F.disc) :
    F'.openPiece φ z = F.openPiece φ z := by
  have hsub : F.openPiece φ z ⊆ discSet P F'.core F'.disc ∩ P.openCut φ := fun x hx =>
    ⟨(hag x (subset_closure hx)).self_of_nhds.2 (F.openPiece_subset φ z hx).1,
      (F.openPiece_subset φ z hx).2⟩
  refine Subset.antisymm (fun x hx => ?_) ((F.isPreconnected_openPiece φ z
    ).subset_connectedComponentIn (mem_openPiece hz) hsub)
  refine ((F'.isPreconnected_openPiece φ z).mem_iff_of_eventually (fun v hv => ?_)
    (mem_openPiece ⟨(hsub (mem_openPiece hz)).1, hz.2⟩) hx).1 (mem_openPiece hz)
  have hvU := (F'.openPiece_subset φ z hv).2
  by_cases hvK : v ∈ F.openPiece φ z
  · filter_upwards [nhdsWithin_le_nhds (hag v (subset_closure hvK)),
      nhdsWithin_le_nhds (eventually_mem_openPiece hφ hvK hfree), self_mem_nhdsWithin]
      with y hy hyK hy'
    exact iff_of_true (hyK.2 (by
      simp [show F.disc y = 1 from (hy.1 (F'.openPiece_subset φ z hy').1).2])) hvK
  · filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds
      fun hc => hvK (closure_openPiece_inter ⟨hc, hvU⟩))] with y hy
    exact iff_of_false (fun hyK => hy (subset_closure hyK)) hvK

/-- A pocket stays one in a frame with the same cores, with the same discs near the closure of
its piece and the same disc map near the piece. -/
theorem IsPocket.congr {F' : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
    (h : F.IsPocket φ z s σ R) (hφ : Continuous φ) {e : Fin F'.card ≃ Fin F.card}
    (he : ∀ i, F'.core i = F.core (e i))
    (hag : ∀ x ∈ closure (F.openPiece φ z), ∀ᶠ y in 𝓝 x,
      y ∈ discSet P F'.core F'.disc ↔ y ∈ discSet P F.core F.disc)
    (hgerm : ∀ x ∈ F.openPiece φ z, F'.disc =ᶠ[𝓝 x] F.disc) :
    F'.IsPocket φ z s σ R := by
  have hK := openPiece_congr (F' := F') hφ h.mem h.core_free hag
  refine ⟨⟨(hag z (subset_closure (mem_openPiece h.mem))).self_of_nhds.2 h.mem.1, h.mem.2⟩,
    fun i => by rw [hK, he i]; exact h.core_free (e i), h.sign_eq, h.sutureSign_eq,
    hK.symm ▸ h.subset, h.frequently_filling.mono ?_⟩
  rintro δ ⟨W, hW, hWR⟩
  rw [hK]
  refine ⟨W, ⟨hW.isClosed, hW.subset_cut, hW.subset, hW.subset_component, fun x hx hxδ => ?_,
    hW.eventually_off, hW.sign_pos, hW.discsRetreat⟩, hWR⟩
  filter_upwards [hW.eventually_near x hx hxδ, hgerm x hx] with y hy hy' h0
  rw [hy']
  exact hy h0

end Canon.Sutured.Frame

end
