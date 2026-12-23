import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.TubeMove
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleSlide

/-!
# Moves in the chart of a handle that keep the piece

The moved piece is the outside of the unit cylinder in the chart of a handle, and its edge the
cylinder. So a diffeomorphism of the chart that keeps the cylinder, its sides and the signs of the
level moves the manifold keeping the moved piece and the parts of its edge. Where the filling,
moved back by such a map, is the piece, it has the signs of the piece.

## Main definitions

* `Canon.Sutured.KeepsPiece`

## Main results

* `Canon.Sutured.IsHandleChart.exists_keepsPiece`
* `Canon.Sutured.IsFilling.sign_of_keepsPiece`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}

/-- The map keeps the moved piece, and on its edge the signs of the suture function. -/
def KeepsPiece (ι : N → M) (P : Piece N) (G : M → M) : Prop :=
  (∀ y, G y ∈ ι '' P.side ↔ y ∈ ι '' P.side) ∧
    ∀ a ∈ P.edge, ∃ a' ∈ P.edge, G (ι a) = ι a' ∧
      (0 < P.sign a' ↔ 0 < P.sign a) ∧ (P.sign a' = 0 ↔ P.sign a = 0)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem keepsPiece_id : KeepsPiece ι P id :=
  ⟨fun _ => Iff.rfl, fun a ha => ⟨a, ha, rfl, Iff.rfl, Iff.rfl⟩⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem KeepsPiece.comp {G G' : M → M} (h : KeepsPiece ι P G) (h' : KeepsPiece ι P G') :
    KeepsPiece ι P (G ∘ G') := by
  refine ⟨fun y => (h.1 _).trans (h'.1 y), fun a ha => ?_⟩
  obtain ⟨a', ha', he, hs, hs0⟩ := h'.2 a ha
  obtain ⟨a'', ha'', he', hs', hs0'⟩ := h.2 a' ha'
  exact ⟨a'', ha'', (congrArg G he).trans he', hs'.trans hs, hs0'.trans hs0⟩

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The diffeomorphism of a filling as a partial homeomorphism. -/
theorem IsFilling.exists_partialHomeomorph [IsManifold (𝓡 3) ∞ M] (hQ : IsFilling ι γ P Q) :
    ∃ E : OpenPartialHomeomorph N M, P.side ⊆ E.source ∧ ⇑E = ι ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ E E.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ E.symm E.target := by
  obtain ⟨U, hU, hPU, hιe, hιs, hιd⟩ := hQ.exists_nhds
  have : Nonempty N := ⟨P.isConnected.nonempty.some⟩
  have hinj : InjOn ι U := injOn_iff_injective.2 hιe.injective
  let E : OpenPartialHomeomorph N M := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv ι U) hιs.continuousOn hιe.isOpenMap hU
  refine ⟨E, hPU, rfl, hιs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (map_nhds_and_contMDiffAt_invFunOn hU hιs hinj hy (hιd y hy)).2.contMDiffWithinAt

/-- The interior of the moved piece is the moved interior. -/
theorem IsFilling.mem_interior_image_iff (hQ : IsFilling ι γ P Q) {a : N} (ha : a ∈ P.side) :
    ι a ∈ interior (ι '' P.side) ↔ 0 < P.height a := by
  obtain ⟨E, hPE, hEι, -, -⟩ := hQ.exists_partialHomeomorph
  constructor <;> intro h
  · have hsub : E.source ∩ ι ⁻¹' interior (ι '' P.side) ⊆ P.side := fun z hz => by
      obtain ⟨w, hw, hwz⟩ := interior_subset hz.2
      exact E.injOn (hPE hw) hz.1 (by rw [hEι]; exact hwz) ▸ hw
    have hopen : IsOpen (E.source ∩ ι ⁻¹' interior (ι '' P.side)) :=
      hEι ▸ E.isOpen_inter_preimage isOpen_interior
    have := interior_maximal hsub hopen ⟨hPE ha, h⟩
    rwa [show interior P.side = _ from P.isCompactSide.interior_eq] at this
  · refine interior_maximal (image_mono fun w hw => (show 0 < P.height w from hw.2).le)
      (hEι ▸ E.isOpen_image_of_subset_source
        (E.open_source.inter P.isCompactSide.isOpen_pos) inter_subset_left)
      (mem_image_of_mem ι (show a ∈ E.source ∩ {w | 0 < P.height w} from ⟨hPE ha, h⟩))

namespace IsHandleChart

/-- The edge of the piece lies on the cylinder. -/
theorem norm_eq_one (h : IsHandleChart ι γ P Q x e τ) (hQ : IsFilling ι γ P Q) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) {a : N} (ha : a ∈ P.edge) (hae : ι a = e p) : ‖p.1‖ = 1 := by
  refine le_antisymm (not_lt.1 fun hlt => ?_)
    ((h.mem_side p hp).1 (hae ▸ mem_image_of_mem ι (show 0 ≤ P.height a from ha.ge)))
  have hO : IsOpen (handleBox ∩ {q : ℂ × ℝ | 1 < ‖q.1‖}) :=
    (isOpen_ball.prod isOpen_Ioo).inter (isOpen_lt continuous_const continuous_fst.norm)
  have hsub : e '' (handleBox ∩ {q : ℂ × ℝ | 1 < ‖q.1‖}) ⊆ ι '' P.side := by
    rintro _ ⟨q, hq, rfl⟩
    exact (h.mem_side q hq.1).2 (le_of_lt (show 1 < ‖q.1‖ from hq.2))
  have := interior_maximal hsub (h.isOpen_image hO inter_subset_left)
    (mem_image_of_mem e (show p ∈ _ from ⟨hp, hlt⟩))
  rw [← hae, hQ.mem_interior_image_iff (show 0 ≤ P.height a from ha.ge)] at this
  exact this.ne' ha

/-- The cylinder is on the edge of the piece. -/
theorem exists_edge (h : IsHandleChart ι γ P Q x e τ) (hQ : IsFilling ι γ P Q) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) (h1 : ‖p.1‖ = 1) : ∃ a ∈ P.edge, ι a = e p := by
  obtain ⟨a, ha, hae⟩ := (h.mem_side p hp).2 h1.ge
  refine ⟨a, ((show 0 ≤ P.height a from ha).eq_of_not_lt fun hpos => ?_).symm, hae⟩
  have hint := (hQ.mem_interior_image_iff ha).2 hpos
  rw [hae] at hint
  have hc : ContinuousAt (fun r : ℝ => (r • p.1, p.2)) 1 := by fun_prop
  have hbox : handleBox ∩ e ⁻¹' interior (ι '' P.side) ∈ 𝓝 ((1 : ℝ) • p.1, p.2) := by
    rw [one_smul]
    exact (h.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo)
      isOpen_interior).mem_nhds ⟨hp, hint⟩
  obtain ⟨r, hr, hr'⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (hc.preimage_mem_nhds hbox)).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hr2 := (h.mem_side _ hr.1).1 (interior_subset hr.2)
  rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hr'.1] at hr2
  linarith [hr'.2]

/-- A move of the chart that keeps the cylinder, its sides and the signs of the level keeps the
piece. -/
theorem exists_keepsPiece [T2Space M] (h : IsHandleChart ι γ P Q x e τ) (hQ : IsFilling ι γ P Q)
    (g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {C : Set (ℂ × ℝ)} (hC : IsCompact C) (hCb : C ⊆ handleBox)
    (hfix : ∀ p ∉ C, g p = p)
    (hcyl : ∀ p ∈ handleBox,
      (1 ≤ ‖(g p).1‖ ↔ 1 ≤ ‖p.1‖) ∧ (‖(g p).1‖ = 1 ↔ ‖p.1‖ = 1))
    (hlev : ∀ p ∈ handleBox, (0 < (g p).2 ↔ 0 < p.2) ∧ ((g p).2 = 0 ↔ p.2 = 0)) :
    ∃ G : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ p ∈ handleBox, G (e p) = e (g p)) ∧
      (∀ y ∉ e '' C, G y = y) ∧ KeepsPiece ι P G := by
  obtain ⟨E, hEs, hEe, hE, hE'⟩ := h.exists_partialHomeomorph
  obtain ⟨G, hGe, hGfix⟩ :=
    Chartwise.exists_diffeomorph_supported E hE hE' g hC (hEs.symm ▸ hCb) hfix
  rw [hEe] at hGfix
  have hGe' : ∀ p ∈ handleBox, G (e p) = e (g p) := fun p hp => by
    rw [← hEe]; exact hGe p (hEs ▸ hp)
  have hbox : ∀ p ∈ handleBox, g p ∈ handleBox := fun p hp => by
    by_cases hq : g p ∈ C
    · exact hCb hq
    · exact (g.injective (hfix _ hq)).symm ▸ hp
  refine ⟨G, hGe', hGfix, fun y => ?_, fun a ha => ?_⟩
  · by_cases hy : y ∈ e '' C
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hGe' p (hCb hp), h.mem_side _ (hbox p (hCb hp)), h.mem_side p (hCb hp)]
      exact (hcyl p (hCb hp)).1
    · rw [hGfix y hy]
  · by_cases hy : ι a ∈ e '' C
    · obtain ⟨p, hp, hpa⟩ := hy
      have hpb := hCb hp
      have h1 := h.norm_eq_one hQ hpb ha hpa.symm
      obtain ⟨a', ha', ha'e⟩ :=
        h.exists_edge hQ (hbox p hpb) ((hcyl p hpb).2.2 h1)
      obtain ⟨hs, hs0⟩ := h.sign_edge p hpb a ha hpa.symm
      obtain ⟨hs', hs0'⟩ := h.sign_edge _ (hbox p hpb) a' ha' ha'e
      exact ⟨a', ha', by rw [← hpa, hGe' p hpb, ha'e],
        hs'.trans ((hlev p hpb).1.trans hs.symm), hs0'.trans ((hlev p hpb).2.trans hs0.symm)⟩
    · exact ⟨a, ha, hGfix _ hy, Iff.rfl, Iff.rfl⟩

end IsHandleChart

/-- Where a map that keeps the piece leads off the closed handles, the filling read through it has
the signs of the piece. -/
theorem IsFilling.sign_of_keepsPiece (hQ : IsFilling ι γ P Q) {G : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hG : KeepsPiece ι P G) {E : OpenPartialHomeomorph N M} (hPE : P.side ⊆ E.source)
    (hEι : ⇑E = ι) {y : N} (hy : y ∈ E.source)
    (hfar : G (ι y) ∉ closure (Q.side \ ι '' P.side)) :
    ((0 < Q.height (G (ι y)) ↔ 0 < P.height y) ∧ (Q.height (G (ι y)) = 0 ↔ P.height y = 0)) ∧
      (P.height y = 0 →
        (0 < Q.sign (G (ι y)) ↔ 0 < P.sign y) ∧ (Q.sign (G (ι y)) = 0 ↔ P.sign y = 0)) := by
  set z := G (ι y)
  set A := ι '' P.side
  have hside : Q.side =ᶠ[𝓝 z] A := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hfar] with w hw
    exact propext ⟨fun hwQ => by_contra fun hwA => hw (subset_closure ⟨hwQ, hwA⟩),
      fun hwA => hQ.subset hwA⟩
  have hmem : y ∈ P.side ↔ z ∈ A := by
    rw [hG.1]
    exact ⟨mem_image_of_mem ι, fun ⟨a, ha, hay⟩ =>
      E.injOn (hPE ha) hy (by rw [hEι]; exact hay) ▸ ha⟩
  have hint : z ∈ interior A ↔ 0 < P.height y := by
    constructor <;> intro h
    · have hyA : y ∈ P.side := hmem.2 (interior_subset h)
      refine (hQ.mem_interior_image_iff hyA).1 ?_
      exact interior_maximal (fun w hw => (hG.1 w).1 (interior_subset (s := A) hw))
        (isOpen_interior.preimage G.continuous) h
    · have hsub : G '' interior A ⊆ A := image_subset_iff.2 fun w hw =>
        (hG.1 w).2 (interior_subset hw)
      exact interior_maximal hsub (G.toHomeomorph.isOpenMap _ isOpen_interior)
        (mem_image_of_mem G ((hQ.mem_interior_image_iff h.le).2 h))
  have hQint : z ∈ interior Q.side ↔ z ∈ interior A := by
    simp only [mem_interior_iff_mem_nhds]
    exact ⟨fun h => by filter_upwards [h, hside] with w hw hw' using hw'.mp hw,
      fun h => mem_of_superset h hQ.subset⟩
  rw [show interior Q.side = {w | 0 < Q.height w} from Q.isCompactSide.interior_eq,
    mem_ofPred_eq, hint] at hQint
  have hle : 0 ≤ Q.height z ↔ 0 ≤ P.height y := by
    rw [show 0 ≤ P.height y ↔ y ∈ P.side from Iff.rfl, hmem]
    exact Iff.of_eq hside.self_of_nhds
  have hzero : Q.height z = 0 ↔ P.height y = 0 := by
    constructor <;> intro h0
    · exact le_antisymm (not_lt.1 fun h => (hQint.2 h).ne' h0) (hle.1 h0.ge)
    · exact le_antisymm (not_lt.1 fun h => (hQint.1 h).ne' h0) (hle.2 h0.ge)
  refine ⟨⟨hQint, hzero⟩, fun h0 => ?_⟩
  obtain ⟨a, ha, hza, hs, hs0⟩ := hG.2 y h0
  obtain ⟨hq, hq0⟩ := hQ.sign a ha (show Q.height (ι a) = 0 from hza ▸ hzero.2 h0)
  exact ⟨by rw [show z = ι a from hza, ← hq, hs], by rw [show z = ι a from hza, ← hq0, hs0]⟩

end Canon.Sutured

end
