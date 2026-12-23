/-
Isotopic drawings in the sphere are joined by moves.
-/
import Canon.Lemmas.PlaneMaps.Deform.SphereMoves
import Canon.Lemmas.PlaneMaps.Webs.Marker
import Canon.Lemmas.PlaneMaps.Webs.MovePoint
import Canon.Lemmas.PlaneMaps.Webs.Plane
import Canon.Lemmas.PlaneMaps.Webs.Room

/-!
# Deformations in the sphere

Every region of a graph on the sphere can be made the outer one by moves. So drawings that are
deformed to each other in the sphere are joined by moves.

## Main results

* `CategoryTheory.PivotalCategoryB.IsotopicDrawings.mk_eq`
-/

open CategoryTheory MonoidalCategory StringDiagram Set Topology

universe t v u

/-- A convex set in the plane with a ray, and the point at infinity, are connected. -/
theorem Convex.isPreconnected_insert_infty {U : Set ℂ} (hU : Convex ℝ U) {z v : ℂ} (hv : v ≠ 0)
    (h : ∀ r : ℝ, 0 ≤ r → z + r • v ∈ U) :
    _root_.IsPreconnected (insert OnePoint.infty ((↑) '' U : Set (OnePoint ℂ))) := by
  refine (hU.isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_closure
    (subset_insert _ _) (insert_subset ?_ subset_closure)
  have h₁ : Filter.Tendsto (fun r : ℝ => z + r • v) Filter.atTop (Filter.cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine Filter.tendsto_atTop_mono (f := fun r : ℝ => r * ‖v‖ - ‖z‖) (fun r => ?_)
      (Filter.tendsto_atTop_add_const_right _ _
        (Filter.tendsto_id.atTop_mul_const (norm_pos_iff.2 hv)))
    have h₁ := norm_sub_le_norm_add (r • v) z
    rw [norm_smul, Real.norm_eq_abs] at h₁
    rw [add_comm z]
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg v)) _).trans h₁
  rw [← Filter.coclosedCompact_eq_cocompact] at h₁
  refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp h₁) ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with r hr
  exact mem_image_of_mem _ (h r hr)

/-- A homeomorphism that carries two disjoint closed sets to two others, and a point of the first,
which is connected, to the first, carries each of them to the corresponding one. -/
theorem Homeomorph.image_eq_of_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) {P R : Set X} {Q S : Set Y} (hP : IsClosed P) (hR : IsClosed R) (hQ : IsClosed Q)
    (hS : IsClosed S) (hPc : IsPreconnected P) (hQc : IsPreconnected Q) (hPR : Disjoint P R)
    (hQS : Disjoint Q S) (h : φ '' (P ∪ R) = Q ∪ S) {x : X} (hx : x ∈ P) (hx' : φ x ∈ Q) :
    φ '' P = Q ∧ φ '' R = S := by
  rw [image_union] at h
  have hsub : ∀ {A B D : Set Y}, IsPreconnected A → IsClosed B → IsClosed D → A ⊆ B ∪ D →
      Disjoint B D → φ x ∈ A → φ x ∈ B → A ⊆ B := fun hA hB hD hABD hBD hxA hxB =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _ hB hD hABD
      (by rw [hBD.inter_eq, inter_empty])).resolve_right
        fun h => disjoint_left.1 hBD hxB (h hxA)
  have hdis : Disjoint (φ '' P) (φ '' R) := (disjoint_image_iff φ.injective).2 hPR
  have h₁ : φ '' P = Q := (hsub (hPc.image _ φ.continuous.continuousOn) hQ hS
    (subset_union_left.trans h.subset) hQS (mem_image_of_mem _ hx) hx').antisymm
      (hsub hQc (φ.isClosedMap _ hP) (φ.isClosedMap _ hR) (subset_union_left.trans h.superset) hdis
        hx' (mem_image_of_mem _ hx))
  refine ⟨h₁, ?_⟩
  rw [← h₁] at h hQS
  rw [← union_sdiff_cancel_left hdis.le_bot, h, union_sdiff_cancel_left hQS.le_bot]

namespace CategoryTheory.PivotalCategoryB

open GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} {K : Empty → SignedCoupon obj}

/-- The vertices of a drawing have finitely many ends. -/
theorem exists_forall_length_lt (D : drawingRow K [] ⟶ drawingRow K []) :
    ∃ n, ∀ t, .inr t ∈ marks K D → t.2.1.1.length < n := by
  obtain ⟨n, hn⟩ := ((drawnStars K D).finite_toSet.image fun s => s.2.1.1.length).bddAbove
  refine ⟨n + 1, fun t ht => Nat.lt_succ_of_le ?_⟩
  rw [marks_eq] at ht
  obtain ⟨_, -, _, -, -, ⟨⟩⟩ | ⟨s, hs, k, ⟨⟩⟩ := ht
  rw [fst_iterate_turnStar, List.length_rotate]
  exact hn (mem_image_of_mem _ hs)

omit [PivotalCategoryB C] in
/-- The points of moved marks. -/
theorem figure_shift (z : ℂ) (M : Set (Mark obj)) :
    figure (shift z M) = (Homeomorph.addRight z).onePointCongr '' figure M :=
  figure_image (Homeomorph.addRight z).onePointCongr M

/-- A deformation that rests on the figure of a drawing carries the drawing to itself. -/
theorem image_marks_eq_self {D : drawingRow K [] ⟶ drawingRow K []} {φ : OnePoint ℂ → OnePoint ℂ}
    (h : EqOn φ id ((↑) '' picture K D)) : Mark.map φ '' marks K D = marks K D :=
  image_eq_self (fun _ hm => in_picture_of_mem_marks K hm) h

/-- The outer region of a drawing is made the outer one. -/
theorem exists_carriesDrawing_infty_of_nil {D : drawingRow K [] ⟶ drawingRow K []} {z : ℂ} {h : ℝ}
    (hz : Disjoint (segment ℝ z ⟨-(1 / 2), h⟩) (picture K D)) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧ CarriesDrawing K φ D D ∧
      φ z = OnePoint.infty := by
  have h₁ := ((convex_segment z ⟨-(1 / 2), h⟩).isPreconnected.image _
    OnePoint.continuous_coe.continuousOn).union ((⟨-(1 / 2), h⟩ : ℂ) : OnePoint ℂ)
      (mem_image_of_mem _ (right_mem_segment ℝ _ _))
      (.inr (mem_image_of_mem _ (by norm_num)))
      ((convex_halfSpace_re_lt 0).isPreconnected_insert_infty (z := -1) (v := -1) (by simp)
        fun r hr => by simp; linarith)
  obtain ⟨φ, hφ, hD, hφz⟩ := Homeomorph.exists_move
    ((isCompact_picture D).image OnePoint.continuous_coe).isClosed h₁ (disjoint_left.2 (by
      rintro _ (⟨x, hx, rfl⟩ | rfl | ⟨x, hx, rfl⟩) ⟨y, hy, e⟩
      · exact disjoint_left.1 hz hx (OnePoint.coe_injective e ▸ hy)
      · exact OnePoint.coe_ne_infty _ e
      · exact (mem_of_mem_picture K D (OnePoint.coe_injective e ▸ hy)).1.not_gt hx))
    (.inl (mem_image_of_mem _ (left_mem_segment ℝ z _))) (.inr (mem_insert _ _))
  exact ⟨φ, hφ, (carriesDrawing_iff K).2 (image_marks_eq_self hD), hφz⟩

/-- **Every region of a graph on the sphere can be made the outer one** by moves. -/
theorem exists_carriesDrawing_infty (D : drawingRow K [] ⟶ drawingRow K []) {z : ℂ}
    (hz : z ∉ picture K D) : ∃ (D' : drawingRow K [] ⟶ drawingRow K [])
      (φ : OnePoint ℂ ≃ₜ OnePoint ℂ), (Homeomorph.refl _).IsotopicB φ ∧ CarriesDrawing K φ D D' ∧
        Quot.mk (SphereMove K) D = Quot.mk (SphereMove K) D' ∧ φ z = OnePoint.infty := by
  obtain ⟨_ | ⟨e, p⟩, q, A, B, rfl, hseg⟩ := exists_gap D hz
  · obtain ⟨φ, hφ, hD, hφz⟩ := exists_carriesDrawing_infty_of_nil (h := A.length)
      (by simpa using hseg)
    exact ⟨_, φ, hφ, hD, rfl, hφz⟩
  obtain ⟨D', hD'⟩ := exists_forall_mk_eq (e :: p) q A B
  obtain ⟨n, hn⟩ := exists_forall_length_lt D'
  obtain ⟨M, hM₀, hM, w, hw, hMw, t, ht, htn⟩ := exists_marker (K := K) e.1 n
  obtain ⟨φ, S, hφ, hS, hS', hE, hR, hMS, hg⟩ := exists_insert K (e :: p) q A B M hM₀
  obtain ⟨χ, hχ, hχm⟩ := (isotopicDrawings_iff K).1
    (isotopicDrawings_of_eqvGen (Quot.eqvGen_exact (hD' M)))
  have hid : Quot.mk (SphereMove K) (A ≫ B) = Quot.mk (SphereMove K) D' :=
    (congrArg (fun d => Quot.mk (SphereMove K) (A ≫ d)) (Category.id_comp B)).symm.trans
      ((hD' (𝟙 _)).trans (congrArg _ (Category.id_comp D')))
  -- the closed part and the rest, before and after the moves
  have hcl : ∀ (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ) (E : drawingRow K [] ⟶ drawingRow K []),
      IsClosed (ψ '' ((↑) '' picture K E)) := fun ψ E =>
    ψ.isClosedMap _ ((isCompact_picture E).image OnePoint.continuous_coe).isClosed
  obtain ⟨τ, hτ⟩ : ∃ τ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      τ = (Homeomorph.addRight (⟨(e :: p).length, A.length⟩ : ℂ)).onePointCongr := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      σ = (Homeomorph.addRight (⟨0, M.length⟩ : ℂ)).onePointCongr := ⟨_, rfl⟩
  have hσ₁ : ∀ z ∈ picture K D', ∃ z' : ℂ, σ z = z' ∧ M.length < z'.im := fun z hz =>
    ⟨z + ⟨0, M.length⟩, by rw [hσ]; rfl, lt_add_of_pos_left _ (im_pos_of_mem_picture K D' hz)⟩
  have hQ : Disjoint ((↑) '' picture K M) (σ '' ((↑) '' picture K D')) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
    obtain ⟨y', hy', h⟩ := hσ₁ y hy
    obtain rfl := OnePoint.coe_injective (hy'.symm.trans e)
    exact (mem_of_mem_picture K M hz).2.2.2.not_gt h
  have hPS : τ '' ((↑) '' picture K M) ⊆ S := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hτ]
    exact hMS z hz
  have hRS : φ '' ((↑) '' picture K (A ≫ B)) ⊆ Sᶜ := by
    rw [← figure_marks, ← figure_image]
    exact figure_subset hS.isClosed_compl hR
  have hP : Disjoint (τ '' ((↑) '' picture K M)) (φ '' ((↑) '' picture K (A ≫ B))) :=
    disjoint_left.2 fun x hx hx' => hRS hx' (hPS hx)
  have hfig := congrArg figure hχm
  rw [figure_image, hE, figure_union, figure_image, figure_shift, figure_marks, figure_marks,
    marks_comp, figure_union, figure_shift, figure_marks, figure_marks, ← hτ, ← hσ,
    union_comm] at hfig
  have hχw : χ (τ w) = w := by
    have h : (Mark.map χ (Mark.map τ (.inr t)) : Mark obj) ∈ marks K (M ≫ D') := by
      rw [← hχm, hE, hτ]
      exact mem_image_of_mem _ (.inr (mem_image_of_mem _ ht))
    rw [marks_comp] at h
    obtain h | ⟨t', ht', h⟩ := h
    · rw [← hMw t ht]
      exact (hMw _ h).trans (hMw t ht).symm
    · obtain _ | t' := t'
      · cases h
      · exact absurd (hn t' ht') (not_lt.2 (htn.trans_eq
          (congrArg (fun a => a.2.1.1.length) (Sum.inr_injective h)).symm))
  have hMc : _root_.IsPreconnected ((↑) '' picture K M : Set (OnePoint ℂ)) :=
    hM.image _ OnePoint.continuous_coe.continuousOn
  obtain ⟨h₁, h₂⟩ := χ.image_eq_of_union (hcl τ M) (hcl φ _)
    ((isCompact_picture M).image OnePoint.continuous_coe).isClosed (hcl σ D')
    (hMc.image _ τ.continuous.continuousOn) hMc hP hQ hfig
    (mem_image_of_mem τ (mem_image_of_mem _ hw)) (mem_of_eq_of_mem hχw (mem_image_of_mem _ hw))
  -- the marks of the drawing
  have hm : Mark.map σ '' marks K D' = shift ⟨0, M.length⟩ (marks K D') := by
    rw [hσ]
    rfl
  have hm' : Mark.map τ '' marks K M = shift ⟨(e :: p).length, A.length⟩ (marks K M) := by
    rw [hτ]
    rfl
  have hin : ∀ (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ) {P : Set (OnePoint ℂ)} {m : Mark obj}, m.In P →
      (m.map ψ).In (ψ '' P) := fun ψ P m h => Mark.in_map.2 (h.mono (subset_preimage_image ψ P))
  have h₃ : Mark.map χ '' (Mark.map φ '' marks K (A ≫ B)) = Mark.map σ '' marks K D' := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨m, hmD, rfl⟩, rfl⟩
      have h : (m.map φ).map χ ∈ marks K (M ≫ D') :=
        hχm.subset (mem_image_of_mem _ (hE.superset (.inl (mem_image_of_mem _ hmD))))
      obtain h | h := (marks_comp K M D').subset h
      · obtain ⟨x, hx, hx'⟩ := inter_nonempty_of_in K h (in_picture_of_mem_marks K h)
          (hin χ (hin φ (in_picture_of_mem_marks K hmD)))
        exact absurd (h₂.subset hx') (disjoint_left.1 hQ hx)
      · exact hm.superset h
    · rintro _ ⟨m, hmD, rfl⟩
      have h : m.map σ ∈ marks K (M ≫ D') :=
        (marks_comp K M D').superset (.inr (hm.subset (mem_image_of_mem _ hmD)))
      obtain ⟨m', h', e⟩ := hχm.superset h
      obtain h' | h' := hE.subset h'
      · exact ⟨m', h', e⟩
      · obtain ⟨m', hmM, rfl⟩ := hm'.superset h'
        obtain ⟨x, hx, hx'⟩ := inter_nonempty_of_in K h (hin σ (in_picture_of_mem_marks K hmD))
          (e ▸ hin χ (hin τ (in_picture_of_mem_marks K hmM)))
        exact absurd hx (disjoint_left.1 hQ (h₁.subset hx'))
  -- the region of the point becomes the outer one
  have h₄ : ∃ ω : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB ω ∧
      EqOn ω id (σ '' ((↑) '' picture K D')) ∧ ω (χ (φ z)) = OnePoint.infty := by
    have c₁ := ((convex_segment z ⟨(e :: p).length - 1 / 2, A.length⟩).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn).image _ φ.continuous.continuousOn
    have c₂ := hS'.subset_closure (subset_insert _ _) (insert_subset hg subset_closure)
    have c₃ := (convex_halfSpace_im_lt (M.length : ℝ)).isPreconnected_insert_infty
      (z := 0) (v := -Complex.I) (by simp) fun r hr =>
        (show (0 + r • -Complex.I).im ≤ 0 by simpa using hr).trans_lt (Nat.cast_pos.2 hM₀)
    have c₄ := ((c₁.union _ (mem_image_of_mem _ (mem_image_of_mem _ (right_mem_segment ℝ _ _)))
      (mem_insert _ _) c₂).image _ χ.continuous.continuousOn).union (w : OnePoint ℂ)
        (hχw ▸ mem_image_of_mem _ (.inr (.inr (hPS (mem_image_of_mem _ (mem_image_of_mem _ hw))))))
        (.inr (mem_image_of_mem _ (mem_of_mem_picture K M hw).2.2.2)) c₃
    refine Homeomorph.exists_move (hcl σ D') c₄ (disjoint_left.2 ?_)
      (.inl (mem_image_of_mem _ (.inl (mem_image_of_mem _ (mem_image_of_mem _
        (left_mem_segment ℝ _ _)))))) (.inr (mem_insert _ _))
    rintro x (⟨y, hy, rfl⟩ | hx) hxD
    · obtain ⟨y, hyD, h⟩ := h₂.superset hxD
      obtain rfl := χ.injective h
      have hseg' : ∀ x ∈ segment ℝ z ⟨(e :: p).length - 1 / 2, A.length⟩,
          φ x ∉ φ '' ((↑) '' picture K (A ≫ B)) := by
        rintro x hx ⟨_, ⟨x', hx', rfl⟩, h⟩
        exact disjoint_left.1 hseg hx (OnePoint.coe_injective (φ.injective h) ▸ hx')
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ | rfl | hy := hy
      · exact hseg' x hx hyD
      · exact hseg' _ (right_mem_segment ℝ _ _) hyD
      · exact hRS hyD hy
    · obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hxD
      obtain ⟨y', hy', h⟩ := hσ₁ y hy
      rw [hy'] at hx
      obtain hx | ⟨x, hx, e⟩ := hx
      · exact OnePoint.coe_ne_infty _ hx
      · exact hx.not_gt (OnePoint.coe_injective e ▸ h)
  obtain ⟨ω, hω, hωD, hωz⟩ := h₄
  obtain ⟨ρ, hρ, hρ₁⟩ := Homeomorph.exists_vertical (f := fun _ y => y - M.length) (by fun_prop)
    (fun _ x y h => sub_lt_sub_right h _) (C := M.length) fun _ y => by simp
  refine ⟨D', ((φ.trans χ).trans ω).trans ρ, ((hφ.trans_homeomorph hχ).trans_homeomorph
    hω).trans_homeomorph hρ, (carriesDrawing_iff K).2 ?_, hid, ?_⟩
  · have h₄ : Mark.map ω '' (Mark.map σ '' marks K D') = Mark.map σ '' marks K D' :=
      image_eq_self (by
        rintro _ ⟨m, hmD, rfl⟩
        exact hin σ (in_picture_of_mem_marks K hmD)) hωD
    rw [image_trans, image_trans, image_trans, h₃, h₄, image_image]
    refine (image_congr fun m hmD => (m.map_map σ ρ).trans
      (((in_picture_of_mem_marks K hmD).map_congr (ψ := id) ?_).trans m.map_id)).trans (image_id' _)
    rintro _ ⟨x, -, rfl⟩
    refine (congrArg ρ (show σ x = ((x + ⟨0, M.length⟩ : ℂ) : OnePoint ℂ) by rw [hσ]; rfl)).trans
      ((hρ₁ _ _).trans (congrArg _ (Complex.ext ?_ ?_)))
    · exact add_zero x.re
    · exact add_sub_cancel_right x.im _
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply, hωz]
    exact apply_infty_of_forall fun x y => hρ₁ x y ▸ OnePoint.coe_ne_infty _

/-- **Isotopic drawings in the sphere are joined by moves.** -/
theorem IsotopicDrawings.mk_eq {D D' : drawingRow K [] ⟶ drawingRow K []}
    (h : IsotopicDrawings K D D') : Quot.mk (SphereMove K) D = Quot.mk (SphereMove K) D' := by
  have hplane : ∀ {φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {E : drawingRow K [] ⟶ drawingRow K []},
      (Homeomorph.refl _).IsotopicB φ → φ OnePoint.infty = OnePoint.infty →
        CarriesDrawing K φ D E → Quot.mk (SphereMove K) D = Quot.mk (SphereMove K) E := by
    intro φ E hφ hφ₀ hE
    rw [← GraphParts.graph_wordPart, ← GraphParts.graph_wordPart,
      wordPart_eq_of_carriesDrawing hφ hφ₀ hE]
  obtain ⟨φ, hφ, h⟩ := h
  induction hz : φ OnePoint.infty using OnePoint.rec with
  | infty => exact hplane hφ hz h
  | coe z =>
    obtain ⟨E, ψ, hψ, hE, hmk, hψz⟩ := exists_carriesDrawing_infty D' (z := z) fun hzD => by
      obtain ⟨_, ⟨x, -, rfl⟩, e⟩ := h.image_picture.superset (mem_image_of_mem _ hzD)
      exact OnePoint.coe_ne_infty x (φ.injective (e.trans hz.symm))
    refine (hplane (hφ.trans_homeomorph hψ) ((congrArg ψ hz).trans hψz)
      ((carriesDrawing_iff K).2 ?_)).trans hmk.symm
    rw [image_trans, (carriesDrawing_iff K).1 h, (carriesDrawing_iff K).1 hE]

end CategoryTheory.PivotalCategoryB
