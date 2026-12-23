/-
Webs whose strands and vertices are carried into each other by a homeomorphism.
-/
import Canon.Lemmas.PlaneMaps.Germs
import Canon.Lemmas.PlaneMaps.Webs.Reading
import Canon.Lemmas.Skein.Spider.Drawing.SameLabels

/-!
# Webs carried by their germs

A homeomorphism of the plane that carries the germs of the strands of a drawn web, with their
colours, to those of another, and the vertices to the vertices, carries the labels.

## Main results

* `CategoryTheory.PivotalCategoryB.WebNames.carriesLabels_of_marks`
-/

open CategoryTheory MonoidalCategory StringDiagram Skein Skein.PlanarWebSignature Set Complex
  Topology

universe t v u

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- A layer consists of its strands and its vertex. -/
theorem drawLayer_eq_union (x : S.Layer) : drawLayer x =
    (⋃ T ∈ layerStrands x, segment ℝ T.1 T.2.1) ∪
      {z | (∃ v, x.2.1 = .vertex v) ∧ z = piecePoint x} := by
  have key : ∀ {l : List S.Colour} {i : ℕ}, i < l.length ↔ ∃ c, l[i]? = some c := fun {l i} => by
    rw [← Option.isSome_iff_exists, isSome_getElem?]
  ext z
  simp only [drawLayer, mem_union, mem_iUnion, exists_prop, mem_singleton_iff, key]
  constructor
  · rintro ((((⟨i, ⟨c, hc⟩, h⟩ | ⟨i, ⟨c, hc⟩, h⟩) | ⟨i, ⟨c, hc⟩, h⟩) | ⟨i, ⟨c, hc⟩, h⟩) | rfl)
    · exact .inl ⟨_, ⟨i, c, .inl ⟨hc, rfl⟩⟩, h⟩
    · exact .inl ⟨_, ⟨i, c, .inr (.inl ⟨hc, rfl⟩)⟩, h⟩
    · exact .inl ⟨_, ⟨i, c, .inr (.inr (.inl ⟨hc, rfl⟩))⟩, h⟩
    · exact .inl ⟨_, ⟨i, c, .inr (.inr (.inr ⟨hc, rfl⟩))⟩, h⟩
    · obtain ⟨l, c | c | v, r⟩ := x
      · exact .inl ⟨_, ⟨0, c, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩, left_mem_segment ℝ _ _⟩
      · exact .inl ⟨_, ⟨0, c, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩, right_mem_segment ℝ _ _⟩
      · exact .inr ⟨⟨v, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨i, c, ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩, h⟩ | ⟨-, rfl⟩)
    · exact .inl (.inl (.inl (.inl ⟨i, ⟨c, hc⟩, h⟩)))
    · exact .inl (.inl (.inl (.inr ⟨i, ⟨c, hc⟩, h⟩)))
    · exact .inl (.inl (.inr ⟨i, ⟨c, hc⟩, h⟩))
    · exact .inl (.inr ⟨i, ⟨c, hc⟩, h⟩)
    · exact .inr rfl

/-- A drawn web consists of its strands and its vertices. -/
theorem drawing_eq_union (d : List S.Layer) :
    drawing d = (⋃ T ∈ strands d, segment ℝ T.1 T.2.1) ∪ nodes d := by
  induction d using List.reverseRecOn with
  | nil => simp [strands]
  | append_singleton d x ih =>
    have h : ∀ p q : ℂ, (fun z => z - 2 * I) '' segment ℝ p q = segment ℝ (p - 2 * I) (q - 2 * I) :=
      fun p q => by simpa [sub_eq_add_neg, add_comm] using segment_translate_image ℝ (-(2 * I)) p q
    rw [drawing_concat, nodes_concat, ih, drawLayer_eq_union, strands_concat, biUnion_union,
      biUnion_image, image_union, image_iUnion₂]
    simp only [h]
    ac_rfl

end Skein.PlanarWebSignature

namespace CategoryTheory.PivotalCategoryB

open GraphMarks

/-- A homeomorphism of the plane that carries the germ of a segment to that of another. -/
theorem map_nhdsWithin_openSegment {ψ : ℂ ≃ₜ ℂ} {p q p' q' : ℂ}
    (h : Filter.map ψ.onePointCongr (segmentGerm p q) = segmentGerm p' q') :
    Filter.map ψ (𝓝[openSegment ℝ p q] p) = 𝓝[openSegment ℝ p' q'] p' :=
  Filter.map_injective OnePoint.coe_injective ((Filter.map_map.trans Filter.map_map.symm).trans h)

instance nhdsWithin_openSegment_neBot (p q : ℂ) : (𝓝[openSegment ℝ p q] p).NeBot :=
  .of_map (m := ((↑) : ℂ → OnePoint ℂ)) (segmentGerm_neBot p q)

/-- The beginning of a segment is carried to the beginning. -/
theorem apply_eq_of_map_nhdsWithin {ψ : ℂ ≃ₜ ℂ} {p q p' q' : ℂ}
    (h : Filter.map ψ (𝓝[openSegment ℝ p q] p) = 𝓝[openSegment ℝ p' q'] p') : ψ p = p' :=
  tendsto_nhds_unique ((ψ.continuous.tendsto p).mono_left nhdsWithin_le_nhds)
    (h.le.trans nhdsWithin_le_nhds)

/-- Near its beginning a segment is carried to a segment. -/
theorem eventually_mem_segment_of_map {ψ : ℂ ≃ₜ ℂ} {p q p' q' : ℂ} (hq : p ≠ q)
    (h : Filter.map ψ (𝓝[openSegment ℝ p q] p) = 𝓝[openSegment ℝ p' q'] p') :
    ∀ᶠ w in 𝓝 p, w ∈ segment ℝ p q → ψ w ∈ segment ℝ p' q' := by
  have h₁ : ∀ᶠ w in 𝓝[openSegment ℝ p q] p, ψ w ∈ openSegment ℝ p' q' :=
    h.le self_mem_nhdsWithin
  filter_upwards [eventually_nhdsWithin_iff.1 h₁, isOpen_ne.mem_nhds hq] with w hw hne hwq
  rw [← insert_endpoints_openSegment] at hwq
  obtain rfl | rfl | hwq := hwq
  · exact apply_eq_of_map_nhdsWithin h ▸ left_mem_segment ℝ _ _
  · exact absurd rfl hne
  · exact openSegment_subset_segment ℝ _ _ (hw hwq)

/-- Near its beginning a segment is what is carried to a segment. -/
theorem eventually_mem_segment_iff {ψ : ℂ ≃ₜ ℂ} {p q p' q' : ℂ} (hq : p ≠ q) (hq' : p' ≠ q')
    (h : Filter.map ψ (𝓝[openSegment ℝ p q] p) = 𝓝[openSegment ℝ p' q'] p') :
    ∀ᶠ w in 𝓝 p, w ∈ segment ℝ p q ↔ ψ w ∈ segment ℝ p' q' := by
  have h' : Filter.map ψ.symm (𝓝[openSegment ℝ p' q'] p') = 𝓝[openSegment ℝ p q] p := by
    rw [← h, Filter.map_map, ψ.symm_comp_self, Filter.map_id]
  have h₁ := (ψ.continuous.tendsto' p p' (apply_eq_of_map_nhdsWithin h)).eventually
    (eventually_mem_segment_of_map hq' h')
  filter_upwards [eventually_mem_segment_of_map hq h, h₁] with w hw hw'
  exact ⟨hw, fun h => by simpa using hw' h⟩

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

/-- The points of straight strands, by their marks. -/
theorem coe_image_segments {A : Set (L × ℂ × ℂ)} (hA : A.Finite) (hne : ∀ a ∈ A, a.2.1 ≠ a.2.2) :
    ((↑) : ℂ → OnePoint ℂ) '' ⋃ a ∈ A, segment ℝ a.2.1 a.2.2 =
      closure {x | ∃ c F, .inl (c, F) ∈ arrowMarks (obj := obj) A ∧ F ≤ 𝓝 x} := by
  refine subset_antisymm ?_ (closure_minimal ?_ ?_)
  · rw [image_iUnion₂]
    refine iUnion₂_subset fun a ha => ?_
    rw [← closure_openSegment]
    refine (image_closure_subset_closure_image OnePoint.continuous_coe).trans (closure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨a.1, _, ⟨a, ha, z, openSegment_subset_segment ℝ _ _ hz, ?_, rfl⟩, segmentGerm_le _ _⟩
    rintro rfl
    exact hne a ha (right_mem_openSegment_iff.1 hz)
  · rintro x ⟨c, F, ⟨a, ha, z, hz, -, e⟩, hx⟩
    obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj (Sum.inl_injective e)
    exact ⟨z, mem_biUnion ha hz, (eq_coe_of_segmentGerm_le hx).symm⟩
  · have h : IsCompact (⋃ a ∈ A, segment ℝ a.2.1 a.2.2) := hA.isCompact_biUnion fun a _ => by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    exact OnePoint.isClosed_image_coe.2 ⟨h.isClosed, h⟩

/-- A homeomorphism that carries the marks of straight strands carries their points. -/
theorem image_segments {φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {A A' : Set (L × ℂ × ℂ)} (hA : A.Finite)
    (hA' : A'.Finite) (hne : ∀ a ∈ A, a.2.1 ≠ a.2.2) (hne' : ∀ a ∈ A', a.2.1 ≠ a.2.2)
    (h : Mark.map φ '' arrowMarks (obj := obj) A = arrowMarks A') :
    φ '' ((↑) '' ⋃ a ∈ A, segment ℝ a.2.1 a.2.2) = (↑) '' ⋃ a ∈ A', segment ℝ a.2.1 a.2.2 := by
  rw [coe_image_segments (obj := obj) hA hne, coe_image_segments (obj := obj) hA' hne',
    φ.image_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨x, ⟨c, F, hF, hx⟩, rfl⟩
    exact ⟨c, _, h ▸ mem_image_of_mem _ hF, φ.map_nhds_eq x ▸ Filter.map_mono hx⟩
  · rintro ⟨c, F, hF, hx⟩
    obtain ⟨⟨c, F⟩ | m, hF', e⟩ := h.symm ▸ hF
    · obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj (Sum.inl_injective e)
      refine ⟨φ.symm x, ⟨c, F, hF', (Filter.map_le_map_iff φ.injective).1 ?_⟩,
        φ.apply_symm_apply x⟩
      rw [φ.map_nhds_eq, φ.apply_symm_apply]
      exact hx
    · exact absurd e Sum.inr_ne_inl

end

namespace WebNames

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} {K : Empty → SignedCoupon obj} {N : WebNames K}
  {t : List N.sig.Colour} {d d' : N.sig.Web [] t}

/-- The strands of a web go up. -/
theorem im_lt_of_mem_strands {T : ℂ × ℂ × N.sig.Colour} (hT : T ∈ strands d.1) :
    T.1.im < T.2.1.im :=
  (exists_strandSet_of_mem_strands d hT (left_mem_segment ℝ _ _)).1

/-- The points of a segment that goes up lie between its ends. -/
theorem _root_.Skein.PlanarWebSignature.im_lt_of_mem_segment {p q z : ℂ} (h : p.im < q.im)
    (hz : z ∈ segment ℝ p q) : (z ≠ q → z.im < q.im) ∧ (z ≠ p → p.im < z.im) := by
  obtain ⟨h₁, h₂, h₃⟩ := (mem_segment_iff h).1 hz
  have h₄ := sub_pos.2 h
  refine ⟨fun hne => h₂.lt_of_ne fun e => hne (Complex.ext ?_ e),
    fun hne => h₁.lt_of_ne fun e => hne (Complex.ext ?_ e.symm)⟩
  · rw [e, sub_self, zero_mul, zero_add] at h₃
    exact mul_left_cancel₀ h₄.ne' h₃
  · rw [← e, sub_self, zero_mul, add_zero] at h₃
    exact mul_left_cancel₀ h₄.ne' h₃

/-- The colour that one sees in the direction of a strand. -/
theorem eventually_view_forward {T : ℂ × ℂ × N.sig.Colour} (hT : T ∈ strands d.1) {a : ℂ}
    (ha : a ∈ segment ℝ T.1 T.2.1) (hne : a ≠ (N.arrow T).2.2)
    (hp : ∀ j < d.1.length, a ≠ (numbers d).point j) :
    ∀ᶠ w in 𝓝[openSegment ℝ a (N.arrow T).2.2] a, w ∈ drawing d.1 ∧ w ≠ a ∧
      ∃ c, view d.1 a w = {.inl c} ∧ N.letter c = ((N.arrow T).1, true) := by
  obtain ⟨him, L, hL, i, hc, hs⟩ := exists_strandSet_of_mem_strands d hT ha
  have hv := eventually_nhdsWithin_iff.1 (eventually_view_eq d hp hL hc hs)
  have hB : (N.arrow T).2.2 ∈ segment ℝ T.1 T.2.1 := by
    rw [arrow]
    cases (N.letter T.2.2).2
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  filter_upwards [nhdsWithin_le_nhds hv, self_mem_nhdsWithin] with w hw hwB
  have hwT := (convex_segment T.1 T.2.1).openSegment_subset ha hB hwB
  have hwd : w ∈ drawing d.1 := drawing_eq_union d.1 ▸ .inl (mem_biUnion hT hwT)
  have hwa : w ≠ a := fun e => hne (left_mem_openSegment_iff.1 (e ▸ hwB))
  refine ⟨hwd, hwa, ?_⟩
  rw [hw hwd]
  rw [openSegment_eq_image_lineMap] at hwB
  obtain ⟨s, hs, rfl⟩ := hwB
  have him' : ∀ B : ℂ, (AffineMap.lineMap a B s : ℂ).im - a.im = s * (B.im - a.im) := fun B => by
    simp [AffineMap.lineMap_apply]
  obtain ⟨h₁, h₂⟩ := im_lt_of_mem_segment him ha
  rcases e : (N.letter T.2.2).2 with _ | _
  · have e' : (N.arrow T).2.2 = T.1 := by simp [arrow, e]
    have h₃ := mul_pos hs.1 (sub_pos.2 (h₂ (e' ▸ hne)))
    have h₄ := him' T.1
    rw [e']
    refine ⟨N.sig.dual T.2.2, Set.ext fun b => ?_, by simp [N.letter_dual, arrow, e]⟩
    have h₅ : (AffineMap.lineMap a T.1 s : ℂ).im < a.im := by linarith
    simp [h₅, h₅.not_gt]
  · have e' : (N.arrow T).2.2 = T.2.1 := by simp [arrow, e]
    have h₃ := mul_pos hs.1 (sub_pos.2 (h₁ (e' ▸ hne)))
    have h₄ := him' T.2.1
    rw [e']
    refine ⟨T.2.2, Set.ext fun b => ?_, _root_.Prod.ext rfl e⟩
    have h₅ : a.im < (AffineMap.lineMap a T.2.1 s : ℂ).im := by linarith
    simp [h₅, h₅.not_gt]

/-- The points of the strands of a web. -/
theorem biUnion_arrows (e : List N.sig.Layer) : ⋃ a ∈ N.arrows e, segment ℝ a.2.1 a.2.2 =
    ⋃ T ∈ strands e, segment ℝ T.1 T.2.1 := by
  rw [arrows, biUnion_image]
  refine iUnion₂_congr fun T _ => ?_
  rw [arrow]
  cases (N.letter T.2.2).2
  · exact segment_symm ℝ _ _
  · rfl

/-- The strands of a web have two ends. -/
theorem ne_of_mem_arrows (d : N.sig.Web [] t) : ∀ a ∈ N.arrows d.1, a.2.1 ≠ a.2.2 := by
  rintro _ ⟨T, hT, rfl⟩
  have h : T.1 ≠ T.2.1 := fun e => (im_lt_of_mem_strands hT).ne (congrArg im e)
  rw [arrow]
  cases (N.letter T.2.2).2
  · exact h.symm
  · exact h

variable {ψ : ℂ ≃ₜ ℂ}

/-- A homeomorphism that carries the marks of the strands carries the colour that one sees. -/
theorem meets_of_image_arrowMarks
    (hA : Mark.map ψ.onePointCongr '' arrowMarks (obj := obj) (N.arrows d.1) =
      arrowMarks (N.arrows d'.1)) {T : ℂ × ℂ × N.sig.Colour} (hT : T ∈ strands d.1) {a : ℂ}
    (ha : a ∈ openSegment ℝ T.1 T.2.1) (hp : ∀ j < d.1.length, a ≠ (numbers d).point j)
    (hp' : ∀ j < d'.1.length, ψ a ≠ (numbers d').point j) :
    WebDrawing.Meets ψ (drawing d.1) (view d.1) (view d'.1) a := by
  have hne : a ≠ (N.arrow T).2.2 := by
    have h : T.1 ≠ T.2.1 := fun e => (im_lt_of_mem_strands hT).ne (congrArg im e)
    rw [arrow]
    cases (N.letter T.2.2).2
    · rintro rfl
      exact h (left_mem_openSegment_iff.1 ha)
    · rintro rfl
      exact h (right_mem_openSegment_iff.1 ha)
  have ha' : a ∈ segment ℝ (N.arrow T).2.1 (N.arrow T).2.2 := by
    have h := openSegment_subset_segment ℝ _ _ ha
    rw [arrow]
    cases (N.letter T.2.2).2
    · exact (segment_symm ℝ T.1 T.2.1).subset h
    · exact h
  obtain ⟨_, ⟨T', hT', rfl⟩, u, hu, hune, e⟩ : Mark.map ψ.onePointCongr
      (.inl ((N.arrow T).1, segmentGerm a (N.arrow T).2.2)) ∈
        arrowMarks (obj := obj) (N.arrows d'.1) :=
    hA ▸ mem_image_of_mem _ ⟨_, ⟨T, hT, rfl⟩, a, ha', hne, rfl⟩
  obtain ⟨hc, hF⟩ := _root_.Prod.mk.inj (Sum.inl_injective e)
  have hF' := map_nhdsWithin_openSegment hF
  obtain rfl := apply_eq_of_map_nhdsWithin hF'
  have hv := eventually_view_forward hT (openSegment_subset_segment ℝ _ _ ha) hne hp
  have hu' : ψ a ∈ segment ℝ T'.1 T'.2.1 := by
    rw [arrow] at hu
    revert hu
    cases (N.letter T'.2.2).2
    · exact fun hu => (segment_symm ℝ T'.2.1 T'.1).subset hu
    · exact id
  have hv' := eventually_view_forward hT' hu' hune hp'
  rw [← hF', Filter.eventually_map] at hv'
  refine ((hv.and hv').mono fun w hw => ?_).frequently.filter_mono
    (nhdsWithin_le_iff.2 (hv.mono fun w hw => hw.1))
  obtain ⟨⟨-, hwa, c, h, hc₁⟩, -, -, c', h', hc₂⟩ := hw
  refine ⟨hwa, ?_⟩
  rw [h, h', N.letter_injective (hc₁.trans ((congrArg (·, true) hc).trans hc₂.symm))]

/-- The point of a piece is an end of the strands on which it lies. -/
theorem ne_point_of_mem_openSegment {T : ℂ × ℂ × N.sig.Colour} (hT : T ∈ strands d.1) {a : ℂ}
    (ha : a ∈ openSegment ℝ T.1 T.2.1) : ∀ j < d.1.length, a ≠ (numbers d).point j := by
  rintro j hj rfl
  have h : T.1 ≠ T.2.1 := fun e => (im_lt_of_mem_strands hT).ne (congrArg im e)
  obtain ⟨i, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := eq_of_point_mem_segment d (List.getElem?_eq_getElem hj) hT
    (openSegment_subset_segment ℝ _ _ ha)
  · rw [← e] at ha
    exact h (left_mem_openSegment_iff.1 ha)
  · rw [← e] at ha
    exact h (right_mem_openSegment_iff.1 ha)

/-- **A homeomorphism that carries the marks of the strands, and the vertices with their legs,
carries the labels.** -/
theorem carriesLabels_of_marks (hfix : ∀ z, 0 ≤ z.im → ψ z = z)
    (hA : Mark.map ψ.onePointCongr '' arrowMarks (obj := obj) (N.arrows d.1) =
      arrowMarks (N.arrows d'.1))
    (hS : ∀ T ∈ labels d.1, ∃ k, (ψ T.1, N.sig.turn^[k] T.2) ∈ labels d'.1 ∧
      ∀ i < (N.sig.legs T.2).length, Filter.map ψ.onePointCongr (segmentGerm T.1
        (T.1 + legDirection (N.sig.legs T.2).length ((i + k) % (N.sig.legs T.2).length))) =
          segmentGerm (ψ T.1) (ψ T.1 + legDirection (N.sig.legs T.2).length i))
    (hS' : ∀ T' ∈ labels d'.1, ∃ T ∈ labels d.1, ψ T.1 = T'.1) : CarriesLabels ψ d.1 d'.1 := by
  have hn : ψ '' nodes d.1 = nodes d'.1 := by
    ext z
    simp only [mem_image, mem_nodes_iff_exists_labels]
    constructor
    · rintro ⟨z, ⟨v, hv⟩, rfl⟩
      obtain ⟨k, hk, -⟩ := hS _ hv
      exact ⟨_, hk⟩
    · rintro ⟨v, hv⟩
      obtain ⟨T, hT, h⟩ := hS' _ hv
      exact ⟨T.1, ⟨T.2, hT⟩, h⟩
  have hψ : ψ '' drawing d.1 = drawing d'.1 := by
    have h := image_segments (obj := obj) ((finite_strands d.1).image _)
      ((finite_strands d'.1).image _) (ne_of_mem_arrows d) (ne_of_mem_arrows d') hA
    rw [drawing_eq_union, drawing_eq_union, image_union, hn]
    refine congrArg (· ∪ _) (OnePoint.coe_injective.image_injective ?_)
    rw [← biUnion_arrows, ← biUnion_arrows]
    refine Eq.trans ?_ h
    rw [image_image, image_image]
    rfl
  refine carriesLabels_of_edges hfix hψ hn ?_ ?_
  · intro z hz
    obtain ⟨j, x, v, hx, hv, rfl⟩ := (mem_nodes_iff d).1 hz
    obtain ⟨k, hk, hg⟩ := hS _ ((mem_labels_iff d (T := (_, v))).2 ⟨j, x, hx, hv, rfl⟩)
    obtain ⟨j', x', hx', hv', hz'⟩ := (mem_labels_iff d').1 hk
    have hne : ∀ (p : ℂ) (n i : ℕ), p ≠ p + legDirection n i := fun p n i e => by
      simpa [legDirection] using congrArg im e
    refine eventually_view_eq_of_legs hψ hx hx' hv hv' hz' fun i hi => ?_
    rw [← hz']
    exact eventually_mem_segment_iff (hne _ _ _) (hne _ _ _) (map_nhdsWithin_openSegment (hg i hi))
  · rintro z ⟨hz, hzn⟩
    obtain hz' | hz' := drawing_eq_union d.1 ▸ hz
    swap
    · exact absurd hz' hzn
    obtain ⟨T, hT, hzT⟩ := mem_iUnion₂.1 hz'
    have h : T.1 ≠ T.2.1 := fun e => (im_lt_of_mem_strands hT).ne (congrArg im e)
    have hsub : insert z (openSegment ℝ T.1 T.2.1) ⊆ drawing d.1 \ nodes d.1 := by
      refine insert_subset ⟨hz, hzn⟩ fun w hw => ⟨drawing_eq_union d.1 ▸ .inl (mem_biUnion hT
        (openSegment_subset_segment ℝ _ _ hw)), fun hwn => ?_⟩
      obtain ⟨j, x, v, hx, -, e⟩ := (mem_nodes_iff d).1 hwn
      exact ne_point_of_mem_openSegment hT hw j (List.getElem?_eq_some_iff.1 hx).1 e
    have hinf : (openSegment ℝ T.1 T.2.1).Infinite := by
      rw [openSegment_eq_image_lineMap]
      exact (Ioo_infinite one_pos).image (AffineMap.lineMap_injective ℝ h).injOn
    obtain ⟨a, ha, ha'⟩ := hinf.exists_notMem_finite
      ((finite_lt_nat d'.1.length).image fun j => ψ.symm ((numbers d').point j))
    have haψ : ∀ j < d'.1.length, ψ a ≠ (numbers d').point j := fun j hj e =>
      ha' ⟨j, hj, ψ.symm_apply_eq.2 e.symm⟩
    have had := hsub (mem_insert_of_mem z ha)
    refine ⟨_, hsub, (convex_openSegment _ _).isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset ((closure_openSegment (𝕜 := ℝ) T.1 T.2.1).ge hzT) subset_closure),
      mem_insert _ _, a,
      mem_insert_of_mem _ ha, .inr ?_⟩
    refine (WebDrawing.Meets.eventually_eq N.sig.dual_dual hψ isPreconnected_singleton
      (singleton_subset_iff.2 had.1) ?_ (mem_singleton a) (mem_singleton a)
      (meets_of_image_arrowMarks hA hT ha (ne_point_of_mem_openSegment hT ha) haψ)).2
    rintro _ rfl
    exact ⟨isEdgePoint d had.1 had.2, isEdgePoint d' (hψ ▸ mem_image_of_mem ψ had.1)
      fun h => had.2 (ψ.injective.mem_set_image.1 (hn ▸ h))⟩

end WebNames

end CategoryTheory.PivotalCategoryB
