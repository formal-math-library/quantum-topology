import Canon.Other.Proofs.FactorizationHomology.GluingPatternSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Manifold.SurfaceOrientation

/-!
# The charts of the surface of a gluing pattern

The disc and the bands are openly embedded in the surface of a gluing pattern, and their charts
change by affine maps.
-/

open Set Topology Complex

noncomputable section

namespace Canon

theorem isOpen_gluingDisc (n : ℕ) : IsOpen (gluingDisc n) :=
  (isOpen_lt continuous_const continuous_im).union
    (isOpen_iUnion fun _ => isOpen_Ioo.reProdIm isOpen_Ioo)

theorem isOpen_handleBand : IsOpen handleBand :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- The chart in the plane of an open embedding of an open subset of the plane. -/
def planeChart {S : Type*} [TopologicalSpace S] {U : Set ℂ} [Nonempty U] (hU : IsOpen U)
    {f : U → S} (hf : IsOpenEmbedding f) : OpenPartialHomeomorph S ℂ :=
  (hf.toOpenPartialHomeomorph f).symm.trans
    (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem planeChart_source {S : Type*} [TopologicalSpace S] {U : Set ℂ} [Nonempty U]
    (hU : IsOpen U) {f : U → S} (hf : IsOpenEmbedding f) : (planeChart hU hf).source = range f := by
  simp [planeChart]

theorem planeChart_apply {S : Type*} [TopologicalSpace S] {U : Set ℂ} [Nonempty U]
    (hU : IsOpen U) {f : U → S} (hf : IsOpenEmbedding f) (z : U) :
    planeChart hU hf (f z) = z := by
  simp [planeChart, hf.toOpenPartialHomeomorph_left_inv f]

theorem planeChart_symm_apply {S : Type*} [TopologicalSpace S] {U : Set ℂ} [Nonempty U]
    (hU : IsOpen U) {f : U → S} (hf : IsOpenEmbedding f) (z : U) :
    (planeChart hU hf).symm z = f z := by
  have h := (planeChart hU hf).left_inv (x := f z) (by simp [planeChart_source])
  rwa [planeChart_apply] at h

/-- Two plane charts related near a point by an affine map with non-zero factor have a transition
which preserves orientation there. -/
theorem isPlaneOrientationPreservingAt_transition {S : Type*} [TopologicalSpace S] {U V : Set ℂ}
    [Nonempty U] [Nonempty V] (hU : IsOpen U) (hV : IsOpen V) {f : U → S} {g : V → S}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) {a b : ℂ} (ha : a ≠ 0) {z : U}
    (hz : a * z + b ∈ V)
    (h : ∀ᶠ u in 𝓝 (z : ℂ), ∀ (hu : u ∈ U) (hv : a * u + b ∈ V), f ⟨u, hu⟩ = g ⟨_, hv⟩) :
    IsPlaneOrientationPreservingAt (planeChart hV hg ∘ (planeChart hU hf).symm) z := by
  refine (isPlaneOrientationPreservingAt_affine ha b z).congr ?_
  have hc : Continuous fun u : ℂ => a * u + b := by fun_prop
  filter_upwards [h, hU.eventually_mem z.2, hc.continuousAt.eventually_mem (hV.mem_nhds hz)]
    with u hu hU' hV'
  rw [Function.comp_apply, planeChart_symm_apply hU hf ⟨u, hU'⟩, hu hU' hV', planeChart_apply]

instance (n : ℕ) : Nonempty (gluingDisc n) :=
  ⟨⟨I, Or.inl (by simp)⟩⟩

instance : Nonempty handleBand :=
  ⟨⟨1 / 2, by simp [handleBand, mem_reProdIm]; norm_num⟩⟩

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

theorem upperEnd_mem (i : Fin n) {w : ℂ} (hw : w ∈ handleBand) (h : 1 < w.im) :
    P.upperEnd i w ∈ gluingDisc n := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hw
  refine Or.inr (mem_iUnion.2 ⟨P.snd i, ⟨?_, ?_⟩, ?_, ?_⟩) <;>
    simp [upperEnd] <;> linarith

theorem lowerEnd_mem (i : Fin n) {w : ℂ} (hw : w ∈ handleBand) (h : w.im < -1) :
    P.lowerEnd i w ∈ gluingDisc n := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hw
  refine Or.inr (mem_iUnion.2 ⟨P.fst i, ⟨?_, ?_⟩, ?_, ?_⟩) <;>
    simp [lowerEnd] <;> linarith

/-- A point in disc and bands, moved into the disc if it is glued to a point there. -/
def normalForm : gluingDisc n ⊕ Fin n × handleBand → gluingDisc n ⊕ Fin n × handleBand
  | Sum.inl z => Sum.inl z
  | Sum.inr (i, w) =>
    if h : (w : ℂ).im < -1 then Sum.inl ⟨_, P.lowerEnd_mem i w.2 h⟩
    else if h' : 1 < (w : ℂ).im then Sum.inl ⟨_, P.upperEnd_mem i w.2 h'⟩
    else Sum.inr (i, w)

theorem mk_eq_mk_iff {x y : gluingDisc n ⊕ Fin n × handleBand} :
    Quot.mk P.Glues x = Quot.mk P.Glues y ↔ P.normalForm x = P.normalForm y := by
  have key : ∀ x, Quot.mk P.Glues (P.normalForm x) = Quot.mk P.Glues x := by
    rintro (z | ⟨i, w⟩)
    · rfl
    · simp only [normalForm]
      split_ifs with h h'
      · exact (Quot.sound ⟨i, w, ⟨_, P.lowerEnd_mem i w.2 h⟩, rfl, rfl, Or.inl ⟨h, rfl⟩⟩).symm
      · exact (Quot.sound ⟨i, w, ⟨_, P.upperEnd_mem i w.2 h'⟩, rfl, rfl, Or.inr ⟨h', rfl⟩⟩).symm
      · rfl
  refine ⟨fun h => ?_, fun h => by rw [← key x, h, key y]⟩
  refine congrArg (Quot.lift P.normalForm ?_) h
  rintro _ _ ⟨i, w, z, rfl, rfl, ⟨hw, hz⟩ | ⟨hw, hz⟩⟩
  · simp only [normalForm, dif_pos hw]
    exact congrArg Sum.inl (Subtype.ext hz.symm)
  · simp only [normalForm, dif_neg (show ¬(w : ℂ).im < -1 by linarith), dif_pos hw]
    exact congrArg Sum.inl (Subtype.ext hz.symm)

theorem bandMap_eq_discMap_iff {i : Fin n} {w : handleBand} {z : gluingDisc n} :
    P.bandMap (i, w) = P.discMap z ↔
      (w : ℂ).im < -1 ∧ (z : ℂ) = P.lowerEnd i w ∨ 1 < (w : ℂ).im ∧ (z : ℂ) = P.upperEnd i w := by
  refine P.mk_eq_mk_iff.trans ?_
  simp only [normalForm]
  split_ifs with h h'
  · simp [Subtype.ext_iff, h, eq_comm, show ¬1 < (w : ℂ).im by linarith]
  · simp [Subtype.ext_iff, h, h', eq_comm]
  · simp [h, h']

theorem re_le_of_bandMap_eq_discMap {i : Fin n} {w : handleBand} {z : gluingDisc n}
    (h : P.bandMap (i, w) = P.discMap z) : (z : ℂ).re ≤ 4 * n := by
  have := w.2.1.1
  have := w.2.1.2
  have h₁ : ((P.fst i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.fst i).2
  have h₂ : ((P.snd i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.snd i).2
  rcases P.bandMap_eq_discMap_iff.1 h with ⟨-, e⟩ | ⟨-, e⟩ <;>
    simp [e, lowerEnd, upperEnd] <;> linarith

theorem place_eq_of_abs_sub_lt {p q : Fin n × Bool}
    (h : |(2 * (P.place p : ℕ) : ℝ) - 2 * (P.place q : ℕ)| < 1) : p = q := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  refine P.place.injective (Fin.ext ?_)
  have h₃ : (2 * (P.place q : ℕ) : ℝ) < (2 * (P.place p : ℕ) + 1 : ℕ) := by push_cast; linarith
  have h₄ : (2 * (P.place p : ℕ) : ℝ) < (2 * (P.place q : ℕ) + 1 : ℕ) := by push_cast; linarith
  norm_cast at h₃ h₄
  omega

theorem discMap_injective : Function.Injective P.discMap := fun _ _ h =>
  Sum.inl_injective (P.mk_eq_mk_iff.1 h)

theorem bandMap_injective : Function.Injective P.bandMap := by
  rintro ⟨i, w⟩ ⟨j, v⟩ h
  have h' := P.mk_eq_mk_iff.1 h
  have hre : ∀ u : handleBand, 0 < (u : ℂ).re ∧ (u : ℂ).re < 1 := fun u => ⟨u.2.1.1, u.2.1.2⟩
  have := hre w
  have := hre v
  simp only [normalForm] at h'
  split_ifs at h' <;> first
    | exact Sum.inr_injective h'
    | simp at h'
  all_goals
    have er := congrArg Complex.re h'
    have ei := congrArg Complex.im h'
    simp [lowerEnd, upperEnd] at er ei
    have hp : ∀ {p q : Fin n × Bool},
        (-1 : ℝ) < 2 * (P.place p : ℕ) - 2 * (P.place q : ℕ) →
        (2 * (P.place p : ℕ) - 2 * (P.place q : ℕ) : ℝ) < 1 → p = q :=
      fun h₁ h₂ => P.place_eq_of_abs_sub_lt (abs_lt.2 ⟨h₁, h₂⟩)
  · obtain rfl : i = j :=
      congrArg Prod.fst (hp (p := (i, false)) (q := (j, false)) (by linarith) (by linarith))
    exact Prod.ext rfl (Subtype.ext (Complex.ext (by linarith) (by linarith)))
  · have := hp (p := (i, false)) (q := (j, true)) (by linarith) (by linarith)
    simp at this
  · have := hp (p := (i, true)) (q := (j, false)) (by linarith) (by linarith)
    simp at this
  · obtain rfl : i = j :=
      congrArg Prod.fst (hp (p := (i, true)) (q := (j, true)) (by linarith) (by linarith))
    exact Prod.ext rfl (Subtype.ext (Complex.ext (by linarith) (by linarith)))

theorem isOpenEmbedding_discMap : IsOpenEmbedding P.discMap := by
  refine .of_continuous_injective_isOpenMap P.discMap.continuous P.discMap_injective fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sum_iff]
  refine ⟨(P.discMap_injective.preimage_image (Subtype.val ⁻¹' V)).symm ▸ hU, ?_⟩
  have hl : Continuous fun p : Fin n × handleBand => P.lowerEnd p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i => by unfold lowerEnd; fun_prop
  have hu : Continuous fun p : Fin n × handleBand => P.upperEnd p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i => by unfold upperEnd; fun_prop
  have hw : Continuous fun p : Fin n × handleBand => (p.2 : ℂ).im := by fun_prop
  convert ((isOpen_lt hw (continuous_const (y := (-1 : ℝ)))).inter (hV.preimage hl)).union
    ((isOpen_lt (continuous_const (y := (1 : ℝ))) hw).inter (hV.preimage hu)) using 1
  ext ⟨i, w⟩
  simp only [mem_preimage, mem_image, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, e⟩
    rcases P.bandMap_eq_discMap_iff.1 e.symm with ⟨h, e'⟩ | ⟨h, e'⟩
    · exact .inl ⟨h, e' ▸ hz⟩
    · exact .inr ⟨h, e' ▸ hz⟩
  · rintro (⟨h, hz⟩ | ⟨h, hz⟩)
    · exact ⟨⟨_, P.lowerEnd_mem i w.2 h⟩, hz,
        (P.bandMap_eq_discMap_iff.2 (.inl ⟨h, rfl⟩)).symm⟩
    · exact ⟨⟨_, P.upperEnd_mem i w.2 h⟩, hz,
        (P.bandMap_eq_discMap_iff.2 (.inr ⟨h, rfl⟩)).symm⟩

theorem isOpenEmbedding_bandMap : IsOpenEmbedding P.bandMap := by
  refine .of_continuous_injective_isOpenMap P.bandMap.continuous P.bandMap_injective fun U hU => ?_
  rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sum_iff]
  refine ⟨?_, (P.bandMap_injective.preimage_image U).symm ▸ hU⟩
  have hi : ∀ i, ∃ V : Set ℂ, IsOpen V ∧ Subtype.val ⁻¹' V = {w : handleBand | (i, w) ∈ U} :=
    fun i => isOpen_induced_iff.1 (hU.preimage (Continuous.prodMk_right i))
  choose V hV hVU using hi
  have he : ∀ i (w : handleBand), (w : ℂ) ∈ V i ↔ (i, w) ∈ U := fun i w => by
    rw [← mem_preimage, hVU i]
    rfl
  have hopen : IsOpen (⋃ i, (P.lowerEnd i '' (V i ∩ handleBand ∩ {w | w.im < -1}) ∪
      P.upperEnd i '' (V i ∩ handleBand ∩ {w | 1 < w.im}))) := by
    refine isOpen_iUnion fun i => IsOpen.union ?_ ?_
    · exact ((Homeomorph.mulLeft₀ (-1 : ℂ) (by norm_num)).trans (Homeomorph.addRight _)).isOpenMap _
        (((hV i).inter isOpen_handleBand).inter (isOpen_lt continuous_im continuous_const))
    · exact ((Homeomorph.mulLeft₀ (1 : ℂ) one_ne_zero).trans (Homeomorph.addRight _)).isOpenMap _
        (((hV i).inter isOpen_handleBand).inter (isOpen_lt continuous_const continuous_im))
  convert hopen.preimage (continuous_subtype_val (p := (· ∈ gluingDisc n))) using 1
  ext z
  simp only [mem_preimage, mem_image, mem_iUnion, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, w⟩, hwU, hwz⟩
    refine ⟨i, ?_⟩
    rcases (P.bandMap_eq_discMap_iff).1 hwz with ⟨h, e⟩ | ⟨h, e⟩
    · exact .inl ⟨w, ⟨⟨(he i w).2 hwU, w.2⟩, h⟩, e.symm⟩
    · exact .inr ⟨w, ⟨⟨(he i w).2 hwU, w.2⟩, h⟩, e.symm⟩
  · rintro ⟨i, ⟨w, ⟨⟨hwV, hwB⟩, h⟩, e⟩ | ⟨w, ⟨⟨hwV, hwB⟩, h⟩, e⟩⟩
    · exact ⟨(i, ⟨w, hwB⟩), (he i ⟨w, hwB⟩).1 hwV, (P.bandMap_eq_discMap_iff).2 (.inl ⟨h, e.symm⟩)⟩
    · exact ⟨(i, ⟨w, hwB⟩), (he i ⟨w, hwB⟩).1 hwV, (P.bandMap_eq_discMap_iff).2 (.inr ⟨h, e.symm⟩)⟩

theorem isOpenEmbedding_band (i : Fin n) : IsOpenEmbedding fun w => P.bandMap (i, w) :=
  P.isOpenEmbedding_bandMap.comp (.of_continuous_injective_isOpenMap (Continuous.prodMk_right i)
    (fun _ _ h => congrArg Prod.snd h) fun U hU => by
      rw [← singleton_prod]
      exact (isOpen_discrete _).prod hU)

/-- The chart of the disc. -/
def discChart : OpenPartialHomeomorph P.Surface ℂ :=
  planeChart (isOpen_gluingDisc n) P.isOpenEmbedding_discMap

/-- The chart of a band. -/
def bandChart (i : Fin n) : OpenPartialHomeomorph P.Surface ℂ :=
  planeChart isOpen_handleBand (P.isOpenEmbedding_band i)

theorem exists_discMap_or_bandMap (x : P.Surface) :
    (∃ z, P.discMap z = x) ∨ ∃ i w, P.bandMap (i, w) = x := by
  induction x using Quot.ind with
  | mk p =>
    rcases p with z | ⟨i, w⟩
    · exact .inl ⟨z, rfl⟩
    · exact .inr ⟨i, w, rfl⟩

theorem transition_band_disc (i : Fin n) {w : handleBand} {z : gluingDisc n}
    (h : P.bandMap (i, w) = P.discMap z) :
    IsPlaneOrientationPreservingAt (P.discChart ∘ (P.bandChart i).symm) w := by
  rcases P.bandMap_eq_discMap_iff.1 h with ⟨hw, hz⟩ | ⟨hw, hz⟩
  · refine isPlaneOrientationPreservingAt_transition (hU := _) (hV := _) _ _
      (a := -1) (b := (2 * (P.fst i : ℕ) + 1 : ℝ) - 2 * I) (by norm_num) ?_ ?_
    · rw [show -1 * (w : ℂ) + _ = P.lowerEnd i w from rfl, ← hz]
      exact z.2
    · filter_upwards [(isOpen_lt continuous_im continuous_const).eventually_mem hw] with u hu hU hV
      exact P.bandMap_eq_discMap_iff.2 (.inl ⟨hu, rfl⟩)
  · refine isPlaneOrientationPreservingAt_transition (hU := _) (hV := _) _ _
      (a := 1) (b := (2 * (P.snd i : ℕ) : ℝ) - 2 * I) one_ne_zero ?_ ?_
    · rw [show 1 * (w : ℂ) + _ = P.upperEnd i w from rfl, ← hz]
      exact z.2
    · filter_upwards [(isOpen_lt continuous_const continuous_im).eventually_mem hw] with u hu hU hV
      exact P.bandMap_eq_discMap_iff.2 (.inr ⟨hu, rfl⟩)

theorem transition_disc_band (i : Fin n) {w : handleBand} {z : gluingDisc n}
    (h : P.bandMap (i, w) = P.discMap z) :
    IsPlaneOrientationPreservingAt (P.bandChart i ∘ P.discChart.symm) z := by
  rcases P.bandMap_eq_discMap_iff.1 h with ⟨hw, hz⟩ | ⟨hw, hz⟩
  · refine isPlaneOrientationPreservingAt_transition (hU := _) (hV := _) _ _
      (a := -1) (b := (2 * (P.fst i : ℕ) + 1 : ℝ) - 2 * I) (by norm_num) ?_ ?_
    · convert w.2 using 1
      simp [hz, lowerEnd]
      ring
    · have hc : Continuous fun u : ℂ => (-1 * u + ((2 * (P.fst i : ℕ) + 1 : ℝ) - 2 * I)).im := by
        fun_prop
      filter_upwards [(isOpen_lt hc continuous_const).eventually_mem (x := (z : ℂ))
        (show _ < (-1 : ℝ) by simpa [hz, lowerEnd] using hw)] with u hu hU hV
      exact (P.bandMap_eq_discMap_iff.2 (.inl ⟨hu, by simp [lowerEnd]; ring⟩)).symm
  · refine isPlaneOrientationPreservingAt_transition (hU := _) (hV := _) _ _
      (a := 1) (b := -((2 * (P.snd i : ℕ) : ℝ) - 2 * I)) one_ne_zero ?_ ?_
    · convert w.2 using 1
      simp [hz, upperEnd]
      ring
    · have hc : Continuous fun u : ℂ => (1 * u + -((2 * (P.snd i : ℕ) : ℝ) - 2 * I)).im := by
        fun_prop
      filter_upwards [(isOpen_lt continuous_const hc).eventually_mem (x := (z : ℂ))
        (show (1 : ℝ) < _ by simpa [hz, upperEnd] using hw)] with u hu hU hV
      exact (P.bandMap_eq_discMap_iff.2 (.inr ⟨hu, by simp [upperEnd]; ring⟩)).symm

/-- The charts of the disc and of the bands change by maps which preserve the orientation of the
plane. -/
theorem compatible_charts : ∀ e ∈ insert P.discChart (range P.bandChart),
    ∀ e' ∈ insert P.discChart (range P.bandChart), ∀ x ∈ e.source ∩ e'.source,
      IsPlaneOrientationPreservingAt (e' ∘ e.symm) (e x) := by
  rintro e (rfl | ⟨i, rfl⟩) e' (rfl | ⟨j, rfl⟩) x ⟨hx, hx'⟩ <;>
    simp only [discChart, bandChart, planeChart_source, mem_range] at hx hx'
  · obtain ⟨z, rfl⟩ := hx
    rw [discChart, planeChart_apply]
    refine isPlaneOrientationPreservingAt_transition _ _ _ _ one_ne_zero (b := 0) (by simp) ?_
    exact Filter.Eventually.of_forall fun u hU hV => by simp
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, hw⟩ := hx'
    rw [discChart, planeChart_apply]
    exact P.transition_disc_band j hw
  · obtain ⟨w, rfl⟩ := hx
    obtain ⟨z, hz⟩ := hx'
    rw [bandChart, planeChart_apply]
    exact P.transition_band_disc i hz.symm
  · obtain ⟨w, rfl⟩ := hx
    obtain ⟨v, hv⟩ := hx'
    obtain rfl : j = i := congrArg Prod.fst (P.bandMap_injective hv)
    rw [bandChart, planeChart_apply]
    refine isPlaneOrientationPreservingAt_transition _ _ _ _ one_ne_zero (b := 0) (by simp) ?_
    exact Filter.Eventually.of_forall fun u hU hV => by simp

end GluingPattern

end Canon

end
