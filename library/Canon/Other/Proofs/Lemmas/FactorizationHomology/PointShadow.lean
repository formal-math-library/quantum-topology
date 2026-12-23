import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternDevelop
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPointFamily

/-!
# The shadow of embedded discs on the surface of a gluing pattern

The shadow of a family of embedded discs consists of their centres, framed by short chords in the
developed coordinate. A chord is short enough when it stays in the disc or in one band, where the
developing map is injective; how short this is varies continuously with the family.

## Main definitions

* `Canon.GluingPattern.sheetWeight`: functions with positive values on the disc and on the bands.
* `Canon.GluingPattern.chordLength`: the length of the chord of an embedded disc.
* `Canon.GluingPattern.shadow`: the shadow.

## Main results

* `Canon.GluingPattern.injective_develop_of_sheetWeight_pos`: the developing map is injective on
  each sheet.
* `Canon.GluingPattern.shadow_framing_of_affine`: the framing of a disc which is round in the
  developed coordinate is a positive multiple of its factor.
-/

open Set Topology Complex Metric

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- A weight on the plane, positive exactly in the open column of a leg below the real axis. -/
def legWeight (k : Fin (2 * n)) (z : ℂ) : ℝ :=
  max 0 ((z.re - 2 * (k : ℕ)) * (2 * (k : ℕ) + 1 - z.re)) * max 0 (-z.im)

theorem legWeight_nonneg (k : Fin (2 * n)) (z : ℂ) : 0 ≤ legWeight k z :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

theorem legWeight_pos_iff {k : Fin (2 * n)} {z : ℂ} :
    0 < legWeight k z ↔ z.re ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) ∧ z.im < 0 := by
  refine ⟨fun h => ?_, fun ⟨⟨h₁, h₂⟩, h₃⟩ => mul_pos (lt_max_of_lt_right
    (mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂))) (lt_max_of_lt_right (neg_pos.2 h₃))⟩
  have hy : z.im < 0 := by
    by_contra hy
    simp [legWeight, max_eq_left (show -z.im ≤ 0 by linarith)] at h
  refine ⟨?_, hy⟩
  by_contra hx
  have : (z.re - 2 * (k : ℕ)) * (2 * (k : ℕ) + 1 - z.re) ≤ 0 := by
    rcases not_and_or.1 hx with hx | hx
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  simp [legWeight, max_eq_left this] at h

theorem legWeight_eq_zero_of_ne {k l : Fin (2 * n)} (h : l ≠ k) {z : ℂ}
    (hz : z.re ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1)) : legWeight l z = 0 := by
  refine le_antisymm (not_lt.1 fun hl => ?_) (legWeight_nonneg l z)
  obtain ⟨⟨h₁, h₂⟩, -⟩ := legWeight_pos_iff.1 hl
  have e₁ : (2 * (l : ℕ) : ℝ) < (2 * (k : ℕ) + 1 : ℕ) := by push_cast; linarith [hz.2]
  have e₂ : (2 * (k : ℕ) : ℝ) < (2 * (l : ℕ) + 1 : ℕ) := by push_cast; linarith [hz.1]
  norm_cast at e₁ e₂
  exact h (Fin.ext (by omega))

/-- The weight of a band on a point of the disc. -/
def discWeight (i : Fin n) (z : ℂ) : ℝ := legWeight (P.fst i) z + legWeight (P.snd i) z

/-- The weight of a sheet on disjoint pieces: for the disc `none` the height over `-1` cut off at
`1`, and the height over one in a band; for a band the product of the distances to its edges. -/
def sheetFun : Option (Fin n) → gluingDisc n ⊕ Fin n × handleBand → ℝ
  | none => Sum.elim (fun z => min 1 ((z : ℂ).im + 1)) fun p => max 0 (|(p.2 : ℂ).im| - 1)
  | some i => Sum.elim (fun z => P.discWeight i z) fun p =>
      if p.1 = i then (p.2 : ℂ).re * (1 - (p.2 : ℂ).re) * (2 - |(p.2 : ℂ).im|) else 0

theorem sheetFun_glues (U : Option (Fin n)) {x y : gluingDisc n ⊕ Fin n × handleBand}
    (h : P.Glues x y) : P.sheetFun U x = P.sheetFun U y := by
  obtain ⟨i, w, z, rfl, rfl, h⟩ := h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := w.2
  have hb : P.bandMap (i, w) = P.discMap z := P.bandMap_eq_discMap_iff.2 h
  have hne : P.snd i ≠ P.fst i := (P.lt i).ne'
  cases U with
  | none =>
    rcases h with ⟨hy, e⟩ | ⟨hy, e⟩ <;> simp only [sheetFun, Sum.elim_inl, Sum.elim_inr, e]
    · rw [abs_of_neg (by linarith), max_eq_right (by linarith), min_eq_right] <;>
        simp [lowerEnd] <;> linarith
    · rw [abs_of_pos (by linarith), max_eq_right (by linarith), min_eq_right] <;>
        simp [upperEnd] <;> linarith
  | some j =>
    have hk : ∀ (l : Fin (2 * n)) (p : Fin n × Bool), P.place p = l → (z : ℂ).re ∈
        Ioo (2 * (l : ℕ) : ℝ) (2 * (l : ℕ) + 1) → p.1 ≠ j → P.discWeight j z = 0 := by
      rintro l p rfl hz hp
      rw [discWeight, legWeight_eq_zero_of_ne (fun e => hp ?_) hz,
        legWeight_eq_zero_of_ne (fun e => hp ?_) hz, add_zero]
      · exact (congrArg Prod.fst (P.place.injective e)).symm
      · exact (congrArg Prod.fst (P.place.injective e)).symm
    simp only [sheetFun, Sum.elim_inl, Sum.elim_inr]
    rcases h with ⟨hy, e⟩ | ⟨hy, e⟩ <;> simp only [e]
    · have hz : (z : ℂ).re ∈ Ioo (2 * (P.fst i : ℕ) : ℝ) (2 * (P.fst i : ℕ) + 1) := by
        simp [e, lowerEnd]
        constructor <;> linarith
      split_ifs with hij
      · subst hij
        rw [← e, discWeight, legWeight_eq_zero_of_ne hne hz, legWeight, e, add_zero]
        simp [lowerEnd]
        rw [max_eq_right (by nlinarith), max_eq_right (by linarith), abs_of_neg (by linarith)]
        ring
      · rw [← e]
        exact (hk _ (i, false) rfl hz hij).symm
    · have hz : (z : ℂ).re ∈ Ioo (2 * (P.snd i : ℕ) : ℝ) (2 * (P.snd i : ℕ) + 1) := by
        simp [e, upperEnd]
        constructor <;> linarith
      split_ifs with hij
      · subst hij
        rw [← e, discWeight, legWeight_eq_zero_of_ne hne.symm hz, legWeight, e, zero_add]
        simp [upperEnd]
        rw [max_eq_right (by nlinarith), max_eq_right (by linarith), abs_of_pos (by linarith)]
        ring
      · rw [← e]
        exact (hk _ (i, true) rfl hz hij).symm

/-- A function on the surface which is positive exactly on one sheet, the disc or a band. -/
def sheetWeight (U : Option (Fin n)) : C(P.Surface, ℝ) where
  toFun := Quot.lift (P.sheetFun U) fun _ _ => P.sheetFun_glues U
  continuous_toFun := continuous_quot_lift _ <| by
    cases U with
    | none => exact .sumElim (by fun_prop) (by fun_prop)
    | some i =>
      refine .sumElim ?_ (continuous_prod_of_discrete_left.2 fun j => ?_)
      · unfold discWeight legWeight
        fun_prop
      · by_cases h : j = i <;> simp [h] <;> fun_prop

theorem sheetWeight_discMap (U : Option (Fin n)) (z : gluingDisc n) :
    P.sheetWeight U (P.discMap z) = P.sheetFun U (.inl z) :=
  rfl

theorem sheetWeight_bandMap (U : Option (Fin n)) (p : Fin n × handleBand) :
    P.sheetWeight U (P.bandMap p) = P.sheetFun U (.inr p) :=
  rfl

theorem sheetWeight_nonneg (U : Option (Fin n)) (x : P.Surface) : 0 ≤ P.sheetWeight U x := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩ <;> cases U <;>
    simp only [sheetWeight_discMap, sheetWeight_bandMap, sheetFun, Sum.elim_inl, Sum.elim_inr]
  · exact le_min one_pos.le (by linarith [neg_one_lt_im_of_mem_gluingDisc z.2])
  · exact add_nonneg (legWeight_nonneg _ _) (legWeight_nonneg _ _)
  · exact le_max_left _ _
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := w.2
    split_ifs
    · exact mul_nonneg (mul_nonneg h₁.le (by linarith)) (sub_nonneg.2 (abs_le.2 ⟨h₃.le, h₄.le⟩))
    · exact le_rfl

/-- Every point is in some sheet. -/
theorem exists_sheetWeight_pos (x : P.Surface) : ∃ U, 0 < P.sheetWeight U x := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact ⟨none, lt_min one_pos (by linarith [neg_one_lt_im_of_mem_gluingDisc z.2])⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := w.2
    refine ⟨some i, ?_⟩
    rw [sheetWeight_bandMap]
    simp only [sheetFun, Sum.elim_inr, if_pos]
    exact mul_pos (mul_pos h₁ (by linarith)) (sub_pos.2 (abs_lt.2 ⟨h₃, h₄⟩))

theorem mem_range_discMap_of_sheetWeight_pos {x : P.Surface} (h : 0 < P.sheetWeight none x) :
    x ∈ range P.discMap := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact mem_range_self z
  · simp only [sheetWeight_bandMap, sheetFun, Sum.elim_inr, lt_max_iff, lt_irrefl, false_or,
      sub_pos, lt_abs] at h
    rcases h with h | h
    · exact ⟨⟨_, P.upperEnd_mem i w.2 h⟩, (P.bandMap_eq_discMap_iff.2 (.inr ⟨h, rfl⟩)).symm⟩
    · exact ⟨⟨_, P.lowerEnd_mem i w.2 (by linarith)⟩,
        (P.bandMap_eq_discMap_iff.2 (.inl ⟨by linarith, rfl⟩)).symm⟩

theorem mem_range_bandMap_of_sheetWeight_pos {i : Fin n} {x : P.Surface}
    (h : 0 < P.sheetWeight (some i) x) : x ∈ range fun w => P.bandMap (i, w) := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨j, w, rfl⟩
  · simp only [sheetWeight_discMap, sheetFun, Sum.elim_inl, discWeight] at h
    have hy := neg_one_lt_im_of_mem_gluingDisc z.2
    rcases (legWeight_nonneg (P.fst i) (z : ℂ)).lt_or_eq with h' | h'
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := legWeight_pos_iff.1 h'
      refine ⟨⟨P.lowerEnd i z, ⟨?_, ?_⟩, ?_, ?_⟩,
        P.bandMap_eq_discMap_iff.2 (.inl ⟨?_, by simp [lowerEnd]; ring⟩)⟩ <;>
        simp [lowerEnd] <;> linarith
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := legWeight_pos_iff.1 (by linarith : 0 < legWeight (P.snd i) (z : ℂ))
      let c : ℂ := (2 * (P.snd i : ℕ) : ℝ) - 2 * I
      refine ⟨⟨(z : ℂ) - c, ⟨?_, ?_⟩, ?_, ?_⟩,
        P.bandMap_eq_discMap_iff.2 (.inr ⟨?_, by simp [upperEnd, c]⟩)⟩ <;>
        simp [c] <;> linarith
  · simp only [sheetWeight_bandMap, sheetFun, Sum.elim_inr] at h
    split_ifs at h with hij
    · exact ⟨w, by rw [← hij]⟩
    · exact absurd h (lt_irrefl _)

/-- The developing map is injective on each sheet. -/
theorem injective_develop_of_sheetWeight_pos {U : Option (Fin n)} {x y : P.Surface}
    (hx : 0 < P.sheetWeight U x) (hy : 0 < P.sheetWeight U y)
    (h : P.develop x = P.develop y) : x = y := by
  cases U with
  | none =>
    obtain ⟨z, rfl⟩ := P.mem_range_discMap_of_sheetWeight_pos hx
    obtain ⟨z', rfl⟩ := P.mem_range_discMap_of_sheetWeight_pos hy
    exact congrArg P.discMap (Subtype.ext h)
  | some i =>
    obtain ⟨w, rfl⟩ := P.mem_range_bandMap_of_sheetWeight_pos hx
    obtain ⟨w', rfl⟩ := P.mem_range_bandMap_of_sheetWeight_pos hy
    exact congrArg (fun v => P.bandMap (i, v)) ((P.isOpenEmbedding_bandDevelop i).injective h)

/-- The closed disc of radius one half, inside the open unit disc. -/
def halfDisc : Set PlaneDisc := Subtype.val ⁻¹' closedBall 0 (1 / 2)

theorem isCompact_halfDisc : IsCompact halfDisc := by
  refine Subtype.isCompact_iff.2 ?_
  rw [halfDisc, image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.2 (closedBall_subset_ball (by norm_num))]
  exact isCompact_closedBall _ _

/-- The room an embedded disc has around its centre in a sheet. -/
def sheetRoom (f : PlaneDisc → P.Surface) (U : Option (Fin n)) : ℝ :=
  sInf ((fun w : PlaneDisc => ‖(w : ℂ)‖ + P.sheetWeight U (f w)) '' halfDisc)

/-- The length of the chord of an embedded disc: half the largest room in a sheet, at most one
half. -/
def chordLength (f : PlaneDisc → P.Surface) : ℝ :=
  min (1 / 2) (Finset.univ.sup' Finset.univ_nonempty (P.sheetRoom f) / 2)

theorem sheetRoom_le {f : PlaneDisc → P.Surface} (hf : Continuous f) (U : Option (Fin n))
    {w : PlaneDisc} (hw : w ∈ halfDisc) :
    P.sheetRoom f U ≤ ‖(w : ℂ)‖ + P.sheetWeight U (f w) :=
  csInf_le (isCompact_halfDisc.image (by fun_prop)).bddBelow (mem_image_of_mem _ hw)

theorem chordLength_pos {f : PlaneDisc → P.Surface} (hf : Continuous f) : 0 < P.chordLength f := by
  obtain ⟨U, hU⟩ := P.exists_sheetWeight_pos (f planeDiscCentre)
  have h0 : planeDiscCentre ∈ halfDisc := by simp [halfDisc, planeDiscCentre]
  obtain ⟨w, hw, e⟩ := (isCompact_halfDisc.image
    (f := fun w : PlaneDisc => ‖(w : ℂ)‖ + P.sheetWeight U (f w)) (by fun_prop)).sInf_mem
      ((nonempty_of_mem h0).image _)
  have hroom : 0 < P.sheetRoom f U := by
    rw [sheetRoom, ← e]
    rcases (norm_nonneg (w : ℂ)).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h (P.sheetWeight_nonneg _ _)
    · obtain rfl : w = planeDiscCentre := Subtype.ext (norm_eq_zero.1 h.symm)
      exact add_pos_of_nonneg_of_pos (norm_nonneg _) hU
  exact lt_min (by norm_num) (half_pos (hroom.trans_le (Finset.le_sup' _ (Finset.mem_univ U))))

theorem chordLength_le (f : PlaneDisc → P.Surface) : P.chordLength f ≤ 1 / 2 :=
  min_le_left _ _

/-- Within the chord length of the centre an embedded disc stays in one sheet. -/
theorem exists_sheet {f : PlaneDisc → P.Surface} (hf : Continuous f) : ∃ U, ∀ w : PlaneDisc,
    ‖(w : ℂ)‖ ≤ P.chordLength f → 0 < P.sheetWeight U (f w) := by
  obtain ⟨U, -, hU⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (P.sheetRoom f)
  refine ⟨U, fun w hw => ?_⟩
  have h₁ := P.sheetRoom_le hf U
    (show w ∈ halfDisc by simpa [halfDisc] using hw.trans (P.chordLength_le f))
  have h₂ := P.chordLength_pos hf
  have h₃ : P.chordLength f ≤ P.sheetRoom f U / 2 := hU ▸ min_le_right _ _
  linarith

/-- The end of the chord of an embedded disc. -/
def chordEnd {f : PlaneDisc → P.Surface} (hf : Continuous f) : PlaneDisc :=
  ⟨P.chordLength f, by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos (P.chordLength_pos hf)]
    linarith [P.chordLength_le f]⟩

theorem develop_chordEnd_ne {f : PlaneDisc → P.Surface} (hf : Continuous f)
    (hi : Function.Injective f) :
    P.develop (f (P.chordEnd hf)) - P.develop (f planeDiscCentre) ≠ 0 := fun h => by
  obtain ⟨U, hU⟩ := P.exists_sheet hf
  have hpos := P.chordLength_pos hf
  have := congrArg (fun w : PlaneDisc => (w : ℂ)) (hi (P.injective_develop_of_sheetWeight_pos
    (hU (P.chordEnd hf) (by simp [chordEnd, abs_of_pos hpos]))
    (hU planeDiscCentre (by simp [planeDiscCentre, hpos.le])) (sub_eq_zero.1 h)))
  simp [chordEnd, planeDiscCentre, hpos.ne'] at this

theorem continuous_eval_embedding (i : Fin r) :
    Continuous fun q : DiscEmbeddings P.orientation r × PlaneDisc => q.1.1 (i, q.2) := by
  have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
  fun_prop

theorem continuous_chordLength (i : Fin r) : Continuous
    fun e : DiscEmbeddings P.orientation r => P.chordLength fun w => e.1 (i, w) := by
  refine continuous_const.min (Continuous.div_const
    (Continuous.finset_sup'_apply _ fun U _ => isCompact_halfDisc.continuous_sInf ?_) _)
  exact (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).add
    ((P.sheetWeight U).continuous.comp (P.continuous_eval_embedding i))

/-- The end of the chord of one disc of a family. -/
def familyChordEnd (e : DiscEmbeddings P.orientation r) (i : Fin r) : PlaneDisc :=
  P.chordEnd (f := fun w => e.1 (i, w)) (e.1.continuous.comp (Continuous.prodMk_right i))

/-- The shadow of embedded discs: their centres, each framed by the chord of its disc in the
developed coordinate. -/
def shadow (r : ℕ) : C(DiscEmbeddings P.orientation r, P.PointFamily r) where
  toFun e := ⟨fun i => (e.centres i,
      P.develop (e.1 (i, P.familyChordEnd e i)) - P.develop (e.centres i)),
    e.injective_centres,
    fun i => P.develop_chordEnd_ne (f := fun w => e.1 (i, w)) _
      fun _ _ h => congrArg Prod.snd (e.2.1.injective h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hc : Continuous fun e : DiscEmbeddings P.orientation r => e.centres i :=
      (P.continuous_eval_embedding i).comp (continuous_id.prodMk continuous_const)
    exact hc.prodMk ((P.develop.continuous.comp ((P.continuous_eval_embedding i).comp
      (continuous_id.prodMk ((continuous_ofReal.comp (P.continuous_chordLength i)).subtype_mk
        fun e => (P.familyChordEnd e i).2)))).sub (P.develop.continuous.comp hc))

@[simp]
theorem shadow_point (e : DiscEmbeddings P.orientation r) (i : Fin r) :
    (P.shadow r e).point i = e.centres i :=
  rfl

theorem shadow_framing (e : DiscEmbeddings P.orientation r) (i : Fin r) :
    (P.shadow r e).framing i =
      P.develop (e.1 (i, P.familyChordEnd e i)) - P.develop (e.centres i) :=
  rfl

/-- A disc which is round in the developed coordinate is framed by a positive multiple of its
factor. -/
theorem shadow_framing_of_affine {e : DiscEmbeddings P.orientation r} {i : Fin r} {a : ℂ}
    (h : ∀ z : PlaneDisc, P.develop (e.1 (i, z)) = P.develop (e.centres i) + a * z) :
    ∃ c : ℝ, 0 < c ∧ (P.shadow r e).framing i = c * a :=
  ⟨P.chordLength fun w => e.1 (i, w), P.chordLength_pos (e.1.continuous.comp
    (Continuous.prodMk_right i)), by rw [shadow_framing, h, add_sub_cancel_left, mul_comm]; rfl⟩

/-- The shadow of a disc depends on that disc alone. -/
theorem shadow_apply_eq {s : ℕ} {e : DiscEmbeddings P.orientation r}
    {e' : DiscEmbeddings P.orientation s} {i : Fin r} {j : Fin s}
    (h : ∀ w, e.1 (i, w) = e'.1 (j, w)) : (P.shadow r e).1 i = (P.shadow s e').1 j := by
  have hl : P.familyChordEnd e i = P.familyChordEnd e' j :=
    Subtype.ext (congrArg (fun f => ((P.chordLength f : ℝ) : ℂ)) (funext h))
  exact Prod.ext (h _) (by
    show P.develop (e.1 _) - P.develop (e.1 _) = P.develop (e'.1 _) - P.develop (e'.1 _)
    rw [h, h, hl])

end Canon.GluingPattern

end
