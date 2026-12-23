/-
The circle cut at finitely many points, and gluing decompositions of it.
-/
import Canon.BlobComplex.Configuration
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.Circle.Offset

/-!
# The circle cut at finitely many points

A point of the circle cut at a finite set `S` is a point `x` of the circle together with, for
each `s ∈ S`, a number `t ∈ [0, 1]` with `s + t = x`: at a cut point there are two of them.
Removing cut points is a gluing, so a decreasing sequence of sets of cut points gives a gluing
decomposition of the circle, of which each set is a stage.

## Main definitions

* `ChainFactorization.BlobGluing.CircleCut.cut S`: the circle cut at `S`.
* `ChainFactorization.BlobGluing.CircleCut.glue`: forgetting cut points.
* `ChainFactorization.BlobGluing.CircleCut.toCircle`: the decomposition of a decreasing sequence.

## Main results

* `ChainFactorization.BlobGluing.CircleCut.exists_isStage`: each set of cut points is a stage.
* `ChainFactorization.BlobGluing.CircleCut.exists_component`: between two neighbouring cut points
  lies an interval component.
-/

open Set Topology UnitAddCircle

noncomputable section

namespace ChainFactorization.BlobGluing.CircleCut

open BlobComplex BlobComplex.ManifoldSanity

variable {S S' : Finset UnitAddCircle}

variable (S) in
/-- The points of the circle cut at `S`. -/
def space : Set (UnitAddCircle × (↥S → Icc (0 : ℝ) 1)) :=
  {v | ∀ s : S, s.1 + ((v.2 s : ℝ) : UnitAddCircle) = v.1}

theorem isClosed_space : IsClosed (space S) := by
  simp only [space, ← iInter_ofPred]
  exact isClosed_iInter fun s => isClosed_eq (continuous_const.add
    ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp
      ((continuous_apply s).comp continuous_snd)))) continuous_fst

instance : CompactSpace (space S) :=
  isCompact_iff_compactSpace.1 isClosed_space.isCompact

/-- The coordinate of a point at a cut point. -/
abbrev coord (v : space S) (s : S) : ℝ := (v.1.2 s : ℝ)

theorem add_coord (v : space S) (s : S) : s.1 + (coord v s : UnitAddCircle) = v.1.1 := v.2 s

/-- Away from the cut point the coordinate is the offset. -/
theorem coord_eq_offset {v : space S} {s : S} (h : v.1.1 ≠ s.1) :
    coord v s = offset s.1 v.1.1 := by
  refine (offset_eq (v.1.2 s).2.1 ((v.1.2 s).2.2.lt_of_ne fun e => h ?_) (add_coord v s)).symm
  rw [← add_coord v s, show coord v s = 1 from e, AddCircle.coe_period, add_zero]

/-- At the cut point the coordinate is `0` or `1`. -/
theorem coord_eq_zero_or_one {v : space S} {s : S} (h : v.1.1 = s.1) :
    coord v s = 0 ∨ coord v s = 1 := by
  refine or_iff_not_imp_right.2 fun h1 => ?_
  have := offset_eq (v.1.2 s).2.1 ((v.1.2 s).2.2.lt_of_ne h1) (add_coord v s)
  rw [h, offset_self] at this
  exact this.symm

theorem ext_coord {v w : space S} (h : v.1.1 = w.1.1) (h' : ∀ s, coord v s = coord w s) : v = w :=
  Subtype.ext (Prod.ext h (funext fun s => Subtype.ext (h' s)))

theorem offset_swap {x y : UnitAddCircle} (h : y ≠ x) : offset y x = 1 - offset x y := by
  have := offset_lt_one x y
  have := offset_pos h
  refine offset_eq (by linarith) (by linarith) ?_
  conv_lhs => arg 1; rw [← add_offset x y]
  rw [add_coe_add, add_sub_cancel, AddCircle.coe_period, add_zero]

/-! ### The intervals between the cut points -/

variable (S) in
/-- The distance to the next cut point after `s`, or `1`. -/
def gap (s : UnitAddCircle) : ℝ :=
  (insert 1 ((S.erase s).image (offset s))).min' (Finset.insert_nonempty _ _)

theorem gap_le_one (s : UnitAddCircle) : gap S s ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem gap_le_offset {s t : UnitAddCircle} (ht : t ∈ S) (h : t ≠ s) : gap S s ≤ offset s t :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, ht⟩)))

theorem le_gap {s : UnitAddCircle} {t : ℝ} (h₁ : t ≤ 1)
    (h : ∀ s' ∈ S, s' ≠ s → t ≤ offset s s') : t ≤ gap S s := by
  refine Finset.le_min' _ _ _ fun a ha => ?_
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact h₁
  · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ha
    exact h s' (Finset.mem_erase.1 hs').2 (Finset.mem_erase.1 hs').1

theorem gap_pos (s : UnitAddCircle) : 0 < gap S s := by
  refine (Finset.lt_min'_iff _ _).2 fun a ha => ?_
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact one_pos
  · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ha
    exact offset_pos (Finset.mem_erase.1 hs').1

/-- The interval from `s` to the next cut point. -/
def piece (s : S) : Set (space S) := {v | ∀ s', coord v s ≤ coord v s'}

theorem eq_of_mem_piece {v : space S} {s s' : S} (h : v ∈ piece s) (h' : v ∈ piece s') :
    s = s' := by
  have he := le_antisymm (h s') (h' s)
  have := (add_coord v s).trans (add_coord v s').symm
  rw [he] at this
  exact Subtype.ext (add_right_cancel this)

theorem continuous_coord (s : S) : Continuous fun v : space S => coord v s :=
  continuous_subtype_val.comp ((continuous_apply s).comp (continuous_snd.comp continuous_subtype_val))

theorem isClosed_piece (s : S) : IsClosed (piece s) := by
  simp only [piece, ← iInter_ofPred]
  exact isClosed_iInter fun s' => isClosed_le (continuous_coord s) (continuous_coord s')

theorem exists_piece [Nonempty S] (v : space S) : ∃ s, v ∈ piece s := by
  obtain ⟨s, hs⟩ := Finite.exists_min fun s => coord v s
  exact ⟨s, hs⟩

theorem isClopen_piece (s : S) : IsClopen (piece s) := by
  refine ⟨isClosed_piece s, ?_⟩
  have : Nonempty S := ⟨s⟩
  rw [← isClosed_compl_iff, show (piece s)ᶜ = ⋃ s' ∈ {s' : S | s' ≠ s}, piece s' by
    ext v
    simp only [mem_compl_iff, mem_iUnion₂, mem_ofPred_eq]
    refine ⟨fun h => ?_, fun ⟨s', hne, hs'⟩ h => hne (eq_of_mem_piece hs' h)⟩
    obtain ⟨s', hs'⟩ := exists_piece v
    exact ⟨s', fun e => h (e ▸ hs'), hs'⟩]
  exact (Set.toFinite _).isClosed_biUnion fun s' _ => isClosed_piece s'

theorem coord_le_gap {v : space S} {s : S} (h : v ∈ piece s) : coord v s ≤ gap S s.1 := by
  refine le_gap (v.1.2 s).2.2 fun s' hs' hne => ?_
  by_contra hlt
  push Not at hlt
  have hd := offset_pos hne
  have hoff : offset s' v.1.1 = coord v s - offset s.1 s' := by
    refine offset_eq (by linarith) (by linarith [(v.1.2 s).2.2]) ?_
    conv_lhs => arg 1; rw [← add_offset s.1 s']
    rw [add_coe_add, add_sub_cancel, add_coord]
  have hne' : v.1.1 ≠ s' := fun e => by rw [e, offset_self] at hoff; linarith
  have := h ⟨s', hs'⟩
  rw [coord_eq_offset (s := ⟨s', hs'⟩) hne', hoff] at this
  linarith

/-- The point of the piece of `s` with coordinate `t`. -/
def pieceIncl (s : S) (t : Icc (0 : ℝ) (gap S s.1)) : piece s :=
  have hle : ∀ s' : S, t.1 + offset s'.1 s.1 ≤ 1 := fun s' => by
    by_cases h : s'.1 = s.1
    · rw [h, offset_self, add_zero]
      exact t.2.2.trans (gap_le_one _)
    · rw [offset_swap h]
      linarith [t.2.2.trans (gap_le_offset s'.2 h)]
  ⟨⟨(s.1 + (t.1 : UnitAddCircle),
      fun s' => ⟨t.1 + offset s'.1 s.1, add_nonneg t.2.1 (offset_nonneg _ _), hle s'⟩),
    fun s' => by
      show s'.1 + ((t.1 + offset s'.1 s.1 : ℝ) : UnitAddCircle) = s.1 + (t.1 : UnitAddCircle)
      rw [add_comm t.1, ← add_coe_add, add_offset]⟩,
    fun s' => by
      show t.1 + offset s.1 s.1 ≤ t.1 + offset s'.1 s.1
      rw [offset_self]
      linarith [offset_nonneg s'.1 s.1]⟩

theorem pieceIncl_val (s : S) (t : Icc (0 : ℝ) (gap S s.1)) :
    (pieceIncl s t).1.1.1 = s.1 + (t.1 : UnitAddCircle) ∧ coord (pieceIncl s t).1 s = t.1 :=
  ⟨rfl, by show t.1 + offset s.1 s.1 = t.1; rw [offset_self, add_zero]⟩

/-- A piece is an interval. -/
def pieceHomeo (s : S) : Icc (0 : ℝ) (gap S s.1) ≃ₜ piece s where
  toFun := pieceIncl s
  invFun v := ⟨coord v.1 s, (v.1.1.2 s).2.1, coord_le_gap v.2⟩
  left_inv t := Subtype.ext (pieceIncl_val s t).2
  right_inv v := by
    have hx := add_coord v.1 s
    refine Subtype.ext (ext_coord hx fun s' => ?_)
    show coord v.1 s + offset s'.1 s.1 = coord v.1 s'
    by_cases h : s' = s
    · rw [h, offset_self, add_zero]
    have hne : s'.1 ≠ s.1 := fun e => h (Subtype.ext e)
    have hd := offset_swap hne
    have hgap := (coord_le_gap v.2).trans (gap_le_offset s'.2 hne)
    have hd' := offset_pos (Ne.symm hne)
    have hsum : s'.1 + ((coord v.1 s + offset s'.1 s.1 : ℝ) : UnitAddCircle) = v.1.1.1 := by
      rw [add_comm (coord v.1 s), ← add_coe_add, add_offset, hx]
    by_cases hx' : v.1.1.1 = s'.1
    · rcases coord_eq_zero_or_one hx' with h0 | h1
      · refine absurd (eq_of_mem_piece (s' := s') v.2 fun u => ?_) (Ne.symm h)
        rw [h0]
        exact (v.1.1.2 u).2.1
      · rw [h1]
        rcases (show coord v.1 s + offset s'.1 s.1 ≤ 1 by linarith).lt_or_eq with hlt | heq
        · have := offset_eq (by linarith [(v.1.1.2 s).2.1]) hlt hsum
          rw [hx', offset_self] at this
          linarith [(v.1.1.2 s).2.1]
        · exact heq
    · rw [coord_eq_offset hx']
      refine (offset_eq (by linarith [(v.1.1.2 s).2.1])
        ((show coord v.1 s + offset s'.1 s.1 ≤ 1 by linarith).lt_of_ne fun e => hx' ?_) hsum).symm
      rw [← hsum, e, AddCircle.coe_period, add_zero]
  continuous_toFun := by
    refine ((Continuous.prodMk ?_ (continuous_pi fun s' => ?_)).subtype_mk _).subtype_mk _
    · exact (continuous_add_coe s.1).comp continuous_subtype_val
    · exact (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := ((continuous_coord s).comp continuous_subtype_val).subtype_mk _

/-- The standard interval in the piece of `s`. -/
def pieceInterval (s : S) : unitInterval ≃ₜ piece s :=
  (iccHomeoI 0 (gap S s.1) (gap_pos _)).symm.trans (pieceHomeo s)

theorem isOpenEmbedding_pieceInterval (s : S) :
    IsOpenEmbedding fun t => (pieceInterval s t).1 :=
  (isClopen_piece s).2.isOpenEmbedding_subtypeVal.comp (pieceInterval s).isOpenEmbedding

/-- The circle cut at nothing is the circle. -/
def uncut : space (∅ : Finset UnitAddCircle) ≃ₜ UnitAddCircle where
  toFun v := v.1.1
  invFun x := ⟨(x, fun s => isEmptyElim s), fun s => isEmptyElim s⟩
  left_inv _ := ext_coord rfl fun s => isEmptyElim s
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

theorem isTopologicalManifold_space : TopManifold.IsTopologicalManifold 1 (space S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact circle.isTopologicalManifold.of_homeomorph uncut.symm
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun v => ?_
  obtain ⟨s, hs⟩ := exists_piece v
  obtain ⟨Φ, hΦ⟩ := TopManifold.isTopologicalManifold_unitInterval.exists_halfSpace_chart
    ((pieceInterval s).symm ⟨v, hs⟩)
  exact ⟨Φ.lift_openEmbedding (isOpenEmbedding_pieceInterval s), _, hΦ,
    congrArg Subtype.val ((pieceInterval s).apply_symm_apply ⟨v, hs⟩)⟩

variable (S) in
/-- The circle cut at `S`. -/
def cut : Manifold 1 where
  carrier := space S
  isTopologicalManifold := isTopologicalManifold_space

theorem mem_boundary {v : space S} {s : S} (h : coord v s = 0 ∨ coord v s = 1) :
    v ∈ TopManifold.boundary 1 (space S) := by
  have : Nonempty S := ⟨s⟩
  obtain ⟨u, hu⟩ := exists_piece v
  suffices hend : coord v u = 0 ∨ coord v u = gap S u.1 by
    have hv : v = (pieceInterval u ((pieceInterval u).symm ⟨v, hu⟩)).1 :=
      (congrArg Subtype.val ((pieceInterval u).apply_symm_apply ⟨v, hu⟩)).symm
    rw [hv]
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (isOpenEmbedding_pieceInterval u) _).2 ?_
    rw [TopManifold.boundary_unitInterval]
    have hcoord : (((pieceInterval u).symm ⟨v, hu⟩ : unitInterval) : ℝ) =
        (coord v u - 0) / (gap S u.1 - 0) := iccHomeoI_apply_coe 0 (gap S u.1) (gap_pos _) _
    rcases hend with e | e
    · exact Or.inl (Subtype.ext (by rw [hcoord, e, sub_zero, zero_div]; rfl))
    · exact Or.inr (Subtype.ext (by
        rw [hcoord, e, sub_zero, div_self (gap_pos u.1).ne']; rfl))
  by_cases hus : u = s
  · subst hus
    exact h.imp id fun h1 => le_antisymm (coord_le_gap hu) ((gap_le_one _).trans_eq h1.symm)
  have hne : s.1 ≠ u.1 := fun e => hus (Subtype.ext e.symm)
  rcases h with h | h
  · exact Or.inl (le_antisymm (h ▸ hu s) (v.1.2 u).2.1)
  · refine Or.inr (le_antisymm (coord_le_gap hu) ?_)
    have := congrArg (fun w : space S => coord w s)
      (congrArg Subtype.val ((pieceHomeo u).apply_symm_apply ⟨v, hu⟩))
    change coord v u + offset s.1 u.1 = coord v s at this
    rw [h, offset_swap hne] at this
    linarith [gap_le_offset s.2 hne]

/-! ### Forgetting cut points -/

variable (S) in
/-- The point `x` with coordinate `side` at `x` and the offsets elsewhere. -/
def onSide (x : UnitAddCircle) (side : Icc (0 : ℝ) 1) (h : side.1 = 0 ∨ side.1 = 1) : space S :=
  ⟨(x, fun s => if s.1 = x then side else
    ⟨offset s.1 x, offset_nonneg _ _, (offset_lt_one _ _).le⟩), fun s => by
    dsimp only
    split_ifs with hs
    · rcases h with h | h <;> simp [h, hs, AddCircle.coe_period]
    · exact add_offset s.1 x⟩

theorem coord_onSide {x : UnitAddCircle} {side : Icc (0 : ℝ) 1} (h : side.1 = 0 ∨ side.1 = 1)
    (s : S) : coord (onSide S x side h) s = if s.1 = x then side.1 else offset s.1 x := by
  simp only [coord, onSide]
  split_ifs <;> rfl

/-- The forgotten cut points. -/
def seam (S S' : Finset UnitAddCircle) : Manifold 0 where
  carrier := ↥(S \ S')
  isTopologicalManifold :=
    TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- A side of a forgotten cut point. -/
def seamEnd (S S' : Finset UnitAddCircle) (side : Icc (0 : ℝ) 1) (h : side.1 = 0 ∨ side.1 = 1) :
    C(seam S S', (cut S).boundary) :=
  ⟨fun p : ↥(S \ S') => ⟨onSide S p.1 side h,
    mem_boundary (s := ⟨p.1, (Finset.mem_sdiff.1 p.2).1⟩) (by
      rwa [coord_onSide, if_pos rfl])⟩, continuous_of_discreteTopology (α := ↥(S \ S'))⟩

theorem seamEnd_injective (side : Icc (0 : ℝ) 1) (h : side.1 = 0 ∨ side.1 = 1) :
    Function.Injective (seamEnd S S' side h) := fun _ _ e =>
  Subtype.ext (congrArg (fun v : space S => v.1.1) (congrArg Subtype.val e) :)

/-- Forgetting cut points is a gluing. -/
def glue (h : S' ⊆ S) : Gluing (cut S) (cut S') where
  seam := seam S S'
  fst := seamEnd S S' ⟨0, by simp⟩ (Or.inl rfl)
  snd := seamEnd S S' ⟨1, by simp⟩ (Or.inr rfl)
  fst_injective := seamEnd_injective _ _
  snd_injective := seamEnd_injective _ _
  disjoint_range := Set.disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => by
    have e : (onSide S p.1 ⟨0, by simp⟩ (Or.inl rfl) : space S) =
        onSide S q.1 ⟨1, by simp⟩ (Or.inr rfl) := congrArg Subtype.val (hp.trans hq.symm)
    have hpq : p.1 = q.1 := congrArg (fun v : space S => v.1.1) e
    have := congrArg (fun v : space S => coord v ⟨p.1, (Finset.mem_sdiff.1 p.2).1⟩) e
    simp only [coord_onSide, hpq, if_true] at this
    norm_num at this
  proj := ⟨fun v : space S => (⟨(v.1.1, fun s => v.1.2 ⟨s.1, h s.2⟩),
      fun s => v.2 ⟨s.1, h s.2⟩⟩ : space S'),
    ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun s =>
      (continuous_apply (⟨s.1, h s.2⟩ : S)).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  proj_surjective (w : space S') := by
    refine ⟨(⟨(w.1.1, fun s => if hs : s.1 ∈ S' then w.1.2 ⟨s.1, hs⟩ else
      ⟨offset s.1 w.1.1, offset_nonneg _ _, (offset_lt_one _ _).le⟩), fun s => ?_⟩ : space S),
      ext_coord rfl fun s => ?_⟩
    · dsimp only
      split_ifs with hs
      · exact w.2 ⟨s.1, hs⟩
      · exact add_offset _ _
    · show ((dite (s.1 ∈ S') _ _ : Icc (0 : ℝ) 1) : ℝ) = coord w s
      rw [dif_pos s.2]
  proj_eq_iff (v w : space S) := by
    constructor
    · intro e
      have hx : v.1.1 = w.1.1 := congrArg (fun u : space S' => u.1.1) e
      by_cases hall : ∀ s, coord v s = coord w s
      · exact Or.inl (ext_coord hx hall)
      push Not at hall
      obtain ⟨s, hs⟩ := hall
      have hxs : v.1.1 = s.1 := by_contra fun hne =>
        hs (by rw [coord_eq_offset hne, coord_eq_offset (hx ▸ hne), hx])
      have hsS : s.1 ∉ S' := fun hmem =>
        hs (congrArg (fun u : space S' => coord u ⟨s.1, hmem⟩) e)
      have key : ∀ u : space S, u.1.1 = s.1 → ∀ side (hside : (side : Icc (0 : ℝ) 1).1 = 0 ∨ side.1 = 1),
          coord u s = side.1 → u = onSide S s.1 side hside := fun u hu side hside hc =>
        ext_coord hu fun s' => by
          rw [coord_onSide]
          split_ifs with h'
          · obtain rfl : s' = s := Subtype.ext h'
            exact hc
          · rw [coord_eq_offset (hu ▸ Ne.symm h'), hu]
      refine Or.inr ⟨(⟨s.1, Finset.mem_sdiff.2 ⟨s.2, hsS⟩⟩ : ↥(S \ S')), ?_⟩
      have hv := coord_eq_zero_or_one hxs
      have hw := coord_eq_zero_or_one (hx ▸ hxs)
      rcases hv with hv | hv <;> rcases hw with hw | hw
      · exact absurd (hv.trans hw.symm) hs
      · exact Or.inl ⟨key v hxs ⟨0, by simp⟩ (Or.inl rfl) hv,
          key w (hx ▸ hxs) ⟨1, by simp⟩ (Or.inr rfl) hw⟩
      · exact Or.inr ⟨key v hxs ⟨1, by simp⟩ (Or.inr rfl) hv,
          key w (hx ▸ hxs) ⟨0, by simp⟩ (Or.inl rfl) hw⟩
      · exact absurd (hv.trans hw.symm) hs
    · have hside : ∀ (p : ↥(S \ S')) a b (ha) (hb),
          ∀ s : S', coord (onSide S p.1 a ha) ⟨s.1, h s.2⟩ = coord (onSide S p.1 b hb) ⟨s.1, h s.2⟩ :=
        fun p a b ha hb s => by
          have hne : s.1 ≠ p.1 := fun e => (Finset.mem_sdiff.1 p.2).2 (e ▸ s.2)
          rw [coord_onSide, coord_onSide, if_neg hne, if_neg hne]
      rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact ext_coord rfl (hside p ⟨0, by simp⟩ ⟨1, by simp⟩ (Or.inl rfl) (Or.inr rfl))
      · exact ext_coord rfl (hside p ⟨1, by simp⟩ ⟨0, by simp⟩ (Or.inr rfl) (Or.inl rfl))

/-- The decomposition of the circle along a decreasing sequence of sets of cut points. -/
def toCircle : ℕ → ∀ (f : ℕ → Finset UnitAddCircle), (∀ i, f (i + 1) ⊆ f i) →
    GluingSequence (cut (f 0)) circle
  | 0, f, _ => .glue (glue (Finset.empty_subset (f 0))) (.homeo uncut)
  | m + 1, f, hf => .glue (glue (hf 0)) (toCircle m (fun i => f (i + 1)) fun i => hf (i + 1))

theorem toCircle_proj : ∀ (m : ℕ) (f : ℕ → Finset UnitAddCircle) (hf : ∀ i, f (i + 1) ⊆ f i)
    (v : space (f 0)), (toCircle m f hf).proj v = v.1.1
  | 0, _, _, _ => by simp only [toCircle]; rfl
  | m + 1, f, hf, v => by
    simp only [toCircle]
    exact toCircle_proj m (fun i => f (i + 1)) (fun i => hf (i + 1)) ((glue (hf 0)).proj v)

/-- Every set of the sequence is a stage, lying over the circle by the projection. -/
theorem exists_isStage : ∀ (m : ℕ) (f : ℕ → Finset UnitAddCircle) (hf : ∀ i, f (i + 1) ⊆ f i),
    ∀ j ≤ m, ∃ (d₁ : GluingSequence (cut (f 0)) (cut (f j)))
      (d₂ : GluingSequence (cut (f j)) circle),
      (toCircle m f hf).IsStage d₁ d₂ ∧ ∀ v : space (f j), d₂.proj v = v.1.1
  | m, f, hf, 0, _ => ⟨_, _, .here _, toCircle_proj m f hf⟩
  | m + 1, f, hf, j + 1, hj => by
    obtain ⟨d₁, d₂, hd, hv⟩ :=
      exists_isStage m (fun i => f (i + 1)) (fun i => hf (i + 1)) j (Nat.le_of_succ_le_succ hj)
    exact ⟨.glue (glue (hf 0)) d₁, d₂, .later (glue (hf 0)) hd, hv⟩

/-- The part of the cut circle off one piece. -/
def rest (s : S) : Manifold 1 where
  carrier := ↥(piece s)ᶜ
  compactSpace := isCompact_iff_compactSpace.1 (isClopen_piece s).compl.1.isCompact
  isTopologicalManifold :=
    (cut S).isTopologicalManifold.of_isOpen (isClopen_piece s).compl.2

/-- Between a cut point and the next lies an interval component. -/
theorem exists_component (s : S) : ∃ (R : Manifold 1) (e : interval.sum R ≃ₜ cut S),
    (∀ t : unitInterval, (e (Sum.inl t) : space S).1.1 =
        s.1 + ((gap S s.1 * t.1 : ℝ) : UnitAddCircle)) := by
  classical
  let f : unitInterval ⊕ ↥(piece s)ᶜ → space S :=
    Sum.elim (fun t => (pieceInterval s t).1) Subtype.val
  have hf : Continuous f := continuous_sumElim.2
    ⟨continuous_subtype_val.comp (pieceInterval s).continuous, continuous_subtype_val⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun v => ?_⟩
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl ((pieceInterval s).injective (Subtype.ext h))
      · exact absurd ((show (pieceInterval s a).1 = b.1 from h) ▸ (pieceInterval s a).2) b.2
      · exact absurd ((show (pieceInterval s b).1 = a.1 from h.symm) ▸ (pieceInterval s b).2) a.2
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases hv : v ∈ piece s
      · exact ⟨Sum.inl ((pieceInterval s).symm ⟨v, hv⟩),
          congrArg Subtype.val ((pieceInterval s).apply_symm_apply _)⟩
      · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
  refine ⟨rest s, Continuous.homeoOfEquivCompactToT2
    (X := interval.sum (rest s)) (Y := cut S) (f := Equiv.ofBijective f hbij) hf, fun t => ?_⟩
  show s.1 + (((iccHomeoI 0 (gap S s.1) (gap_pos _)).symm t).1 : UnitAddCircle) = _
  simp [iccHomeoI_symm_apply_coe]

end ChainFactorization.BlobGluing.CircleCut

end
