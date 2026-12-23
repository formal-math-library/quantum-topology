import Canon.Lemmas.Tangle.SlabOf
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.StackingTensor
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard

/-!
# Cutting the bottom of a framed tangle off

Let `T` and `T'` be framed tangles in boxes of the same size that have the same oriented image
and the same framing above a level, and let `T'` consist, below a higher level, of vertical
strands of the plane `y = 0` with the framing `(0, -1, 0)`. Then `T` differs from `T'` only
near the bottom, and its class is a composite: the class of the part of `T` below a level
between the two, followed by the class of `T'`
(`TangleB.FramedHom.isComp_of_lower_slab_of_topWord`, `TangleB.FramedHom.isComp_of_lower_slab`).

The part of `T` below the cut level is not described here: the statement asks for a class of
which every such part is a member, however this is known (from the description of the part as
a set, or from the word of the window: `TangleB.FramedHom.isComp_wordClass_of_isWordIn`).
-/

open Set

namespace FramedTangleB

variable {a c a' c' : ℕ}

/-- A framed tangle whose points between two heights lie in the plane `y = 0` with vertical
directions is vertical near every height strictly between them. -/
theorem isVerticalAt_of_forall_mem_orientedCarrier_of_mem_Ioo {T : FramedTangleB a c}
    {z₀ z₁ ζ : ℝ} (hζ : ζ ∈ Ioo z₀ z₁)
    (hv : ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.2 ∈ Ioo z₀ z₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0) :
    T.toTangleB.IsVerticalAt ζ := by
  refine ⟨min (ζ - z₀) (z₁ - ζ), lt_min (sub_pos.2 hζ.1) (sub_pos.2 hζ.2), fun j hj hz => ?_⟩
  have h1 := (abs_lt.1 (lt_of_lt_of_le hz (min_le_left _ _))).1
  have h2 := (abs_lt.1 (lt_of_lt_of_le hz (min_le_right _ _))).2
  exact hv j (T.toTangleB.jets_subset_orientedCarrier hj) ⟨by linarith, by linarith⟩

/-- A framed tangle whose framing vectors between two heights are `(0, -1, 0)` has this framing
near every height strictly between them. -/
theorem isFlatAt_of_forall_mem_framing_of_mem_Ioo {T : FramedTangleB a c} {z₀ z₁ ζ : ℝ}
    (hζ : ζ ∈ Ioo z₀ z₁)
    (hf : ∀ q ∈ T.framing, q.1.2.2 ∈ Ioo z₀ z₁ → q.2 = (0, -1, 0)) : T.IsFlatAt ζ := by
  refine ⟨min (ζ - z₀) (z₁ - ζ), lt_min (sub_pos.2 hζ.1) (sub_pos.2 hζ.2), fun q hq hz => ?_⟩
  have h1 := (abs_lt.1 (lt_of_lt_of_le hz (min_le_left _ _))).1
  have h2 := (abs_lt.1 (lt_of_lt_of_le hz (min_le_right _ _))).2
  exact hf q hq ⟨by linarith, by linarith⟩

/-- A framed tangle that is vertical near a height is vertical near this height in every framed
tangle that has the same oriented image above a lower level. -/
theorem isVerticalAt_of_orientedCarrier_iff {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    {ζ₀ ζ : ℝ} (h : ζ₀ < ζ)
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T.toTangleB.orientedCarrier ↔ q ∈ T'.toTangleB.orientedCarrier))
    (hv : T.toTangleB.IsVerticalAt ζ) : T'.toTangleB.IsVerticalAt ζ := by
  obtain ⟨η, hη, H⟩ := hv.exists_forall_orientedCarrier
  refine ⟨min η (ζ - ζ₀), lt_min hη (sub_pos.2 h), fun j hj hz => ?_⟩
  have hz1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 := (abs_lt.1 (lt_of_lt_of_le hz (min_le_right _ _))).1
  exact H j ((hoc j (by linarith)).2 (T'.toTangleB.jets_subset_orientedCarrier hj)) hz1

/-- A framed tangle that has the framing `(0, -1, 0)` near a height has it near this height in
every framed tangle that has the same framing above a lower level. -/
theorem isFlatAt_of_framing_iff {T : FramedTangleB a c} {T' : FramedTangleB a' c'} {ζ₀ ζ : ℝ}
    (h : ζ₀ < ζ)
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T.framing ↔ q ∈ T'.framing))
    (hf : T.IsFlatAt ζ) : T'.IsFlatAt ζ := by
  obtain ⟨η, hη, H⟩ := hf
  refine ⟨min η (ζ - ζ₀), lt_min hη (sub_pos.2 h), fun q hq hz => ?_⟩
  have hz1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 := (abs_lt.1 (lt_of_lt_of_le hz (min_le_right _ _))).1
  exact H q ((hfr q (by linarith)).2 hq) hz1

end FramedTangleB

namespace TangleB

namespace FramedHom

variable {a k a' k' : ℕ}

/-- **The class of a framed tangle of vertical strands.** A framed tangle with the blackboard
framing whose points lie in the plane `y = 0` with vertical directions has the class of the
vertical strands of its word on the bottom line. -/
theorem isClassOf_strands_of_forall_mem_orientedCarrier {X : FramedTangleB a k}
    (hX : X.IsBlackboard)
    (hv : ∀ q ∈ X.toTangleB.orientedCarrier, q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0) :
    (strands X.botWord).IsClassOf X := by
  refine isClassOf_strands_of_isMorseWord_nil hX (X.toTangleB.isMorseWord_nil_of_alone
    fun j hj => ⟨fun h0 => ?_, fun j' hj' hp => ?_⟩)
  · obtain ⟨-, h1, h2⟩ := hv j (X.toTangleB.jets_subset_orientedCarrier hj)
    have hne : j.2 ≠ 0 := by
      rcases hj with ⟨i, t, ht, rfl⟩ | ⟨n, t, rfl⟩
      · exact X.arc_deriv_ne_zero i t ht
      · exact X.circle_deriv_ne_zero n t
    exact hne (Prod.ext h1 (Prod.ext h2 h0))
  · exact TangleB.eq_of_proj_eq_of_depth_eq hp
      ((hv j' (X.toTangleB.jets_subset_orientedCarrier hj')).1.trans
        (hv j (X.toTangleB.jets_subset_orientedCarrier hj)).1.symm)

/-- **Cutting the bottom of a framed tangle off.** Let `T` and `T'` be framed tangles in boxes
of the same size with the same oriented image and the same framing above the height `ζ₀`, and
let `T'` consist, below the height `ζ₁`, of vertical strands of the plane `y = 0` with the
framing `(0, -1, 0)`; let `T` be vertical with this framing near its bottom and its top. If
`g` is a class of every part of `T` below a height `ζ` between `ζ₀` and `ζ₁`, then the class of
`T` is a composite of `g` followed by the class of `T'`. Such a part has the word of `T` on its
bottom line, the word of `T'` on its top line, and vertical ends. -/
theorem isComp_of_lower_slab_of_topWord {T : FramedTangleB a k} {T' : FramedTangleB a' k'}
    (hw : T'.width = T.width) (hh : T'.height = T.height) {ζ₀ ζ ζ₁ : ℝ} (h0 : 0 < ζ)
    (h01 : ζ₀ < ζ) (h12 : ζ < ζ₁) (h1 : ζ < T.height)
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T.toTangleB.orientedCarrier ↔ q ∈ T'.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T.framing ↔ q ∈ T'.framing))
    (hv' : ∀ q ∈ T'.toTangleB.orientedCarrier, q.1.2.2 < ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hf' : ∀ q ∈ T'.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hv0 : T.toTangleB.IsVerticalAt 0) (hf0 : T.IsFlatAt 0)
    (hv1 : T.toTangleB.IsVerticalAt T.height) (hf1 : T.IsFlatAt T.height)
    {u v w : List Bool} {g : FramedHom u v}
    (hg : ∀ {a₁ k₁ : ℕ} (X : FramedTangleB a₁ k₁), X.IsSlabOf T 0 ζ → X.botWord = u →
      X.topWord = v → X.toTangleB.HasVerticalEnds → g.IsClassOf X)
    {f : FramedHom v w} {h : FramedHom u w} (hf : f.IsClassOf T') (hT : h.IsClassOf T) :
    g.IsComp f h := by
  have h1' : ζ < T'.height := hh ▸ h1
  have hζ₁ : (0 : ℝ) < ζ₁ := h0.trans h12
  -- the tangle `T'` near the bottom, near the cut level and near the top
  have hvI : ∀ q ∈ T'.toTangleB.orientedCarrier, q.1.2.2 ∈ Ioo (-1 : ℝ) ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 := fun q hq hz => hv' q hq hz.2
  have hfI : ∀ q ∈ T'.framing, q.1.2.2 ∈ Ioo (-1 : ℝ) ζ₁ → q.2 = (0, -1, 0) :=
    fun q hq hz => hf' q hq hz.2
  have hv0' : T'.toTangleB.IsVerticalAt 0 :=
    FramedTangleB.isVerticalAt_of_forall_mem_orientedCarrier_of_mem_Ioo
      ⟨by norm_num, hζ₁⟩ hvI
  have hf0' : T'.IsFlatAt 0 :=
    FramedTangleB.isFlatAt_of_forall_mem_framing_of_mem_Ioo ⟨by norm_num, hζ₁⟩ hfI
  have hvζ' : T'.toTangleB.IsVerticalAt ζ :=
    FramedTangleB.isVerticalAt_of_forall_mem_orientedCarrier_of_mem_Ioo
      ⟨by linarith, h12⟩ hvI
  have hfζ' : T'.IsFlatAt ζ :=
    FramedTangleB.isFlatAt_of_forall_mem_framing_of_mem_Ioo ⟨by linarith, h12⟩ hfI
  have hv1' : T'.toTangleB.IsVerticalAt T'.height := by
    rw [hh]
    exact FramedTangleB.isVerticalAt_of_orientedCarrier_iff (h01.trans h1) hoc hv1
  have hf1' : T'.IsFlatAt T'.height := by
    rw [hh]
    exact FramedTangleB.isFlatAt_of_framing_iff (h01.trans h1) hfr hf1
  -- the tangle `T` near the cut level
  have hvζ : T.toTangleB.IsVerticalAt ζ :=
    FramedTangleB.isVerticalAt_of_orientedCarrier_iff h01 (fun q hq => (hoc q hq).symm) hvζ'
  have hfζ : T.IsFlatAt ζ :=
    FramedTangleB.isFlatAt_of_framing_iff h01 (fun q hq => (hfr q hq).symm) hfζ'
  -- both tangles are cut at the level
  obtain ⟨a₁, c₁, X₁, hX₁⟩ := FramedTangleB.exists_isSlabOf (T := T) le_rfl h0 h1.le hv0 hvζ
    hf0 hfζ
  obtain ⟨a₂, c₂, X₂, hX₂⟩ := FramedTangleB.exists_isSlabOf (T := T) h0.le h1 le_rfl hvζ hv1
    hfζ hf1
  obtain ⟨b₁, d₁, Y₁, hY₁⟩ := FramedTangleB.exists_isSlabOf (T := T') le_rfl h0 h1'.le hv0'
    hvζ' hf0' hfζ'
  obtain ⟨b₂, d₂, Y₂, hY₂⟩ := FramedTangleB.exists_isSlabOf (T := T') h0.le h1' le_rfl hvζ'
    hv1' hfζ' hf1'
  have hprod : X₂.IsProduct X₁ T :=
    hX₁.isProduct hX₂ (FramedTangleB.isSlabOf_self T) h0.le h1.le
  have hprod' : Y₂.IsProduct Y₁ T' :=
    hY₁.isProduct hY₂ (FramedTangleB.isSlabOf_self T') h0.le h1'.le
  -- the part of `T'` below the level is a tangle of vertical strands
  have hY₁s : (strands Y₁.botWord).IsClassOf Y₁ :=
    isClassOf_strands_of_forall_mem_orientedCarrier
      (hY₁.isBlackboard fun q hq hz => hf' q hq (lt_of_le_of_lt hz.2 h12))
      (hY₁.forall_mem_orientedCarrier fun q hq hz => hv' q hq (lt_of_le_of_lt hz.2 h12))
  have hY₁b : Y₁.botWord = v := hprod'.1.botWord_eq.symm.trans hf.1.1
  rw [hY₁b] at hY₁s
  have hY₂e : Y₂.HasEnds v w :=
    ⟨hprod'.1.botWord_eq_topWord.trans hY₁s.1.2, hprod'.1.topWord_eq.symm.trans hf.1.2⟩
  have hfY₂ : f = mk Y₂ hY₂e := by
    have hc : (strands v).IsComp (mk Y₂ hY₂e) f :=
      ⟨_, _, _, _, _, _, Y₁, Y₂, T', hY₁s, isClassOf_mk _ _, hf, hprod'⟩
    rw [(stacking.isComp_iff _ _ _).1 hc, stacking.strands_comp]
  -- the part of `T` below the level
  have hX₁v : X₁.toTangleB.HasVerticalEnds := by
    have hsub : ∀ p x, (p, x) ∈ X₁.toTangleB.orientedCarrier →
        (p + (0, 0, (0 : ℝ)), x) ∈ T.toTangleB.orientedCarrier :=
      fun p x hpx => ((hX₁.2.2.1 p x).1 hpx).1
    refine TangleB.hasVerticalEnds_of_isVerticalAt
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub ?_)
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub ?_)
    · rw [add_zero]
      exact hv0
    · rw [add_zero, hX₁.2.1, sub_zero]
      exact hvζ
  -- the parts above the level are the same
  have hwX : X₂.width = Y₂.width := hX₂.1.trans (hw.symm.trans hY₂.1.symm)
  have hhX : X₂.height = Y₂.height :=
    hX₂.2.1.trans ((congrArg (· - ζ) hh.symm).trans hY₂.2.1.symm)
  have hocX : X₂.toTangleB.orientedCarrier = Y₂.toTangleB.orientedCarrier := by
    ext ⟨p, x⟩
    rw [hX₂.2.2.1 p x, hY₂.2.2.1 p x, hh]
    refine and_congr_left fun hp => hoc _ ?_
    show ζ₀ ≤ p.2.2 + ζ
    linarith [hp.1]
  have hfrX : X₂.framing = Y₂.framing := by
    ext ⟨p, ν⟩
    rw [hX₂.2.2.2 p ν, hY₂.2.2.2 p ν, hh]
    refine and_congr_left fun hp => hfr _ ?_
    show ζ₀ ≤ p.2.2 + ζ
    linarith [hp.1]
  -- hence the part of `T` below the level has the word of `T'` on its top line
  have hbX : X₂.botWord = v := by
    have key : ∀ {a₃ c₃ : ℕ} (Z : FramedTangleB a₃ c₃), a₃ = b₂ → c₃ = d₂ →
        Z.width = Y₂.width → Z.height = Y₂.height →
        Z.toTangleB.orientedCarrier = Y₂.toTangleB.orientedCarrier →
        Z.botWord = Y₂.botWord := by
      rintro a₃ c₃ Z rfl rfl hZw hZh hZ
      exact (TangleB.isReparam_of_orientedCarrier_eq hZw hZh hZ).botWord_eq
    have hcar : X₂.toTangleB.carrier = Y₂.toTangleB.carrier := by
      rw [← X₂.toTangleB.image_fst_orientedCarrier, ← Y₂.toTangleB.image_fst_orientedCarrier,
        hocX]
    obtain ⟨e₁, e₂⟩ := TangleB.eq_and_eq_of_carrier_eq hwX hhX hcar
    exact (key X₂ e₁ e₂ hwX hhX hocX).trans hY₂e.1
  have hgX₁ := hg X₁ hX₁ (hprod.1.botWord_eq.symm.trans hT.1.1)
    (hprod.1.botWord_eq_topWord.symm.trans hbX) hX₁v
  have hX₂e : X₂.HasEnds v w := ⟨hbX, hprod.1.topWord_eq.symm.trans hT.1.2⟩
  have hup : mk X₂ hX₂e = mk Y₂ hY₂e :=
    mk_eq_mk_of_carrier hX₂e hY₂e hwX hhX hocX hfrX
  have hfX₂ : f.IsClassOf X₂ := by
    rw [hfY₂, ← hup]
    exact isClassOf_mk _ _
  exact ⟨_, _, _, _, _, _, X₁, X₂, T, hgX₁, hfX₂, hT, hprod⟩

/-- **Cutting the bottom of a framed tangle off**, without the word of the top line of the
part: if `g` is a class of every part of `T` below the cut level that has the word of `T` on
its bottom line and vertical ends, then the class of `T` is a composite of `g` followed by the
class of `T'`. -/
theorem isComp_of_lower_slab {T : FramedTangleB a k} {T' : FramedTangleB a' k'}
    (hw : T'.width = T.width) (hh : T'.height = T.height) {ζ₀ ζ ζ₁ : ℝ} (h0 : 0 < ζ)
    (h01 : ζ₀ < ζ) (h12 : ζ < ζ₁) (h1 : ζ < T.height)
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T.toTangleB.orientedCarrier ↔ q ∈ T'.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T.framing ↔ q ∈ T'.framing))
    (hv' : ∀ q ∈ T'.toTangleB.orientedCarrier, q.1.2.2 < ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hf' : ∀ q ∈ T'.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hv0 : T.toTangleB.IsVerticalAt 0) (hf0 : T.IsFlatAt 0)
    (hv1 : T.toTangleB.IsVerticalAt T.height) (hf1 : T.IsFlatAt T.height)
    {u v w : List Bool} {g : FramedHom u v}
    (hg : ∀ {a₁ k₁ : ℕ} (X : FramedTangleB a₁ k₁), X.IsSlabOf T 0 ζ → X.botWord = u →
      X.toTangleB.HasVerticalEnds → g.IsClassOf X)
    {f : FramedHom v w} {h : FramedHom u w} (hf : f.IsClassOf T') (hT : h.IsClassOf T) :
    g.IsComp f h :=
  isComp_of_lower_slab_of_topWord hw hh h0 h01 h12 h1 hoc hfr hv' hf' hv0 hf0 hv1 hf1
    (fun X hX hb _ hve => hg X hX hb hve) hf hT

/-- **Cutting a word off the bottom of a framed tangle.** Let `T` and `T'` be framed tangles in
boxes of the same size with the same oriented image and the same framing above the height
`ζ₀`; below the height `ζ₁` let `T'` consist of vertical strands of the plane `y = 0`, and let
both have the framing `(0, -1, 0)` there; let `T` be vertical near its bottom, and vertical
with the framing `(0, -1, 0)` near its top. If the window of `T` below a height `ζ` between
`ζ₀` and `ζ₁` reads as the word `W`, then the class of `T` is a composite of the class of `W`
followed by the class of `T'`. -/
theorem isComp_wordClass_of_isWordIn {T : FramedTangleB a k} {T' : FramedTangleB a' k'}
    (hw : T'.width = T.width) (hh : T'.height = T.height) {ζ₀ ζ ζ₁ : ℝ} (h0 : 0 < ζ)
    (h01 : ζ₀ < ζ) (h12 : ζ < ζ₁) (h1 : ζ < T.height)
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T.toTangleB.orientedCarrier ↔ q ∈ T'.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T.framing ↔ q ∈ T'.framing))
    (hv' : ∀ q ∈ T'.toTangleB.orientedCarrier, q.1.2.2 < ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hf' : ∀ q ∈ T'.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hfT : ∀ q ∈ T.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hv0 : T.toTangleB.IsVerticalAt 0)
    (hv1 : T.toTangleB.IsVerticalAt T.height) (hf1 : T.IsFlatAt T.height)
    {W : List (Autonomous.WordCat.Slab RibbonCat.sig)}
    (hW : T.toTangleB.IsWordIn 0 T.width 0 ζ [] W) {u v w : List Bool}
    (hp : Autonomous.WordCat.IsPath u W v) {f : FramedHom v w} {h : FramedHom u w}
    (hf : f.IsClassOf T') (hT : h.IsClassOf T) : (stacking.wordClass W hp).IsComp f h := by
  have hf0 : T.IsFlatAt 0 :=
    FramedTangleB.isFlatAt_of_forall_mem_framing_of_mem_Ioo (z₀ := -1) (z₁ := ζ₁)
      ⟨by norm_num, h0.trans h12⟩ fun q hq hz => hfT q hq hz.2
  refine isComp_of_lower_slab hw hh h0 h01 h12 h1 hoc hfr hv' hf' hv0 hf0 hv1 hf1
    (fun X hX hb hve => ?_) hf hT
  exact stacking.isClassOf_wordClass_of_botWord_eq W X
    (hX.isBlackboard fun q hq hz => hfT q hq (lt_of_le_of_lt hz.2 h12)) hve
    (hX.isMorseWord le_rfl h1.le hW) hp hb

end FramedHom

end TangleB
