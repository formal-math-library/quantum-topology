import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SurfaceCells
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The open surface of the all-`A` state is covered along its state graph

For each circle, the piece of the circle is its wall, the disc that closes the wall and more than
half of each band ending on it, all off the link. The pieces are open in the open surface and
simply connected, as sliding the bands onto the wall and the wall down onto the disc contracts
them. Two pieces meet only in the middles of the bands between them.

## Main results

* `Canon.StateSurface.Crossings.isOpen_pieceSet`
* `Canon.StateSurface.Crossings.isSimplyConnected_pieceSet`
* `Canon.StateSurface.Crossings.exists_gateSet_of_mem_pieceSet`
* `Canon.StateSurface.Crossings.isPathConnected_gateSet`
-/

noncomputable section

open Set Metric

namespace Canon.StateSurface

/-- An inverse of a continuous injection of a compact set is continuous on the image. -/
lemma continuousOn_invFunOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    [Nonempty α] {f : α → β} {s : Set α} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hi : InjOn f s) : ContinuousOn (Function.invFunOn f s) (f '' s) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (t ∩ s),
    ((hs.inter_left ht).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, v, hv, rfl⟩
    exact ⟨⟨v, ⟨hi.leftInvOn_invFunOn hv ▸ hq, hv⟩, rfl⟩, v, hv, rfl⟩
  · rintro ⟨⟨v, ⟨hvt, hv⟩, rfl⟩, hq⟩
    exact ⟨show Function.invFunOn f s (f v) ∈ t by rwa [hi.leftInvOn_invFunOn hv], hq⟩

/-- A band is compact. -/
lemma isCompact_band : IsCompact band := by
  refine ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).of_isClosed_subset ?_
    (fun q hq => (⟨Crossings.mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hq),
      abs_le.1 hq.2.1⟩ : q ∈ outerSquare ×ˢ Icc (-1 : ℝ) 1))
  unfold band
  simp only [ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop)))

/-- More than half of the band, on one side. -/
def halfBand (σ : Bool) : Set ((ℝ × ℝ) × ℝ) :=
  {w | w ∈ band ∧ -(1 / 2 : ℝ) < side σ * (w.1.1 + w.1.2)}

/-- The points of a band slid towards one of its ends. -/
def bandSlide (σ : Bool) (w : (ℝ × ℝ) × ℝ) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  let s := (1 - t) * (w.1.1 + w.1.2) + t * side σ
  ((s * (1 + w.2) / 2, s * (1 - w.2) / 2), w.2)

/-- Sliding keeps the half band, and at the end reaches the wall. -/
lemma bandSlide_mem {σ : Bool} {w : (ℝ × ℝ) × ℝ} (hw : w ∈ halfBand σ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    bandSlide σ w t ∈ halfBand σ ∧
      (bandSlide σ w 1).1 ∈ cornerArc σ ∧ cornerTop σ (bandSlide σ w 1).1 = w.2 := by
  obtain ⟨⟨hs, hz, hp⟩, hσ⟩ := hw
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  obtain ⟨t1, t2⟩ := ht
  refine ⟨⟨⟨?_, hz, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [bandSlide]
    rw [← add_div, ← mul_add, show (1 + w.2) + (1 - w.2) = 2 by ring, mul_div_cancel_right₀ _
      two_ne_zero, abs_le]
    cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] at * <;>
      constructor <;> nlinarith
  · simp only [bandSlide]
    ring
  · simp only [bandSlide]
    rw [← add_div, ← mul_add, show (1 + w.2) + (1 - w.2) = 2 by ring, mul_div_cancel_right₀ _
      two_ne_zero]
    cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] at * <;> nlinarith
  · simp only [bandSlide, cornerArc, mem_ofPred_eq, sub_self, zero_mul, zero_add, one_mul]
    rw [← add_div, ← mul_add, show (1 + w.2) + (1 - w.2) = 2 by ring, mul_div_cancel_right₀ _
      two_ne_zero, side_mul_side, ← sub_div, ← mul_sub,
          show (1 + w.2) - (1 - w.2) = 2 * w.2 by ring,
      show side σ * (2 * w.2) / 2 = side σ * w.2 by ring, abs_mul]
    have : |side σ| = 1 := by cases σ <;> simp [side]
    rw [this, one_mul, max_eq_right hz]
  · simp only [bandSlide, cornerTop, sub_self, zero_mul, zero_add, one_mul]
    rw [← sub_div, ← mul_sub, show (1 + w.2) - (1 - w.2) = 2 * w.2 by ring,
      show side σ * (2 * w.2) / 2 = side σ * w.2 by ring, ← mul_assoc, side_mul_side, one_mul,
      min_eq_right z2, max_eq_right z1]

/-- Sliding fixes the end. -/
lemma bandSlide_of_end {σ : Bool} {w : (ℝ × ℝ) × ℝ} (hw : w ∈ band)
    (h : side σ * (w.1.1 + w.1.2) = 1) (t : ℝ) : bandSlide σ w t = w := by
  obtain ⟨-, -, hp⟩ := hw
  have e : (1 - t) * (w.1.1 + w.1.2) + t * side σ = w.1.1 + w.1.2 := by
    linear_combination t * (w.1.1 + w.1.2) * side_mul_side σ - t * side σ * h
  simp only [bandSlide, e]
  exact Prod.ext (Prod.ext (by linarith) (by linarith)) rfl

/-- The slide is continuous. -/
lemma continuous_bandSlide (σ : Bool) :
    Continuous fun a : ((ℝ × ℝ) × ℝ) × ℝ => bandSlide σ a.1 a.2 := by
  simp only [bandSlide]
  fun_prop

/-- The start of the slide. -/
lemma bandSlide_zero (σ : Bool) {w : (ℝ × ℝ) × ℝ} (hw : w ∈ band) : bandSlide σ w 0 = w := by
  obtain ⟨-, -, hp⟩ := hw
  simp only [bandSlide, sub_zero, one_mul, zero_mul, add_zero]
  exact Prod.ext (Prod.ext (by linarith) (by linarith)) rfl

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- The cells of a circle with more than half of each band that ends on it. -/
def pieceSet (x : Fin D.numCrossings × Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  X.wallFloor x ∪ {q | ∃ c σ, X.stateCircle (cornerSlot c σ) = X.stateCircle x ∧
    q ∈ X.bandPoint c '' halfBand σ}

/-- The middle of a band, off the link. -/
def gateSet (c : Fin D.numCrossings) : Set ((ℝ × ℝ) × ℝ) :=
  X.bandPoint c '' {w | w ∈ band ∧ |w.1.1 + w.1.2| < 1 / 2 ∧ |w.2| < 1}

/-- The piece of a circle does not depend on the slot that names it. -/
lemma pieceSet_congr {x y : Fin D.numCrossings × Fin 4} (h : X.stateCircle x = X.stateCircle y) :
    X.pieceSet x = X.pieceSet y := by
  simp only [pieceSet, X.wallFloor_eq_of_stateCircle_eq h, h]

/-- The pieces cover the surface. -/
theorem exists_mem_pieceSet {q : (ℝ × ℝ) × ℝ} (hq : q ∈ X.stateSurface) :
    ∃ x, q ∈ X.pieceSet x := by
  rcases hq with hq | hq
  · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hq
    rcases le_total 0 (w.1.1 + w.1.2) with h | h
    · exact ⟨_, Or.inr ⟨c, true, rfl, w, ⟨hw, by simp only [side, if_true]; linarith⟩, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨c, false, rfl, w,
        ⟨hw, by simp only [side, Bool.false_eq_true, if_false]; linarith⟩, rfl⟩⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hq
    exact ⟨x, Or.inl hx⟩

/-- A piece is open in the open surface. -/
theorem isOpen_pieceSet (hfree : ∀ i, ∃ x, X.comp x = i) (x : Fin D.numCrossings × Fin 4) :
    IsOpen (Subtype.val ⁻¹' X.pieceSet x : Set X.openStateSurface) := by
  let B : Fin D.numCrossings → Set ((ℝ × ℝ) × ℝ) := fun c =>
    band ∩ ⋂ σ, ⋂ (_ : X.stateCircle (cornerSlot c σ) = X.stateCircle x),
      {w | side σ * (w.1.1 + w.1.2) ≤ -(1 / 2)}
  let K := (⋃ y ∈ {y | X.stateCircle y ≠ X.stateCircle x}, X.wallFloor y) ∪
    ⋃ c, X.bandPoint c '' B c
  have hK : IsClosed K := by
    refine IsClosed.union ((Set.toFinite _).isClosed_biUnion
      fun y _ => (X.isCompact_wallFloor hfree y).isClosed) (isClosed_iUnion_of_finite fun c => ?_)
    refine (IsCompact.image ?_ ((X.continuous_square c).prodMap continuous_id)).isClosed
    exact isCompact_band.inter_right (isClosed_iInter fun σ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const)
  suffices h : (Subtype.val ⁻¹' X.pieceSet x : Set X.openStateSurface) = Subtype.val ⁻¹' Kᶜ by
    rw [h]
    exact hK.isOpen_compl.preimage continuous_subtype_val
  ext ⟨q, hq⟩
  simp only [mem_preimage, mem_compl_iff]
  constructor
  · rintro (h | ⟨c, σ, he, w, ⟨hw, hσ⟩, rfl⟩) (hK | hK)
    · obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hK
      exact disjoint_left.1 (X.disjoint_wallFloor hfree hy) hqy h
    · obtain ⟨c, w, ⟨hw, hB⟩, rfl⟩ := mem_iUnion.1 hK
      obtain ⟨σ, -, hs, he⟩ := X.stateBand_inter_wallFloor hw h
      have := mem_iInter₂.1 hB σ he.symm
      simp only [mem_ofPred_eq, hs] at this
      norm_num at this
    · obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hK
      obtain ⟨τ, -, hs, hτ⟩ := X.stateBand_inter_wallFloor hw hqy
      cases σ <;> cases τ <;> simp only [side, if_true, Bool.false_eq_true, if_false] at hσ hs
      exacts [hy (hτ.trans he), by linarith, by linarith, hy (hτ.trans he)]
    · obtain ⟨d, v, ⟨hv, hB⟩, e⟩ := mem_iUnion.1 hK
      obtain ⟨rfl, rfl⟩ := X.bandPoint_inj hw hv e
      have := mem_iInter₂.1 hB σ he
      simp only [mem_ofPred_eq] at this
      linarith
  · intro h
    rcases hq.1 with hb | hy
    · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hb
      by_contra hn
      refine h (Or.inr (mem_iUnion.2 ⟨c, w, ⟨hw, mem_iInter₂.2 fun σ hσ => ?_⟩, rfl⟩))
      exact le_of_not_gt fun hlt => hn (Or.inr ⟨c, σ, hσ, w, ⟨hw, hlt⟩, rfl⟩)
    · obtain ⟨y, hy⟩ := mem_iUnion.1 hy
      by_cases he : X.stateCircle y = X.stateCircle x
      · exact Or.inl (X.wallFloor_eq_of_stateCircle_eq he ▸ hy)
      · exact absurd (Or.inl (mem_iUnion₂.2 ⟨y, he, hy⟩)) h

/-- The middle of a band is in the pieces of its two ends. -/
theorem gateSet_subset (c : Fin D.numCrossings) (σ : Bool) :
    X.gateSet c ⊆ X.openStateSurface ∩ X.pieceSet (cornerSlot c σ) := by
  rintro _ ⟨w, ⟨hw, hs, hz⟩, rfl⟩
  refine ⟨X.bandPoint_mem_openStateSurface hw hz, Or.inr ⟨c, σ, rfl, w, ⟨hw, ?_⟩, rfl⟩⟩
  obtain ⟨a, b⟩ := abs_lt.1 hs
  cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] <;> linarith

/-- Pieces of different circles meet only in the middles of the bands between the two circles. -/
theorem exists_gateSet_of_mem_pieceSet (hfree : ∀ i, ∃ x, X.comp x = i)
    {x y : Fin D.numCrossings × Fin 4} (hxy : X.stateCircle x ≠ X.stateCircle y)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ X.openStateSurface) (hx : q ∈ X.pieceSet x)
    (hy : q ∈ X.pieceSet y) :
    ∃ c σ, q ∈ X.gateSet c ∧ X.stateCircle (cornerSlot c σ) = X.stateCircle x ∧
      X.stateCircle (cornerSlot c (!σ)) = X.stateCircle y := by
  have key : ∀ {x y}, X.stateCircle x ≠ X.stateCircle y → ∀ {c σ}, ∀ w ∈ halfBand σ,
      X.stateCircle (cornerSlot c σ) = X.stateCircle x → X.bandPoint c w ∉ X.wallFloor y := by
    rintro x y hxy c σ w ⟨hw, hσ⟩ he h
    obtain ⟨τ, -, hs, hτ⟩ := X.stateBand_inter_wallFloor hw h
    cases σ <;> cases τ <;> simp only [side, if_true, Bool.false_eq_true, if_false] at hσ hs
    exacts [hxy (he.symm.trans hτ.symm), by linarith, by linarith, hxy (he.symm.trans hτ.symm)]
  rcases hx with hx | ⟨c, σ, he, w, hw, rfl⟩
  · rcases hy with hy | ⟨d, τ, he', v, hv, rfl⟩
    · exact absurd hy (disjoint_left.1 (X.disjoint_wallFloor hfree hxy) hx)
    · exact absurd hx (key hxy.symm v hv he')
  · rcases hy with hy | ⟨d, τ, he', v, hv, e⟩
    · exact absurd hy (key hxy w hw he)
    · obtain ⟨rfl, rfl⟩ := X.bandPoint_inj hw.1 hv.1 e
      have hne : τ = !σ := by
        cases σ <;> cases τ <;> first | rfl | exact absurd (he.symm.trans he') hxy
      subst hne
      refine ⟨d, σ, ⟨v, ⟨hv.1, ?_, X.abs_lt_one_of_bandPoint hv.1 hq⟩, rfl⟩, he, he'⟩
      have h1 := hw.2
      have h2 := hv.2
      rw [abs_lt]
      cases σ <;> simp only [side, if_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_false] at h1 h2 <;> constructor <;> linarith

/-- The middle of a band is path connected. -/
theorem isPathConnected_gateSet (c : Fin D.numCrossings) :
    IsPathConnected (Subtype.val ⁻¹' X.gateSet c : Set X.openStateSurface) := by
  let g : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun a => ((a.1 * (1 + a.2) / 2, a.1 * (1 - a.2) / 2), a.2)
  have he : X.gateSet c = (X.bandPoint c ∘ g) '' (Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-1) 1) := by
    rw [image_comp, gateSet]
    refine congrArg _ (Set.ext fun w => ⟨fun ⟨⟨_, _, hp⟩, hs, hz⟩ => ?_, ?_⟩)
    · exact ⟨(w.1.1 + w.1.2, w.2), ⟨abs_lt.1 hs, abs_lt.1 hz⟩,
        Prod.ext (Prod.ext (by simp only [g]; linarith) (by simp only [g]; linarith)) rfl⟩
    · rintro ⟨⟨s, z⟩, ⟨⟨a1, a2⟩, b1, b2⟩, rfl⟩
      have e : s * (1 + z) / 2 + s * (1 - z) / 2 = s := by ring
      simp only [g, band, mem_ofPred_eq, e]
      exact ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨b1.le, b2.le⟩, by ring⟩,
        abs_lt.2 ⟨a1, a2⟩, abs_lt.2 ⟨b1, b2⟩⟩
  have hc : Continuous (X.bandPoint c ∘ g) :=
    ((X.continuous_square c).prodMap continuous_id).comp (by fun_prop)
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, image_preimage_eq_inter_range,
    Subtype.range_coe, inter_eq_left.2 ((X.gateSet_subset c true).trans inter_subset_left), he]
  have hne : ((Ioo (-(1 / 2)) (1 / 2) : Set ℝ) ×ˢ (Ioo (-1) 1 : Set ℝ)).Nonempty :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  exact (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPathConnected hne).image hc

variable (hfree : ∀ i, ∃ x, X.comp x = i)

open Classical in
/-- A point of a band slid to its end on a circle; other points stay. -/
def slide (x : Fin D.numCrossings × Fin 4) (a : ((ℝ × ℝ) × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if h : ∃ c, a.1 ∈ X.bandPoint c '' band then
    X.bandPoint h.choose
      (bandSlide (decide (X.stateCircle (cornerSlot h.choose true) = X.stateCircle x))
        (Function.invFunOn (X.bandPoint h.choose) band a.1) a.2)
  else a.1

open Classical in
/-- The slide in the coordinates of a band. -/
lemma slide_bandPoint (x : Fin D.numCrossings × Fin 4) (c : Fin D.numCrossings)
    {w : (ℝ × ℝ) × ℝ} (hw : w ∈ band) (t : ℝ) :
    X.slide x (X.bandPoint c w, t) = X.bandPoint c
      (bandSlide (decide (X.stateCircle (cornerSlot c true) = X.stateCircle x)) w t) := by
  have h : ∃ d, X.bandPoint c w ∈ X.bandPoint d '' band := ⟨c, w, hw, rfl⟩
  obtain ⟨v, hv, e⟩ := h.choose_spec
  obtain ⟨hd, -⟩ := X.bandPoint_inj hw hv e
  have hinv : Function.invFunOn (X.bandPoint c) band (X.bandPoint c w) = w :=
    InjOn.leftInvOn_invFunOn (fun _ ha _ hb hab => (X.bandPoint_inj hb ha hab).2) hw
  simp only [slide, dif_pos h, hd, hinv]

open Classical in
/-- The side of a band on a circle is the chosen one, when its two ends are on two circles. -/
lemma side_eq_decide (hne : ∀ c, X.stateCircle (cornerSlot c true) ≠
    X.stateCircle (cornerSlot c false)) {x : Fin D.numCrossings × Fin 4} {c : Fin D.numCrossings}
    {σ : Bool} (he : X.stateCircle (cornerSlot c σ) = X.stateCircle x) :
    decide (X.stateCircle (cornerSlot c true) = X.stateCircle x) = σ := by
  cases σ
  · exact decide_eq_false fun h => hne c (h.trans he.symm)
  · exact decide_eq_true he

/-- The slide fixes the cells of its circle. -/
lemma slide_wallFloor (hne : ∀ c, X.stateCircle (cornerSlot c true) ≠
    X.stateCircle (cornerSlot c false)) {x : Fin D.numCrossings × Fin 4} {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ X.wallFloor x) (t : ℝ) : X.slide x (q, t) = q := by
  classical
  by_cases h : ∃ c, q ∈ X.bandPoint c '' band
  · obtain ⟨c, w, hw, rfl⟩ := h
    obtain ⟨σ, -, hs, he⟩ := X.stateBand_inter_wallFloor hw hq
    rw [X.slide_bandPoint x c hw, X.side_eq_decide hne he.symm, bandSlide_of_end hw hs]
  · exact dif_neg h

include hfree

/-- The slide is continuous. -/
lemma continuousOn_slide (hne : ∀ c, X.stateCircle (cornerSlot c true) ≠
    X.stateCircle (cornerSlot c false)) (x : Fin D.numCrossings × Fin 4) :
    ContinuousOn (X.slide x)
      (((⋃ c, X.bandPoint c '' band) ∪ X.wallFloor x) ×ˢ univ) := by
  classical
  let S : Option (Fin D.numCrossings) → Set (((ℝ × ℝ) × ℝ) × ℝ) := fun o =>
    o.elim (X.wallFloor x ×ˢ univ) fun c => (X.bandPoint c '' band) ×ˢ univ
  have hS : ((⋃ c, X.bandPoint c '' band) ∪ X.wallFloor x) ×ˢ univ = ⋃ o, S o := by
    ext ⟨q, t⟩
    simp [S, Option.exists, or_comm]
  have hcont : ∀ c, Continuous (X.bandPoint c) := fun c =>
    (X.continuous_square c).prodMap continuous_id
  rw [hS]
  refine (locallyFinite_of_finite S).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · cases o with
    | none => exact (X.isCompact_wallFloor hfree x).isClosed.prod isClosed_univ
    | some c => exact (isCompact_band.image (hcont c)).isClosed.prod isClosed_univ
  · cases o with
    | none => exact continuous_fst.continuousOn.congr fun a ha => X.slide_wallFloor hne ha.1 a.2
    | some c =>
      have hinv := continuousOn_invFunOn isCompact_band (hcont c).continuousOn
        fun _ ha _ hb hab => (X.bandPoint_inj hb ha hab).2
      show ContinuousOn (X.slide x) ((X.bandPoint c '' band) ×ˢ univ)
      refine ContinuousOn.congr (f := fun a => X.bandPoint c
        (bandSlide (decide (X.stateCircle (cornerSlot c true) = X.stateCircle x))
          (Function.invFunOn (X.bandPoint c) band a.1) a.2)) ?_ ?_
      · have h : ContinuousOn (fun a : ((ℝ × ℝ) × ℝ) × ℝ =>
            (Function.invFunOn (X.bandPoint c) band a.1, a.2)) ((X.bandPoint c '' band) ×ˢ univ) :=
          (hinv.comp continuousOn_fst fun a ha => ha.1).prodMk continuousOn_snd
        generalize decide (X.stateCircle (cornerSlot c true) = X.stateCircle x) = σ
        exact (hcont c).comp_continuousOn ((continuous_bandSlide σ).comp_continuousOn h)
      · rintro ⟨q, t⟩ ⟨⟨w, hw, rfl⟩, -⟩
        simp only [X.slide_bandPoint x c hw,
          InjOn.leftInvOn_invFunOn (fun _ ha _ hb hab => (X.bandPoint_inj hb ha hab).2) hw]

/-- A piece is simply connected. -/
theorem isSimplyConnected_pieceSet (hne : ∀ c, X.stateCircle (cornerSlot c true) ≠
    X.stateCircle (cornerSlot c false)) (x : Fin D.numCrossings × Fin 4) :
    IsSimplyConnected (Subtype.val ⁻¹' X.pieceSet x : Set X.openStateSurface) := by
  classical
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, image_preimage_eq_inter_range,
    Subtype.range_coe]
  set P := X.pieceSet x ∩ X.openStateSurface
  have hcl := X.closure_stateDisc hfree x
  -- the slide stays in the piece and ends in the cells
  have h1 : ∀ q ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, X.slide x (q, t) ∈ P ∧ X.slide x (q, 0) = q ∧
      X.slide x (q, 1) ∈ X.wallFloor x := by
    rintro q ⟨h | ⟨c, σ, he, w, hw, rfl⟩, hq⟩ t ht
    · simp only [X.slide_wallFloor hne h]
      exact ⟨⟨Or.inl h, hq⟩, trivial, h⟩
    · obtain ⟨hm, ha, htop⟩ := bandSlide_mem hw ht
      simp only [X.slide_bandPoint x c hw.1, X.side_eq_decide hne he]
      refine ⟨⟨Or.inr ⟨c, σ, he, _, hm, rfl⟩, X.bandPoint_mem_openStateSurface hm.1
        (show |w.2| < 1 from X.abs_lt_one_of_bandPoint hw.1 hq)⟩, by rw [bandSlide_zero σ hw.1],
            Or.inl ⟨?_, ?_, ?_⟩⟩
      · have ho := mem_openSquare_of_mem_band (bandSlide_mem hw ⟨zero_le_one, le_rfl⟩).1.1
        refine (X.square_mem_stateCircle_iff c ho x).2 ?_
        cases σ
        exacts [Or.inr ⟨ha, he.symm⟩, Or.inl ⟨ha, he.symm⟩]
      · exact (X.depth_le x).trans (by linarith [(abs_le.1 hw.1.2.1).1, show (X.bandPoint c
          (bandSlide σ w 1)).2 = w.2 from rfl])
      · exact (X.isBelowEdge_square_iff (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band
          (bandSlide_mem hw ⟨zero_le_one, le_rfl⟩).1.1)) ha).2 htop.ge
  -- lowering stays in the cells off the link
  have h2 : ∀ q ∈ X.wallFloor x, q ∈ X.openStateSurface → ∀ t ∈ Icc (0 : ℝ) 1,
      ((q.1, (1 - t) * q.2 + t * X.depth x) :
          (ℝ × ℝ) × ℝ) ∈ X.wallFloor x ∩ X.openStateSurface := by
    rintro q (⟨hc, hd, hb⟩ | ⟨hc, hd : q.2 = X.depth x⟩) hq t ⟨t0, t1⟩
    · have hle : (1 - t) * q.2 + t * X.depth x ≤ q.2 := by nlinarith
      have hge : X.depth x ≤ (1 - t) * q.2 + t * X.depth x := by nlinarith
      have hb' : X.IsBelowEdge q.1 ((1 - t) * q.2 + t * X.depth x) := by
        rcases hb with ⟨i, s, e, hn, hz⟩ | ⟨c, σ, u, hu, hu1, e, hz⟩
        · exact Or.inl ⟨i, s, e, hn, hle.trans hz⟩
        · exact Or.inr ⟨c, σ, u, hu, hu1, e, hle.trans hz⟩
      refine ⟨Or.inl ⟨hc, hge, hb'⟩, Or.inr (mem_iUnion.2 ⟨x, Or.inl ⟨hc, hge, hb'⟩⟩),
        fun hlink => ?_⟩
      obtain ⟨i, s, e, hz⟩ := planeHeight_mem_image_iff.1 hlink
      have hzq : q.2 ≤ L.curve i s 2 := X.le_height_of_isBelowEdge (e ▸ hb)
      refine hq.2 (planeHeight_mem_image_iff.2 ⟨i, s, e, le_antisymm ?_ hzq⟩)
      simp only [hz]
      exact hle
    · rw [show (1 - t) * q.2 + t * X.depth x = q.2 by rw [hd]; ring]
      exact ⟨Or.inr ⟨hc, hd⟩, hq⟩
  have h3 : ∀ q ∈ X.wallFloor x, q.1 ∈ closure (X.stateDisc x) := by
    rintro q (⟨hc, -, -⟩ | ⟨hc, -⟩)
    · rw [hcl]
      exact Or.inr hc
    · exact hc
  have hband : ∀ q ∈ P, q ∈ (⋃ c, X.bandPoint c '' band) ∪ X.wallFloor x := by
    rintro q ⟨h | ⟨c, σ, -, w, hw, rfl⟩, -⟩
    exacts [Or.inr h, Or.inl (mem_iUnion.2 ⟨c, w, hw.1, rfl⟩)]
  have hfloor : X.stateFloor x ⊆ P := fun q hq => ⟨Or.inl (Or.inr hq),
    Or.inr (mem_iUnion.2 ⟨x, Or.inr hq⟩), fun hlink => by
      obtain ⟨i, s, -, hz⟩ := planeHeight_mem_image_iff.1 hlink
      linarith [(abs_le.1 (X.abs_height_le i s)).1, X.depth_le x, show q.2 = X.depth x from hq.2]⟩
  -- the two stages and the contraction of the disc
  have hsl := X.continuousOn_slide hfree hne x
  let H₁ : C(unitInterval × P, P) := ⟨fun a => ⟨X.slide x (a.2.1, a.1), (h1 _ a.2.2 _ a.1.2).1⟩,
    (hsl.comp_continuous (by fun_prop) fun a => ⟨hband _ a.2.2, mem_univ _⟩).subtype_mk _⟩
  let H₂ : C(unitInterval × P, P) := ⟨fun a => ⟨((X.slide x (a.2.1, 1)).1,
      (1 - (a.1 : ℝ)) * (X.slide x (a.2.1, 1)).2 + a.1 * X.depth x),
      let hw := (h1 _ a.2.2 1 ⟨zero_le_one, le_rfl⟩)
      ⟨Or.inl (h2 _ hw.2.2 hw.1.2 _ a.1.2).1, (h2 _ hw.2.2 hw.1.2 _ a.1.2).2⟩⟩,
    (by
      have := hsl.comp_continuous (f := fun a : unitInterval × P => (a.2.1, (1 : ℝ))) (by fun_prop)
        fun a => ⟨hband _ a.2.2, mem_univ _⟩
      fun_prop : Continuous fun a : unitInterval × P => ((X.slide x (a.2.1, 1)).1,
      (1 - (a.1 : ℝ)) * (X.slide x (a.2.1, 1)).2 + a.1 * X.depth x)).subtype_mk _⟩
  let e : closure (X.stateDisc x) ≃ₜ X.stateFloor x :=
    { toFun := fun p => ⟨(p.1, X.depth x), p.2, rfl⟩
      invFun := fun q => ⟨q.1.1, q.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl q.2.2.symm) }
  have : ContractibleSpace (closure (X.stateDisc x)) :=
    X.contractibleSpace_closure_stateDisc hfree x
  have : ContractibleSpace (X.stateFloor x) := e.symm.contractibleSpace
  let ι : C(X.stateFloor x, P) := ⟨fun q => ⟨q.1, hfloor q.2⟩, by fun_prop⟩
  let r : C(P, X.stateFloor x) := (e : C(closure (X.stateDisc x), X.stateFloor x)).comp
    ⟨fun q => ⟨(X.slide x (q.1, 1)).1, h3 _ (h1 _ q.2 1 ⟨zero_le_one, le_rfl⟩).2.2⟩,
      ((hsl.comp_continuous (f := fun q : P => (q.1, (1 : ℝ))) (by fun_prop)
        fun q => ⟨hband _ q.2, mem_univ _⟩).fst).subtype_mk _⟩
  have hcon : ContractibleSpace P := by
    refine (contractible_iff_id_nullhomotopic _).2 ?_
    obtain ⟨p, hp⟩ := id_nullhomotopic (X.stateFloor x)
    let f : C(P, P) := H₁.comp ((ContinuousMap.const P 1).prodMk (ContinuousMap.id P))
    refine ⟨ι p, (ContinuousMap.Homotopic.trans (g := f) ?_
      (ContinuousMap.Homotopic.trans (g := ι.comp r) ?_ ?_) :
      (ContinuousMap.id P).Homotopic (ContinuousMap.const P (ι p)))⟩
    · exact ⟨⟨H₁, fun q => Subtype.ext (h1 _ q.2 0 ⟨le_rfl, zero_le_one⟩).2.1, fun q => rfl⟩⟩
    · exact ⟨⟨H₂, fun q => Subtype.ext (by simp [H₂, H₁, f]),
        fun q => Subtype.ext (by
          show ((X.slide x (q.1, 1)).1, (1 - (1 : ℝ)) * (X.slide x (q.1, 1)).2 + 1 * X.depth x) =
            ((X.slide x (q.1, 1)).1, X.depth x)
          simp)⟩⟩
    · exact (ContinuousMap.Homotopic.refl ι).comp (hp.comp (ContinuousMap.Homotopic.refl r))
  exact SimplyConnectedSpace.ofContractible P

end Crossings

end Canon.StateSurface
