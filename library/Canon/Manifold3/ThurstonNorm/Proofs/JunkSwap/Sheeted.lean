/-
The Euler characteristic of a surface made of pieces of two sheets and arcs in a box.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.PieceWeight
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Regions

/-!
# Surfaces made of pieces of two sheets

Off a small square about a shifted crossing a sheeted set consists of whole pieces of the second
sheet and of whole pieces of the first one, pushed by the shift.  If in the box it consists of
arcs, twice its Euler characteristic is the sum of the weights of these pieces.

## Main definitions

* `Manifold3.JunkSwap.hole`, `Manifold3.JunkSwap.IsSideSaturated`
* `Manifold3.JunkSwap.sidePiece`, `Manifold3.JunkSwap.shiftMap`, `Manifold3.JunkSwap.IsSheeted`

## Main results

* `Manifold3.JunkSwap.IsSheeted.of_isClopen`
* `Manifold3.JunkSwap.IsSheeted.two_mul_euler`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

variable {N : Type} [TopologicalSpace N] {f g : C(N, Circle)} {r w δ : ℝ}

/-- The points off the closed square of radius `w` about the first phase `δ`. -/
def hole (f g : C(N, Circle)) (δ w : ℝ) : Set N :=
  {x | ¬ (|phase f x - δ| ≤ w ∧ |phase g x| ≤ w)}

/-- The size conditions on the window and the shift. -/
structure IsSmall (r w δ : ℝ) : Prop where
  pos : 0 < w
  lt : w < r / 4
  shift : |δ| < w

/-- The conditions hold without a shift too. -/
theorem IsSmall.zero (hs : IsSmall r w δ) : IsSmall r w 0 :=
  ⟨hs.pos, hs.lt, by rw [abs_zero]; exact hs.pos⟩

/-- On the level one of `g` the hole is where the first phase is off the window. -/
theorem mem_hole_of_level {x : N} (hg : g x = 1) (hw : 0 ≤ w) :
    x ∈ hole f g δ w ↔ w < |phase f x - δ| := by
  simp only [hole, mem_ofPred_eq, Circle.phase_eq_zero_iff.2 hg, abs_zero, hw, and_true, not_le]

variable [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The hole is open. -/
theorem IsSmall.isOpen_hole (hs : IsSmall r w δ) (D : CrossingFlows f g r) :
    IsOpen (hole f g δ w) := by
  set B : Set N := {x | |phase f x| ≤ r / 2 ∧ |phase g x| ≤ r / 2}
  have hB : IsClosed B := (isClosed_le (Circle.continuous_abs_phase f.continuous) continuous_const)
    |>.inter (isClosed_le (Circle.continuous_abs_phase g.continuous) continuous_const)
  have hc : ContinuousOn (fun x => (phase f x, phase g x)) B := fun x hx =>
    ((Circle.continuousAt_phase f.continuous (D.abs_lt_half (by linarith [hx.1, D.pos]))).prodMk
      (Circle.continuousAt_phase g.continuous
        (D.abs_lt_half (by linarith [hx.2, D.pos])))).continuousWithinAt
  have h := hc.preimage_isClosed_of_isClosed hB
    (((isClosed_le ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)) :
      IsClosed {q : ℝ × ℝ | |q.1 - δ| ≤ w ∧ |q.2| ≤ w})
  rw [show hole f g δ w = (B ∩ (fun x => (phase f x, phase g x)) ⁻¹'
      {q : ℝ × ℝ | |q.1 - δ| ≤ w ∧ |q.2| ≤ w})ᶜ from Set.ext fun x => by
    refine not_congr ⟨fun hx => ⟨⟨?_, by linarith [hx.2, hs.lt, hs.pos]⟩, hx⟩, fun hx => hx.2⟩
    have h1 := abs_sub_abs_le_abs_sub (phase f x) δ
    linarith [hx.1, hs.shift, hs.lt]]
  exact h.isOpen_compl

/-- Membership in the set is constant on each half axis off the square, and open and closed on
the far part of the second sheet. -/
structure IsSideSaturated (D : CrossingFlows f g r) (δ w : ℝ) (Z : Set N) : Prop where
  mem_iff : ∀ x, g x = 1 → w < |phase f x - δ| → (x ∈ Z ↔ D.side x ∈ Z)
  isClopen_far : IsClopen (Subtype.val ⁻¹' Z : Set {x : N | g x = 1 ∧ r / 2 ≤ |phase f x|})

/-- The pieces of the second sheet that run in the set. -/
def sidePiece (D : CrossingFlows f g r) (P : Set N) : Set N :=
  {x | x ∈ cutSheet f g ∧ D.side x ∈ P}

variable {D : CrossingFlows f g r}

/-- A clopen part of a saturated set is saturated. -/
theorem IsSideSaturated.of_isClopen {Z P : Set N} (hs : IsSmall r w δ)
    (h : IsSideSaturated D δ w Z) (hPZ : P ⊆ Z)
    (hP : IsClopen (Subtype.val ⁻¹' P : Set Z)) : IsSideSaturated D δ w P := by
  refine ⟨fun x hg hx => ?_, ?_⟩
  · by_cases hxZ : x ∈ Z
    swap
    · exact iff_of_false (fun h' => hxZ (hPZ h')) fun h' => hxZ ((h.mem_iff x hg hx).2 (hPZ h'))
    rcases le_or_gt (r / 2) |phase f x| with hge | hlt
    · rw [D.side_of_level hg hge]
    have hsd := hs.shift
    obtain ⟨hd1, hd2⟩ := abs_lt.1 hsd
    have hne : phase f x ≠ 0 := fun h0 => by
      rw [h0, zero_sub, abs_neg] at hx
      linarith
    have hu : |phase f x| < r := by linarith [D.pos]
    set c := D.foot x
    have hc : c ∈ crossingSet f g := D.foot_mem (mem_crossingBox_of_level D hg hu)
    set e := arcEnd r (decide (0 < phase f x)) with he
    have hseg : ∀ t ∈ uIcc (phase f x) e, w < |t - δ| ∧ |t| ≤ r / 2 ∧ t ≠ 0 ∧
        decide (0 < t) = decide (0 < phase f x) := fun t ht => by
      rcases lt_or_gt_of_ne hne with h0 | h0
      · rw [he, decide_eq_false (not_lt.2 h0.le)] at ht
        simp only [arcEnd, Bool.false_eq_true, if_false] at ht
        rw [uIcc_of_ge (by linarith [abs_of_neg h0, hlt])] at ht
        have hx1 : phase f x - δ < -w := by
          rcases lt_abs.1 hx with h1 | h1 <;> linarith
        exact ⟨lt_abs.2 (Or.inr (by linarith [ht.2])),
          abs_le.2 ⟨ht.1, by linarith [ht.2, D.pos]⟩,
          by linarith [ht.2], decide_eq_decide.2 (iff_of_false (by linarith [ht.2]) (by linarith))⟩
      · rw [he, decide_eq_true h0] at ht
        simp only [arcEnd, if_true] at ht
        rw [uIcc_of_le (by linarith [abs_of_pos h0, hlt])] at ht
        have hx1 : w < phase f x - δ := by
          rcases lt_abs.1 hx with h1 | h1 <;> linarith
        exact ⟨lt_abs.2 (Or.inl (by linarith [ht.1])),
          abs_le.2 ⟨by linarith [ht.1, D.pos], ht.2⟩,
          by linarith [ht.1], decide_eq_decide.2 (iff_of_true (by linarith [ht.1]) h0)⟩
    have hside := side_eq_place D hg hlt hne
    refine mem_iff_mem_of_isPreconnected hP (isPreconnected_uIcc.image
      (fun t => D.place c (t, 0)) (D.continuous_place.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn)
      ?_ ⟨phase f x, left_mem_uIcc, ?_⟩ ⟨e, right_mem_uIcc, hside.symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hseg t ht
      have htr : |t| < r := by linarith [D.pos]
      obtain ⟨e1, e2⟩ := D.phase_place hc (q := (t, 0)) htr (by simpa using D.pos)
      have hg' := Circle.phase_eq_zero_iff.1 e2
      refine (h.mem_iff _ hg' (by rw [e1]; exact h1)).2 ?_
      rcases h2.lt_or_eq with h5 | h5
      · rw [side_eq_place D hg' (by rw [e1]; exact h5) (by rw [e1]; exact h3),
          D.foot_place hc htr (by simpa using D.pos), e1, show decide (0 < t) = _ from h4, ← hside]
        exact (h.mem_iff x hg hx).1 hxZ
      · rw [D.side_of_level hg' (by rw [e1]; exact h5.ge)]
        have : t = e := by
          rw [he, ← show decide (0 < t) = decide (0 < phase f x) from h4]
          rcases lt_or_gt_of_ne h3 with h6 | h6
          · rw [decide_eq_false (not_lt.2 h6.le), arcEnd, ← h5, abs_of_neg h6]; simp
          · rw [decide_eq_true h6, arcEnd, ← h5, abs_of_pos h6]; simp
        rw [this, ← hside]
        exact (h.mem_iff x hg hx).1 hxZ
    · conv_rhs => rw [← D.place_foot (x := x), Circle.phase_eq_zero_iff.2 hg]
  · set F : Set N := {x : N | g x = 1 ∧ r / 2 ≤ |phase f x|}
    have hopen : ∀ (W : Set Z), IsClopen W →
        IsClopen (Subtype.val ⁻¹' (Subtype.val '' W) : Set F) := fun W hW => by
      let i : (Subtype.val ⁻¹' Z : Set F) → Z := fun y => ⟨y.1.1, y.2⟩
      have hi : Continuous i :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have e : (Subtype.val ⁻¹' (Subtype.val '' W) : Set F) = Subtype.val '' (i ⁻¹' W) :=
        Set.ext fun y => ⟨fun ⟨z, hz, hzy⟩ => ⟨⟨y, show y.1 ∈ Z from hzy ▸ z.2⟩, by
          show i ⟨y, _⟩ ∈ W
          rwa [show i ⟨y, show y.1 ∈ Z from hzy ▸ z.2⟩ = z from Subtype.ext hzy.symm], rfl⟩,
          fun ⟨z, hz, hzy⟩ => ⟨i z, hz, hzy ▸ rfl⟩⟩
      rw [e]
      exact ⟨h.isClopen_far.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
          (hW.isClosed.preimage hi),
        h.isClopen_far.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.isOpen.preimage hi)⟩
    have := hopen _ hP
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hPZ] at this

/-- The side piece of a saturated set is a piece. -/
theorem IsSideSaturated.isSheetPiece_sidePiece {P : Set N} (h : IsSideSaturated D δ w P) :
    IsSheetPiece f g (sidePiece D P) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  let F : cutSheet f g → {x : N | g x = 1 ∧ r / 2 ≤ |phase f x|} := fun x => ⟨D.side x, by
    have hv : |phase g (x : N)| < r := by
      rw [Circle.phase_eq_zero_iff.2 x.2.1, abs_zero]; exact D.pos
    obtain ⟨h1, h2, -⟩ := D.phase_side hv fun h0 => x.2.2 (Circle.phase_eq_zero_iff.1 h0)
    exact ⟨h1, h2⟩⟩
  have hF : Continuous F := (D.continuousOn_side.comp_continuous continuous_subtype_val fun x =>
    ⟨by rw [Circle.phase_eq_zero_iff.2 x.2.1, abs_zero]; exact D.pos,
      fun h0 => x.2.2 (Circle.phase_eq_zero_iff.1 h0)⟩).subtype_mk _
  rw [show (Subtype.val ⁻¹' sidePiece D P : Set (cutSheet f g)) = F ⁻¹' (Subtype.val ⁻¹' P) from
    Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩]
  exact h.isClopen_far.preimage hF

/-- Off the window a saturated set meets the second sheet in its side piece with the phase outside
the window. -/
theorem IsSideSaturated.inter_eq {P : Set N} (hs : IsSmall r w δ)
    (h : IsSideSaturated D δ w P) :
    {x | g x = 1 ∧ w < |phase f x - δ| ∧ x ∈ P} =
      {x | x ∈ sidePiece D P ∧ (|phase f x| < r →
        phase f x ∈ Ioo (δ + w) r ∪ Ioo (-r) (δ - w))} := by
  have hsd := hs.shift
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hsd
  ext x
  constructor
  · rintro ⟨hg, hu, hx⟩
    have hf : f x ≠ 1 := fun hf => by
      rw [Circle.phase_eq_zero_iff.2 hf, zero_sub, abs_neg] at hu
      linarith
    refine ⟨⟨⟨hg, hf⟩, (h.mem_iff x hg hu).1 hx⟩, fun hr => ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hr
    exact (lt_abs.1 hu).imp (fun h3 => ⟨by linarith, h2⟩) fun h3 => ⟨h1, by linarith⟩
  · rintro ⟨⟨⟨hg, hf⟩, hx⟩, hI⟩
    have hu : w < |phase f x - δ| := by
      rcases lt_or_ge |phase f x| r with hr | hr
      · exact lt_abs.2 ((hI hr).imp (fun h3 => by linarith [h3.1]) fun h3 => by linarith [h3.2])
      · linarith [abs_sub_abs_le_abs_sub (phase f x) δ, hs.lt, D.pos]
    exact ⟨hg, hu, (h.mem_iff x hg hu).2 hx⟩

/-- The shift of the first sheet. -/
def shiftMap (D : CrossingFlows f g r) (δ : ℝ) : N ≃ₜ N where
  toFun := D.left.flow δ
  invFun := D.left.flow (-δ)
  left_inv := D.left.flow_neg_apply δ
  right_inv := D.left.flow_apply_neg δ
  continuous_toFun := D.left.continuous_flow_apply δ
  continuous_invFun := D.left.continuous_flow_apply (-δ)

/-- The shift by zero is the identity. -/
theorem shiftMap_zero (D : CrossingFlows f g r) (x : N) : shiftMap D 0 x = x :=
  D.left.flow_zero x

/-- The shift takes the first sheet to phase `δ` and keeps a small second phase. -/
theorem phase_shiftMap (D : CrossingFlows f g r) (hδ : |δ| < r) {y : N} (hy : f y = 1) :
    phase f (shiftMap D δ y) = δ ∧
      (|phase g (shiftMap D δ y)| < r ↔ |phase g y| < r) ∧
      (|phase g y| < r → phase g (shiftMap D δ y) = phase g y) := by
  have hu : phase f y = 0 := Circle.phase_eq_zero_iff.2 hy
  have hu' : |phase f y| < r := by rw [hu, abs_zero]; exact D.pos
  exact ⟨(D.left.phase_fst y δ hu' hδ).trans (by rw [hu, zero_add]),
    D.left.phase_snd y δ hu' hδ⟩

/-- Only points of the first sheet are shifted to phase `δ`. -/
theorem eq_one_of_phase_shiftMap (D : CrossingFlows f g r) (hδ : |δ| < r) {y : N}
    (hy : phase f (shiftMap D δ y) = δ) : f y = 1 := by
  refine Circle.phase_eq_zero_iff.1 ?_
  have h := D.left.phase_fst (shiftMap D δ y) (-δ) (by rw [hy]; exact hδ) (by rwa [abs_neg])
  have e : D.left.flow (-δ) (shiftMap D δ y) = y := (shiftMap D δ).symm_apply_apply y
  rw [e, hy] at h
  linarith

/-- A shifted point of the first sheet is in the hole iff its second phase is off the window. -/
theorem shiftMap_hole (D : CrossingFlows f g r) (hs : IsSmall r w δ) {y : N} (hy : f y = 1) :
    shiftMap D δ y ∈ hole f g δ w ↔ w < |phase g y| := by
  have hd : |δ| < r := by linarith [hs.shift, hs.lt, D.pos]
  obtain ⟨e1, e2, e3⟩ := phase_shiftMap D hd hy
  simp only [hole, mem_ofPred_eq, e1, sub_self, abs_zero, hs.pos.le, true_and, not_le]
  rcases lt_or_ge |phase g y| r with h | h
  · rw [e3 h]
  · have := fun hh => h.not_gt (e2.1 hh)
    exact iff_of_true (by linarith [not_lt.1 this, hs.lt, D.pos]) (by linarith [hs.lt, D.pos])

/-- A set made of pieces of the second and of the shifted first sheet off the square. -/
structure IsSheeted (D : CrossingFlows f g r) (δ w : ℝ) (Z : Set N) : Prop where
  subset : ∀ x ∈ Z, x ∈ hole f g δ w → g x = 1 ∨ phase f x = δ
  fst : IsSideSaturated D δ w Z
  snd : IsSideSaturated D.symm 0 w (shiftMap D δ ⁻¹' Z)

/-- A clopen part of a sheeted set is sheeted. -/
theorem IsSheeted.of_isClopen {Z P : Set N} (hs : IsSmall r w δ) (h : IsSheeted D δ w Z)
    (hPZ : P ⊆ Z) (hP : IsClopen (Subtype.val ⁻¹' P : Set Z)) : IsSheeted D δ w P := by
  refine ⟨fun x hx => h.subset x (hPZ hx), h.fst.of_isClopen hs hPZ hP,
    h.snd.of_isClopen hs.zero (preimage_mono hPZ) ?_⟩
  let i : ↥(shiftMap D δ ⁻¹' Z) → Z := fun y => ⟨shiftMap D δ y, y.2⟩
  exact hP.preimage (f := i) (((shiftMap D δ).continuous.comp continuous_subtype_val).subtype_mk _)

/-- **Twice the Euler characteristic is the sum of the weights of the pieces.**  In the box the
set must be arcs: twice its Euler characteristic there is that off the square. -/
theorem IsSheeted.two_mul_euler [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
    (hfg : Circle.IsTransversePair f g) (o : Manifold.Orientation (𝓡∂ 3) N) {P : Set N}
    (hs : IsSmall r w δ) (h : IsSheeted D δ w P) {c : ℤ}
    (hbox : HasEulerChar ↥(P ∩ {x | |phase f x - δ| < r / 2 ∧ |phase g x| < r / 2}) c)
    (hring : HasEulerChar ↥(P ∩ ({x | |phase f x - δ| < r / 2 ∧ |phase g x| < r / 2} ∩
      hole f g δ w)) (2 * c)) :
    ∃ p mX mY, HasEulerChar P p ∧ HasPieceWeight D (sidePiece D P) mX ∧
      HasPieceWeight D.symm (sidePiece D.symm (shiftMap D δ ⁻¹' P)) mY ∧ 2 * p = mX + mY := by
  have hr := D.pos
  have hw := hs.pos
  have hwr := hs.lt
  have hsd := hs.shift
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hsd
  have hdr : |δ| < r := by linarith
  set X := sidePiece D P
  set Y := sidePiece D.symm (shiftMap D δ ⁻¹' P)
  obtain ⟨mX, hmX⟩ := h.fst.isSheetPiece_sidePiece.exists_hasPieceWeight hfg D o
  obtain ⟨mY, hmY⟩ := h.snd.isSheetPiece_sidePiece.exists_hasPieceWeight hfg.symm D.symm o
  obtain ⟨x₁, a₁, b₁, hx₁, ha₁, hb₁, emX⟩ := id hmX
  obtain ⟨y₁, a₂, b₂, hy₁, ha₂, hb₂, emY⟩ := id hmY
  set B : Set N := {x | |phase f x - δ| < r / 2 ∧ |phase g x| < r / 2}
  set H : Set N := hole f g δ w
  have hH : IsOpen H := hs.isOpen_hole D
  have hB : IsOpen B := isOpen_shiftBox D (by linarith)
  have hcov : ∀ x, x ∈ B ∪ H := fun x => by
    by_cases hx : |phase f x - δ| ≤ w ∧ |phase g x| ≤ w
    · exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact Or.inr hx
  -- the two parts off the square
  set A₁ : Set N := {x | g x = 1 ∧ w < |phase f x - δ| ∧ x ∈ P}
  set A₂ : Set N := {y | f y = 1 ∧ w < |phase g y - 0| ∧ y ∈ shiftMap D δ ⁻¹' P}
  have hA₁ : HasEulerChar A₁ x₁ := by
    rw [show A₁ = _ from h.fst.inter_eq hs]
    exact h.fst.isSheetPiece_sidePiece.hasEulerChar_trimmed D (ρ := r / 2)
      ⟨by linarith, by linarith⟩ (convex_Ioo _ _) (Ioo_subset_Ioo_left (by linarith))
      (Ioo_subset_Ioo_left (by linarith)) (convex_Ioo _ _) (Ioo_subset_Ioo_right (by linarith))
      (Ioo_subset_Ioo_right (by linarith)) ha₁ hb₁ hx₁
  have hA₂ : HasEulerChar A₂ y₁ := by
    rw [show A₂ = _ from h.snd.inter_eq hs.zero]
    exact h.snd.isSheetPiece_sidePiece.hasEulerChar_trimmed D.symm (ρ := r / 2)
      ⟨by linarith, by linarith⟩ (convex_Ioo _ _) (Ioo_subset_Ioo_left (by linarith))
      (Ioo_subset_Ioo_left (by linarith)) (convex_Ioo _ _) (Ioo_subset_Ioo_right (by linarith))
      (Ioo_subset_Ioo_right (by linarith)) ha₂ hb₂ hy₁
  have hsplit : P ∩ H = A₁ ∪ shiftMap D δ '' A₂ := by
    ext x
    constructor
    · rintro ⟨hx, hxH⟩
      rcases h.subset x hx hxH with hg | hu
      · exact Or.inl ⟨hg, (mem_hole_of_level hg hw.le).1 hxH, hx⟩
      · obtain ⟨y, rfl⟩ := (shiftMap D δ).surjective x
        have hy := eq_one_of_phase_shiftMap D hdr hu
        exact Or.inr ⟨y, ⟨hy, by rw [sub_zero]; exact (shiftMap_hole D hs hy).1 hxH, hx⟩, rfl⟩
    · rintro (⟨hg, hu, hx⟩ | ⟨y, ⟨hy, hv, hx⟩, rfl⟩)
      · exact ⟨hx, (mem_hole_of_level hg hw.le).2 hu⟩
      · exact ⟨hx, (shiftMap_hole D hs hy).2 (by rwa [sub_zero] at hv)⟩
  have hO₁ : IsOpen {x : N | |phase g x| < w / 2} :=
    isOpen_lt (Circle.continuous_abs_phase g.continuous) continuous_const
  have hO₂ : IsOpen {x : N | w / 2 < |phase g x|} :=
    isOpen_lt continuous_const (Circle.continuous_abs_phase g.continuous)
  have hd : Disjoint {x : N | |phase g x| < w / 2} {x : N | w / 2 < |phase g x|} :=
    disjoint_left.2 fun x h1 h2 => lt_asymm (show |phase g x| < w / 2 from h1)
      (show w / 2 < |phase g x| from h2)
  have hsub₁ : ∀ x, g x = 1 → x ∈ {x : N | |phase g x| < w / 2} := fun x hg => by
    show |phase g x| < w / 2
    rw [Circle.phase_eq_zero_iff.2 hg, abs_zero]; linarith
  have hsub₂ : shiftMap D δ '' A₂ ⊆ {x : N | w / 2 < |phase g x|} := by
    rintro _ ⟨y, ⟨hy, hv, -⟩, rfl⟩
    rw [sub_zero] at hv
    obtain ⟨-, e2, e3⟩ := phase_shiftMap D hdr hy
    show w / 2 < |phase g _|
    rcases lt_or_ge |phase g y| r with h' | h'
    · rw [e3 h']; linarith
    · linarith [not_lt.1 fun hh => h'.not_gt (e2.1 hh)]
  have hPH : HasEulerChar ↥(P ∩ H) (x₁ + y₁) :=
    hasEulerChar_union_of_separated hsplit hO₁ hO₂ (fun x hx => hsub₁ x hx.1) hsub₂ hd hA₁
      (hA₂.of_homeomorph ((shiftMap D δ).image A₂))
  -- the ring
  have hI : Ioo (δ + w) (δ + r / 2) ⊆ Ioo 0 r := Ioo_subset_Ioo (by linarith) (by linarith)
  have hJ : Ioo (δ - r / 2) (δ - w) ⊆ Ioo (-r) 0 := Ioo_subset_Ioo (by linarith) (by linarith)
  have hI' : Ioo (0 + w) (0 + r / 2) ⊆ Ioo 0 r := Ioo_subset_Ioo (by linarith) (by linarith)
  have hJ' : Ioo (0 - r / 2) (0 - w) ⊆ Ioo (-r) 0 := Ioo_subset_Ioo (by linarith) (by linarith)
  have hR₁ : A₁ ∩ B = endBands D X (Ioo (δ + w) (δ + r / 2)) (Ioo (δ - r / 2) (δ - w)) := by
    rw [← h.fst.isSheetPiece_sidePiece.inter_eq_endBands D hI hJ,
      show A₁ = _ from h.fst.inter_eq hs]
    ext x
    constructor
    · rintro ⟨⟨hx, hI₀⟩, hu, -⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 hu
      have hxr : |phase f x| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      exact ⟨hx, hxr, (hI₀ hxr).imp (fun h3 => ⟨h3.1, by linarith⟩)
        fun h3 => ⟨by linarith, h3.2⟩⟩
    · rintro ⟨hx, hxr, hI₀⟩
      refine ⟨⟨hx, fun _ => hI₀.imp (fun h3 => ⟨h3.1, (hI h3).2⟩) fun h3 => ⟨(hJ h3).1, h3.2⟩⟩,
        abs_lt.2 ?_, ?_⟩
      · rcases hI₀ with h3 | h3 <;> constructor <;> linarith [h3.1, h3.2]
      · rw [Circle.phase_eq_zero_iff.2 hx.1.1, abs_zero]; linarith
  have hR₂ : shiftMap D δ '' A₂ ∩ B = shiftMap D δ ''
      endBands D.symm Y (Ioo (0 + w) (0 + r / 2)) (Ioo (0 - r / 2) (0 - w)) := by
    rw [← h.snd.isSheetPiece_sidePiece.inter_eq_endBands D.symm hI' hJ',
      show A₂ = _ from h.snd.inter_eq hs.zero, ← image_inter_preimage]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, B]
    constructor
    · rintro ⟨⟨hy, hI₀⟩, -, hv⟩
      have hy1 : f y = 1 := hy.1.1
      obtain ⟨-, e2, e3⟩ := phase_shiftMap D hdr hy1
      have hyr : |phase g y| < r := e2.1 (by linarith)
      rw [e3 hyr] at hv
      obtain ⟨h1, h2⟩ := abs_lt.1 hv
      exact ⟨hy, hyr, (hI₀ hyr).imp (fun h3 => ⟨h3.1, by linarith⟩)
        fun h3 => ⟨by linarith, h3.2⟩⟩
    · rintro ⟨hy, hyr, hI₀⟩
      obtain ⟨e1, -, e3⟩ := phase_shiftMap D hdr hy.1.1
      refine ⟨⟨hy, fun _ => hI₀.imp (fun h3 => ⟨h3.1, (hI' h3).2⟩) fun h3 => ⟨(hJ' h3).1, h3.2⟩⟩,
        by rw [e1, sub_self, abs_zero]; linarith, ?_⟩
      rw [e3 hyr]
      rcases hI₀ with h3 | h3 <;> rw [abs_lt] <;> constructor <;> linarith [h3.1, h3.2]
  have hne : ∀ {l u : ℝ}, l < u → (Ioo l u).Nonempty := fun h => nonempty_Ioo.2 h
  have hring' : HasEulerChar ↥(P ∩ (B ∩ H)) (a₁ + b₁ + (a₂ + b₂)) := by
    rw [show P ∩ (B ∩ H) = P ∩ H ∩ B by rw [inter_comm B H, ← inter_assoc], hsplit,
      union_inter_distrib_right]
    refine hasEulerChar_union_of_separated rfl hO₁ hO₂ (fun x hx => hsub₁ x hx.1.1)
      (inter_subset_left.trans hsub₂) hd
      (hR₁ ▸ IsSheetPiece.hasEulerChar_endBands D (convex_Ioo _ _)
        (hne (by linarith)) hI (convex_Ioo _ _) (hne (by linarith)) hJ ha₁ hb₁) ?_
    exact hR₂ ▸ (IsSheetPiece.hasEulerChar_endBands D.symm (convex_Ioo _ _) (hne (by linarith)) hI'
      (convex_Ioo _ _) (hne (by linarith)) hJ' ha₂ hb₂).of_homeomorph ((shiftMap D δ).image _)
  refine ⟨_, mX, mY, HasEulerChar.of_split hB hH (fun x _ => hcov x) hbox hPH hring, hmX, hmY, ?_⟩
  have := hring.unique hring'
  omega

end Manifold3.JunkSwap

end
