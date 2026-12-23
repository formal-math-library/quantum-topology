/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Defs
import Canon.Lemmas.Surface.NormalRealisation.Rounding

/-!
# The chords of the strands in the fans

Let the ends of arcs of the surface lie at the parameters `σ z` of their boundary sides,
decreasing with the number of the strand.  In the triangle `(b, j)` of a fan the strand
`(b, i)`, `j < i`, is the chord from the side `2` to the spine at the constant first coordinate
`1 - σ (b, i)`, and the strand `(b, j)` the chord to the middle of the final side.  These chords
are pairwise disjoint in every triangle, and their ends are glued across the sides of the fans
according to the crossings.

## Main definitions

* `Surface.ClosurePattern.strandSide`, `Surface.ClosurePattern.strandParam`: the sides and the
  parameters of the ends of the strands.
* `Surface.ClosurePattern.strandPt`: the ends of the chords of the strands.
* `Surface.ClosurePattern.IsEndParam`: the parameters of the ends of arcs on their sides.

## Main statements

* `Surface.ClosurePattern.IsFanInput.exists_isEndParam`: an input of fans has such parameters.
* `Surface.ClosurePattern.IsEndParam.exists_crossingPoint`: the points of the crossings.
* `Surface.ClosurePattern.IsEndParam.exists_radius`: disjoint neighbourhoods of the chords.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- The side of the triangle on which an end of a strand lies: the first end of a strand lies on
the side `2`, the second one on the spine, or on the final side for the strand of the ear. -/
def strandSide (q : P.StrandArc × Bool) : Fin 3 :=
  if q.2 then (if (q.1.1.2 : ℕ) < q.1.2.1 then 0 else 1) else 2

/-- The parameter of an end of a strand on its side, for the parameters `σ` of the ends on the
boundary sides. -/
def strandParam (σ : P.End → ℝ) (q : P.StrandArc × Bool) : ℝ :=
  if q.2 then (if (q.1.1.2 : ℕ) < q.1.2.1 then σ ⟨q.1.1.1, q.1.2.1⟩ else 1 / 2)
  else 1 - σ ⟨q.1.1.1, q.1.2.1⟩

/-- The end of the chord of a strand, as a point of the triangle. -/
def strandPt (σ : P.End → ℝ) (q : P.StrandArc × Bool) : Fin 3 → ℝ :=
  sideAt (P.strandSide q) (P.strandParam σ q)

variable [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- The numbers `σ z` are the parameters, on their boundary sides, of the ends of the arcs `γ`
numbered by `e`, and along every side they decrease as the number of the end increases. -/
structure IsEndParam (hsurj : ∀ e, ∃ f k, side₀ f k = e) {m : ℕ}
    (γ : Fin m → ℝ → IdealRealization side₀) (e : Fin m × Bool ≃ P.End) (σ : P.End → ℝ) : Prop where
  /-- The end `z` is the point of its side with the parameter `σ z`. -/
  isSidePoint : ∀ z, (P.triangulation hsurj).IsSidePoint (Sum.inl z.1.1.1) z.1.1.2 (σ z)
    (P.incl (IdealTriangulation.arcEnd γ (e.symm z) 0))
  /-- Along a side the parameters decrease as the numbers increase. -/
  lt : ∀ b (i i' : Fin (P.num b)), i < i' → σ ⟨b, i'⟩ < σ ⟨b, i⟩

variable {P} {hsurj : ∀ e, ∃ f k, side₀ f k = e} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {e : Fin m × Bool ≃ P.End}

/-- The ends of the arcs of an input of fans have parameters on their sides. -/
theorem IsFanInput.exists_isEndParam (h : P.IsFanInput hsurj c γ e) :
    ∃ σ, P.IsEndParam hsurj γ e σ := by
  have key : ∀ z : P.End, ∃ X : idealTriangle, (X : Fin 3 → ℝ) (z.1.1.2 + 2) = 0 ∧
      IdealRealization.mk side₀ z.1.1.1 X = IdealTriangulation.arcEnd γ (e.symm z) 0 := by
    intro z
    have h1 := h.mem_sideSet (e.symm z)
    rw [e.apply_symm_apply] at h1
    exact h1
  choose X hX hXmk using key
  refine ⟨fun z => (X z : Fin 3 → ℝ) (z.1.1.2 + 1), fun z => ⟨X z, hX z, rfl, ?_⟩,
    fun b i i' hii => ?_⟩
  · rw [← hXmk z]
    rfl
  · have h1 := h.param_lt (e.symm ⟨b, i⟩) (e.symm ⟨b, i'⟩) (X ⟨b, i⟩) (X ⟨b, i'⟩)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1 rfl hii (hX ⟨b, i⟩) (hX ⟨b, i'⟩) (hXmk ⟨b, i⟩) (hXmk ⟨b, i'⟩)

namespace IsEndParam

variable {σ : P.End → ℝ} (hσ : P.IsEndParam hsurj γ e σ)
include hσ

theorem mem_Ioo (z : P.End) : σ z ∈ Ioo (0 : ℝ) 1 :=
  (hσ.isSidePoint z).pos_lt_one

/-- Two ends on one side with the same parameter are equal. -/
theorem eq_of_eq {z z' : P.End} (h1 : z.1 = z'.1) (h2 : σ z = σ z') : z = z' := by
  obtain ⟨b, i⟩ := z
  obtain ⟨b', i'⟩ := z'
  obtain rfl : b = b' := h1
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd h2 (hσ.lt b i i' h).ne'
  · rw [h]
  · exact absurd h2 (hσ.lt b i' i h).ne

theorem strandParam_mem (q : P.StrandArc × Bool) : P.strandParam σ q ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨s, β⟩ := q
  have h1 := hσ.mem_Ioo ⟨s.1.1, s.2.1⟩
  unfold strandParam
  split_ifs
  · exact h1
  · constructor <;> norm_num
  · exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

theorem strandPt_mem (q : P.StrandArc × Bool) : P.strandPt σ q ∈ idealTriangle :=
  sideAt_mem _ (hσ.strandParam_mem q).1 (hσ.strandParam_mem q).2

omit [Finite F] hs₀ hσ in
theorem strandSide_other_ne (q : P.StrandArc × Bool) :
    P.strandSide (q.1, !q.2) ≠ P.strandSide q := by
  obtain ⟨s, β⟩ := q
  cases β <;> simp only [strandSide] <;> split_ifs <;> simp_all

/-- An end of a strand lies above the side of the other end. -/
theorem strandPt_other_pos (q : P.StrandArc × Bool) :
    0 < P.strandPt σ q (P.strandSide (q.1, !q.2) + 2) :=
  sideAt_pos (hσ.strandParam_mem q).1 (hσ.strandParam_mem q).2 fun h =>
    strandSide_other_ne q (add_left_injective 2 h)

/-- **The chords of two strands in one triangle are disjoint.** -/
theorem disjoint_segment {s s' : P.StrandArc} (h1 : s.1 = s'.1) (h2 : s ≠ s') :
    Disjoint (segment ℝ (P.strandPt σ (s, false)) (P.strandPt σ (s, true)))
      (segment ℝ (P.strandPt σ (s', false)) (P.strandPt σ (s', true))) := by
  have key : ∀ s : P.StrandArc, ∀ v ∈ segment ℝ (P.strandPt σ (s, false)) (P.strandPt σ (s, true)),
      v 0 ≤ 1 - σ ⟨s.1.1, s.2.1⟩ ∧ ((s.1.2 : ℕ) < s.2.1 → v 0 = 1 - σ ⟨s.1.1, s.2.1⟩) := by
    rintro s v ⟨a, b, ha, hb, hab, rfl⟩
    have hz := hσ.mem_Ioo ⟨s.1.1, s.2.1⟩
    have e0 : P.strandPt σ (s, false) 0 = 1 - σ ⟨s.1.1, s.2.1⟩ := by
      simp [strandPt, strandSide, strandParam, sideAt]
    by_cases hlt : (s.1.2 : ℕ) < s.2.1
    · have e1 : P.strandPt σ (s, true) 0 = 1 - σ ⟨s.1.1, s.2.1⟩ := by
        simp [strandPt, strandSide, strandParam, hlt, sideAt]
      have hv : (a • P.strandPt σ (s, false) + b • P.strandPt σ (s, true)) 0 =
          1 - σ ⟨s.1.1, s.2.1⟩ := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, e1, ← add_mul, hab, one_mul]
      exact ⟨hv.le, fun _ => hv⟩
    · have e1 : P.strandPt σ (s, true) 0 = 0 := by
        simp [strandPt, strandSide, hlt, sideAt]
      refine ⟨?_, fun h => absurd h hlt⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, e1]
      nlinarith [hz.2]
  have main : ∀ s s' : P.StrandArc, s.1 = s'.1 → s ≠ s' → (s.1.2 : ℕ) < s.2.1 →
      Disjoint (segment ℝ (P.strandPt σ (s, false)) (P.strandPt σ (s, true)))
        (segment ℝ (P.strandPt σ (s', false)) (P.strandPt σ (s', true))) := by
    rintro ⟨y, i, hi⟩ ⟨y', i', hi'⟩ hy hne hlt
    obtain rfl : y = y' := hy
    have hii : (i : ℕ) ≠ i' := fun h => hne (strandArc_ext rfl h)
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨-, h4⟩ := key _ v hv
    obtain ⟨h5, h6⟩ := key _ v hv'
    have hv0 := h4 hlt
    by_cases hlt' : (y.2 : ℕ) < i'
    · have h7 := hσ.eq_of_eq (z := ⟨y.1, i⟩) (z' := ⟨y.1, i'⟩) rfl (by
        have := h6 hlt'
        simp only at this hv0
        linarith)
      exact hii (congrArg (fun z : P.End => (z.2 : ℕ)) h7)
    · have hlt2 : i' < i := by
        simp only at hlt
        exact Fin.lt_def.2 (by omega)
      have h8 := hσ.lt y.1 i' i hlt2
      simp only at h5 hv0
      linarith
  by_cases hlt : (s.1.2 : ℕ) < s.2.1
  · exact main s s' h1 h2 hlt
  by_cases hlt' : (s'.1.2 : ℕ) < s'.2.1
  · exact (main s' s h1.symm h2.symm hlt').symm
  · refine absurd (strandArc_ext h1 ?_) h2
    have h3 := s.2.2
    have h4 := s'.2.2
    have h5 : (s.1.2 : ℕ) = s'.1.2 := congrArg (fun y : P.Ear => (y.2 : ℕ)) h1
    omega

/-- **The radius of the chords of the strands.**  There is a radius which is at most half of the
height of every end above the side of the other end and such that the neighbourhoods of this
radius of two chords in one triangle are disjoint. -/
theorem exists_radius :
    ∃ r : ℝ, 0 < r ∧ (∀ q, r ≤ P.strandPt σ q (P.strandSide (q.1, !q.2) + 2) / 2) ∧
      ∀ s s' : P.StrandArc, s.1 = s'.1 → s ≠ s' →
        Disjoint
          (Metric.thickening r
            (segment ℝ (P.strandPt σ (s, false)) (P.strandPt σ (s, true))))
          (Metric.thickening r
            (segment ℝ (P.strandPt σ (s', false)) (P.strandPt σ (s', true)))) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_pos_forall_le
    (fun q => P.strandPt σ q (P.strandSide (q.1, !q.2) + 2) / 2)
    fun q => half_pos (hσ.strandPt_other_pos q)
  have hcomp : ∀ x y : Fin 3 → ℝ, IsCompact (segment ℝ x y) := fun x y => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have key : ∀ pp : P.StrandArc × P.StrandArc, ∃ δ : ℝ, 0 < δ ∧
      (pp.1.1 = pp.2.1 → pp.1 ≠ pp.2 → Disjoint
        (Metric.thickening δ
          (segment ℝ (P.strandPt σ (pp.1, false)) (P.strandPt σ (pp.1, true))))
        (Metric.thickening δ
          (segment ℝ (P.strandPt σ (pp.2, false)) (P.strandPt σ (pp.2, true))))) := by
    intro pp
    by_cases hpp : pp.1.1 = pp.2.1 ∧ pp.1 ≠ pp.2
    · obtain ⟨δ, hδ, hd⟩ := (hσ.disjoint_segment hpp.1 hpp.2).exists_thickenings
        (hcomp _ _) (hcomp _ _).isClosed
      exact ⟨δ, hδ, fun _ _ => hd⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hpp⟩
  choose g hg hgd using key
  obtain ⟨r₂, hr₂, h₂⟩ := exists_pos_forall_le g hg
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q => (min_le_left _ _).trans (h₁ q),
    fun s s' hf hne => ?_⟩
  have hle : min r₁ r₂ ≤ g (s, s') := (min_le_right _ _).trans (h₂ (s, s'))
  exact (hgd (s, s') hf hne).mono (Metric.thickening_mono hle _) (Metric.thickening_mono hle _)

/-- **The points of the crossings.**  The crossings have pairwise different points: the crossing
of an end of an arc is this end, and the crossing of an end of a strand is the point of this end
of its chord. -/
theorem exists_crossingPoint :
    ∃ pt : P.Crossing → IdealRealization P.side, Function.Injective pt ∧
      (∀ q, pt (Sum.inl (e q)) = P.incl (IdealTriangulation.arcEnd γ q 0)) ∧
      ∀ (s : P.StrandArc) (β : Bool), (P.triangulation hsurj).IsSidePoint (Sum.inr s.1)
        (P.strandSide (s, β)) (P.strandParam σ (s, β)) (pt (P.endCrossing e (Sum.inr s, β))) := by
  classical
  set lam := P.triangulation hsurj
  have hsurf : ∀ z : P.End, lam.IsSidePoint (Sum.inr ⟨z.1, 0⟩) 2 (1 - σ z)
      (P.incl (IdealTriangulation.arcEnd γ (e.symm z) 0)) := fun z =>
    (hσ.isSidePoint z).opposite (by simp) (P.earSide_zero_two z.1).symm
  have hthread : ∀ w : P.Thread, ∃ p, lam.IsSidePoint (Sum.inr (P.earOf w.1)) 0
      (σ ⟨w.1.1, w.2.1⟩) p ∧
      lam.IsSidePoint (Sum.inr (P.earNext w.1)) 2 (1 - σ ⟨w.1.1, w.2.1⟩) p := by
    intro w
    obtain ⟨h0, h1⟩ := hσ.mem_Ioo ⟨w.1.1, w.2.1⟩
    have hp := lam.isSidePoint_faceMap_sideAt (Sum.inr (P.earOf w.1)) 0 h0 h1
    exact ⟨_, hp, hp.opposite (by simp)
      ((P.earSide_earOf_zero w.1).trans (P.earSide_earNext_two w.1).symm)⟩
  have hmid : ∀ s : {s : Sym2 P.End // ∃ x, s = s(x, P.partner x)},
      ∃ p, ∀ x, P.pair x = s → lam.IsSidePoint (Sum.inr (P.earOf x)) 1 (1 / 2) p := by
    rintro ⟨s, x₀, rfl⟩
    have hp := lam.isSidePoint_faceMap_sideAt (Sum.inr (P.earOf x₀)) 1 (t := 1 / 2)
      (by norm_num) (by norm_num)
    refine ⟨lam.faceMap (Sum.inr (P.earOf x₀)) ⟨sideAt 1 (1 / 2),
      sideAt_mem _ (by norm_num) (by norm_num)⟩, fun x hx => ?_⟩
    rcases P.pair_eq_pair_iff.1 (hx.trans (rfl : _ = P.pair x₀)).symm with rfl | rfl
    · exact hp
    · have h' := hp.opposite (f' := Sum.inr (P.earOf (P.partner x₀))) (l := 1) (fun h => ?_)
        (by simp [lam, IdealTriangulation.ofSide, P.pair_partner])
      · have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rwa [e2] at h'
      · have h1 : P.earOf x₀ = P.earOf (P.partner x₀) := Sum.inr.inj (congrArg Prod.fst h)
        exact P.partner_ne x₀ (end_ext (congrArg Sigma.fst h1).symm
          (congrArg (fun y : P.Ear => (y.2 : ℕ)) h1).symm)
  choose pt₂ hpt₂ hpt₂' using hthread
  choose pt₃ hpt₃ using hmid
  set pt : P.Crossing → IdealRealization P.side := Sum.elim
    (fun z => P.incl (IdealTriangulation.arcEnd γ (e.symm z) 0)) (Sum.elim pt₂ pt₃) with hpt
  refine ⟨pt, ?_, fun q => by simp [pt], ?_⟩
  · -- different crossings have different labels or different parameters
    set lab : P.Crossing → P.Label := Sum.elim (fun z => Label.old (side₀ z.1.1.1 z.1.1.2))
      (Sum.elim (fun w => Label.spine w.1) fun s => Label.final s) with hlab
    have hedge : ∀ x, pt x ∈ lam.edgeSet (lab x) := by
      rintro (z | w | s)
      · exact (hσ.isSidePoint z).mem_edgeSet
      · have h1 := (hpt₂ w).mem_edgeSet
        rwa [show lam.side (Sum.inr (P.earOf w.1)) 0 = Label.spine w.1 from
          P.earSide_earOf_zero w.1] at h1
      · obtain ⟨s, x₀, rfl⟩ := s
        have h1 := (hpt₃ _ x₀ rfl).mem_edgeSet
        rwa [show lam.side (Sum.inr (P.earOf x₀)) 1 = Label.final (P.pair x₀) from
          P.earSide_earOf_one x₀] at h1
    intro x x' hxx
    have hl : lab x = lab x' := by
      by_contra hne
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) (hedge x) (hxx ▸ hedge x')
    rcases x with z | w | s <;> rcases x' with z' | w' | s' <;>
      simp only [lab, Sum.elim_inl, Sum.elim_inr, Label.old.injEq, Label.spine.injEq,
        Label.final.injEq, reduceCtorEq] at hl
    · have hb : z.1 = z'.1 := Subtype.ext (z'.1.2 z.1.1 hl)
      obtain ⟨b, i⟩ := z
      obtain ⟨b', i'⟩ := z'
      obtain rfl : b = b' := hb
      have h1 := hσ.isSidePoint ⟨b, i⟩
      have h2 := hσ.isSidePoint ⟨b, i'⟩
      simp only [pt, Sum.elim_inl] at hxx
      rw [hxx] at h1
      exact congrArg Sum.inl (hσ.eq_of_eq rfl (h1.param_eq h2))
    · obtain ⟨⟨b, j⟩, i, hi⟩ := w
      obtain ⟨x', i', hi'⟩ := w'
      obtain rfl : (⟨b, j⟩ : P.End) = x' := hl
      have h1 := hpt₂ ⟨⟨b, j⟩, i, hi⟩
      simp only [pt, Sum.elim_inr, Sum.elim_inl] at hxx
      rw [hxx] at h1
      have h3 := hσ.eq_of_eq (z := ⟨b, i⟩) (z' := ⟨b, i'⟩) rfl (h1.param_eq (hpt₂ ⟨⟨b, j⟩, i',
          hi'⟩))
      obtain rfl : i = i' := Fin.ext (congrArg (fun z : P.End => (z.2 : ℕ)) h3)
      rfl
    · rw [hl]
  · rintro ⟨⟨b, j⟩, i, hi⟩ β
    cases β
    · change lam.IsSidePoint _ 2 (1 - σ ⟨b, i⟩) (pt (P.baseCrossing ⟨b, j⟩ i))
      unfold baseCrossing
      split_ifs with hj
      · obtain ⟨hj0, -⟩ := hj
        simp only at hj0
        have hjn := j.2
        set x : P.End := ⟨b, ⟨(j : ℕ) - 1, by have := i.2; simp only at hi; omega⟩⟩
        have h1 := hpt₂' ⟨x, ⟨i, Fin.lt_def.2 (by simp only [x] at hi ⊢; omega)⟩⟩
        have e1 : P.earNext x = ⟨b, j⟩ := ear_ext rfl (by simp [x]; omega)
        rw [e1] at h1
        exact h1
      · obtain rfl : j = 0 := Fin.ext (by
          simp only at hi hj
          simp only [Fin.val_zero]
          omega)
        exact hsurf ⟨b, i⟩
    · change lam.IsSidePoint _ (P.strandSide (⟨⟨b, j⟩, i, hi⟩, true))
        (P.strandParam σ (⟨⟨b, j⟩, i, hi⟩, true)) (pt (P.exitCrossing ⟨b, j⟩ i hi))
      by_cases hji : (j : ℕ) < i
      · simp only [exitCrossing, strandSide, strandParam, hji, dite_true, if_true]
        exact hpt₂ ⟨⟨b, ⟨j, lt_trans hji i.2⟩⟩, ⟨i, Fin.lt_def.2 hji⟩⟩
      · simp only [exitCrossing, strandSide, strandParam, hji, dite_false, if_true, if_false]
        exact hpt₃ _ ⟨b, ⟨j, lt_of_le_of_lt hi i.2⟩⟩ rfl

end IsEndParam

end Surface.ClosurePattern
