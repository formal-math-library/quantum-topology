/-
Ribbon diagrams without coupons whose ribbons rise in the plane of the centres have the class of
vertical strands.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.Tangle.Ribbon.SlabClass

/-!
# Monotone diagrams in the plane of the centres

A ribbon diagram is *monotone in the plane of the centres* (`RibbonGraphB.Diagram.IsMonotone`)
when every ribbon lies in the plane `x = 1 / 2`, the height has no critical point on it, and its
framing vectors point to the side of the viewer. Such a diagram without coupons between centred
boundaries has no annulus, its tangle lies in the plane of projection of tangles and has neither
crossings nor critical points, and its framing is joined to the blackboard framing by a segment
of nowhere tangent fields. So its tangles are fixed-end isotopic to tangles with the blackboard
framing that read as the empty word, and its class is the class of vertical strands.

* `RibbonGraphB.Diagram.IsMonotone.exists_isBlackboard`: the normal form of the tangles.
* `RibbonGraphB.Diagram.IsMonotone.isClassOf_strands`: the class of vertical strands is the
  class of the tangles.
* `RibbonGraphB.Diagram.IsMonotone.signs_eq`: the bottom and the top have the same word of
  directions.
* `RibbonGraphB.Diagram.IsMonotone.tangleClass_heq`: the class of the tangles of the diagram is
  the class of vertical strands.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- `D.IsMonotone`: the ribbon diagram `D` is monotone in the plane of the centres. Every ribbon
lies in the plane `x = 1 / 2`, its framing vectors have a positive first coordinate, so they
point to the side of the viewer, and the height has no critical point on it. -/
def IsMonotone (D : Diagram A B) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (D.strand r s).1 = 1 / 2 ∧ 0 < (D.framing r s).1 ∧ (deriv (D.strand r) s).2.2 ≠ 0

namespace IsMonotone

variable {D : Diagram A B}

/-- The velocity of a ribbon of a monotone diagram is parallel to the plane `x = 1 / 2`. -/
theorem deriv_strand_fst (hD : D.IsMonotone) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (deriv (D.strand r) s).1 = 0 := by
  have hd : DifferentiableAt ℝ (D.strand r) s := (D.strand_contDiff r).differentiable (by simp) s
  have h1 : HasDerivWithinAt (fun s => (D.strand r s).1) (deriv (D.strand r) s).1 (Icc 0 1) s :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      hd.hasDerivAt).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s => (D.strand r s).1) 0 (Icc 0 1) s :=
    (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 / 2 : ℝ)).congr (fun x hx => (hD r x hx).1)
      (hD r s hs).1
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1 h2

/-- A monotone diagram has no annulus: the height would have a critical point on it. -/
theorem annular_eq_false (hD : D.IsMonotone) (r : Fin D.graph.ribbons) :
    D.graph.annular r = false := by
  by_contra h
  have hr : D.graph.annular r = true := by simpa using h
  have hd : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  have hc : ContinuousOn (fun s => (D.strand r s).2.2) (Icc 0 1) :=
    (continuous_snd.comp (continuous_snd.comp hd.continuous)).continuousOn
  have he : (D.strand r 0).2.2 = (D.strand r 1).2.2 := by
    have := D.strand_add_intCast hr 0 1
    simp only [Int.cast_one, zero_add] at this
    rw [this]
  obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_zero zero_lt_one hc he
  exact (hD r c (Ioo_subset_Icc_self hc1)).2.2 ((TangleB.Curve.deriv_snd_snd (hd c)).trans hc2)

/-- A run ribbon of a monotone diagram lies in the plane of projection of tangles. -/
theorem course_snd_fst (hD : D.IsMonotone) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (D.course r t).2.1 = 0 := by
  show 1 / 2 - (D.strand r (dirParam (!D.graph.dir r) t)).1 = 0
  rw [(hD r _ (dirParam_mem_Icc ht)).1, sub_self]

/-- The height has no critical point on a run ribbon of a monotone diagram. -/
theorem deriv_course_snd_snd (hD : D.IsMonotone) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (deriv (D.course r) t).2.2 ≠ 0 := by
  rw [deriv_course]
  show outward (!D.graph.dir r) * (deriv (D.strand r) (dirParam (!D.graph.dir r) t)).2.2 ≠ 0
  exact mul_ne_zero (outward_ne_zero _) (hD r _ (dirParam_mem_Icc ht)).2.2

/-- The velocity of a run ribbon of a monotone diagram is parallel to the plane of projection
of tangles. -/
theorem deriv_course_snd_fst (hD : D.IsMonotone) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (deriv (D.course r) t).2.1 = 0 := by
  rw [deriv_course]
  show outward (!D.graph.dir r) * -(deriv (D.strand r) (dirParam (!D.graph.dir r) t)).1 = 0
  rw [hD.deriv_strand_fst r (dirParam_mem_Icc ht), neg_zero, mul_zero]

/-- The rotated framing vectors of a monotone diagram point to the side of the blackboard
vector. -/
theorem courseFrame_snd_fst (hD : D.IsMonotone) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (D.courseFrame r t).2.1 < 0 := by
  show -(D.framing r (dirParam (!D.graph.dir r) t)).1 < 0
  exact neg_lt_zero.2 (hD r _ (dirParam_mem_Icc ht)).2.1

variable (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) {n c : ℕ}
  (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
  (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true})

include ec in
/-- A tangle of a monotone diagram has no closed curve. -/
theorem isEmpty_circles (hD : D.IsMonotone) : IsEmpty (Fin c) :=
  ⟨fun j => absurd (ec j).2 (by simp [hD.annular_eq_false])⟩

/-- **The normal form of the tangles of a monotone diagram.** A tangle of a monotone diagram
without coupons between centred boundaries is fixed-end isotopic to the same tangle with the
blackboard framing, and this tangle reads as the empty word: it has neither crossings nor
critical points of the height. -/
theorem exists_isBlackboard (hD : D.IsMonotone) :
    ∃ T : FramedTangleB n c, T.toTangleB = (D.tangleVia h0 hA hB ea ec).toTangleB ∧
      (D.tangleVia h0 hA hB ea ec).FixedEndIsotopic T ∧ T.IsBlackboard ∧
      T.toTangleB.IsMorseWord [] := by
  have hc := hD.isEmpty_circles ec
  obtain ⟨S, hS⟩ : ∃ S : FramedTangleB n c, S = D.tangleVia h0 hA hB ea ec := ⟨_, rfl⟩
  have harc : ∀ i t, S.arc i t = D.course (ea i).1 t := fun i t => by rw [hS]; rfl
  have hfr : ∀ i t, S.arcFrame i t = D.courseFrame (ea i).1 t := fun i t => by rw [hS]; rfl
  have harc' : ∀ i, S.arc i = D.course (ea i).1 := fun i => funext (harc i)
  refine ⟨FramedTangleB.blackboard S.toTangleB
    (fun i t ht => Or.inr (by rw [harc']; exact hD.deriv_course_snd_snd _ ht))
    (fun j => hc.elim j), ?_, ?_, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  · rw [← hS]
    rfl
  · rw [← hS]
    refine FramedTangleB.fixedEndIsotopic_of_segment rfl (fun i t ht s hs r e => ?_)
      (fun j => hc.elim j)
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    simp only [FramedTangleB.blackboard_arcFrame, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
      Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, smul_eq_mul] at e1
    rw [harc', hD.deriv_course_snd_fst _ ht, hfr, mul_zero] at e1
    have h1 := hD.courseFrame_snd_fst (ea i).1 ht
    have h2 : (1 - s) * (D.courseFrame (ea i).1 t).2.1 = s := by linarith
    have h3 : (1 - s) * (D.courseFrame (ea i).1 t).2.1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) h1.le
    have h4 : s = 0 := le_antisymm (h2 ▸ h3) hs.1
    rw [h4, sub_zero, one_mul] at h2
    exact h1.ne h2
  · have key : ∀ j ∈ S.toTangleB.jets, j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 := by
      rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
      · refine ⟨?_, ?_⟩
        · show (deriv (S.arc i) t).2.2 ≠ 0
          rw [harc']
          exact hD.deriv_course_snd_snd _ ht
        · show (S.arc i t).2.1 = 0
          rw [harc]
          exact hD.course_snd_fst _ ht
      · exact hc.elim k
    exact S.toTangleB.isMorseWord_nil_of_alone fun j hj => ⟨(key j hj).1, fun j' hj' hp =>
      TangleB.eq_of_proj_eq_of_depth_eq hp ((key j' hj').2.trans (key j hj).2.symm)⟩

/-- **The class of the tangles of a monotone diagram.** The class of vertical strands on the
word of directions of the bottom is the class of every tangle of a monotone diagram without
coupons between centred boundaries. -/
theorem isClassOf_strands (hD : D.IsMonotone) :
    (TangleB.FramedHom.strands A.signs).IsClassOf (D.tangleVia h0 hA hB ea ec) := by
  obtain ⟨T, hT, hiso, hbb, hW⟩ := hD.exists_isBlackboard h0 hA hB ea ec
  have hbot : T.botWord = A.signs := by
    have h1 : T.botWord = (D.tangleVia h0 hA hB ea ec).botWord :=
      congrArg TangleB.botWord hT
    exact h1.trans (D.hasEnds_tangleVia h0 hA hB ea ec).1
  have hcl := TangleB.FramedHom.isClassOf_strands_of_isMorseWord_nil hbb hW
  rw [hbot] at hcl
  exact hcl.of_freeEndIsotopic hiso.symm.isotopic.freeEndIsotopic

include h0 hA hB in
/-- The bottom and the top of a monotone diagram without coupons between centred boundaries
have the same word of directions. -/
theorem signs_eq (hD : D.IsMonotone) : A.signs = B.signs := by
  obtain ⟨h, -⟩ := hD.isClassOf_strands h0 hA hB D.graph.arcEquiv D.graph.circleEquiv
  exact h.2.symm.trans (D.hasEnds_tangleVia h0 hA hB _ _).2

/-- **A monotone diagram is an identity.** The class of the tangles of a monotone diagram
without coupons between centred boundaries is the class of vertical strands on the word of
directions of its bottom, which is the word of directions of its top. -/
theorem tangleClass_heq (hD : D.IsMonotone) :
    HEq (D.tangleClass h0 hA hB) (TangleB.FramedHom.strands A.signs) := by
  have hs := hD.signs_eq h0 hA hB
  have hcl := hD.isClassOf_strands h0 hA hB D.graph.arcEquiv D.graph.circleEquiv
  have hcl' : (D.tangleClass h0 hA hB).IsClassOf (D.tangle h0 hA hB) :=
    (D.isTangle_tangle h0 hA hB).isClassOf h0 hA hB
  revert hcl'
  generalize D.tangleClass h0 hA hB = f
  revert f
  rw [← hs]
  intro f hf
  exact heq_of_eq (hf.eq hcl)

end IsMonotone

end Diagram

end RibbonGraphB

end
