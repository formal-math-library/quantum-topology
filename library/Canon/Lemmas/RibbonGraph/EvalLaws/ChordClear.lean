/-
The diagram of a cut, cut along the restricted tails, near the square of the cut.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutReparam
import Canon.Lemmas.RibbonGraph.EvalLaws.CutRetract
import Canon.Lemmas.RibbonGraph.TailIndep.CutLoose

/-!
# The cut diagram near the square of a cut

Let `x` be a cut of a ribbon diagram `D` without annuli, `τ` a clear system of tails of the
diagram `x.diagram` with the mark, whose bands do not meet the squares below their bases, and
`E` the diagram `x.reparam.diagram` cut along the restricted tails `x.tails τ` with a small
splicing width. This file locates the points of `E` near the square of the cut: they are points
of the ribbon of the cut, at the parameters `RibbonGraphB.Diagram.Cut.cutArcParam` of that
ribbon in `D`.

## Main definitions

* `RibbonGraphB.Diagram.Cut.cutArcParam`: the parameter of the ribbon of the cut in `D` at a
  parameter of that ribbon in the cut diagram.

## Main statements

* `RibbonGraphB.Diagram.Cut.strand_cut_of_mem`: between its ends the ribbon of the cut in the
  cut diagram is the ribbon of `D`.
* `RibbonGraphB.Diagram.Cut.exists_forall_strand_cut_mem_square`: the cut diagram meets the
  square of the cut in the arc only.
* `RibbonGraphB.Diagram.Cut.exists_forall_strand_cut_near`: the cut diagram passes near a point
  of the arc only by the ribbon of the cut, near that point.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- For rates between `0` and `1` the change of parameter carries exactly the parameters of
`[0, 1]` into `[0, 1]`. -/
theorem rescaleParam_mem_Icc_iff {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    {u : ℝ} : rescaleParam a b u ∈ Icc (0 : ℝ) 1 ↔ u ∈ Icc (0 : ℝ) 1 := by
  have hm := strictMono_rescaleParam ha ha1 hb hb1
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => (bijOn_rescaleParam ha ha1 hb hb1).mapsTo h⟩
  · by_contra hneg
    have h0 := hm (not_le.1 hneg)
    rw [rescaleParam_zero] at h0
    exact absurd h.1 (not_le.2 h0)
  · by_contra hneg
    have h1 := hm (not_le.1 hneg)
    rw [rescaleParam_one] at h1
    exact absurd h.2 (not_le.2 h1)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-- The parameter of the ribbon of the cut at the parameter `s` of that ribbon in the diagram
`x.reparam.diagram` cut along the tails `x.tails τ`. -/
def cutArcParam (τ : x.diagram.TailSystem) (s : ℝ) : ℝ :=
  rescaleParam (x.rateAt (x.r, false)) (x.rateAt (x.r, true)) ((x.tails τ).cutParam x.r s)

variable (τ : x.diagram.TailSystem)

/-- On the ribbon of the cut, between its ends, the cut diagram is the diagram. -/
theorem strand_cut_of_mem {δ : ℝ} (hδ : 0 < δ) {A' : Boundary C} {E : Diagram A' B}
    (hE : E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
      ((x.tails τ).cutFraming δ)) {s : ℝ} (hs : x.cutArcParam τ s ∈ Icc (0 : ℝ) 1) :
    E.strand (hE.ribbon x.r) s = D.strand x.r (x.cutArcParam τ s) ∧
      E.framing (hE.ribbon x.r) s = D.framing x.r (x.cutArcParam τ s) := by
  have hu : (x.tails τ).cutParam x.r s ∈ Icc (0 : ℝ) 1 :=
    (rescaleParam_mem_Icc_iff (x.rateAt_pos _) (x.rateAt_le_one _) (x.rateAt_pos _)
      (x.rateAt_le_one _)).1 hs
  exact ⟨(congrFun (hE.strand_ribbon x.r) s).trans
      ((x.tails τ).cutPath_eq_strand hδ x.r (by linarith [hu.1]) (by linarith [hu.2])),
    (congrFun (hE.framing_ribbon x.r) s).trans
      ((x.tails τ).cutFramePath_eq_framing hδ x.r (by linarith [hu.1]) (by linarith [hu.2]))⟩

/-- The square of a cut is closed in space. -/
theorem isClosed_image_square : IsClosed (x.square '' unitSquare) :=
  ((isCompact_Icc.prod isCompact_Icc).image x.square_contDiff.continuous).isClosed

/-- The points at which the legs of the diagram are attached do not lie on the square of a
cut. -/
theorem legPath_reparam_zero_notMem (ℓ : D.graph.Leg) :
    x.reparam.diagram.legPath ℓ 0 ∉ x.square '' unitSquare := by
  rintro ⟨q, hq, h⟩
  rw [x.legPath_reparam ℓ (by norm_num), mul_zero, D.legPath_zero, D.strand_legEnd] at h
  exact x.square_ne_plaque q hq _ _ (D.legBase_mem_unitSquare ℓ) h

/-- A point of a ribbon of the cut diagram is a point of the ribbon of the diagram, at the
changed parameter, or a point after the time `0` of the spliced curve of a leg. -/
theorem cutStrand_tails_cases {δ : ℝ} (hδ : 0 < δ) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (rescaleParam (x.rateAt (r, false)) (x.rateAt (r, true)) ((x.tails τ).cutParam r s) ∈
        Icc (0 : ℝ) 1 ∧
      (x.tails τ).cutStrand δ r s = D.strand r
        (rescaleParam (x.rateAt (r, false)) (x.rateAt (r, true)) ((x.tails τ).cutParam r s))) ∨
    ∃ ℓ : D.graph.Leg, ∃ t ∈ Ioc 0 ((x.tails τ).lead ℓ),
      (x.tails τ).cutStrand δ r s = (x.tails τ).splice δ ℓ t := by
  rcases (x.tails τ).cutPath_cases r ((x.tails τ).cutParam_mem r hs) with hu | ⟨ℓ, hℓ, t, ht, hut⟩
  · exact Or.inl ⟨(bijOn_rescaleParam (x.rateAt_pos _) (x.rateAt_le_one _) (x.rateAt_pos _)
      (x.rateAt_le_one _)).mapsTo hu,
      (x.tails τ).cutPath_eq_strand hδ r (by linarith [hu.1]) (by linarith [hu.2])⟩
  · refine Or.inr ⟨ℓ, t, ht, ?_⟩
    subst hℓ
    show (x.tails τ).cutPath δ _ ((x.tails τ).cutParam _ s) = _
    rw [hut, (x.tails τ).cutPath_eq_splice hδ ℓ (by linarith [ht.1])]

variable {τ}

/-- The continuations of the legs of the diagram along clear tails of the diagram with the
mark, whose bands do not meet the squares below their bases, do not meet the square of the
cut. -/
theorem cont_tails_notMem_square (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ x.diagram.plaque c₂ '' unitSquare)
    (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 ((x.tails τ).lead ℓ)) :
    (x.tails τ).cont ℓ t ∉ x.square '' unitSquare := by
  rintro ⟨q, hq, hqe⟩
  rw [← x.cont_legOld_eq τ ℓ] at hqe
  have hne : (x.legOld ℓ).coupon ≠ x.coupon := by
    rw [x.legOld_coupon]
    exact x.old_ne_coupon _
  have hlead : t ∈ Icc 0 (τ.lead (x.legOld ℓ)) := by
    rw [x.lead_legOld_eq τ ℓ]
    exact ht
  refine hτ.cont_notMem_image hoff (c := x.coupon) (R := unitSquare) subset_union_left hne hlead
    ⟨q, hq, ?_⟩
  rw [(τ x.coupon).chart_eq_plaque hq, x.plaque_coupon]
  exact hqe

variable (τ)

/-- **The cut diagram meets the square of the mark in the arc only**, for small widths. -/
theorem exists_forall_strand_cut_mem_square (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ x.diagram.plaque c₂ '' unitSquare) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' : Boundary C} (E : Diagram A' B)
      (hE : E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
        ((x.tails τ).cutFraming δ)) (r : Fin x.reparam.diagram.graph.cut.ribbons),
      ∀ s ∈ Icc (0 : ℝ) 1, E.strand (hE.ribbon r) s ∈ x.square '' unitSquare →
        r = x.r ∧ x.cutArcParam τ s ∈ Icc x.lo x.hi := by
  obtain ⟨δ₂, hδ₂, hsp⟩ := (x.tails τ).exists_forall_splice_notMem x.isClosed_image_square
    x.legPath_reparam_zero_notMem
  refine ⟨δ₂, hδ₂, fun δ hδ A' E hE r s hs hmem => ?_⟩
  rw [hE.strand_ribbon] at hmem
  rcases x.cutStrand_tails_cases τ hδ.1 r hs with ⟨hu, hstr⟩ | ⟨ℓ, t, ht, hstr⟩
  · rw [hstr] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    obtain ⟨hr, hmem'⟩ := x.meets q hq r _ hu hqe.symm
    subst hr
    exact ⟨rfl, hmem'⟩
  · rw [hstr] at hmem
    rcases le_or_gt t (2 * δ) with h2 | h2
    · exact absurd hmem (hsp δ hδ ℓ t ⟨ht.1.le, h2⟩)
    · rw [(x.tails τ).splice_of_ge hδ.1 ℓ h2.le] at hmem
      exact absurd hmem (x.cont_tails_notMem_square hτ hoff ℓ ⟨ht.1.le, ht.2⟩)

/-- **The cut diagram passes near a point of the arc only by the ribbon of the cut, near that
point**, for small widths. -/
theorem exists_forall_strand_cut_near (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ x.diagram.plaque c₂ '' unitSquare)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc x.lo x.hi) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' : Boundary C} (E : Diagram A' B)
      (hE : E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
        ((x.tails τ).cutFraming δ)) (r : Fin x.reparam.diagram.graph.cut.ribbons),
      ∀ s ∈ Icc (0 : ℝ) 1, dist (E.strand (hE.ribbon r) s) (D.strand x.r t₀) < ε →
        r = x.r ∧ |x.cutArcParam τ s - t₀| ≤ η := by
  have ht01 : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨(x.lo_pos.trans_le ht₀.1).le, (ht₀.2.trans_lt x.hi_lt_one).le⟩
  have hP : D.strand x.r t₀ ∈ x.square '' unitSquare := x.arc_subset t₀ ht₀
  -- the ribbons of the diagram away from the point
  have hS : ∀ r : Fin D.graph.ribbons, IsCompact {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧
      (r ≠ x.r ∨ η ≤ |u - t₀|)} := by
    intro r
    have hcl : IsClosed {u : ℝ | r ≠ x.r ∨ η ≤ |u - t₀|} := by
      by_cases hr : r = x.r
      · have : {u : ℝ | r ≠ x.r ∨ η ≤ |u - t₀|} = {u : ℝ | η ≤ |u - t₀|} := by
          ext u
          simp [hr]
        rw [this]
        exact isClosed_le continuous_const (by fun_prop)
      · have : {u : ℝ | r ≠ x.r ∨ η ≤ |u - t₀|} = univ := by
          ext u
          simp [hr]
        rw [this]
        exact isClosed_univ
    exact isCompact_Icc.inter_right hcl
  have hK₁ : IsCompact (⋃ r, D.strand r '' {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧
      (r ≠ x.r ∨ η ≤ |u - t₀|)}) :=
    isCompact_iUnion fun r => (hS r).image (D.strand_contDiff r).continuous
  have hp₁ : D.strand x.r t₀ ∉ ⋃ r, D.strand r '' {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧
      (r ≠ x.r ∨ η ≤ |u - t₀|)} := by
    intro h
    obtain ⟨r, u, ⟨hu, hbad⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨rfl, h2⟩ := D.strand_injective r _ u _ hu ht01 he
    rcases h2 with rfl | ⟨-, h1⟩
    · rcases hbad with hbad | hbad
      · exact hbad rfl
      · rw [sub_self, abs_zero] at hbad
        linarith
    · have hlt : |u - t₀| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hu.1, hu.2, x.lo_pos, x.hi_lt_one, ht₀.1, ht₀.2]
      linarith
  obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.1 hK₁.isClosed.isOpen_compl _ hp₁
  -- the continuations of the legs
  have hK₂ : IsCompact (⋃ ℓ : D.graph.Leg,
      (x.tails τ).cont ℓ '' Icc 0 ((x.tails τ).lead ℓ)) :=
    isCompact_iUnion fun ℓ => isCompact_Icc.image ((x.tails τ).contDiff_cont ℓ).continuous
  have hp₂ : D.strand x.r t₀ ∉ ⋃ ℓ : D.graph.Leg,
      (x.tails τ).cont ℓ '' Icc 0 ((x.tails τ).lead ℓ) := by
    intro h
    obtain ⟨ℓ, t, ht, he⟩ := mem_iUnion.1 h
    exact x.cont_tails_notMem_square hτ hoff ℓ ht (he ▸ hP)
  obtain ⟨ε₂, hε₂, hsub₂⟩ := Metric.isOpen_iff.1 hK₂.isClosed.isOpen_compl _ hp₂
  -- the junctions
  have hJ : IsClosed (range fun ℓ : D.graph.Leg => x.reparam.diagram.legPath ℓ 0) :=
    (finite_range _).isClosed
  have hp₃ : D.strand x.r t₀ ∉ range fun ℓ : D.graph.Leg => x.reparam.diagram.legPath ℓ 0 := by
    rintro ⟨ℓ, he⟩
    have he' : x.reparam.diagram.legPath ℓ 0 = D.strand x.r t₀ := he
    exact x.legPath_reparam_zero_notMem ℓ (he' ▸ hP)
  obtain ⟨ε₃, hε₃, hsub₃⟩ := Metric.isOpen_iff.1 hJ.isOpen_compl _ hp₃
  obtain ⟨δ₂, hδ₂, hsp⟩ := (x.tails τ).exists_forall_splice_notMem
    (T := Metric.closedBall (D.strand x.r t₀) (ε₃ / 2)) Metric.isClosed_closedBall
    (fun ℓ hℓ => hsub₃ (Metric.closedBall_subset_ball (half_lt_self hε₃) hℓ) ⟨ℓ, rfl⟩)
  refine ⟨min ε₁ (min ε₂ (ε₃ / 2)), lt_min hε₁ (lt_min hε₂ (half_pos hε₃)), δ₂, hδ₂,
    fun δ hδ A' E hE r s hs hdist => ?_⟩
  rw [hE.strand_ribbon] at hdist
  rcases x.cutStrand_tails_cases τ hδ.1 r hs with ⟨hu, hstr⟩ | ⟨ℓ, t, ht, hstr⟩
  · rw [hstr] at hdist
    by_contra hcon
    refine hsub₁ (Metric.mem_ball.2 (lt_of_lt_of_le hdist (min_le_left _ _)))
      (mem_iUnion.2 ⟨r, _, ⟨hu, ?_⟩, rfl⟩)
    by_cases hr : r = x.r
    · subst hr
      exact Or.inr (le_of_lt (not_le.1 fun hle => hcon ⟨rfl, hle⟩))
    · exact Or.inl hr
  · rw [hstr] at hdist
    exfalso
    rcases le_or_gt t (2 * δ) with h2 | h2
    · exact hsp δ hδ ℓ t ⟨ht.1.le, h2⟩ (Metric.mem_closedBall.2
        (le_of_lt (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))))
    · rw [(x.tails τ).splice_of_ge hδ.1 ℓ h2.le] at hdist
      exact hsub₂ (Metric.mem_ball.2
        (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))))
        (mem_iUnion.2 ⟨ℓ, t, ⟨ht.1.le, ht.2⟩, rfl⟩)

end Cut

end Diagram

end RibbonGraphB

end
