/-
The ribbon diagrams that draw a ribbon tangle.
-/
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonTangleFunctor.Family
import Canon.Lemmas.RibbonTangleFunctor.NormalField

/-!
# Pictures of ribbon tangles

A ribbon diagram is a picture of a ribbon tangle when its figure is that of the edges of the tangle
in a chart of the slab, framed by a normal field of the tangle.  Every ribbon tangle has pictures,
and two pictures of one tangle can be deformed into each other.

## Main definitions

* `RibbonTangle.slabFigure`: the figure in the cube of an edge figure.
* `RibbonTangle.IsPicture`: a ribbon diagram is a picture of a ribbon tangle.

## Main results

* `RibbonTangle.exists_isPicture`: pictures exist.
* `RibbonTangle.IsPicture.isDeformableTo`: pictures of one tangle are deformable.
-/

open Set Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

section Figure

variable {V : Type u}

/-- The figure in the cube of an edge figure `E` in the slab, in the chart `u` and with the framing
vectors `N`: the ribbons are run against the directions of the edges. -/
def slabFigure (u : ℝ × ℝ → ℝ) (N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (E : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) :=
  {z | ∃ q ∈ E, ∃ b > (0 : ℝ), ∃ r : ℝ, z = (slabMap u q.1, -fderiv ℝ (slabMap u) q.1 q.2.1,
    fderiv ℝ (slabMap u) q.1 (b • N q.1 + r • q.2.1), q.2.2.2)}

variable (T : RibbonTangle V)

/-- Vectors with a third one that is not coplanar with them are independent. -/
theorem linearIndependent_of_det3 {a w v : ℝ × ℝ × ℝ} (h : det3 a w v ≠ 0) :
    LinearIndependent ℝ ![a, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : t * det3 a w v = 0 := by
    have h2 : det3 a w (s • a + t • v) = t * det3 a w v := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
      ring
    rw [← h2, hst]
    simp [det3]
  obtain rfl : t = 0 := (mul_eq_zero.1 h1).resolve_right h
  refine ⟨?_, rfl⟩
  have h3 : s * det3 a w v = 0 := by
    have h4 : det3 (s • a) w v = s * det3 a w v := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [← h4, show s • a = 0 by simpa using hst]
    exact det3_zero_left _ _
  exact (mul_eq_zero.1 h3).resolve_right h

variable {T} {N N' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The edges of a ribbon tangle with a normal field are framed strands. -/
theorem IsNormalField.isFramedStrands (hN : T.IsNormalField N) :
    T.IsFramedStrands T.edge fun c t => N (T.edge c t) where
  contDiff_curve := T.contDiff_edge
  contDiff_normal c := hN.contDiff.comp (T.contDiff_edge c)
  periodic j := ⟨T.periodic_edge j, fun t => by simp only [T.periodic_edge j t]⟩
  independent c t ht := linearIndependent_of_det3 (isNormalField_det_neg_iff.1 hN.det_neg c t ht).ne
  injective _ _ _ ht _ ht' := T.edge_injective ht ht'
  height _ _ := T.edge_height
  ends b e := by
    have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    obtain ⟨ε, hε, h, -⟩ := T.exists_edge_end
    obtain ⟨δ, hδ, h'⟩ := hN.levels
    refine ⟨by rw [(h b e _ he (by simpa)).1]; simp, ?_⟩
    have h1 : ∀ᶠ t in 𝓝 (level e), |t - level e| < min ε δ :=
      (by fun_prop : Continuous fun t => |t - level e|).continuousAt.eventually
        (gt_mem_nhds (by simp [hε, hδ]))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with t h2 ht
    have h3 := (h b e t ht (h2.trans_le (min_le_left _ _))).1
    refine ⟨by rw [h3], by rw [h3], h' _ ?_⟩
    have h4 := abs_lt.1 (h2.trans_le (min_le_right _ _))
    rw [h3]
    cases hT : T.endTop b e
    · refine Or.inl ?_
      cases T.endUp b e <;> simp [level, outward] at h4 ⊢ <;> linarith [h4.1, h4.2]
    · refine Or.inr ?_
      cases T.endUp b e <;> simp [level, outward] at h4 ⊢ <;> linarith [h4.1, h4.2]

/-- Normal fields form a convex set. -/
theorem IsNormalField.convex (hN : T.IsNormalField N) (hN' : T.IsNormalField N') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : T.IsNormalField fun p => (1 - s) • N p + s • N' p where
  contDiff := (hN.contDiff.const_smul (1 - s)).add (hN'.contDiff.const_smul s)
  det_neg z hz := by
    have h1 := hN.det_neg z hz
    have h2 := hN'.det_neg z hz
    rw [det3_add_right, det3_smul_right, det3_smul_right]
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using h1
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (neg_nonneg.2 h1.le), mul_pos h (neg_pos.2 h2)]
  levels := by
    obtain ⟨ε, hε, h⟩ := hN.levels
    obtain ⟨ε', hε', h'⟩ := hN'.levels
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    have h1 := min_le_left ε ε'
    have h2 := min_le_right ε ε'
    rw [h p (by rcases hp with hp | hp; exacts [Or.inl (by linarith), Or.inr (by linarith)]),
      h' p (by rcases hp with hp | hp; exacts [Or.inl (by linarith), Or.inr (by linarith)]),
      ← add_smul]
    simp

end Figure

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  (T : RibbonTangle V) {A B : Boundary V}

/-- The ribbon diagram `D` is a picture of the ribbon tangle `T`: in some chart of the slab and with
the framing of some normal field, the edges of `T` have the figure of `D`. -/
def IsPicture (D : Diagram A B) : Prop :=
  ∃ u N, IsChart T.source T.target A B u ∧ T.IsNormalField N ∧
    D.figure = (slabFigure u N T.edgeFigure, ∅)

variable {T} {u : ℝ × ℝ → ℝ} {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The velocity of a strand of the diagram of framed strands. -/
theorem deriv_slabMap_comp (hu : ContDiff ℝ ∞ u) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun t => slabMap u (γ t)) t = fderiv ℝ (slabMap u) (γ t) (deriv γ t) :=
  ((((contDiff_slabMap hu).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    ((hγ.differentiable (by simp)) t).hasDerivAt).deriv

/-- The figure of the diagram of framed strands. -/
theorem strandFigure_diagram {γ ν : Fin T.bands ⊕ Fin T.annuli → ℝ → ℝ × ℝ × ℝ}
    (hu : IsChart T.source T.target A B u) (h : T.IsFramedStrands γ ν) :
    (T.diagram hu h).figure = ({z | ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ r : ℝ,
      z = (slabMap u (γ c t), -fderiv ℝ (slabMap u) (γ c t) (a • deriv (γ c) t),
        fderiv ℝ (slabMap u) (γ c t) (b • ν c t + r • deriv (γ c) t), T.label c)}, ∅) := by
  refine Prod.ext ?_ (eq_empty_of_forall_notMem ?_)
  · have h1 : ∀ (r : Fin (T.diagram hu h).graph.ribbons) t (a b c : ℝ),
        ((T.diagram hu h).strand r t,
          (a * outward ((T.diagram hu h).graph.dir r)) • deriv ((T.diagram hu h).strand r) t,
          b • (T.diagram hu h).framing r t + c • deriv ((T.diagram hu h).strand r) t,
          (T.diagram hu h).colouring.ribbon r) =
        (slabMap u (γ (T.comp r) t),
          -fderiv ℝ (slabMap u) (γ (T.comp r) t) (a • deriv (γ (T.comp r)) t),
          fderiv ℝ (slabMap u) (γ (T.comp r) t) (b • ν (T.comp r) t + c • deriv (γ (T.comp r)) t),
          T.label (T.comp r)) := fun r t a b c => by
      have h2 : deriv ((T.diagram hu h).strand r) t =
          fderiv ℝ (slabMap u) (γ (T.comp r) t) (deriv (γ (T.comp r)) t) :=
        deriv_slabMap_comp hu.contDiff (h.contDiff_curve _) t
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show (a * outward false) • _ = _
        rw [h2, map_smul]
        simp [outward]
      · show b • fderiv ℝ (slabMap u) _ _ + c • _ = _
        simp only [h2, map_add, map_smul]
    ext z
    constructor
    · rintro ⟨r, t, ht, a, ha, b, hb, c, rfl⟩
      exact ⟨T.comp r, t, ht, a, ha, b, hb, c, h1 r t a b c⟩
    · rintro ⟨c, t, ht, a, ha, b, hb, r, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i, T.comp i = c := finSumFinEquiv.symm.surjective c
      exact ⟨i, t, ht, a, ha, b, hb, r, (h1 i t a b r).symm⟩
  · rintro _ ⟨c, -⟩
    exact c.elim0

/-- The figure of the diagram of the edges of a ribbon tangle. -/
theorem figure_diagram (hu : IsChart T.source T.target A B u) (hN : T.IsNormalField N) :
    (T.diagram hu hN.isFramedStrands).figure = (slabFigure u N T.edgeFigure, ∅) := by
  rw [strandFigure_diagram]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨c, t, ht, a, ha, b, hb, r, rfl⟩
    refine ⟨_, ⟨c, t, ht, a, ha, 1, one_pos, 0, rfl⟩, b, hb, r / a, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ha.ne']
  · rintro ⟨_, ⟨c, t, ht, x, hx, y, hy, r, rfl⟩, b, hb, r', rfl⟩
    refine ⟨c, t, ht, x, hx, b, hb, r' * x, ?_⟩
    rw [← smul_smul]

/-- A deformation step is a deformation. -/
theorem isDeformableTo_of_step {D D' : Diagram A B} (h : D.IsDeformationStep D') :
    D.IsDeformableTo D' := Relation.EqvGen.rel _ _ (Or.inr h)

/-- **Pictures exist**, in every chart of the slab. -/
theorem exists_isPicture (T : RibbonTangle V) (hu : IsChart T.source T.target A B u) :
    ∃ D : Diagram A B, T.IsPicture D := by
  obtain ⟨N, hN⟩ := T.exists_isNormalField
  exact ⟨_, u, N, hu, hN, figure_diagram hu hN⟩

/-- **Two pictures of one ribbon tangle can be deformed into each other.** -/
theorem IsPicture.isDeformableTo {D D' : Diagram A B} (h : T.IsPicture D) (h' : T.IsPicture D') :
    D.IsDeformableTo D' := by
  obtain ⟨u, N, hu, hN, hD⟩ := h
  obtain ⟨u', N', hu', hN', hD'⟩ := h'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 := T.isDeformationStep_diagram
    (u := fun s p => (1 - s) * u p + s * u' p) (γ := fun _ => T.edge)
    (ν := fun s c t => (1 - s) • N (T.edge c t) + s • N' (T.edge c t))
    (((contDiff_const.sub contDiff_fst).mul (hu.contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul (hu'.contDiff.comp contDiff_snd)))
    (fun c => (T.contDiff_edge c).comp contDiff_snd)
    (fun c => ((contDiff_const.sub contDiff_fst).smul
      (hN.contDiff.comp ((T.contDiff_edge c).comp contDiff_snd))).add
        (contDiff_fst.smul (hN'.contDiff.comp ((T.contDiff_edge c).comp contDiff_snd))))
    (fun s hs => hu.convex hu' hs) (fun s hs => (hN.convex hN' hs).isFramedStrands)
  have h3 := isDeformableTo_of_step h2
  have h4 := (figure_diagram (hu.convex hu' h0) (hN.convex hN' h0)).trans
    (show _ = (slabFigure u N T.edgeFigure, ∅) by simp)
  have h5 := (figure_diagram (hu.convex hu' h1) (hN.convex hN' h1)).trans
    (show _ = (slabFigure u' N' T.edgeFigure, ∅) by simp)
  exact (Diagram.isDeformableTo_of_figure_eq (hD.trans h4.symm)).trans
    (h3.trans (Diagram.isDeformableTo_of_figure_eq (h5.trans hD'.symm)))

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
