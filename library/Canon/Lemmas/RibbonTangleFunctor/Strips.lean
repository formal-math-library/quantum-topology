import Canon.Lemmas.RibbonTangleFunctor.Picture
import Canon.Lemmas.RibbonTangleFunctor.Steady

/-!
# Pictures of ribbon tangles whose bands run up or down

The edge of a band with a given parametrisation is read off the parametrisation. If all bands of a
ribbon tangle run up or down at vertical speed one, and there are no annuli, then the picture of the
tangle in the framing of a horizontal normal field is the diagram of moving points.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.edge_of_strip`: the edge of a parametrised band.
* `ComparisonTheorems.RibbonTangleFunctor.exists_movingPoints`: the moving points of a ribbon tangle.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonTangle
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

variable {V : Type u} {K : RibbonTangle V}

/-- The edge of a band with a given smooth parametrisation, its velocity and the derivative across
it. -/
theorem edge_of_strip {b : Fin K.bands} {g : ℝ × ℝ → ℝ × ℝ × ℝ} (hg : Differentiable ℝ g)
    (h : ∀ p : I × I, K.toFun (.inl (b, p)) = g (p.1, p.2)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v w : ℝ × ℝ × ℝ} (hv : HasDerivAt (fun t => g (t, 0)) v t)
    (hw : HasDerivAt (fun s => g (t, s)) w 0) :
    K.edge (.inl b) t = g (t, 0) ∧ deriv (K.edge (.inl b)) t = v ∧ K.side (.inl b) t = w := by
  have hs : EqOn (K.sheet (.inl b)) g (K.strip (.inl b)) := fun p hp => by
    simp only [sheet, projIcc_of_mem zero_le_one hp.1, projIcc_of_mem zero_le_one hp.2]
    exact h (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  have h0 : (t, (0 : ℝ)) ∈ K.strip (.inl b) := ⟨ht, le_rfl, zero_le_one⟩
  have h1 : fderiv ℝ (K.surf (.inl b)) (t, 0) = fderiv ℝ g (t, 0) :=
    K.fderiv_surf_eq h0 (hg _).hasFDerivAt.hasFDerivWithinAt
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hs.symm)
  refine ⟨(K.edge_eq h0).trans (hs h0), ?_, ?_⟩
  · rw [K.deriv_edge, h1]
    exact ((hg _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
      (hasDerivAt_const t 0))).unique hv
  · rw [side, h1]
    exact ((hg _).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 t).prodMk
      (hasDerivAt_id 0))).unique hw

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {A B : Boundary V}
  {u : ℝ × ℝ → ℝ} {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Moving points of a ribbon tangle.** If the bands of a ribbon tangle without annuli run up or
down at vertical speed one, then the picture of the tangle in a chart and in the framing of a
horizontal normal field has the figure of moving points. -/
theorem exists_movingPoints (hu : IsChart K.source K.target A B u) (hN : K.IsNormalField N)
    (hN0 : ∀ p, (N p).2.2 = 0) (hK : K.annuli = 0) {n : ℕ} (e : Fin n ≃ Fin K.bands)
    (d : Fin n → Bool) (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (K.edge (.inl (e i)) t).2.2 = stdCrossHeight (d i) t) :
    ∃ W : MovingPoints (Fin n) V, W.figure = (slabFigure u N K.edgeFigure, ∅) ∧
      (∀ i, W.colour i = K.label (.inl (e i)) ∧ W.dir i = !d i) ∧ ∀ i z q,
        q = K.edge (.inl (e i)) (paramAt (d i) z) → W.pos i z = (slabDepth q.2.1, u (q.1, q.2.2)) ∧
          W.frame i z = (-(1 / (1 + (Real.pi * q.2.1) ^ 2)) * (N q).2.1,
            (N q).1 * fderiv ℝ u (q.1, q.2.2) (1, 0)) := by
  have : IsEmpty (Fin K.annuli) := by rw [hK]; infer_instance
  let r : Fin n ≃ Fin (K.bands + K.annuli) :=
    (e.trans (Equiv.sumEmpty _ (Fin K.annuli)).symm).trans finSumFinEquiv
  have hr : ∀ i, K.comp (r i) = .inl (e i) := fun i => by simp [r, RibbonTangle.comp]
  have hS : IsSteady (K.diagram hu hN.isFramedStrands) fun i => d (r.symm i) :=
    { coupons := rfl
      annular := fun i => by
        obtain ⟨j, rfl⟩ := r.surjective i
        show (K.comp (r j)).isRight = false
        rw [hr]
        rfl
      height := fun i t ht => by
        obtain ⟨j, rfl⟩ := r.surjective i
        show (K.edge (K.comp (r j)) t).2.2 = _
        rw [hr, hd j t ht, r.symm_apply_apply]
      horizontal := fun i t ht => by
        show (fderiv ℝ (slabMap u) _ _).2.2 = 0
        rw [fderiv_slabMap hu.contDiff]
        exact hN0 _ }
  refine ⟨hS.points.reindex r, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (MovingPoints.figure_reindex _ r).trans (hS.figure_points.trans (figure_diagram hu hN))
  · show K.label (K.comp (r i)) = _
    rw [hr]
  · show (false == d (r.symm (r i))) = _
    rw [r.symm_apply_apply]
    cases d i <;> rfl
  · rintro i z q rfl
    have h1 : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ), L (x, 0) = x * L (1, 0) := fun L x => by
      rw [← smul_eq_mul, ← map_smul]
      simp
    constructor
    · show ((slabMap u (K.edge (K.comp (r i)) (paramAt (d (r.symm (r i))) z))).1,
        (slabMap u (K.edge (K.comp (r i)) (paramAt (d (r.symm (r i))) z))).2.1) = _
      rw [hr, r.symm_apply_apply]
      rfl
    · show ((fderiv ℝ (slabMap u) (K.edge (K.comp (r i)) (paramAt (d (r.symm (r i))) z))
          (N (K.edge (K.comp (r i)) (paramAt (d (r.symm (r i))) z)))).1,
        (fderiv ℝ (slabMap u) (K.edge (K.comp (r i)) (paramAt (d (r.symm (r i))) z))
          (N (K.edge (K.comp (r i)) (paramAt (d (r.symm (r i))) z)))).2.1) = _
      rw [hr, r.symm_apply_apply, fderiv_slabMap hu.contDiff]
      refine Prod.ext rfl ?_
      show fderiv ℝ u _ ((N _).1, (N _).2.2) = _
      rw [hN0, h1]

end ComparisonTheorems.RibbonTangleFunctor

end
