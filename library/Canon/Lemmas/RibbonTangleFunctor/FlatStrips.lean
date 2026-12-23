import Canon.Lemmas.RibbonTangleFunctor.Strips

/-!
# Pictures of ribbon tangles whose bands face the front

A flat strip is a strip that faces the front all the way and runs up or down at vertical speed one.
The picture of a ribbon tangle that consists of flat strips is the diagram of moving points, which
are framed to the front.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.flatStrip`: flat strips.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_picture_of_flatStrips`: the picture.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonTangle
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

/-- The strip of width `1 / 2` that faces the front and whose core is at the place `(x z, y z)` at
the height `z`. It runs up if `d` is true and down otherwise. -/
def flatStrip (x y : ℝ → ℝ) (d : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x (stdCrossHeight d p.1) + outward d * stdOffset p.2, y (stdCrossHeight d p.1),
    stdCrossHeight d p.1)

variable {V : Type u} {K : RibbonTangle V}

/-- The edge of a flat strip, its height, and the fact that the strip faces the front there. -/
theorem edge_flatStrip {b : Fin K.bands} {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    {d : Bool} (h : ∀ p : I × I, K.toFun (.inl (b, p)) = flatStrip x y d (p.1, p.2)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    K.edge (.inl b) t = (x (stdCrossHeight d t) - outward d / 4, y (stdCrossHeight d t),
      stdCrossHeight d t) ∧
      det3 (deriv (K.edge (.inl b)) t) (K.side (.inl b) t) (0, -1, 0) < 0 := by
  have hh := hasDerivAt_stdCrossHeight d t
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt (fun t => f (stdCrossHeight d t))
      (deriv f (stdCrossHeight d t) * outward d) t := fun hf =>
    ((hf.differentiable (by simp)) _).hasDerivAt.comp t hh
  have hg : ContDiff ℝ ∞ (flatStrip x y d) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => stdCrossHeight d p.1 :=
      (contDiff_stdCrossHeight d).comp contDiff_fst
    unfold flatStrip stdOffset
    exact ((hx.comp h1).add (by fun_prop)).prodMk ((hy.comp h1).prodMk h1)
  have hv : HasDerivAt (fun t => flatStrip x y d (t, 0)) (deriv x (stdCrossHeight d t) * outward d,
      deriv y (stdCrossHeight d t) * outward d, outward d) t :=
    ((hd hx).add_const (outward d * stdOffset 0)).prodMk ((hd hy).prodMk hh)
  have hw : HasDerivAt (fun s => flatStrip x y d (t, s)) (outward d * (1 / 2), 0, 0) 0 :=
    (((hasDerivAt_stdOffset 0).const_mul (outward d)).const_add (x (stdCrossHeight d t))).prodMk
      ((hasDerivAt_const 0 (y (stdCrossHeight d t))).prodMk
        (hasDerivAt_const 0 (stdCrossHeight d t)))
  obtain ⟨h1, h2, h3⟩ := edge_of_strip (hg.differentiable (by simp)) h ht hv hw
  rw [h1, h2, h3]
  constructor
  · refine Prod.ext ?_ rfl
    simp only [flatStrip, stdOffset]
    ring
  · cases d <;> norm_num [det3, outward]

/-- If all components face the front along their edges, then the direction to the back is a normal
field. -/
theorem isNormalField_front (h : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
    det3 (deriv (K.edge c) t) (K.side c t) (0, -1, 0) < 0) :
    K.IsNormalField fun _ => (0, -1, 0) :=
  ⟨contDiff_const, isNormalField_det_neg_iff (N := fun _ => (0, -1, 0)) |>.2 h, 1, one_pos,
    fun _ _ => rfl⟩

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {A B : Boundary V}
  {u : ℝ × ℝ → ℝ}

/-- **The picture of flat strips.** A ribbon tangle that consists of flat strips has a picture with
the figure of moving points that are framed to the front. -/
theorem exists_picture_of_flatStrips (hu : IsChart K.source K.target A B u) (hK : K.annuli = 0)
    {n : ℕ} (e : Fin n ≃ Fin K.bands) {x y : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (hy : ∀ i, ContDiff ℝ ∞ (y i)) {d : Fin n → Bool}
    (h : ∀ i (p : I × I), K.toFun (.inl (e i, p)) = flatStrip (x i) (y i) (d i) (p.1, p.2)) :
    ∃ (D : Diagram A B) (W : MovingPoints (Fin n) V), K.IsPicture D ∧ D.figure = W.figure ∧
      (∀ i, W.colour i = K.label (.inl (e i)) ∧ W.dir i = !d i) ∧ ∀ i (z : ℝ) (w : ℝ),
        w = projIcc (0 : ℝ) 1 zero_le_one z →
          W.pos i z = (slabDepth (y i w), u (x i w - outward (d i) / 4, w)) ∧
          W.frame i z = (1 / (1 + (Real.pi * y i w) ^ 2), 0) := by
  have hN : K.IsNormalField fun _ => (0, -1, 0) := by
    refine isNormalField_front fun c t ht => ?_
    rcases c with b | j
    · obtain ⟨i, rfl⟩ := e.surjective b
      exact (edge_flatStrip (hx i) (hy i) (h i) ht).2
    · exact (Fin.cast hK j).elim0
  obtain ⟨W, hW, hW1, hW2⟩ := exists_movingPoints hu hN (fun _ => rfl) hK e d fun i t ht => by
    rw [(edge_flatStrip (hx i) (hy i) (h i) ht).1]
  refine ⟨K.diagram hu hN.isFramedStrands, W, ⟨u, _, hu, hN, figure_diagram hu hN⟩,
    (figure_diagram hu hN).trans hW.symm, hW1, ?_⟩
  rintro i z _ rfl
  have h1 := (edge_flatStrip (hx i) (hy i) (h i) (paramAt_mem (d i) z)).1
  rw [paramAt, stdCrossHeight_stdCrossHeight] at h1
  obtain ⟨h2, h3⟩ := hW2 i z _ rfl
  rw [h2, h3, paramAt, h1]
  simp

end ComparisonTheorems.RibbonTangleFunctor

end
