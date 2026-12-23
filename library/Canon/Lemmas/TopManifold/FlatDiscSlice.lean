/-
The core of a flat disc is a slice disc.
-/
import Canon.TopManifold.FlatDisc
import Canon.TopManifold.SliceDisc
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatDiscModel

/-!
# The core of a flat disc

The product `D × ℝ²` has a chart of type (α) along the open disc and one of type (β) along the
circle, in which `D × 0` is the coordinate plane.  An open embedding carries them to the core of
a flat disc, which is therefore a slice disc, bounded by the image of the circle.

## Main results

* `TopManifold.boundary_iff_of_isOpenEmbedding_discProd`: in an open embedding of `D × ℝ²`
  exactly the points over the circle go to the boundary.
* `TopManifold.IsFlatDiscEmbedding.isSliceDisc`: the core of a flat disc is a slice disc.
-/

open Set Metric
open scoped Manifold Topology

noncomputable section

namespace TopManifold

open FlatDiscModel Manifold.HalfSpace

/-- The nearest point of the disc. -/
private def toDisc (u : Plane) : Disc :=
  ⟨(max 1 ‖u‖)⁻¹ • u, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _⟩

private theorem continuous_toDisc : Continuous toDisc :=
  (((continuous_const.max continuous_norm).inv₀ fun u =>
    (one_pos.trans_le (le_max_left 1 ‖u‖)).ne').smul continuous_id).subtype_mk _

private theorem toDisc_eq {u : Plane} (hu : ‖u‖ ≤ 1) : (toDisc u : Plane) = u := by
  simp [toDisc, max_eq_left hu]

/-- The chart along the open disc. -/
private def interiorChart : OpenPartialHomeomorph (Disc × Plane) (EuclideanSpace ℝ (Fin 4)) where
  toFun p := !₂[(p.1 : Plane) 0, (p.1 : Plane) 1, p.2 0, p.2 1]
  invFun y := (toDisc !₂[y 0, y 1], !₂[y 2, y 3])
  source := {p | ‖(p.1 : Plane)‖ < 1}
  target := {y | ‖(!₂[y 0, y 1] : Plane)‖ < 1}
  map_source' p hp := by
    show ‖(!₂[(p.1 : Plane) 0, (p.1 : Plane) 1] : Plane)‖ < 1
    rwa [show (!₂[(p.1 : Plane) 0, (p.1 : Plane) 1] : Plane) = p.1 from
      PiLp.ext fun i => by fin_cases i <;> rfl]
  map_target' y hy := by
    show ‖(toDisc !₂[y 0, y 1] : Plane)‖ < 1
    rwa [toDisc_eq hy.le]
  left_inv' p hp := by
    have h : (!₂[(p.1 : Plane) 0, (p.1 : Plane) 1] : Plane) = p.1 :=
      PiLp.ext fun i => by fin_cases i <;> rfl
    refine Prod.ext (Subtype.ext ?_) (PiLp.ext fun i => by fin_cases i <;> rfl)
    show (toDisc !₂[(p.1 : Plane) 0, (p.1 : Plane) 1] : Plane) = p.1
    rw [h, toDisc_eq hp.le]
  right_inv' y hy := PiLp.ext fun i => by fin_cases i <;> simp [toDisc_eq hy.le]
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun :=
    ((continuous_toDisc.comp (by fun_prop)).prodMk (by fun_prop)).continuousOn

variable {M : Type} [TopologicalSpace M]

/-- An open embedding of `D × ℝ²` sends exactly the points over the circle to the boundary. -/
theorem boundary_iff_of_isOpenEmbedding_discProd {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {e : Disc × Plane → N}
    (he : Topology.IsOpenEmbedding e) (p : Disc × Plane) :
    e p ∈ (𝓡∂ 4).boundary N ↔ ‖(p.1 : Plane)‖ = 1 := by
  rw [← boundary_eq_modelBoundary, mem_boundary_iff_of_isOpenEmbedding he,
    ← mem_boundary_iff_of_isOpenEmbedding isOpenEmbedding_flatDisc, boundary_eq_modelBoundary]
  exact flatDisc_mem_boundary_iff p

/-- A chart of the product carried along an open embedding. -/
private theorem exists_chart {H : Type*} [TopologicalSpace H] {e : Disc × Plane → M}
    (he : Topology.IsOpenEmbedding e) (Ψ : OpenPartialHomeomorph (Disc × Plane) H) {P : Set H}
    (hP : ∀ p ∈ Ψ.source, Ψ p ∈ P ↔ p.2 = 0) {x : Disc} (hx : (x, (0 : Plane)) ∈ Ψ.source) :
    ∃ Φ : OpenPartialHomeomorph M H, e (x, 0) ∈ Φ.source ∧ Φ (e (x, 0)) = Ψ (x, 0) ∧
      Φ '' (Φ.source ∩ range fun y => e (y, 0)) = Φ.target ∩ P := by
  have : Nonempty (Disc × Plane) := ⟨(x, 0)⟩
  let E := he.toOpenPartialHomeomorph e
  have hsymm : ∀ p, E.symm (e p) = p := fun p => E.left_inv (by simp [E])
  have hs : ∀ p, e p ∈ (E.symm.trans Ψ).source ↔ p ∈ Ψ.source := fun p => by
    simp [E, hsymm p]
  refine ⟨E.symm.trans Ψ, (hs _).2 hx, by simp [hsymm], ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨h1, y, rfl⟩, rfl⟩
    refine ⟨(E.symm.trans Ψ).map_source h1, ?_⟩
    show Ψ (E.symm (e (y, 0))) ∈ P
    rw [hsymm]
    exact (hP _ ((hs _).1 h1)).2 rfl
  · rintro ⟨h1, h2⟩
    have h3 : Ψ.symm z ∈ Ψ.source := Ψ.map_target h1.1
    have h4 : (Ψ.symm z).2 = 0 := (hP _ h3).1 (by rwa [Ψ.right_inv h1.1])
    have h5 : e ((Ψ.symm z).1, 0) = e (Ψ.symm z) := congrArg e (Prod.ext rfl h4.symm)
    refine ⟨e (Ψ.symm z), ⟨(hs _).2 h3, (Ψ.symm z).1, h5⟩, ?_⟩
    show Ψ (E.symm (e (Ψ.symm z))) = z
    rw [hsymm, Ψ.right_inv h1.1]

/-- **The core of a flat disc is a slice disc**, bounded by the image of the circle. -/
theorem IsFlatDiscEmbedding.isSliceDisc [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
    {e : Disc × Plane → M} (h : IsFlatDiscEmbedding e) :
    IsSliceDisc (range fun x => e (x, 0))
      ((fun x => e (x, 0)) '' {x | ‖(x : Plane)‖ = 1}) := by
  have hcore : Topology.IsEmbedding fun x => e (x, 0) :=
    h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  refine ⟨⟨by norm_num, (isCompact_range hcore.continuous).isClosed, ?_⟩,
    hcore.toHomeomorph, rfl⟩
  rintro _ ⟨x, rfl⟩
  have hplane : ∀ {y : EuclideanSpace ℝ (Fin 4)} {v : Plane},
      y 2 = v 0 → y 3 = v 1 → (y ∈ coordPlane 4 2 ↔ v = 0) := fun {y v} h2 h3 =>
    ⟨fun hy => PiLp.ext fun i => by
      fin_cases i
      · exact h2.symm.trans (hy 2 le_rfl)
      · exact h3.symm.trans (hy 3 (by decide)),
    fun hv i hi => by
      fin_cases i <;> simp_all⟩
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.2) with hx | hx
  · obtain ⟨Φ, h1, -, h3⟩ := exists_chart h.isOpenEmbedding interiorChart
      (P := coordPlane 4 2) (fun p _ => hplane rfl rfl) (x := x) hx
    exact Or.inl ⟨Φ, h1, h3⟩
  · -- coordinates `(a, b)` of the disc along `x` and the perpendicular unit vector
    have hx2 : (x : Plane) 0 ^ 2 + (x : Plane) 1 ^ 2 = 1 := by
      rw [← DiscModel.norm_sq_eq, hx, one_pow]
    let a : Plane → ℝ := fun u => u 0 * (x : Plane) 0 + u 1 * (x : Plane) 1
    let b : Plane → ℝ := fun u => u 1 * (x : Plane) 0 - u 0 * (x : Plane) 1
    let c : ℝ → ℝ → Plane := fun s t =>
      !₂[s * (x : Plane) 0 - t * (x : Plane) 1, s * (x : Plane) 1 + t * (x : Plane) 0]
    have hab : ∀ u : Plane, a u ^ 2 + b u ^ 2 = ‖u‖ ^ 2 := fun u => by
      rw [DiscModel.norm_sq_eq]
      linear_combination (u 0 ^ 2 + u 1 ^ 2) * hx2
    have hc : ∀ u : Plane, c (a u) (b u) = u := fun u => PiLp.ext fun i => by
      fin_cases i
      · show a u * (x : Plane) 0 - b u * (x : Plane) 1 = u 0
        linear_combination (u 0) * hx2
      · show a u * (x : Plane) 1 + b u * (x : Plane) 0 = u 1
        linear_combination (u 1) * hx2
    have hac : ∀ s t, a (c s t) = s ∧ b (c s t) = t := fun s t => by
      refine ⟨?_, ?_⟩
      · show (s * (x : Plane) 0 - t * (x : Plane) 1) * (x : Plane) 0 +
          (s * (x : Plane) 1 + t * (x : Plane) 0) * (x : Plane) 1 = s
        linear_combination s * hx2
      · show (s * (x : Plane) 1 + t * (x : Plane) 0) * (x : Plane) 0 -
          (s * (x : Plane) 0 - t * (x : Plane) 1) * (x : Plane) 1 = t
        linear_combination t * hx2
    have hnorm : ∀ s t, ‖c s t‖ ^ 2 = s ^ 2 + t ^ 2 := fun s t => by
      rw [← hab, (hac s t).1, (hac s t).2]
    let back : EuclideanHalfSpace 4 → Disc × Plane := fun y =>
      (toDisc (c √(1 - y.1 0 - y.1 1 ^ 2) (y.1 1)), !₂[y.1 2, y.1 3])
    let fwd : Disc × Plane → EuclideanHalfSpace 4 := fun p =>
      ⟨!₂[1 - ‖(p.1 : Plane)‖ ^ 2, b p.1, p.2 0, p.2 1],
        sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 p.1.2))⟩
    have hfwd : Continuous fwd := Continuous.subtype_mk
      (show Continuous fun p : Disc × Plane =>
        (!₂[1 - ‖(p.1 : Plane)‖ ^ 2, b p.1, p.2 0, p.2 1] : EuclideanSpace ℝ (Fin 4)) by fun_prop) _
    let Ψ : OpenPartialHomeomorph (Disc × Plane) (EuclideanHalfSpace 4) :=
      { toFun := fwd
        invFun := back
        source := {p | 0 < a p.1}
        target := {y | y.1 0 + y.1 1 ^ 2 < 1}
        map_source' := fun p (hp : 0 < a p.1) => by
          show 1 - ‖(p.1 : Plane)‖ ^ 2 + b p.1 ^ 2 < 1
          nlinarith [hab p.1]
        map_target' := fun y (hy : y.1 0 + y.1 1 ^ 2 < 1) => by
          show 0 < a (toDisc (c √(1 - y.1 0 - y.1 1 ^ 2) (y.1 1)) : Plane)
          rw [toDisc_eq, (hac _ _).1]
          · exact Real.sqrt_pos.2 (by linarith)
          · rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hnorm,
              Real.sq_sqrt (by linarith)]
            linarith [y.2]
        left_inv' := fun p (hp : 0 < a p.1) => by
          refine Prod.ext (Subtype.ext ?_) (PiLp.ext fun i => by fin_cases i <;> rfl)
          show (toDisc (c √(1 - (1 - ‖(p.1 : Plane)‖ ^ 2) - b p.1 ^ 2) (b p.1)) : Plane) = p.1
          rw [show 1 - (1 - ‖(p.1 : Plane)‖ ^ 2) - b p.1 ^ 2 = a p.1 ^ 2 by linarith [hab p.1],
            Real.sqrt_sq hp.le, hc, toDisc_eq (mem_closedBall_zero_iff.1 p.1.2)]
        right_inv' := fun y (hy : y.1 0 + y.1 1 ^ 2 < 1) => by
          have h0 : 0 ≤ 1 - y.1 0 - y.1 1 ^ 2 := by linarith
          have h1 : ‖c √(1 - y.1 0 - y.1 1 ^ 2) (y.1 1)‖ ≤ 1 := by
            rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hnorm, Real.sq_sqrt h0]
            linarith [y.2]
          refine Subtype.ext (PiLp.ext fun i => ?_)
          fin_cases i
          · show 1 - ‖(toDisc (c _ (y.1 1)) : Plane)‖ ^ 2 = y.1 0
            rw [toDisc_eq h1, hnorm, Real.sq_sqrt h0]
            ring
          · show b (toDisc (c _ (y.1 1)) : Plane) = y.1 1
            rw [toDisc_eq h1, (hac _ _).2]
          · rfl
          · rfl
        open_source := isOpen_lt continuous_const (by fun_prop)
        open_target := isOpen_lt (by fun_prop) continuous_const
        continuousOn_toFun := hfwd.continuousOn
        continuousOn_invFun :=
          ((continuous_toDisc.comp (by fun_prop)).prodMk (by fun_prop)).continuousOn }
    have hxa : 0 < a x := lt_of_lt_of_eq one_pos (by
      show 1 = (x : Plane) 0 * (x : Plane) 0 + (x : Plane) 1 * (x : Plane) 1
      linarith)
    obtain ⟨Φ, h1, h2, h3⟩ := exists_chart h.isOpenEmbedding Ψ
      (P := {y | y.1 ∈ coordPlane 4 2}) (fun p _ => hplane rfl rfl) (x := x) hxa
    refine Or.inr ⟨two_pos, Φ, h1, ?_, h3⟩
    rw [h2]
    show 1 - ‖(x : Plane)‖ ^ 2 = 0
    rw [hx]
    norm_num

end TopManifold

end
