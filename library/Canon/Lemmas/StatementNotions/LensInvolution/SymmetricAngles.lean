/-
Coordinates of the Heegaard torus of `L(3, 1)` in which the exchange of the handlebodies is the
exchange of the two angles.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.LensHeegaard
import Canon.Lemmas.FurtherTheory.LensDegree.StraightDiagram

/-!
# Symmetric angles on the Heegaard torus of `L(3, 1)`

Over the lens space `L(3, 1)` the points `(exp (i A), exp (i B)) / √2` of the Clifford torus have
the angles `u = 2 A + B` and `v = A + 2 B`.  The exchange of `A` and `B` is that of `u` and `v`, and
the circles `B = 0` and `A = 0` on the torus of the angles `u`, `v` are a Heegaard diagram.

## Main definitions

* `StatementNotions.LensInvolution.lensCollar f`: the map of space in these angles.
* `StatementNotions.LensInvolution.curveA`, `StatementNotions.LensInvolution.curveB`: the circles.

## Main results

* `StatementNotions.LensInvolution.isPlaneCollar_lensCollar`: the map is a collar over the plane.
* `StatementNotions.LensInvolution.isHeegaardDiagram_lens`: the diagram.
-/

open scoped Manifold ContDiff
open Set Function Metric Module HeegaardFloer Manifold3 FloerAnalysis.LensDiagram

noncomputable section

namespace StatementNotions.LensInvolution

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The change of angles. -/
def changeAngles : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0 - v 1, 2 * v 1 - v 0, v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c w => by ext i; fin_cases i <;> simp <;> ring }

/-- The coordinates of a point in the changed angles. -/
theorem changeAngles_apply (v : E3) : changeAngles v = !₂[v 0 - v 1, 2 * v 1 - v 0, v 2] := rfl

/-- The change of angles on the plane times the line. -/
theorem changeAngles_space (v : ℂ × ℝ) : changeAngles (space v) =
    space (⟨v.1.re - v.1.im, 2 * v.1.im - v.1.re⟩, v.2) := by
  rw [changeAngles_apply, space_apply, space_apply]
  ext i
  fin_cases i <;> simp

section Change

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {K : E3 → M}

/-- A collar over the plane in the changed angles. -/
theorem isPlaneCollar_comp_changeAngles (h : IsPlaneCollar o H₁ H₂ K) :
    IsPlaneCollar o H₁ H₂ (K ∘ changeAngles) where
  splitting := h.splitting
  contMDiff := h.contMDiff.comp changeAngles.contMDiff
  preserves v := by
    have hm : HasMFDerivAt (𝓡 3) (𝓡 3) changeAngles v changeAngles :=
      changeAngles.hasFDerivAt.hasMFDerivAt
    refine Manifold.Orientation.PreservesAt.comp (h.preserves _) ?_
      (h.contMDiff.mdifferentiable (by simp) _) hm.mdifferentiableAt
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Basis.orientation_reindex _ _).symm
      (Basis.orientation_reindex _ _).symm ?_
    rw [hm.mfderiv]
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
        changeAngles ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, changeAngles_apply]
    exact hdet
  eq_iff v w := by
    have key : ∀ v : ℂ × ℝ, (K ∘ changeAngles) (space v) =
        K (space (⟨v.1.re - v.1.im, 2 * v.1.im - v.1.re⟩, v.2)) := fun v =>
      congrArg K (changeAngles_space v)
    rw [key, key, h.eq_iff]
    refine and_congr_left fun _ => ?_
    have hproj : ∀ z : ℂ, AngleTorus.proj ⟨z.re - z.im, 2 * z.im - z.re⟩ =
        AngleTorus.mk (Circle.exp z.re / Circle.exp z.im)
          (Circle.exp z.im * Circle.exp z.im / Circle.exp z.re) := fun z => by
      simp only [AngleTorus.proj, two_mul, Circle.exp_sub, Circle.exp_add]
    rw [hproj, hproj]
    constructor
    · intro e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [AngleTorus.mk] at e1 e2
      have hb : Circle.exp v.1.im = Circle.exp w.1.im := by
        have := congrArg₂ (· * ·) e1 e2
        simpa [div_mul_div_comm, mul_comm, mul_assoc] using this
      rw [hb, div_left_inj] at e1
      exact Prod.ext e1 hb
    · intro e
      have e1 : Circle.exp v.1.re = Circle.exp w.1.re := congrArg Prod.fst e
      have e2 : Circle.exp v.1.im = Circle.exp w.1.im := congrArg Prod.snd e
      rw [e1, e2]
  mem_lower v := (h.mem_lower _).trans Iff.rfl
  mem_upper v := (h.mem_upper _).trans Iff.rfl
  subset_range := by
    refine h.subset_range.trans ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨!₂[2 * v 0 + v 1, v 0 + v 1, v 2], congrArg K ?_⟩
    rw [changeAngles_apply]
    ext i
    fin_cases i <;> simp <;> ring

end Change

/-! ### The circles -/

/-- The circle `B = 0`. -/
def curveA (_ : Fin 1) (c : Circle) : AngleTorus := AngleTorus.mk (c * c) c

/-- The circle `A = 0`. -/
def curveB (_ : Fin 1) (c : Circle) : AngleTorus := AngleTorus.mk c (c * c)

/-- The circle `B = 0` is straight. -/
theorem isStraight_curveA (i : Fin 1) : IsStraight (curveA i) (2 + Complex.I) :=
  ⟨0, fun θ => by simp [curveA, AngleTorus.proj, ← Circle.exp_add, mul_two]⟩

/-- The circle `A = 0` is straight. -/
theorem isStraight_curveB (i : Fin 1) : IsStraight (curveB i) (1 + 2 * Complex.I) :=
  ⟨0, fun θ => by simp [curveB, AngleTorus.proj, ← Circle.exp_add, mul_two]⟩

/-- The circle `B = 0` is simple. -/
theorem injective_curveA (i : Fin 1) : Injective (curveA i) := fun _ _ h => congrArg Prod.snd h

/-- The circle `A = 0` is simple. -/
theorem injective_curveB (i : Fin 1) : Injective (curveB i) := fun _ _ h => congrArg Prod.fst h

/-- The basepoint. -/
def point : AngleTorus := AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi)

/-- The basepoint is off the circles. -/
theorem point_notMem : point ∉ circleSet curveA ∪ circleSet curveB := by
  have h : Circle.exp Real.pi * Circle.exp Real.pi ≠ Circle.exp Real.pi := fun h =>
    Circle.exp_pi_ne_one (mul_eq_left.1 h)
  rintro (hz | hz) <;> obtain ⟨i, c, hc⟩ := mem_circleSet.1 hz
  · have e1 : c * c = Circle.exp Real.pi := congrArg Prod.fst hc
    have e2 : c = Circle.exp Real.pi := congrArg Prod.snd hc
    exact h (e2 ▸ e1)
  · have e1 : c = Circle.exp Real.pi := congrArg Prod.fst hc
    have e2 : c * c = Circle.exp Real.pi := congrArg Prod.snd hc
    exact h (e1 ▸ e2)

/-! ### The lens space -/

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}

/-- The map of space over the lens space in the symmetric angles. -/
def lensCollar (f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M) : E3 → M :=
  lensMap f 3 1 ∘ changeAngles

/-- It is a collar over the plane. -/
theorem isPlaneCollar_lensCollar (h : IsLensSpaceProjection (𝓡 3) 3 1 f)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    IsPlaneCollar o (lowerBody f) (upperBody f) (lensCollar f) :=
  isPlaneCollar_comp_changeAngles (isPlaneCollar_lensMap (s := 1) h three_pos rfl ho)

/-- The Heegaard torus over the plane. -/
theorem inclusion_lensCollar (h : IsPlaneCollar o (lowerBody f) (upperBody f) (lensCollar f))
    (w : ℂ) : inclusion (lensCollar f) (AngleTorus.proj w) = f (LensTorus.sphereTorusPoint
      (Circle.exp ((2 * w.re - w.im) / 3)) (Circle.exp ((2 * w.im - w.re) / 3))) := by
  rw [h.inclusion_proj, lensCollar, comp_apply, changeAngles_space, lensMap,
    ← coordSphere_symm_anglePoint]
  refine congrArg (fun x => f (coordSphere.symm x)) ?_
  simp only [angleMap, space_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1 <;> push_cast <;> ring

/-- The circles form a Heegaard diagram. -/
theorem isHeegaardDiagram_lens (h : IsLensSpaceProjection (𝓡 3) 3 1 f)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    IsHeegaardDiagram 1 (lowerBody f) (upperBody f) (fun i => inclusion (lensCollar f) ∘ curveA i)
      fun i => inclusion (lensCollar f) ∘ curveB i := by
  have hK := isPlaneCollar_lensCollar h ho
  have hS := hK.isSurfaceComplexStructure
  have hemb : ∀ {γ : Circle → AngleTorus} {w : ℂ}, IsStraight γ w → Injective γ →
      Topology.IsEmbedding (inclusion (lensCollar f) ∘ γ) := fun hγ hi =>
    ((hS.contMDiff.continuous.comp hγ.continuous).isClosedEmbedding
      (hS.isEmbedding.injective.comp hi)).isEmbedding
  refine isHeegaardDiagram_of_range h three_pos (c := 1)
    (fun i => hemb (isStraight_curveA i) (injective_curveA i))
    (fun i => hemb (isStraight_curveB i) (injective_curveB i)) (fun i => ?_) fun i => ?_
  · refine congrArg range (funext fun u => ?_)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have e : curveA i (Circle.exp θ) = AngleTorus.proj ⟨2 * θ, θ⟩ := by
      simp [curveA, AngleTorus.proj, ← Circle.exp_add, two_mul]
    rw [comp_apply, e, inclusion_lensCollar hK]
    congr 2
    · congr 1; ring
    · simp
  · refine congrArg range (funext fun u => ?_)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have e : curveB i (Circle.exp θ) = AngleTorus.proj ⟨θ, 2 * θ⟩ := by
      simp [curveB, AngleTorus.proj, ← Circle.exp_add, two_mul]
    rw [comp_apply, e, inclusion_lensCollar hK]
    congr 2
    · simp
    · congr 1; ring

end StatementNotions.LensInvolution

end
