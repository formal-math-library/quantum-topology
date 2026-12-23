/-
The open face of a smooth ideal triangulation as a copy of the plane.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.CornerStrip

/-!
# A chart of an open face by the whole plane

The interior of a face of a smooth ideal triangulation is an open triangle.  The map
`u ↦ (e^{u₀}, e^{u₁}) / (1 + e^{u₀} + e^{u₁})` is a diffeomorphism of the plane onto the open
plane triangle, with positive Jacobian, so its composition with the characteristic map of the
face is an injective, orientation-preserving smooth map of the plane into the surface.  Every
regular closed curve of the open triangle, given in barycentric coordinates, is the image of a
regular closed curve of the plane, with the coordinates `log (y₁ / y₀)` and `log (y₂ / y₀)`.

## Main definitions

* `Skein.FaceChart.softmax`: the map `u ↦ (e^{u₀}, e^{u₁}) / (1 + e^{u₀} + e^{u₁})` of the plane.

## Main statements

* `Skein.preservesAt_of_faceMap_euclidean`: a map of the plane to a smooth triangulated surface
  which has positive Jacobian in the plane coordinates of a face preserves the orientation.
* `Skein.exists_faceChart`: the chart of the open face, with the lifts of the closed curves.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Skein

namespace FaceChart

/-- The map `u ↦ (e^{u₀}, e^{u₁}) / (1 + e^{u₀} + e^{u₁})` from the plane onto the open plane
triangle. -/
def softmax (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp (u 0) / (1 + Real.exp (u 0) + Real.exp (u 1)),
    Real.exp (u 1) / (1 + Real.exp (u 0) + Real.exp (u 1))]

/-- The first coordinate of `softmax`. -/
theorem softmax_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    softmax u 0 = Real.exp (u 0) / (1 + Real.exp (u 0) + Real.exp (u 1)) :=
  rfl

/-- The second coordinate of `softmax`. -/
theorem softmax_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    softmax u 1 = Real.exp (u 1) / (1 + Real.exp (u 0) + Real.exp (u 1)) :=
  rfl

/-- The common denominator of the two coordinates of `softmax` is positive. -/
theorem den_pos (u : EuclideanSpace ℝ (Fin 2)) : 0 < 1 + Real.exp (u 0) + Real.exp (u 1) := by
  positivity

/-- The three barycentric coordinates of a value of `softmax` are positive: the values lie in
the open plane triangle. -/
theorem softmax_mem_openPlaneTriangle (u : EuclideanSpace ℝ (Fin 2)) :
    softmax u ∈ Surface.openPlaneTriangle := by
  have hd := den_pos u
  intro i
  fin_cases i
  · change 0 < 1 - softmax u 0 - softmax u 1
    rw [softmax_apply_zero, softmax_apply_one]
    have e : 1 - Real.exp (u 0) / (1 + Real.exp (u 0) + Real.exp (u 1)) -
        Real.exp (u 1) / (1 + Real.exp (u 0) + Real.exp (u 1)) =
        1 / (1 + Real.exp (u 0) + Real.exp (u 1)) := by
      field_simp
      ring
    rw [e]
    positivity
  · change 0 < softmax u 0
    rw [softmax_apply_zero]
    positivity
  · change 0 < softmax u 1
    rw [softmax_apply_one]
    positivity

/-- The values of `softmax` are points of the plane triangle. -/
theorem softmax_mem (u : EuclideanSpace ℝ (Fin 2)) :
    Surface.planeToTriangle (softmax u) ∈ Surface.idealTriangle :=
  Surface.openPlaneTriangle_subset (softmax_mem_openPlaneTriangle u)

/-- `softmax` is injective: `e^{u₀}` is the quotient of the first coordinate of the value by the
barycentric coordinate `1 - softmax u 0 - softmax u 1`. -/
theorem softmax_injective : Function.Injective softmax := by
  intro u v huv
  have h0 : softmax u 0 = softmax v 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) huv
  have h1 : softmax u 1 = softmax v 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) huv
  rw [softmax_apply_zero, softmax_apply_zero] at h0
  rw [softmax_apply_one, softmax_apply_one] at h1
  have hv := den_pos v
  have e : ∀ w : EuclideanSpace ℝ (Fin 2), (1 + Real.exp (w 0) + Real.exp (w 1))⁻¹ =
      1 - Real.exp (w 0) / (1 + Real.exp (w 0) + Real.exp (w 1)) -
        Real.exp (w 1) / (1 + Real.exp (w 0) + Real.exp (w 1)) := by
    intro w
    have := den_pos w
    field_simp
    ring
  have hD : 1 + Real.exp (u 0) + Real.exp (u 1) = 1 + Real.exp (v 0) + Real.exp (v 1) :=
    inv_injective ((e u).trans ((congrArg₂ (fun s t => 1 - s - t) h0 h1).trans (e v).symm))
  rw [hD] at h0 h1
  have e0 : Real.exp (u 0) = Real.exp (v 0) := (div_left_inj' hv.ne').1 h0
  have e1 : Real.exp (u 1) = Real.exp (v 1) := (div_left_inj' hv.ne').1 h1
  ext i
  fin_cases i
  · exact Real.exp_injective e0
  · exact Real.exp_injective e1

/-- `softmax` is smooth. -/
theorem contDiff_softmax : ContDiff ℝ ∞ softmax := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) =>
      Real.exp (u 0) / (1 + Real.exp (u 0) + Real.exp (u 1))
    exact ContDiff.div (by fun_prop) (by fun_prop) fun u => (den_pos u).ne'
  · change ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) =>
      Real.exp (u 1) / (1 + Real.exp (u 0) + Real.exp (u 1))
    exact ContDiff.div (by fun_prop) (by fun_prop) fun u => (den_pos u).ne'

/-- The differential of the coordinate `e^{u i} / (1 + e^{u₀} + e^{u₁})` of `softmax`, in terms
of the differential `e^{x i} • dxᵢ` of its numerator. -/
theorem hasFDerivAt_exp_div (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) =>
        Real.exp (v i) / (1 + Real.exp (v 0) + Real.exp (v 1)))
      ((1 + Real.exp (x 0) + Real.exp (x 1))⁻¹ •
          (Real.exp (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) -
        (Real.exp (x i) / (1 + Real.exp (x 0) + Real.exp (x 1)) ^ 2) •
          (Real.exp (x 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            Real.exp (x 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x := by
  have hp : ∀ j : Fin 2, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => Real.exp (v j))
      (Real.exp (x j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.exp
  have hden : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) => 1 + Real.exp (v 0) + Real.exp (v 1))
      (Real.exp (x 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        Real.exp (x 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    ((hp 0).const_add 1).add (hp 1)
  have hinv := (hasDerivAt_inv (den_pos x).ne').comp_hasFDerivAt x hden
  have hmul := (hp i).mul hinv
  have hd := (den_pos x).ne'
  simp only [div_eq_mul_inv]
  refine hmul.congr_fderiv ?_
  ext w
  simp only [Fin.isValue, smul_add, neg_smul, smul_neg, Function.comp_apply, add_apply, neg_apply,
    smul_apply, PiLp.proj_apply, smul_eq_mul, sub_apply]
  field_simp
  ring

/-- The Jacobian determinant of `softmax` is positive. -/
theorem softmax_det_pos (x : EuclideanSpace ℝ (Fin 2)) {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (h₀ : HasFDerivAt (fun v => softmax v 0) L₀ x) (h₁ : HasFDerivAt (fun v => softmax v 1) L₁ x) :
    0 < L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
      L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1) := by
  rw [h₀.unique (hasFDerivAt_exp_div x 0), h₁.unique (hasFDerivAt_exp_div x 1)]
  have hd := den_pos x
  have ha := Real.exp_pos (x 0)
  have hb := Real.exp_pos (x 1)
  have key : ∀ a b : ℝ, 0 < a → 0 < b →
      a / (1 + a + b) ^ 2 * b * (b / (1 + a + b) ^ 2 * a) <
        ((1 + a + b)⁻¹ * a - a / (1 + a + b) ^ 2 * a) *
          ((1 + a + b)⁻¹ * b - b / (1 + a + b) ^ 2 * b) := by
    intro a b ha hb
    have hd : 0 < 1 + a + b := by positivity
    rw [← sub_pos]
    have e : ((1 + a + b)⁻¹ * a - a / (1 + a + b) ^ 2 * a) *
          ((1 + a + b)⁻¹ * b - b / (1 + a + b) ^ 2 * b) -
        a / (1 + a + b) ^ 2 * b * (b / (1 + a + b) ^ 2 * a) = a * b / (1 + a + b) ^ 3 := by
      field_simp
      ring
    rw [e]
    positivity
  simp only [Fin.isValue, smul_add, sub_apply, smul_apply, PiLp.proj_apply, PiLp.single_eq_same,
    smul_eq_mul, mul_one, add_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
    mul_zero, add_zero, zero_ne_one, zero_add, zero_sub, mul_neg, neg_mul, neg_neg, sub_pos]
  exact key _ _ ha hb

/-- A point of the open triangle with barycentric coordinates `y` is the value of `softmax` at
`(log (y₁ / y₀), log (y₂ / y₀))`. -/
theorem planeToTriangle_softmax_log {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i)
    (hs : y 0 + y 1 + y 2 = 1) :
    Surface.planeToTriangle (softmax !₂[Real.log (y 1 / y 0), Real.log (y 2 / y 0)]) = y := by
  have h0 := hy 0
  have e1 : Real.exp (Real.log (y 1 / y 0)) = y 1 / y 0 := Real.exp_log (div_pos (hy 1) h0)
  have e2 : Real.exp (Real.log (y 2 / y 0)) = y 2 / y 0 := Real.exp_log (div_pos (hy 2) h0)
  have hD : 1 + y 1 / y 0 + y 2 / y 0 = 1 / y 0 := by
    field_simp
    linarith
  have q0 : softmax !₂[Real.log (y 1 / y 0), Real.log (y 2 / y 0)] 0 = y 1 := by
    rw [softmax_apply_zero]
    change Real.exp (Real.log (y 1 / y 0)) /
      (1 + Real.exp (Real.log (y 1 / y 0)) + Real.exp (Real.log (y 2 / y 0))) = y 1
    rw [e1, e2, hD]
    field_simp
  have q1 : softmax !₂[Real.log (y 1 / y 0), Real.log (y 2 / y 0)] 1 = y 2 := by
    rw [softmax_apply_one]
    change Real.exp (Real.log (y 2 / y 0)) /
      (1 + Real.exp (Real.log (y 1 / y 0)) + Real.exp (Real.log (y 2 / y 0))) = y 2
    rw [e1, e2, hD]
    field_simp
  funext i
  fin_cases i
  · change 1 - softmax _ 0 - softmax _ 1 = y 0
    rw [q0, q1]
    linarith
  · exact q0
  · exact q1

end FaceChart

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E}

/-- **Positive Jacobian in the plane coordinates of a face, for maps of the plane.**  Let `ψ` be
a map from the plane to a surface with a smooth ideal triangulation which, in the plane
coordinates of a face, is a map `Q` of the plane whose two coordinates are differentiable at
the point `x`, with differentials `L₀` and `L₁`.  If the Jacobian determinant of `Q` at `x` is
positive, then `ψ` preserves the orientation at `x`.  This is
`Skein.preservesAt_of_faceMap_plane` with the plane in place of the half-plane. -/
theorem preservesAt_of_faceMap_euclidean (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    {Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hmem : ∀ y, Surface.planeToTriangle (Q y) ∈ Surface.idealTriangle)
    {ψ : EuclideanSpace ℝ (Fin 2) → S}
    (hψ : ∀ y, ψ y = lam.faceMap f ⟨Surface.planeToTriangle (Q y), hmem y⟩)
    (x : EuclideanSpace ℝ (Fin 2)) {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (h₀ : HasFDerivAt (fun v => Q v 0) L₀ x) (h₁ : HasFDerivAt (fun v => Q v 1) L₁ x)
    (hdet : 0 < L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
      L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1)) :
    (Manifold.Orientation.euclidean 2).PreservesAt o ψ x := by
  obtain ⟨hfin, hg⟩ := h
  obtain ⟨g, hgf, hgsm, hgb⟩ := hg f
  have hψg : ψ = fun y => g (Q y) := funext fun y => (hψ y).trans (hgf _ (hmem y)).symm
  subst hψg
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![L₀, L₁]) with hD
  have hQ : HasFDerivAt Q D x := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact h₀.hasFDerivWithinAt
    · exact h₁.hasFDerivWithinAt
  obtain ⟨b', hb', hbo⟩ := hgb (Q x) (hmem x)
  have hgd := ((hgsm _ (hmem x)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hψd : HasMFDerivAt (𝓡 2) (𝓡∂ 2) (fun y : EuclideanSpace ℝ (Fin 2) => g (Q y)) x
      ((mfderivWithin (𝓡 2) (𝓡∂ 2) g (Surface.planeToTriangle ⁻¹' Surface.idealTriangle)
        (Q x)).comp D) := by
    rw [← hasMFDerivWithinAt_univ]
    exact HasMFDerivWithinAt.comp x hgd hQ.hasMFDerivAt.hasMFDerivWithinAt (fun y _ => hmem y)
  have e0 : ∀ i : Fin 2, D (EuclideanSpace.single i 1) =
      L₀ (EuclideanSpace.single i 1) • EuclideanSpace.single 0 (1 : ℝ) +
        L₁ (EuclideanSpace.single i 1) • EuclideanSpace.single 1 (1 : ℝ) := by
    intro i
    ext j
    fin_cases j <;> simp [hD]
  have hbas : ∀ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i =
      EuclideanSpace.single i (1 : ℝ) := fun i => by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hfin
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b' ?_ hbo.symm ?_
  · exact (Basis.orientation_reindex _ _).symm
  · rw [hψd.mfderiv]
    have hfun : (fun i => ((mfderivWithin (𝓡 2) (𝓡∂ 2) g
        (Surface.planeToTriangle ⁻¹' Surface.idealTriangle) (Q x)).comp D)
            ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) =
        fun i => L₀ (EuclideanSpace.single i 1) • b' 0 + L₁ (EuclideanSpace.single i 1) • b' 1 := by
      funext i
      change mfderivWithin (𝓡 2) (𝓡∂ 2) g (Surface.planeToTriangle ⁻¹' Surface.idealTriangle)
        (Q x) (D ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = _
      rw [hbas, e0, hb' 0, hb' 1]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
    refine lt_of_lt_of_eq ?_ (congrArg b'.det hfun).symm
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
    linarith

open FaceChart in
/-- **The open face of a smooth triangulation is a copy of the plane.**  Let `f` be a face of a
smooth ideal triangulation whose three sides lie on three different edges.  There is an
injective smooth map `ψ` from the plane to the surface, preserving the orientations, such that
every regular closed curve of the open triangle, given by its barycentric coordinates `y`, is
the image under `ψ` of a regular smooth closed curve `γ` of the plane:
`ψ (γ τ) = lam.arcCurve f y τ`.

The map is `ψ u = lam.faceMap f (planeToTriangle (softmax u))`, and
`γ τ = (log (y τ 1 / y τ 0), log (y τ 2 / y τ 0))`. -/
theorem exists_faceChart (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (lam.side f)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → S, ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ ∧ Function.Injective ψ ∧
      (Manifold.Orientation.euclidean 2).Preserves o ψ ∧
      ∀ y : ℝ → Fin 3 → ℝ, IsFaceLoop y →
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ γ ∧ (∀ τ, γ (τ + 1) = γ τ) ∧
          (∀ τ, deriv γ τ ≠ 0) ∧ ∀ τ, ψ (γ τ) = lam.arcCurve f y τ := by
  refine ⟨fun u => lam.faceMap f ⟨Surface.planeToTriangle (softmax u), softmax_mem u⟩,
    ?_, ?_, fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨_, hg⟩ := h
    obtain ⟨g, hgf, hgsm, -⟩ := hg f
    have e : (fun u => lam.faceMap f ⟨Surface.planeToTriangle (softmax u), softmax_mem u⟩) =
        g ∘ softmax := funext fun u => (hgf _ (softmax_mem u)).symm
    rw [e]
    exact hgsm.comp_contMDiff contDiff_softmax.contMDiff softmax_mem
  · intro u v huv
    have e := congrArg Subtype.val ((lam.faceMap_injective_iff f).2 hf huv)
    refine softmax_injective ?_
    ext i
    fin_cases i
    · exact congrFun e 1
    · exact congrFun e 2
  · exact preservesAt_of_faceMap_euclidean h f softmax_mem (fun _ => rfl) x
      (hasFDerivAt_exp_div x 0) (hasFDerivAt_exp_div x 1)
      (softmax_det_pos x (hasFDerivAt_exp_div x 0) (hasFDerivAt_exp_div x 1))
  · have hpos : ∀ τ, 0 < y τ 0 := fun τ => hy.pos τ 0
    have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun τ => Real.log (y τ j / y τ 0) := fun j =>
      ((hy.contDiff j).div (hy.contDiff 0) fun τ => (hpos τ).ne').log
        fun τ => (div_pos (hy.pos τ j) (hpos τ)).ne'
    have hγ : ContDiff ℝ ∞ fun τ =>
        (!₂[Real.log (y τ 1 / y τ 0), Real.log (y τ 2 / y τ 0)] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact hc 1
      · exact hc 2
    refine ⟨fun τ => !₂[Real.log (y τ 1 / y τ 0), Real.log (y τ 2 / y τ 0)], hγ, fun τ => ?_,
      fun τ hd => ?_, fun τ => ?_⟩
    · simp only [hy.periodic τ]
    · -- the derivatives of the three barycentric coordinates
      have hy' : ∀ j : Fin 3, HasDerivAt (fun s => y s j) (deriv (fun s => y s j) τ) τ := fun j =>
        ((hy.contDiff j).differentiable (by simp) τ).hasDerivAt
      -- the two coordinates of the lift have the derivative `0`
      have hcoord : ∀ i : Fin 2, HasDerivAt (fun s =>
          (!₂[Real.log (y s 1 / y s 0), Real.log (y s 2 / y s 0)] : EuclideanSpace ℝ (Fin 2)) i)
          0 τ := by
        intro i
        have h1 : HasDerivAt (fun s =>
            (!₂[Real.log (y s 1 / y s 0), Real.log (y s 2 / y s 0)] : EuclideanSpace ℝ (Fin 2)) i)
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (deriv (fun τ =>
              (!₂[Real.log (y τ 1 / y τ 0), Real.log (y τ 2 / y τ 0)] :
                EuclideanSpace ℝ (Fin 2))) τ)) τ :=
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
            ((hγ.differentiable (by simp) τ).hasDerivAt)
        rw [hd, map_zero] at h1
        exact h1
      -- hence `y_j' y₀ = y_j y₀'` for `j = 1, 2`
      have hlog : ∀ j : Fin 3, HasDerivAt (fun s => Real.log (y s j / y s 0)) 0 τ →
          deriv (fun s => y s j) τ * y τ 0 = y τ j * deriv (fun s => y s 0) τ := by
        intro j hj
        have hq := (hy.pos τ j)
        have h2 := (((hy' j).div (hy' 0) (hpos τ).ne').log (div_pos hq (hpos τ)).ne').unique hj
        have h0 := hpos τ
        simp only [Pi.div_apply] at h2
        have h3 := (div_eq_zero_iff.1 h2).resolve_right (div_pos hq h0).ne'
        have h4 := (div_eq_zero_iff.1 h3).resolve_right (pow_pos h0 2).ne'
        linarith
      have e1 := hlog 1 (hcoord 0)
      have e2 := hlog 2 (hcoord 1)
      -- the sum of the three derivatives vanishes
      have hsum : deriv (fun s => y s 0) τ + deriv (fun s => y s 1) τ +
          deriv (fun s => y s 2) τ = 0 := by
        have h3 := ((hy' 0).add (hy' 1)).add (hy' 2)
        have h4 : (fun s => y s 0 + y s 1 + y s 2) = fun _ => (1 : ℝ) := funext hy.sum_eq
        have h5 : HasDerivAt (fun s => y s 0 + y s 1 + y s 2) 0 τ := by
          rw [h4]
          exact hasDerivAt_const τ 1
        exact h3.unique h5
      have h0 := hpos τ
      have hs := hy.sum_eq τ
      have d0 : deriv (fun s => y s 0) τ = 0 := by
        have : deriv (fun s => y s 0) τ * (y τ 0 + y τ 1 + y τ 2) = 0 := by
          linear_combination y τ 0 * hsum - e1 - e2
        rwa [hs, mul_one] at this
      have d1 : deriv (fun s => y s 1) τ = 0 := by
        rw [d0, mul_zero] at e1
        exact (mul_eq_zero.1 e1).resolve_right h0.ne'
      have d2 : deriv (fun s => y s 2) τ = 0 := by
        rw [d0, mul_zero] at e2
        exact (mul_eq_zero.1 e2).resolve_right h0.ne'
      obtain ⟨i, hi⟩ := hy.deriv_ne τ
      fin_cases i
      · exact hi d0
      · exact hi d1
      · exact hi d2
    · have hm : y τ ∈ Surface.idealTriangle := by
        have := softmax_mem !₂[Real.log (y τ 1 / y τ 0), Real.log (y τ 2 / y τ 0)]
        rwa [planeToTriangle_softmax_log (hy.pos τ) (hy.sum_eq τ)] at this
      rw [lam.arcCurve_of_mem f hm]
      exact congrArg (lam.faceMap f)
        (Subtype.ext (planeToTriangle_softmax_log (hy.pos τ) (hy.sum_eq τ)))

end Skein
