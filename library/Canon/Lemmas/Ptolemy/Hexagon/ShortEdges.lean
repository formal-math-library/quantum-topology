/-
The cubic integral over a triangle in a coset.
-/
import Canon.Lemmas.Analysis.HalfCube
import Canon.Lemmas.Ptolemy.Hexagon.CubeIntegral
import Canon.Lemmas.Ptolemy.Hexagon.Segments

/-!
# Short edges

Three representatives of one coset span an affine triangle inside the coset. For a path of such
triples the cubic density of the family of triangles is exact on every triangle, because the
logarithmic derivatives of a unitriangular family are strictly triangular. So its integral over
the prism is a sum of one pairing for each of the three edges, and the pairing of an edge only
depends on the path of its two ends.

## Main definitions

* `Ptolemy.triangleMat`: the affine triangle of three matrices.
* `Ptolemy.straightPairing`: the pairing along a path of segments.

## Main results

* `Ptolemy.integral_density_triangleMat`: the integral over the prism.
-/

noncomputable section

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

variable {n : ℕ}

/-- A product with a segment is the segment of the products. -/
lemma mul_straightSeg (g A B : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    g * straightSeg A B t = straightSeg (g * A) (g * B) t := by
  simp [straightSeg, Matrix.mul_add]

/-- The affine triangle on three matrices, with its vertices at `(0, 0)`, `(1, 0)`, `(1, 1)`. -/
def triangleMat (A B C : Matrix (Fin n) (Fin n) ℂ) (x : Fin 2 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((1 : ℂ) - x 0) • A + ((x 0 : ℂ) - x 1) • B + (x 1 : ℂ) • C

variable {A B C : Matrix (Fin n) (Fin n) ℂ}

lemma mul_triangleMat (g A B C : Matrix (Fin n) (Fin n) ℂ) (x : Fin 2 → ℝ) :
    g * triangleMat A B C x = triangleMat (g * A) (g * B) (g * C) x := by
  simp [triangleMat, Matrix.mul_add]

lemma triangleMat_one_left (A B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    triangleMat A B C ![1, t] = straightSeg B C t := by
  simp [triangleMat, straightSeg]

lemma triangleMat_zero_right (A B C : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    triangleMat A B C ![s, 0] = straightSeg A B s := by
  simp [triangleMat, straightSeg]

lemma triangleMat_diag (A B C : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    triangleMat A B C ![x, x] = straightSeg A C x := by
  simp [triangleMat, straightSeg]

lemma inv_mul_triangleMat (hA : IsUnit A.det) (B C : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin 2 → ℝ) :
    A⁻¹ * triangleMat A B C x =
      1 + (((x 0 : ℂ) - x 1) • (A⁻¹ * B - 1) + (x 1 : ℂ) • (A⁻¹ * C - 1)) := by
  rw [mul_triangleMat, triangleMat, nonsing_inv_mul _ hA]
  module

lemma isUnitriangular_inv_mul_triangleMat (hA : IsUnit A.det) (hB : Jet.SameCoset A B)
    (hC : Jet.SameCoset A C) (x : Fin 2 → ℝ) :
    Jet.IsUnitriangular (A⁻¹ * triangleMat A B C x) := by
  obtain ⟨U, hU, rfl⟩ := hB
  obtain ⟨V, hV, rfl⟩ := hC
  rw [inv_mul_triangleMat hA, nonsing_inv_mul_cancel_left _ _ hA,
    nonsing_inv_mul_cancel_left _ _ hA]
  refine ⟨fun r c hrc => ?_, fun r => ?_⟩
  · have h' : r ≠ c := fun e => lt_irrefl (id c) (e ▸ hrc)
    simp [hU.1 hrc, hV.1 hrc, one_apply_ne h']
  · simp [hU.2 r, hV.2 r]

lemma sameCoset_triangleMat (hA : IsUnit A.det) (hB : Jet.SameCoset A B)
    (hC : Jet.SameCoset A C) (x : Fin 2 → ℝ) : Jet.SameCoset A (triangleMat A B C x) :=
  ⟨_, isUnitriangular_inv_mul_triangleMat hA hB hC x, by
    rw [mul_nonsing_inv_cancel_left _ _ hA]⟩

lemma det_triangleMat (hA : IsUnit A.det) (hB : Jet.SameCoset A B) (hC : Jet.SameCoset A C)
    (x : Fin 2 → ℝ) : (triangleMat A B C x).det = A.det := by
  obtain ⟨U, hU, e⟩ := sameCoset_triangleMat hA hB hC x
  rw [e, det_mul, hU.det_eq_one, mul_one]

lemma contDiff_triangleMat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C : E → Matrix (Fin n) (Fin n) ℂ} {X : E → Fin 2 → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ fun y => triangleMat (A y) (B y) (C y) (X y) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun y => (X y i : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hX i)
  exact (((contDiff_const.sub (hc 0)).smul hA).add (((hc 0).sub (hc 1)).smul hB)).add
    ((hc 1).smul hC)

section BaseChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' γ γ' : E → Matrix (Fin n) (Fin n) ℂ}

/-- The pairing along a segment may be based at either of two points of the unitriangular family:
a pairing based at the product at `x₀` is one based at the first factor there. -/
lemma traceCLM_base_change (hf : Cubic.IsInversePair f f') (hp : Cubic.IsInversePair γ γ')
    (hγ : ∀ y, Jet.IsUnitriangular (γ y)) (x₀ x₁ t v : E) :
    Gauge.traceCLM n (γ' x₀ * fderiv ℝ γ x₁ t * (γ' x₁ * γ x₀) *
        Cubic.leftD (fun y => f y * γ y) (fun y => γ' y * f' y) v x₀) =
      Gauge.traceCLM n (Cubic.rightD γ γ' t x₁ * Cubic.leftD f f' v x₀) := by
  have hleft : Cubic.leftD (fun y => f y * γ y) (fun y => γ' y * f' y) v x₀ =
      γ' x₀ * (Cubic.leftD f f' v x₀ + Cubic.rightD γ γ' v x₀) * γ x₀ := by
    rw [Cubic.leftD, Cubic.fderiv_mul_apply (hf.differentiableAt _) (hp.differentiableAt _),
      Cubic.leftD, Cubic.rightD, mul_add, mul_add, add_mul, add_comm]
    congr 1
    · simp only [mul_assoc]
    · simp only [mul_assoc]
      rw [← mul_assoc (f' x₀) (f x₀), hf.inv_mul, one_mul, hp.inv_mul, mul_one]
  have e : ∀ a, Gauge.traceCLM n (γ' x₀ * fderiv ℝ γ x₁ t * (γ' x₁ * γ x₀) *
      (γ' x₀ * a * γ x₀)) = Gauge.traceCLM n (Cubic.rightD γ γ' t x₁ * a) := fun a => by
    simp only [mul_assoc, Cubic.rightD, Gauge.traceCLM_apply]
    rw [← mul_assoc (γ x₀) (γ' x₀), hp.mul_inv, one_mul, Matrix.trace_mul_comm (γ' x₀)]
    simp only [mul_assoc, hp.mul_inv, mul_one]
  have h : ∀ w y i j, j ≤ i → Cubic.rightD γ γ' w y i j = 0 := fun w y _ _ hij =>
    rightD_apply_eq_zero hγ (hp.differentiableAt y) (hp.mul_inv y) w hij
  rw [hleft, e, mul_add, map_add, traceCLM_mul_eq_zero (h t x₁) (h v x₀), add_zero]

end BaseChange

/-- The pairing along a path of segments, written from the first end. -/
def straightPairing (P Q : ℝ → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Gauge.traceCLM n
    (deriv (fun r => (P u)⁻¹ * straightSeg (P u) (Q u) r) t *
        ((P u)⁻¹ * straightSeg (P u) (Q u) t)⁻¹ * ((P u)⁻¹ * deriv P u))

open Cubic in
/-- **The cubic integral of a path of triangles in cosets**, over the prism `t ≤ s`: the sum of
the pairings along the edges. -/
theorem integral_density_triangleMat {P Q R : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ i j, ContDiff ℝ ∞ fun u => P u i j) (hdet : ∀ u, (P u).det = 1)
    (hPQ : ∀ u, Jet.SameCoset (P u) (Q u)) (hPR : ∀ u, Jet.SameCoset (P u) (R u))
    {F F' : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hF : IsInversePair F F')
    (hFx : ∀ x, F x = triangleMat (P (x 0)) (Q (x 0)) (R (x 0)) ![x 1, x 2]) :
    ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
        density (Gauge.traceCLM n) F F' (coordVec 0) (coordVec 1) (coordVec 2) ![u, s, t] =
      straightPairing Q R - straightPairing P R + straightPairing P Q := by
  let T := Gauge.traceCLM n
  have hT : ∀ a b, T (a * b) = T (b * a) := fun a b => by
    simp only [T, Gauge.traceCLM_apply, Matrix.trace_mul_comm a b]
  have hPs : ContDiff ℝ ∞ P := Family.contDiff_of_entries hP
  let G : Family n 3 :=
    Family.ofFun (fun y => P (y 0)) (hPs.comp (contDiff_apply ℝ ℝ 0)) fun y => hdet _
  let A := G.val
  let A' := G.inv
  have hA : IsInversePair A A' := G.isInversePair
  have hA' : ∀ y, (P (y 0))⁻¹ = A' y := fun y => Matrix.inv_eq_left_inv (hA.inv_mul y)
  let γ := fun y => A' y * F y
  let γ' := fun y => F' y * A y
  have hγ : IsInversePair γ γ' :=
    (IsInversePair.mk hA.contDiff_inv hA.contDiff hA.inv_mul hA.mul_inv).mul hF
  have hU : ∀ y, Jet.IsUnitriangular (γ y) := fun y => by
    show Jet.IsUnitriangular (A' y * F y)
    rw [← hA', hFx]
    exact isUnitriangular_inv_mul_triangleMat (by simp [hdet]) (hPQ _) (hPR _) _
  have hprod : F = fun y => A y * γ y := funext fun y => by
    rw [← mul_assoc, hA.mul_inv, one_mul]
  have hprod' : F' = fun y => γ' y * A' y := funext fun y => by
    rw [mul_assoc, hA.mul_inv, mul_one]
  -- Derivatives along curves of parameters.
  have hcurve : ∀ {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}, Differentiable ℝ g →
      ∀ {c : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {r : ℝ}, HasDerivAt c v r →
        fderiv ℝ g (c r) v = deriv (fun a => g (c a)) r := fun hg _ _ r hc =>
    ((hg _).hasFDerivAt.comp_hasDerivAt r hc).deriv.symm
  have hc0 : ∀ s t r, HasDerivAt (fun a => (![a, s, t] : Fin 3 → ℝ)) (coordVec 0) r :=
    fun s t r => hasDerivAt_pi.2 fun i => by
      fin_cases i <;> simp [coordVec, hasDerivAt_id', hasDerivAt_const]
  have hc1 : ∀ u t r, HasDerivAt (fun a => (![u, a, t] : Fin 3 → ℝ)) (coordVec 1) r :=
    fun u t r => hasDerivAt_pi.2 fun i => by
      fin_cases i <;> simp [coordVec, hasDerivAt_id', hasDerivAt_const]
  have hc2 : ∀ u s r, HasDerivAt (fun a => (![u, s, a] : Fin 3 → ℝ)) (coordVec 2) r :=
    fun u s r => hasDerivAt_pi.2 fun i => by
      fin_cases i <;> simp [coordVec, hasDerivAt_id', hasDerivAt_const]
  have hc12 : ∀ u r,
      HasDerivAt (fun a => (![u, a, a] : Fin 3 → ℝ)) (coordVec 1 + coordVec 2) r :=
    fun u r => hasDerivAt_pi.2 fun i => by
      fin_cases i <;> simp [coordVec, hasDerivAt_id', hasDerivAt_const]
  have hdA : Differentiable ℝ A := fun y => hA.differentiableAt y
  have hdγ : Differentiable ℝ γ := fun y => hγ.differentiableAt y
  have hα : ∀ u s t,
      leftD A A' (coordVec 0) ![u, s, t] = (P u)⁻¹ * deriv P u := fun u s t => by
    rw [leftD, hcurve hdA (hc0 s t u), ← hA']
    rfl
  have hA1 : ∀ y,
      fderiv ℝ A y (coordVec 1) = 0 ∧ fderiv ℝ A y (coordVec 2) = 0 := fun y => by
    constructor <;> rw [fderiv_apply_coordVec (hdA y)] <;>
      simp [A, G, Function.update_of_ne]
  have hγinv : ∀ y, (γ y)⁻¹ = γ' y := fun y => Matrix.inv_eq_right_inv (hγ.mul_inv y)
  -- The two potentials of the density.
  let φ := fun y => T (leftD A A' (coordVec 0) y * rightD γ γ' (coordVec 1) y)
  let ψ := fun y => T (rightD γ γ' (coordVec 2) y * leftD A A' (coordVec 0) y)
  have hφ : ContDiff ℝ 1 φ :=
    T.contDiff.comp ((hA.contDiff_leftD _).mul (hγ.contDiff_rightD _))
  have hψ : ContDiff ℝ 1 ψ :=
    T.contDiff.comp ((hγ.contDiff_rightD _).mul (hA.contDiff_leftD _))
  have hden : ∀ y, density T F F' (coordVec 0) (coordVec 1) (coordVec 2) y =
      fderiv ℝ ψ y (coordVec 1) - fderiv ℝ φ y (coordVec 2) := fun y => by
    have hz : ∀ z, leftD A A' (coordVec 1) z = 0 := fun z => by simp [leftD, (hA1 z).1]
    rw [hprod, hprod', density_mul T hA hγ hT _ _ _ (fun z => (hA1 z).2),
      traceCLM_commutator_eq_zero hU hγ]
    simp [hz, φ, ψ]
  -- The three sides of the triangle at a fixed parameter of the path.
  have hPQside : ∀ u s, φ ![u, s, 0] =
      T (deriv (fun r => (P u)⁻¹ * straightSeg (P u) (Q u) r) s *
        ((P u)⁻¹ * straightSeg (P u) (Q u) s)⁻¹ * ((P u)⁻¹ * deriv P u)) := fun u s => by
    have e : ∀ r, γ ![u, r, 0] = (P u)⁻¹ * straightSeg (P u) (Q u) r := fun r => by
      simp only [γ, ← hA', hFx]
      simp [triangleMat_zero_right]
    simp only [φ, rightD, hα, hcurve hdγ (hc1 u 0 s), ← hγinv, e]
    exact hT _ _
  have hPRside : ∀ u x, φ ![u, x, x] + ψ ![u, x, x] =
      T (deriv (fun r => (P u)⁻¹ * straightSeg (P u) (R u) r) x *
        ((P u)⁻¹ * straightSeg (P u) (R u) x)⁻¹ * ((P u)⁻¹ * deriv P u)) := fun u x => by
    have e : ∀ r, γ ![u, r, r] = (P u)⁻¹ * straightSeg (P u) (R u) r := fun r => by
      simp only [γ, ← hA', hFx]
      simp [triangleMat_diag]
    simp only [φ, ψ, hT (leftD A A' _ _), ← map_add, ← add_mul, rightD, hα]
    rw [hcurve hdγ (hc12 u x), ← hγinv]
    simp only [e]
  have hQRside : ∀ u t, ψ ![u, 1, t] =
      T (deriv (fun r => (Q u)⁻¹ * straightSeg (Q u) (R u) r) t *
        ((Q u)⁻¹ * straightSeg (Q u) (R u) t)⁻¹ * ((Q u)⁻¹ * deriv Q u)) := fun u t => by
    let x₀ : Fin 3 → ℝ := ![u, 1, 0]
    let x₁ : Fin 3 → ℝ := ![u, 1, t]
    have hFQ : ∀ a, F ![a, 1, 0] = Q a := fun a => by
      rw [hFx]; simp [triangleMat_zero_right, straightSeg_one]
    have hQ : (Q u)⁻¹ = γ' x₀ * A' x₀ := by
      rw [← hFQ]
      exact (Matrix.inv_eq_left_inv (hF.inv_mul _)).trans (congrFun hprod' _)
    have hseg : ∀ r,
        (Q u)⁻¹ * straightSeg (Q u) (R u) r = γ' x₀ * γ ![u, 1, r] := fun r => by
      rw [hQ, mul_assoc]
      simp only [γ, ← hA', hFx, x₀]
      simp [triangleMat_one_left]
    have hd : deriv (fun r => γ' x₀ * γ ![u, 1, r]) t =
        γ' x₀ * fderiv ℝ γ x₁ (coordVec 2) :=
      (((hdγ _).hasFDerivAt.comp_hasDerivAt t (hc2 u 1 t)).const_mul (γ' x₀)).deriv
    have hinv : (γ' x₀ * γ ![u, 1, t])⁻¹ = γ' x₁ * γ x₀ := Matrix.inv_eq_right_inv (by
      rw [mul_assoc, ← mul_assoc (γ ![u, 1, t]), hγ.mul_inv, one_mul, hγ.inv_mul])
    have hdQ : deriv Q u = fderiv ℝ F x₀ (coordVec 0) :=
      ((hcurve (fun y => hF.differentiableAt y) (hc0 1 0 u)).trans
        (congrArg (fun g => deriv g u) (funext hFQ))).symm
    have hlog : (Q u)⁻¹ * deriv Q u =
        leftD (fun y => A y * γ y) (fun y => γ' y * A' y) (coordVec 0) x₀ := by
      rw [hdQ, hQ, hprod]; rfl
    simp only [hseg, hd, hinv, hlog]
    rw [traceCLM_base_change hA hγ hU]
    simp only [ψ, x₀, x₁, hα]
    rfl
  -- Green's formula on every triangle.
  have hgreen : ∀ u, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
      density T F F' (coordVec 0) (coordVec 1) (coordVec 2) ![u, s, t] =
      (∫ t in (0 : ℝ)..1, ψ ![u, 1, t]) + (∫ s in (0 : ℝ)..1, φ ![u, s, 0]) -
        ∫ x in (0 : ℝ)..1, (φ ![u, x, x] + ψ ![u, x, x]) := fun u => by
    have hl : ContDiff ℝ 1 fun z : ℝ × ℝ => (![u, z.1, z.2] : Fin 3 → ℝ) :=
      contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop
    rw [← CubeTriangulation.integral_triangle_deriv_sub (p := fun s t => φ ![u, s, t])
      (q := fun s t => ψ ![u, s, t]) (hφ.comp hl) (hψ.comp hl)]
    refine intervalIntegral.integral_congr fun s _ =>
      intervalIntegral.integral_congr fun t _ => ?_
    show density T F F' _ _ _ ![u, s, t] = _
    rw [hden]
    exact congrArg₂ _
      (((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (hc1 u t s)).deriv.symm)
      (((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hc2 u s t)).deriv.symm)
  have hint : ∀ {g : ℝ → ℝ → ℂ}, Continuous (Function.uncurry g) →
      IntervalIntegrable (fun u => ∫ t in (0 : ℝ)..1, g u t) volume 0 1 := fun hg =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
      ).intervalIntegrable _ _
  have h1 : Continuous (Function.uncurry fun u t => ψ ![u, 1, t]) :=
    hψ.continuous.comp (by fun_prop)
  have h2 : Continuous (Function.uncurry fun u s => φ ![u, s, 0]) :=
    hφ.continuous.comp (by fun_prop)
  have h3 : Continuous (Function.uncurry fun u x => φ ![u, x, x] + ψ ![u, x, x]) :=
    (hφ.continuous.comp (by fun_prop)).add (hψ.continuous.comp (by fun_prop))
  show ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
    density T F F' (coordVec 0) (coordVec 1) (coordVec 2) ![u, s, t] = _
  rw [intervalIntegral.integral_congr fun u _ => hgreen u,
    intervalIntegral.integral_sub ((hint h1).add (hint h2)) (hint h3),
    intervalIntegral.integral_add (hint h1) (hint h2)]
  simp only [straightPairing, hQRside, hPQside, hPRside]
  simp only [T]
  abel

end Ptolemy

end
