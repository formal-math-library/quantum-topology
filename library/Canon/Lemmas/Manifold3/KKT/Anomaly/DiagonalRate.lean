/-
The form on the manifold that a graph gets from data on the blown-up diagonal.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.AnomalySeries
import Canon.Lemmas.Manifold3.KKT.Families.DirectionForm
import Canon.Lemmas.Manifold3.KKT.Stokes.FamilyBound
import Canon.Lemmas.Manifold3.KKT.Universality.RegionForm

/-!
# The rate of a graph on the diagonal

Where all vertices of a graph run together only the data on the diagonal is seen.  Over the time
and the common place the screens are the configurations of the directions in the framing, the
first vertex at the origin.  Integrating the product of the data of the edges over one screen for
each ray gives a three-form in the place for each value of the parameter; its integral over the
manifold is the rate with which the graph changes along a family.

## Main definitions

* `Manifold3.KKT.dataEdgeForm`: the data of one edge on a screen.
* `Manifold3.KKT.diagonalValue`: the integral over the screens.
* `Manifold3.KKT.diagonalForm`: the same as a form of top degree on configurations of one point.

## Main results

* `Manifold3.KKT.isLinearTopForm_diagonalForm`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Jacobi Jacobi.PointClusters

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : Type*}

/-- The data at the direction of an edge on a screen, in the parameter, the place and the
screen. -/
def dataEdgeForm (B : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (t : ℝ) (x : M) (p : V × Fin 3 → V × Fin 3) (u : V → R3) (h : V × Fin 3) :
    (ℝ × R3) × (V → R3) →ₗ[ℝ] (ℝ × R3) × (V → R3) →ₗ[ℝ] ℝ :=
  let L : (ℝ × R3) × (V → R3) →ₗ[ℝ] ℝ × (R3 × R3) :=
    ((LinearMap.fst ℝ ℝ R3).comp (LinearMap.fst ℝ (ℝ × R3) (V → R3))).prod
      (((LinearMap.snd ℝ ℝ R3).comp (LinearMap.fst ℝ (ℝ × R3) (V → R3))).prod
        ((edgeDifference p h).comp (LinearMap.snd ℝ (ℝ × R3) (V → R3))))
  (twoFormBilin (show (ℝ × (R3 × R3)) [⋀^Fin 2]→L[ℝ] ℝ from
    B (t, x, edgeDifference p h u))).toLinearMap₁₂.compl₁₂ L L

theorem dataEdgeForm_apply (B : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (t : ℝ) (x : M) (p : V × Fin 3 → V × Fin 3) (u : V → R3) (h : V × Fin 3)
    (X Z : (ℝ × R3) × (V → R3)) :
    dataEdgeForm B t x p u h X Z = B (t, x, edgeDifference p h u)
      ![(X.1.1, X.1.2, edgeDifference p h X.2), (Z.1.1, Z.1.2, edgeDifference p h Z.2)] := by
  exact twoFormBilin_apply (X := ℝ × (R3 × R3)) _ _ _

/-- The direction of the parameter followed by three directions of places. -/
def rateDirections (v : Fin 3 → R3) : Fin 4 → ℝ × R3 :=
  Fin.cons (1, 0) fun i => (0, v i)

/-- The normalised product of the data over the edges of a graph, integrated over the screens with
the first vertex at the origin, on the parameter and three directions at a place. -/
def diagonalValue (B : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ) :
    {k : ℕ} → Diagram (Fin k) Empty → ℝ → M → (Fin 3 → R3) → ℝ
  | 0, _, _, _, _ => 0
  | _ + 1, D, t, x, v => ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∫ y in screenWindow 0,
      screenValue 0 (slotPair_involutive D) (mem_tailSlots_iff D)
        (dataEdgeForm B t x D.slotPair (screenOf 0 y)) (gaugeSlope (screenOf 0 y))
        (rateDirections v)

/-- The rate of a graph before the integration over the place. -/
def diagonalForm (B : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    {k : ℕ} (D : Diagram (Fin k) Empty) (t : ℝ) (x : Fin 1 → M) (u : Fin 1 × Fin 3 → R3) : ℝ :=
  diagonalValue B D t (x 0) fun i => u (0, i)

/-- An alternating function of four vectors, the first fixed, follows an endomorphism of the
space of the last three by its determinant. -/
theorem screenValue_rateDirections [Fintype V] [DecidableEq V] {p : V × Fin 3 → V × Fin 3}
    {T : Finset (V × Fin 3)} (a : V) (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (β : V × Fin 3 → (ℝ × R3) × (V → R3) →ₗ[ℝ] (ℝ × R3) × (V → R3) →ₗ[ℝ] ℝ)
    (ρ : (V → R3) →ₗ[ℝ] ℝ) (G : R3 →ₗ[ℝ] R3) (v : Fin 3 → R3) :
    screenValue a hp hT β ρ (rateDirections fun i => G (v i)) =
      LinearMap.det G * screenValue a hp hT β ρ (rateDirections v) := by
  classical
  -- the value as an alternating function of the three directions
  set w₀ : V × Fin 3 → (ℝ × R3) × (V → R3) :=
    fun c => (ρ (screenVector c) • ((1 : ℝ), (0 : R3)), screenVector c) with hw₀
  have key : ∀ v : Fin 3 → R3, screenValue a hp hT β ρ (rateDirections v) =
      edgeForm hp hT β fun c => if c.1 = a then ((0, v c.2), 0) else w₀ c := fun v => by
    refine congrArg (edgeForm hp hT β) (funext fun c => ?_)
    by_cases h : c.1 = a
    · simp only [frameVector, if_pos h, rateDirections, Fin.cons_succ]
    · simp only [frameVector, if_neg h, rateDirections, Fin.cons_zero, hw₀]
  set Φ : R3 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
    { toFun := fun v => edgeForm hp hT β fun c => if c.1 = a then ((0, v c.2), 0) else w₀ c
      map_update_add' := fun v i x y => by
        have e : ∀ z : R3, (fun c => if c.1 = a then ((((0 : ℝ), Function.update v i z c.2), 0) :
            (ℝ × R3) × (V → R3)) else w₀ c) =
            Function.update (fun c => if c.1 = a then ((0, v c.2), 0) else w₀ c) (a, i)
              ((0, z), 0) := fun z => by
          funext c
          rcases eq_or_ne c (a, i) with rfl | hc
          · simp
          · rw [Function.update_of_ne hc]
            split_ifs with h
            · rw [Function.update_of_ne fun e => hc (Prod.ext h e)]
            · rfl
        simp only [e]
        rw [← AlternatingMap.map_update_add]
        simp
      map_update_smul' := fun v i r x => by
        have e : ∀ z : R3, (fun c => if c.1 = a then ((((0 : ℝ), Function.update v i z c.2), 0) :
            (ℝ × R3) × (V → R3)) else w₀ c) =
            Function.update (fun c => if c.1 = a then ((0, v c.2), 0) else w₀ c) (a, i)
              ((0, z), 0) := fun z => by
          funext c
          rcases eq_or_ne c (a, i) with rfl | hc
          · simp
          · rw [Function.update_of_ne hc]
            split_ifs with h
            · rw [Function.update_of_ne fun e => hc (Prod.ext h e)]
            · rfl
        simp only [e]
        rw [← AlternatingMap.map_update_smul]
        simp
      map_eq_zero_of_eq' := fun v i j h hij =>
        (edgeForm hp hT β).map_eq_zero_of_eq _ (i := (a, i)) (j := (a, j))
          (by simp [h]) fun e => hij (congrArg Prod.snd e) }
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [key, key]
  show Φ (G ∘ v) = _ * Φ v
  rw [Φ.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, smul_eq_mul]
  ring

/-- The rate before the integration is a form of top degree on one point. -/
theorem isLinearTopForm_diagonalForm
    (B : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    {k : ℕ} (D : Diagram (Fin k) Empty) (t : ℝ) :
    Diagram.IsLinearTopForm (diagonalForm B D t) := by
  intro x u G
  rw [Fin.prod_univ_one]
  cases k with
  | zero => simp [diagonalForm, diagonalValue]
  | succ k =>
    simp only [diagonalForm, diagonalValue]
    rw [mul_left_comm, ← integral_const_mul (LinearMap.det (G 0))]
    simp only [screenValue_rateDirections]

end Manifold3.KKT

end
