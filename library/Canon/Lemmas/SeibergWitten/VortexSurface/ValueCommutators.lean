/-
Commutators of the linearised Seiberg-Witten equations with linear maps that come to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.ValueMaps

/-!
# Commutators with linear maps that come to rest

Let linear maps of the values commute with the symbol of the linearised Seiberg-Witten equations,
and let them come to rest.  Then their commutators with the equations come to rest, too.  The limits
are the commutators with the limits, and everything depends continuously on the linear maps and
their derivatives.

## Main results

* `SeibergWitten.VortexSurface.comp_valueCommutator_add`: inverse linear maps.
* `SeibergWitten.VortexSurface.IsSteady.tendsto_valueCommutator`: **the limits.**
* `SeibergWitten.VortexSurface.continuous_valueCommutator`: families of linear maps.
-/

open Filter FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Manifold Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {s : ℝ} {A A' : ℝ → Y → SpinorPair →L[ℝ] SpinorPair}

/-- The commutators with linear maps and their inverses. -/
theorem comp_valueCommutator_add {t : ℝ} {y : Y}
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair)
      (fun p : ℝ × Y => A p.1 p.2) (t, y))
    (hA' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair)
      (fun p : ℝ × Y => A' p.1 p.2) (t, y))
    (h : ∀ k W, A t y (pathSymbol s (unit k) W) = pathSymbol s (unit k) (A t y W))
    (h' : ∀ k W, A' t y (pathSymbol s (unit k) W) = pathSymbol s (unit k) (A' t y W))
    (hi : ∀ t y, A t y ∘L A' t y = .id ℝ SpinorPair) :
    A t y ∘L valueCommutator he u s A' t y + valueCommutator he u s A t y ∘L A' t y = 0 := by
  refine ContinuousLinearMap.ext fun W => ?_
  have hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun _ : ℝ × Y => W) (t, y) :=
    mdifferentiableAt_const
  have h1 := pathHessian_clm_apply (he := he) (u := u) (V := fun t y => A' t y W) hA
    (hA'.clm_apply hW) h
  have h2 := pathHessian_clm_apply (he := he) (u := u) (V := fun _ _ => W) hA' hW h'
  have h3 : (fun t y => A t y (A' t y W)) = fun _ _ => W := funext₂ fun t y =>
    DFunLike.congr_fun (hi t y) W
  have h4 (X : SpinorPair) : A t y (A' t y X) = X := DFunLike.congr_fun (hi t y) X
  rw [h3, h2, map_add, h4, add_assoc, left_eq_add] at h1
  exact h1

/-- The commutators with static linear maps are static. -/
theorem valueCommutator_const (B : Y → SpinorPair →L[ℝ] SpinorPair) (t : ℝ) :
    valueCommutator he u s (fun _ => B) t = valueCommutator he u s (fun _ => B) 0 := by
  have h1 (k : Fin 4) (y : Y) : pathDeriv e (fun _ => B) t y (unit k) =
      pathDeriv e (fun _ => B) 0 y (unit k) := by
    simp only [pathDeriv, deriv_const]
  funext y
  simp only [valueCommutator, h1]

theorem valueCommutator_id : valueCommutator he u s (fun _ _ => .id ℝ SpinorPair) = 0 := by
  funext t y
  have h1 (k : Fin 4) : pathDeriv e (fun _ (_ : Y) => ContinuousLinearMap.id ℝ SpinorPair) t y
      (unit k) = 0 := pathDeriv_const _ _
  simp only [valueCommutator, h1, ContinuousLinearMap.comp_zero, Finset.sum_const_zero,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, sub_self, add_zero]
  rfl

/-- Combinations of products depend continuously on the factors. -/
private theorem continuous_combination {R Z : Type*} [NormedRing R] [TopologicalSpace Z] {a : Z → R}
    {b : Fin 4 → Z → R} (ha : Continuous a) (hb : ∀ k, Continuous (b k)) (T : R) (S : Fin 4 → R) :
    Continuous fun z => ∑ k, S k * b k z + (T * a z - a z * T) :=
  (continuous_finsetSum _ fun k _ => continuous_const.mul (hb k)).add
    ((continuous_const.mul ha).sub (ha.mul continuous_const))

variable [CompactSpace Y]

/-- The limits of the commutators. -/
theorem IsSteady.tendsto_valueCommutator (h : IsSteady e A) {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) {B : Y → SpinorPair →L[ℝ] SpinorPair}
    (hB : ∀ y, Tendsto (fun t => A t y) l (𝓝 (B y))) (y : Y) :
    Tendsto (fun t => VortexSurface.valueCommutator he u s A t y) l
      (𝓝 (VortexSurface.valueCommutator he u s (fun _ => B) 0 y)) := by
  have h1 : Continuous fun p : (SpinorPair →L[ℝ] SpinorPair) ×
      (Fin 4 → SpinorPair →L[ℝ] SpinorPair) => ∑ k, symbolBilin s (unit k) ∘L p.2 k +
        (sliceTerm u 0 he y ∘L p.1 - p.1 ∘L sliceTerm u 0 he y) := by
    fun_prop
  have h2 := (h1.tendsto _).comp
    ((hB y).prodMk_nhds (tendsto_pi_nhds.2 fun k => h.tendsto_pathDeriv_unit he hl hB k y))
  exact h2

variable [T2Space Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
include hn

/-- The commutators come to rest. -/
theorem IsSteady.valueCommutator (h : IsSteady e A) : IsSteady e (valueCommutator he u s A) := by
  have h1 : IsSteady e fun _ => sliceTerm u 0 he := .const he
    (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩)
  exact (IsSteady.sum he Finset.univ fun k => (h.pathDeriv he k).clm he
    (.compL ℝ SpinorPair SpinorPair SpinorPair (symbolBilin s (unit k)))).add he
      ((h1.bilin he h (.compL ℝ SpinorPair SpinorPair SpinorPair)).sub he
        (h.bilin he h1 (.compL ℝ SpinorPair SpinorPair SpinorPair)))

/-- The commutators depend continuously on the linear maps and their derivatives. -/
theorem continuous_valueCommutator {Z : Type*} [TopologicalSpace Z]
    {A : Z → ℝ → Y → SpinorPair →L[ℝ] SpinorPair} (h : ∀ z, IsSteady e (A z))
    (h0 : Continuous fun z => (h z).boundedPath)
    (h1 : ∀ k, Continuous fun z => ((h z).pathDeriv he k).boundedPath) :
    Continuous fun z => ((h z).valueCommutator (s := s) hn).boundedPath := by
  let S (k : Fin 4) : C(Y, SpinorPair →L[ℝ] SpinorPair) := .const Y (symbolBilin s (unit k))
  let T : C(Y, SpinorPair →L[ℝ] SpinorPair) := ⟨sliceTerm u 0 he,
    (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩).continuous⟩
  refine (continuous_combination (R := ℝ →ᵇ C(Y, SpinorPair →L[ℝ] SpinorPair)) h0 h1 (.const ℝ T)
    fun k => .const ℝ (S k)).congr fun z => BoundedContinuousFunction.ext fun t =>
      ContinuousMap.ext fun y => ?_
  rw [IsSteady.boundedPath_apply, valueCommutator, Fin.sum_univ_four, Fin.sum_univ_four]
  rfl

end SeibergWitten.VortexSurface
