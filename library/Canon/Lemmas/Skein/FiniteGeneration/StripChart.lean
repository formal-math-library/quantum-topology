/-
A fibre chart of a thickened surface which straightens the region between two graphs.
-/
import Canon.Lemmas.Skein.FiniteGeneration.PlaneChart
import Canon.Lemmas.Skein.FiniteGeneration.SwapPieces
import Canon.Lemmas.Skein.Fibred.AffineChart

/-!
# The chart which straightens the region between two graphs

Let `ε` be a plane chart of an oriented surface `F`, with coordinates `(x, y)`, and let
`x = A y` and `x = B y` be two disjoint graphs, `A < B`.  The map
`(ξ, t) ↦ ε (A t + ξ (B t - A t), σ t)`, `σ ≠ 0`, is again a plane chart; it carries the lines
`ξ = 0` and `ξ = 1` to the two graphs.  This file gives a chart `e` of `F` onto the plane over
which the thickened chart `(x, y, z) ↦ (e⁻¹ (x, y), z)` is a fibre chart of the thickened surface
and whose inverse is this map, or this map with the two graphs exchanged, according to the
orientation.  It is the chart in which the strip swap (`Skein.StripSwap.Strip`) is performed.

## Main results

* `Skein.IsPlaneChart.comp_between`: the map `(ξ, t) ↦ ε (A t + ξ (B t - A t), σ t)` is a plane
  chart.
* `Skein.IsPlaneChart.exists_isFibreChart_between`: the fibre chart over it.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.IsPlaneChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {ε : ℝ × ℝ → F}

/-- **Straightening the region between two graphs.**  Let `ε` be a plane chart and `A < B` two
smooth functions.  The map `(ξ, t) ↦ ε (A t + ξ (B t - A t), σ t)`, `σ ≠ 0`, is a plane chart:
it is `ε` after a diffeomorphism of the plane. -/
theorem comp_between (hε : IsPlaneChart I ε) {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hAB : ∀ t, A t < B t) {σ : ℝ} (hσ : σ ≠ 0) :
    IsPlaneChart I fun p : ℝ × ℝ => ε (A p.2 + p.1 * (B p.2 - A p.2), σ * p.2) := by
  have hne : ∀ t, B t - A t ≠ 0 := fun t => (sub_pos.2 (hAB t)).ne'
  -- the diffeomorphism of the plane
  let Ψ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
    { toFun := fun p => (A p.2 + p.1 * (B p.2 - A p.2), σ * p.2)
      invFun := fun q => ((q.1 - A (q.2 / σ)) / (B (q.2 / σ) - A (q.2 / σ)), q.2 / σ)
      left_inv := fun p => by
        have h1 : σ * p.2 / σ = p.2 := mul_div_cancel_left₀ _ hσ
        refine Prod.ext ?_ h1
        change (A p.2 + p.1 * (B p.2 - A p.2) - A (σ * p.2 / σ)) /
          (B (σ * p.2 / σ) - A (σ * p.2 / σ)) = p.1
        rw [h1, add_sub_cancel_left, mul_div_assoc, div_self (hne _), mul_one]
      right_inv := fun q => by
        refine Prod.ext ?_ (mul_div_cancel₀ _ hσ)
        change A (q.2 / σ) + (q.1 - A (q.2 / σ)) / (B (q.2 / σ) - A (q.2 / σ)) *
          (B (q.2 / σ) - A (q.2 / σ)) = q.1
        rw [div_mul_cancel₀ _ (hne _)]
        ring
      contMDiff_toFun := by
        have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.2 := hA.comp contDiff_snd
        have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => B p.2 := hB.comp contDiff_snd
        exact ((h1.add (contDiff_fst.mul (h2.sub h1))).prodMk
          (contDiff_const.mul contDiff_snd)).contMDiff
      contMDiff_invFun := by
        have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / σ := contDiff_snd.div_const σ
        have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => A (q.2 / σ) := hA.comp h0
        have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => B (q.2 / σ) := hB.comp h0
        exact (((contDiff_fst.sub h1).div (h2.sub h1) fun q => hne _).prodMk h0).contMDiff }
  refine ⟨hε.1.comp Ψ.injective, fun p => ?_⟩
  exact (Ψ.isLocalDiffeomorph p).comp I F (hε.2 (Ψ p))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- **The fibre chart which straightens the region between two graphs.**  Let `ε` be a plane
chart of the oriented surface `F` and `A < B` two smooth functions.  There is a chart `e` of `F`
onto the plane over which the thickened chart `(x, y, z) ↦ (e⁻¹ (x, y), z)` is a fibre chart of
the thickened surface, and whose inverse is the map `(ξ, t) ↦ ε (A t + ξ (B t - A t), σ t)` or,
when this map reverses the orientation, the map `(ξ, t) ↦ ε (B t + ξ (A t - B t), σ t)`, in which
the two graphs are exchanged. -/
theorem exists_isFibreChart_between (hε : IsPlaneChart I ε) (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAB : ∀ t, A t < B t) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e (StripSwap.thick e) ∧
        ((∀ v, e.symm v = ε (A (v 1) + v 0 * (B (v 1) - A (v 1)), σ * v 1)) ∨
          ∀ v, e.symm v = ε (B (v 1) + v 0 * (A (v 1) - B (v 1)), σ * v 1)) := by
  set ε' : ℝ × ℝ → F := fun p => ε (A p.2 + p.1 * (B p.2 - A p.2), σ * p.2) with hε'def
  have hε' : IsPlaneChart I ε' := hε.comp_between hA hB hAB hσ
  obtain ⟨e, ψ, hfib, hsrc, hψ, he1, he0⟩ := hε'.exists_isFibreChart hE o
  have hthick : ψ = StripSwap.thick e := funext hψ
  rcases he0 with he0 | he0
  · -- the chart preserves the orientation
    refine ⟨e, hthick ▸ hfib, Or.inl fun v => ?_⟩
    have hx : ε' (v 0, v 1) ∈ e.source := by
      rw [hsrc]
      exact mem_range_self _
    have hev : e (ε' (v 0, v 1)) = v := by
      ext i
      fin_cases i
      · simp [he0, hε'.planeCoord_apply]
      · simp [he1, hε'.planeCoord_apply]
    calc e.symm v = e.symm (e (ε' (v 0, v 1))) := by rw [hev]
      _ = ε' (v 0, v 1) := e.left_inv hx
  · -- the chart reverses the orientation: translate the mirrored chart
    have hneg : ∀ v, e.symm v = ε' (-v 0, v 1) := by
      intro v
      have hx : ε' (-v 0, v 1) ∈ e.source := by
        rw [hsrc]
        exact mem_range_self _
      have hev : e (ε' (-v 0, v 1)) = v := by
        ext i
        fin_cases i
        · simp [he0, hε'.planeCoord_apply]
        · simp [he1, hε'.planeCoord_apply]
      calc e.symm v = e.symm (e (ε' (-v 0, v 1))) := by rw [hev]
        _ = ε' (-v 0, v 1) := e.left_inv hx
    have hdet : 0 < ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
      simp [ContinuousLinearMap.det]
    have hvert : Reidemeister.shadowL ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) = 0 := by
      ext k
      fin_cases k <;> simp
    obtain ⟨e', he'⟩ := hfib.exists_comp_affine (ContinuousLinearEquiv.refl ℝ _) hvert hdet
      (-(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) one_pos
    have hψ' : ∀ q : EuclideanSpace ℝ (Fin 3),
        ψ (-(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
          (1 : ℝ) • (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) q) =
          (e.symm !₂[q 0 - 1, q 1], q 2) := by
      intro q
      rw [hψ]
      refine Prod.ext (congrArg e.symm ?_) ?_
      · ext i
        fin_cases i
        · simp
          ring
        · simp
      · simp
    have hsymm' : ∀ v, e'.symm v = e.symm !₂[v 0 - 1, v 1] := by
      intro v
      have h1 := he'.proj !₂[v 0, v 1, 0]
      rw [hψ'] at h1
      have h2 : (!₂[(!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) 0,
          (!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) = v := by
        ext i
        fin_cases i <;> simp
      rw [h2] at h1
      rw [← h1]
      simp
    refine ⟨e', ?_, Or.inr fun v => ?_⟩
    · have h3 : StripSwap.thick e' = fun q =>
          ψ (-(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
            (1 : ℝ) • (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) q) := by
        funext q
        rw [hψ', StripSwap.thick, hsymm']
        simp
      rw [h3]
      exact he'
    · rw [hsymm', hneg]
      change ε (A _ + _ * (B _ - A _), σ * _) = _
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2
      ring

end Skein.IsPlaneChart
