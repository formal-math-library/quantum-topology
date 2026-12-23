/-
Modes in the place of clocks.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LineRows
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedMultiples

/-!
# Modes in the place of clocks

The linearised equations along a surface with a page have two clocks. In their place there may be
two modes of the page, and then the complex structure turns the first one into the second one.

## Main definition

* `SeibergWitten.VortexEnd.AreClockModes`: modes in the place of two clocks.

## Main result

* `SeibergWitten.VortexEnd.AreClockModes.congr`: the complex structure matters only near the clocks.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The modes `G i` may take the place of the two clocks** `w i η i`: the equations have the same
signs with both. The complex structure turns one mode into the other one, and they are where the
clocks are. -/
structure AreClockModes (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (w : Fin 2 → ℝ → ℝ)
    (η : Fin 2 → Y → Fin 3 → ℝ) (A φ : ℝ → ℝ → Y → ℍ[ℝ]) (G : Fin 2 → ℝ → ℝ → Y → SpinorPair) :
    Prop where
  tendsto_pathMean : Tendsto (fun ρ => pathMean e fun t y =>
    turnPair (v t y) (direction he u y) (G 0 ρ t y) + G 1 ρ t y) atTop (𝓝 0)
  tendsto_smul (i : Fin 2) {β : ℝ → Y → ℝ} (hβ : HasBoundedDerivs e β)
    (h : ∀ t, ∀ y ∈ tsupport (η i), β t y = 0) :
    Tendsto (fun ρ => pathMean e fun t y => β t y • G i ρ t y) atTop (𝓝 0)
  haveSameSigns : ∃ ε > 0, ∀ᶠ ρ in atTop, (∀ i, IsTestField univ (G i ρ)) ∧
    HaveSameSigns he u ε (A ρ) (φ ρ) (fun i => clockField he (w i) (η i)) fun i => G i ρ

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v' : ℝ → Y → Fin 3 → ℝ} {w : Fin 2 → ℝ → ℝ}
  {η : Fin 2 → Y → Fin 3 → ℝ} {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {G : Fin 2 → ℝ → ℝ → Y → SpinorPair}

/-- **The complex structure matters only near the clocks.** -/
theorem AreClockModes.congr (h : AreClockModes he u v w η A φ G)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsSteady e v) (hv' : IsSteady e v')
    (hη : ∀ t, ∀ y ∈ tsupport (η 0), v' t y = v t y) :
    AreClockModes he u v' w η A φ G where
  __ := h
  tendsto_pathMean := by
    obtain ⟨ε, -, h1⟩ := h.haveSameSigns
    let β (i : Fin 3) (t : ℝ) (y : Y) : ℝ := v' t y i + -v t y i
    have hβ (i : Fin 3) : HasBoundedDerivs e (β i) :=
      ((hv'.add he (hv.clm he (-.id ℝ _))).clm he (.proj i)).toHasBoundedDerivs
    have h2 := h.tendsto_pathMean.add (tendsto_finsetSum Finset.univ fun i _ =>
      h.tendsto_smul 0 (hβ i) fun t y hy => by simp [β, hη t y hy])
    rw [Finset.sum_const_zero, add_zero] at h2
    refine squeeze_zero' (.of_forall fun _ => pathMean_nonneg _) ?_ h2
    filter_upwards [h1] with ρ h1
    have h3 (i : Fin 3) : IsCompactPath fun t y => β i t y • G 0 ρ t y :=
      (h1.1 0).isCompactPath.of_eq_zero
        ((hβ i).contMDiff.continuous.smul (h1.1 0).isCompactPath.1) fun t y h => by
          rw [h, smul_zero]
    have h4 : IsCompactPath fun t y =>
        turnPair (v t y) (direction he u y) (G 0 ρ t y) + G 1 ρ t y :=
      ((h1.1 0).turnPair hu hu0 hv.contMDiff).isCompactPath.add (h1.1 1).isCompactPath
    have h5 (i : Fin 3) : IsCompactPath fun t y => ‖β i t y • G 0 ρ t y‖ :=
      (h3 i).of_eq_zero (h3 i).1.norm fun t y h => by rw [h, norm_zero]
    have h6 : IsCompactPath fun t y => ‖turnPair (v t y) (direction he u y) (G 0 ρ t y) +
        G 1 ρ t y‖ := h4.of_eq_zero h4.1.norm fun t y h => by rw [h, norm_zero]
    have h7 := (h6.add (.sum Finset.univ fun i _ => h5 i)).pathMean_le_mul he zero_le_one
      (f := fun t y => turnPair (v' t y) (direction he u y) (G 0 ρ t y) + G 1 ρ t y)
      fun t y => ?_
    · rw [one_mul] at h7
      refine h7.trans ((h6.pathMean_add_le he (.sum Finset.univ fun i _ => h5 i)).trans
        (add_le_add ?_ ((IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => h5 i).trans_eq
          ?_)))
      all_goals simp [pathMean]
    · rw [one_mul, Real.norm_of_nonneg (by positivity)]
      have h8 : ‖imQ (fun i => β i t y)‖ ≤ ∑ i, |β i t y| := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [norm_imQ_sq, dotProduct]
        simp only [← sq, ← sq_abs (β _ t y), Fin.sum_univ_three]
        have k1 (i j : Fin 3) := mul_nonneg (abs_nonneg (β i t y)) (abs_nonneg (β j t y))
        linarith [k1 0 1, k1 0 2, k1 1 2]
      have h9 : turnPair (v' t y) (direction he u y) (G 0 ρ t y) =
          turnPair (v t y) (direction he u y) (G 0 ρ t y) +
            WithLp.toLp 2 ((G 0 ρ t y).fst * imQ (fun i => β i t y), 0) := by
        have k1 : v' t y = v t y + fun i => β i t y := funext fun i => by simp [β]
        rw [k1, VortexSurface.turnPair, VortexSurface.turnPair, imQ_add, mul_add,
          ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
      rw [h9, add_right_comm]
      refine norm_add_le_of_le le_rfl ?_
      rw [WithLp.norm_toLp_fst, norm_mul, ← Finset.sum_congr rfl fun i _ => (norm_smul _ _).symm,
        ← Finset.sum_mul, mul_comm]
      exact mul_le_mul h8 (WithLp.norm_fst_le _ _) (norm_nonneg _) (by positivity)

end SeibergWitten.VortexEnd
