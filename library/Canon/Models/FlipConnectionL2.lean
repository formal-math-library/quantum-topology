import Canon.Skein.Cluster.QuantumEnsemble.Intertwiner

noncomputable section

open MeasureTheory

namespace FlipConnectionL2

open ClusterAlgebra

/-- The unitary `L²(ℝ^I) → L²(ℝ^J)`, `f ↦ (b ↦ f (b ∘ σ))`, of a bijection of coordinates
`σ : I ≃ J`. -/
def transportL2 {I J : Type} [Fintype I] [Fintype J] (σ : I ≃ J) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 J :=
  Lp.compMeasurableEquiv (MeasurableEquiv.arrowCongr' σ.symm (.refl ℝ))
    (volume_preserving_arrowCongr' _ _ (.id volume))

/-- The unit box `∏_j (o_j, o_j + 1)` of `ℝ^I` at the corner `o`. -/
def unitBox {I : Type} (o : I → ℝ) : Set (I → ℝ) := Set.univ.pi fun j => Set.Ioo (o j) (o j + 1)

/-- A unit box is measurable. -/
theorem measurableSet_unitBox {I : Type} [Fintype I] (o : I → ℝ) : MeasurableSet (unitBox o) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- A unit box has volume `1`. -/
theorem volume_unitBox {I : Type} [Fintype I] (o : I → ℝ) : volume (unitBox o) = 1 := by
  rw [unitBox, Real.volume_pi_Ioo]
  simp only [add_sub_cancel_left, ENNReal.ofReal_one, Finset.prod_const_one]

/-- The indicator of the unit box at `o`, as a vector of `L²(ℝ^I)`. -/
def boxVector {I : Type} [Fintype I] (o : I → ℝ) : logFeedL2 I :=
  indicatorConstLp 2 (measurableSet_unitBox o) (by rw [volume_unitBox]; exact ENNReal.one_ne_top)
    (1 : ℂ)

/-- The indicator of a unit box has norm `1`. -/
theorem norm_boxVector {I : Type} [Fintype I] (o : I → ℝ) : ‖boxVector o‖ = 1 := by
  rw [boxVector, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, measureReal_def,
    volume_unitBox]
  simp only [norm_one, ENNReal.toReal_one, Real.one_rpow, mul_one]

/-- Unit boxes whose corners differ by at least `1` in one coordinate are disjoint. -/
theorem disjoint_unitBox {I : Type} {o o' : I → ℝ} (i : I) (h : o i + 1 ≤ o' i) :
    Disjoint (unitBox o) (unitBox o') := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 := (hx i (Set.mem_univ i)).2
  have h2 := (hx' i (Set.mem_univ i)).1
  linarith

/-- The indicators of two disjoint unit boxes are orthogonal in `L²(ℝ^I)`. -/
theorem inner_boxVector_eq_zero {I : Type} [Fintype I] {o o' : I → ℝ}
    (h : Disjoint (unitBox o) (unitBox o')) : inner ℂ (boxVector o) (boxVector o') = 0 := by
  rw [boxVector, L2.inner_indicatorConstLp_eq_setIntegral_inner]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume) (c := (1 : ℂ))
    (hs := measurableSet_unitBox o')
    (hμs := by rw [volume_unitBox]; exact ENNReal.one_ne_top)] with x hx hxo
  rw [boxVector, hx, Set.indicator_of_notMem (Set.disjoint_left.1 h hxo), inner_zero_right]

/-- For `I` nonempty, `L²(ℝ^I)` has two nonzero orthogonal vectors: it is not a line. -/
theorem exists_orthogonal_pair (I : Type) [Fintype I] [Nonempty I] :
    ∃ u v : logFeedL2 I, u ≠ 0 ∧ v ≠ 0 ∧ inner ℂ u v = 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨boxVector 0, boxVector (Pi.single i 1), fun h => ?_, fun h => ?_,
    inner_boxVector_eq_zero (disjoint_unitBox i ?_)⟩
  · simpa only [h, norm_zero, zero_ne_one] using norm_boxVector (I := I) 0
  · simpa only [h, norm_zero, zero_ne_one] using norm_boxVector (Pi.single i (1 : ℝ))
  · simp only [Pi.zero_apply, zero_add, Pi.single_eq_same, le_refl]

end FlipConnectionL2
