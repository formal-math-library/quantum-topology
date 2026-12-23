import Canon.Lemmas.KZ.LoopHolonomyEnveloping
import Canon.Lemmas.Published5.PathHolonomy
import Canon.Lemmas.Published5.PiecewiseSmooth

/-!
# The holonomy and the homotopy classes of paths

The formal Knizhnik–Zamolodchikov connection with values in the chord diagrams is flat. So the
holonomy of a piecewise smooth path of configurations depends only on the homotopy class with fixed
ends, and that of a path followed by another path is the product.

## Main results

* `Published5.isAlgFlat_chords`: flatness.
* `Published5.pathHolonomy_eq_of_homotopic`: homotopic paths.
* `Published5.pathHolonomy_trans`: a path followed by another path.
-/

open Set StrandChord GradedCompletion

namespace Published5

variable {n : ℕ}

/-- The form of the formal Knizhnik–Zamolodchikov equation with values in the chord diagrams is
flat. -/
theorem isAlgFlat_chords (n : ℕ) : FlatTransport.IsAlgFlat KZ.increasingPairForm
    (fun q : KZ.IncreasingPair n =>
      MulOpposite.op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord q.1.1 q.1.2)))
    (KZ.distinctTuples n) := by
  have he : ∀ q : KZ.IncreasingPair n, KZ.increasingPairForm q = fun z =>
      (2 : ℂ) • KZ.pairForm q.1 z := fun q => by
    funext z
    refine ContinuousLinearMap.ext fun u => ?_
    rw [smul_apply, KZ.increasingPairForm_apply, KZ.pairForm_apply, smul_eq_mul]
    ring
  refine ⟨fun q z hz => ?_, fun q z hz u v => ?_, fun z hz u v => ?_⟩
  · rw [he]
    exact ((KZ.hasFDerivAt_pairForm hz q.1).1.const_smul (2 : ℂ)).differentiableWithinAt
  · rw [he, fderiv_fun_const_smul (KZ.hasFDerivAt_pairForm hz q.1).1]
    exact congrArg ((2 : ℂ) • ·) ((KZ.hasFDerivAt_pairForm hz q.1).2 u v)
  · have hs : ∀ x : Fin n → ℂ, ∑ q : KZ.IncreasingPair n, KZ.increasingPairForm q z x •
          MulOpposite.op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord q.1.1 q.1.2)) =
        MulOpposite.op ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∑ e ∈ (Finset.univ : Finset (Fin n)).offDiag with e.1 < e.2,
            ((x e.1 - x e.2) / (z e.1 - z e.2)) •
              ChordAlgebra.of ℂ (Fin n) (Diagram.chord e.1 e.2)) := fun x => by
      rw [Finset.smul_sum, Finset.op_sum, Finset.sum_subtype _
        (p := fun e : Fin n × Fin n => e.1 < e.2) fun e => ?_]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [KZ.increasingPairForm_apply, smul_smul, MulOpposite.op_smul]
      · simpa using fun h : e.1 < e.2 => h.ne
    rw [hs, hs]
    exact ((((ChordAlgebra.commute_sum_dlog Finset.univ z u v (hz.injOn)).smul_left _).smul_right
      _).op)

/-- The terms of the holonomy of a curve are the terms of the transport of the flat form, in the
opposite algebra. -/
theorem component_pathHolonomy_eq_unop {c : ℝ → Fin n → ℂ} (hc : FlatTransport.IsCurve c 0 1)
    (h : MapsTo c (Icc 0 1) (KZ.distinctTuples n)) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) m (pathHolonomy n c) =
      MulOpposite.unop (PowerSeries.coeff m (FlatTransport.algTransport KZ.increasingPairForm
        (fun q : KZ.IncreasingPair n =>
          MulOpposite.op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord q.1.1 q.1.2)))
        (KZ.distinctTuples n) c)) := by
  rw [(isAlgFlat_chords n).algTransport_eq_algSeries (KZ.isOpen_distinctTuples n) hc h,
    FlatTransport.algSeries, PowerSeries.coeff_mk, component_pathHolonomy, KZ.seriesTerm]
  refine congrArg MulOpposite.unop (Finset.sum_congr rfl fun v _ => ?_)
  rw [KZ.iteratedIntegral_pullbackCoeff]
  rfl

variable {x y z : TopCat.configurationSpace (Fin n) ℂ}

/-- **Homotopy invariance.** Piecewise smooth paths of configurations that are homotopic with fixed
ends have the same holonomy. -/
theorem pathHolonomy_eq_of_homotopic {γ δ : Path x y} (h : γ.Homotopic δ)
    (hγ : KZ.IsPiecewiseSmooth (KZ.pathPoints γ) 0 1)
    (hδ : KZ.IsPiecewiseSmooth (KZ.pathPoints δ) 0 1) :
    pathHolonomy n (KZ.pathPoints γ) = pathHolonomy n (KZ.pathPoints δ) := by
  obtain ⟨F⟩ := h
  have key := (isAlgFlat_chords n).algTransport_eq_of_homotopy (KZ.isOpen_distinctTuples n)
    (H := fun q : ℝ × ℝ => (F (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2)).1)
    (by fun_prop) (fun q _ => (F _).2) (fun s _ => by simp) (fun s _ => by simp)
  have e : ∀ ε : Path x y, KZ.pathPoints ε =
      fun t => (ε (projIcc 0 1 zero_le_one t)).1 := fun ε => rfl
  refine GradedCompletion.ext fun m => ?_
  rw [component_pathHolonomy_eq_unop hγ.isCurve (KZ.mapsTo_pathPoints γ _),
    component_pathHolonomy_eq_unop hδ.isCurve (KZ.mapsTo_pathPoints δ _), e, e]
  simpa using congrArg (fun s => MulOpposite.unop (PowerSeries.coeff m s)) key

/-- **A path followed by another path.** The holonomy is the product, with the later path on the
left. -/
theorem pathHolonomy_trans {γ : Path x y} {δ : Path y z}
    (hγ : KZ.IsPiecewiseSmooth (KZ.pathPoints γ) 0 1)
    (hδ : KZ.IsPiecewiseSmooth (KZ.pathPoints δ) 0 1) :
    pathHolonomy n (KZ.pathPoints (γ.trans δ)) =
      pathHolonomy n (KZ.pathPoints δ) * pathHolonomy n (KZ.pathPoints γ) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, KZ.pathPoints (γ.trans δ) (t / 2) = KZ.pathPoints γ t := by
    intro t ht
    have h2 : t / 2 ∈ unitInterval := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [KZ.pathPoints, Path.extend_apply _ h2, Path.trans_apply]
    rw [dif_pos (show t / 2 ≤ 1 / 2 by linarith [ht.2]), Path.extend_apply _ ht]
    congr 2
    exact Subtype.ext (mul_div_cancel₀ t two_ne_zero)
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, KZ.pathPoints (γ.trans δ) ((1 + t) / 2) = KZ.pathPoints δ t := by
    intro t ht
    have h2 : (1 + t) / 2 ∈ unitInterval := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [KZ.pathPoints, Path.extend_apply _ h2, Path.trans_apply]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [dif_pos (by norm_num), Path.extend_zero]
      simp
    · rw [dif_neg (by simp; linarith), Path.extend_apply _ ht]
      congr 2
      exact Subtype.ext (by simp; ring)
  have h3 : FlatTransport.IsCurve (KZ.pathPoints (γ.trans δ)) 0 (1 / 2) := by
    have h4 := hγ.isCurve.comp_affine two_pos 0
    norm_num at h4
    refine h4.congr fun t ht => ?_
    rw [← h1 (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_div_cancel_left₀ t two_ne_zero]
  have h5 : FlatTransport.IsCurve (KZ.pathPoints (γ.trans δ)) (1 / 2) 1 := by
    have h4 := hδ.isCurve.comp_affine two_pos (-1)
    norm_num at h4
    refine h4.congr fun t ht => ?_
    rw [← h2 (2 * t + -1) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    ring
  have key := (isAlgFlat_chords n).algTransport_eq_mul (KZ.isOpen_distinctTuples n)
    (KZ.continuous_pathPoints γ).continuousOn (KZ.mapsTo_pathPoints γ _)
    (KZ.continuous_pathPoints δ).continuousOn (KZ.mapsTo_pathPoints δ _)
    (KZ.continuous_pathPoints _).continuousOn (KZ.mapsTo_pathPoints _ _) h1 h2
  refine GradedCompletion.ext fun m => ?_
  rw [component_mul, component_pathHolonomy_eq_unop (h3.trans h5) (KZ.mapsTo_pathPoints _ _), key,
    PowerSeries.coeff_mul, Finset.unop_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_pathHolonomy_eq_unop hγ.isCurve (KZ.mapsTo_pathPoints γ _),
    component_pathHolonomy_eq_unop hδ.isCurve (KZ.mapsTo_pathPoints δ _), MulOpposite.unop_mul]
  rfl

end Published5
