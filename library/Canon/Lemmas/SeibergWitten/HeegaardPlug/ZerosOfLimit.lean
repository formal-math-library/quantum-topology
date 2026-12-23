/-
Solutions whose zeros tend to a closed set.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLimit
import Canon.Lemmas.SeibergWitten.LargeField.LocalMass
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroLimit

/-!
# No zeros off their limit

If the zeros of a sequence of solutions for one field of the plug tend to those of each section that
vanishes on a closed set, then the solutions have no zeros near the other points.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyAt.eventually_notMem_smallSet`
* `SeibergWitten.HeegaardPlug.IsFieldSequence.eventually_notMem_smallSet`
-/

open Filter Set Topology SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ}
  {R : PathSequence o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A function with bounded derivatives that is one near a point and vanishes on a closed set. -/
private theorem exists_hasBoundedDerivs {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Z : Set (ℝ × M)}
    (hZ : IsClosed Z) {p : ℝ × M} (hp : p ∉ Z) : ∃ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ ∧
      (∀ q ∈ Z, σ q.1 q.2 = 0) ∧ ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 1 := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hZ.isOpen_compl.mem_nhds hp)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  let θ : ContDiffBump p.1 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) p.2).mem_iff.1 hV
  have h1 : HasBoundedDerivs e fun t _ => θ t := hasBoundedDerivs_time θ.contDiff (C := 1)
    (fun t => by rw [Real.norm_of_nonneg θ.nonneg]; exact θ.le_one) θ.hasCompactSupport.deriv
  refine ⟨fun t y => (θ t * χ y) • 1, (h1.prodMk he (hasBoundedDerivs_const he χ.contMDiff)).comp he
    (Φ := fun x : ℝ × ℝ => (x.1 * x.2) • (1 : ℍ[ℝ]))
      ((contDiff_fst.mul contDiff_snd).smul contDiff_const), fun q hq => ?_, ?_⟩
  · by_contra h
    have h2 := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 h).1
    have h3 : q.1 ∈ Function.support θ := h2.1
    rw [θ.support_eq] at h3
    exact hUV ⟨hδU h3, hχ (subset_tsupport _ h2.2)⟩ hq
  · filter_upwards [continuous_fst.continuousAt.eventually θ.eventuallyEq_one,
      continuous_snd.continuousAt.eventually χ.eventuallyEq_one] with q h2 h3
    rw [h2, h3]
    simp

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x} {E : ℝ} {r : ℕ → ℝ} {W : ℕ → ℝ → M → Fin 3 → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field M} {ψ : ℕ → ℕ} {Z : Set (ℝ × M)} {p : ℝ × M}

/-- **Steady solutions whose zeros tend to a closed set** have no zeros near other points. -/
theorem PathSequence.IsSteadyAt.eventually_notMem_smallSet (hp : R.IsSteadyAt D p.2)
    (hA : IsClosed A) (hFA : F.handles ⊆ A) (hψ : StrictMono ψ)
    (hR : ∀ i, R.strength i = r (ψ i) ∧ R.path i = scaledPath (r (ψ i)) (z (ψ i)))
    (hW : ∀ i t, ∀ x ∉ A, W i t x = r i • F.field x) (hZ : IsClosed Z)
    (hz : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ → (∀ p ∈ Z, σ p.1 p.2 = 0) →
      HasZeroLimit he u E r W σ z) (hpZ : p ∉ Z) (hpA : p.2 ∉ A) :
    ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ R.smallSet q.1 := by
  obtain ⟨σ, hσ, hσZ, hσp⟩ := exists_hasBoundedDerivs he hZ hpZ
  obtain ⟨N, O, v, hO, hpO, hOA, hv, hv1, hvN⟩ :=
    hp.exists_unit_field (hA.isOpen_compl.mem_nhds hpA)
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨B, hB, hpB, hBO⟩ := exists_compact_subset hO.isOpen hpO
  obtain ⟨κ, hκ, H⟩ := exists_isTamePathOn (he := (R.field N).isFrame)
    (R.contMDiff_direction_field N) (R.direction_field_self N) hv hv1 (b := 0) contMDiff_const
    hO.isOpen (K := B) (hB.isClosed.closure_eq.subset.trans hBO) (S := |p.1| + 2)
    (S' := |p.1| + 1) (by linarith) (by positivity)
  have h1 := (((hψ.tendsto_atTop.eventually ((hz σ hσ hσZ).eventually_isVacuumOff (1 / 16)
    (by norm_num))).and (R.tendsto_strength.eventually_ge_atTop (32 * κ))).and
      (hO.isPathOn (|p.1| + 2))).and (eventually_ge_atTop N)
  have h2 : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 1 ∧ |q.1| < |p.1| + 1 ∧ q.2 ∈ interior B :=
    hσp.and ((continuous_fst.abs.continuousAt.eventually_lt_const (lt_add_one _)).and
      (continuous_snd.continuousAt.eventually (isOpen_interior.mem_nhds hpB)))
  refine eventually_prod_iff.2 ⟨_, h1, _, h2, fun {n} hn {q} hq hsmall => ?_⟩
  have hs := hO.isSameOn hvN hn.2
  have hr : 0 < R.strength n := by linarith [hn.1.1.2]
  have hqB : q.2 ∈ B := interior_subset hq.2.2
  have hqA : q.2 ∉ A := hOA (hBO hqB)
  have h3 := (H (R.strength n) (by linarith [hn.1.1.2]) D (R.path n)
    (hs.isPathOn subset_rfl hn.1.2)).norm_sq_betaPath_le q.1 hq.2.1 q.2 hqB
  have h4 := norm_sq_eq (φ := (R.path n q.1).2 q.2) (hv1 q.2) (R.direction_field_self N q.2)
  rw [PathSequence.smallSet, LargeField.smallSet, mem_ofPred_eq, hs.alphaPath_eq (hBO hqB)]
    at hsmall
  have h5 := hn.1.1.1 q.1 q.2 (by rw [hq.1, norm_one]; norm_num)
  have h6 : ‖(R.path n q.1).2 q.2‖ ^ 2 = ‖(z (ψ n) q.1).2 q.2‖ ^ 2 / R.strength n := by
    have h7 : (R.path n q.1).2 q.2 = (√(R.strength n))⁻¹ • (z (ψ n) q.1).2 q.2 := by
      rw [(hR n).1, (hR n).2]
      rfl
    rw [h7, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hr.le, inv_mul_eq_div]
  rw [hW _ _ _ hqA, ← (hR n).1, smul_dotProduct, dotProduct_smul,
    F.dotProduct_self _ fun h' => hqA (hFA h'), smul_eq_mul, smul_eq_mul, mul_one,
    Real.sqrt_mul_self hr.le] at h5
  rw [eq_div_iff hr.ne'] at h6
  simp only [alphaPath, betaPath] at h3 hsmall
  set x := ‖alphaPart (v q.2) _ ((R.path n q.1).2 q.2)‖
  set y := ‖betaPart (v q.2) _ ((R.path n q.1).2 q.2)‖
  have h7 : κ / R.strength n ≤ 1 / 32 := by
    rw [div_le_iff₀ hr]
    linarith [hn.1.1.2]
  have h8 : κ * (1 - x ^ 2 + κ / R.strength n) ≤ κ * (33 / 32) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg x]) (by linarith)
  have h9 : x ^ 2 * R.strength n < 3 / 4 * R.strength n := mul_lt_mul_of_pos_right hsmall hr
  rw [h4, add_mul] at h6
  linarith [hn.1.1.2]

/-- **Solutions whose zeros tend to a closed set** have no zeros near other points. -/
theorem IsFieldSequence.eventually_notMem_smallSet (h : IsFieldSequence F A ε D R)
    (hψ : StrictMono ψ)
    (hR : ∀ i, R.strength i = r (ψ i) ∧ R.path i = scaledPath (r (ψ i)) (z (ψ i)))
    (hW : ∀ i t, ∀ x ∉ A, W i t x = r i • F.field x) (hZ : IsClosed Z)
    (hz : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ → (∀ p ∈ Z, σ p.1 p.2 = 0) →
      HasZeroLimit he u E r W σ z) (hp : p ∉ Z) (hpA : p.2 ∉ A) :
    ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ R.smallSet q.1 :=
  (h.isSteadyAt hpA).eventually_notMem_smallSet h.isClosed h.handles_subset hψ hR hW hZ hz hp hpA

end SeibergWitten.HeegaardPlug
