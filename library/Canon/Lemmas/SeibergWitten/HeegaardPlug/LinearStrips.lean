/-
Wide curves that consist of strips: the fields of functions are complex linear.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.LinearLifts

/-!
# Complex linear fields on strips

Functions on the wide strip are fields on the surface of lines that slide in a neck. We show that
multiplication with `I` is multiplication with the direction of the vector field on the right, up to
the sign, and that the potential of a complex linear frame is complex linear.

## Main results

* `SeibergWitten.HeegaardPlug.IsStripCurve.apply_smul_I`: the fields on the wide strip.
* `SeibergWitten.VortexSurface.IsPageFrame.potential_smul_I`: the potential.
-/

open Complex FloerAnalysis Manifold SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

variable {g : ℕ} {τ : Fin g ≃ Fin g} {ℓ : ℝ} {a : Fin g → Bool → ℂ}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- **The potential of a complex linear frame** is complex linear. -/
theorem SeibergWitten.VortexSurface.IsPageFrame.potential_smul_I {K : ℝ} {p : Fin g → ℂ}
    (hG : IsPageFrame τ p ℓ K a G) {s : ℝ}
    {S : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hS : ∀ b, G s (S b) = -(I • deriv G s b)) (b : EuclideanSpace ℂ (Fin g)) :
    S (I • b) = I • S b := by
  have h1 := (hG.contDiff.differentiable (by simp) s).hasDerivAt
  have h2 (b : EuclideanSpace ℂ (Fin g)) : HasDerivAt (fun s => G s b) (deriv G s b) s := by
    simpa using h1.clm_apply (hasDerivAt_const s b)
  have h3 : deriv G s (I • b) = I • deriv G s b :=
    (h2 (I • b)).unique (((h2 b).const_smul I).congr_of_eventuallyEq
      (.of_forall fun s => hG.smul_I s b))
  refine (hG.bijective s).1 ?_
  rw [hG.smul_I, hS, hS, h3, smul_neg]

namespace SeibergWitten.HeegaardPlug

/-- The sheets near the edges are parts of the strips. -/
theorem re_mem_of_mem_sheetPart {r : ℝ} {q' : Fin g → Bool → ℝ} (hr : 0 < r) (hℓ : ℓ ≤ 1)
    (hq : ∀ i, q' i false ≤ 0 ∧ 1 ≤ q' i true) {i : Fin g} {s : Bool} {z : ℂ}
    (hz : z ∈ sheetPart r ℓ q' i s) : let j := stripIndex τ i s
    z.re ∈ Ioo (q' (τ j) false - r) (q' j true + r) := by
  cases s
  · have h1 : z.re ∈ Ioo (q' i false - r) ℓ := hz
    simp only [stripIndex, Bool.false_eq_true, if_false, Equiv.apply_symm_apply]
    exact ⟨h1.1, by linarith [h1.2, (hq (τ.symm i)).2]⟩
  · have h1 : z.re ∈ Ioo (1 - ℓ) (q' i true + r) := hz
    exact ⟨by linarith [h1.1, (hq (τ (stripIndex τ i true))).1], h1.2⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K K' r : ℝ} {p q' : Fin g → Bool → ℝ}
  {F : Fin g → ℂ → ℝ × Y} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c : Fin g → ℂ → ℝ}
  {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ} {π₀ : ℝ × Y → ℂ}
  {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n n' : Fin g → ℂ → ℂ} {S : Fin g → ℂ → ℂ →L[ℝ] ℂ} {X : WideCurve Y g}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The fields on a wide strip that consists of strips are complex linear**: multiplication with
`I` is multiplication with the direction of the vector field on the right, up to the sign. -/
theorem IsStripCurve.apply_smul_I
    (h : IsStripCurve he u K r ℓ τ a G p q' F E m c A A' C π₀ L₀ L₀' k' n n' S X)
    (hF : ∀ i, IsSurfaceChart he X.v K'
      {z | z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r)} (F i) (E i) (A i) (A' i) (C i))
    (hX : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot R)
    (hG : ∀ s b, G s (I • b) = I • G s b) (hr : 0 < r) (hℓ : ℓ ≤ 1)
    (hq : ∀ i, q' i false ≤ 0 ∧ 1 ≤ q' i true) (y : ℝ × Y) (b : EuclideanSpace ℂ (Fin g)) :
    X.L y (I • b) = -(X.L y b * imQ (direction he u y.2)) ∧
      X.L' y (I • b) = -(X.L' y b * imQ (direction he u y.2)) := by
  have key (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (q' (τ i) false - r) (q' i true + r)) (b : ℂ) :
      derivMap e X.σ (F i z) (E i z (I * b)) =
        -(derivMap e X.σ (F i z) (E i z b) * imQ (direction he u (F i z).2)) ∧
      k' i z (I * b) = -(k' i z b * imQ (direction he u (F i z).2)) := by
    obtain ⟨h1, -, h2, h3⟩ := h.factor i z hz
    have hz' : z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact ⟨(hF i).derivMap_I_mul hX (h.zero i) hz' h1 (fun b => (h2 b).1) (fun b => (h2 b).2.1) b,
      (hF i).apply_I_mul hX (h.zero i) hz' h1 (fun b => (h2 b).1) (fun b => (h2 b).2.1) h3 b⟩
  obtain h1 | ⟨i, s, z, hz, -, rfl⟩ | ⟨-, -, h1, h2⟩ := h.isJoined.cases y
  · obtain ⟨-, h2, h3⟩ := h.isJoined.page y h1
    obtain ⟨i, h4⟩ := h.exists_eq y (Ioo_subset_Icc_self h1)
    have h5 := (h.page i (π₀ y) (Ioo_subset_Icc_self h1)).2
    have h6 := key i (π₀ y) ⟨by linarith [h1.1, (hq (τ i)).1], by linarith [h1.2, (hq i).2]⟩
      (G (π₀ y).re b i)
    rw [h4] at h5 h6
    rw [h2, h3, (h5 _).1, (h5 _).1, (h5 _).2, (h5 _).2, hG]
    exact h6
  · have h1 := (h.isJoined.sheet i s z hz).2
    have h2 := key (stripIndex τ i s) z (re_mem_of_mem_sheetPart hr hℓ hq hz)
      (a (stripIndex τ i s) s * b i)
    rw [mul_left_comm] at h2
    rw [(h1 _).1, (h1 _).1, (h1 _).2, (h1 _).2]
    exact h2
  · simp [h1, h2]

end SeibergWitten.HeegaardPlug
