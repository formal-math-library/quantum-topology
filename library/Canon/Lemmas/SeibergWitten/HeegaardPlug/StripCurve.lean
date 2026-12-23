/-
Wide curves that consist of strips between two edges.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets

/-!
# Curves that consist of strips

The surface of lines that slide slowly in a neck consists of strips between two handles. Its wide
curve has the maps of these strips, so it can be compared with the curves of holomorphic discs.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsStripCurve`: a wide curve consists of strips.

## Main results

* `SeibergWitten.HeegaardPlug.IsStripCurve.exists_of_isOverStrip`: functions on the wide strip have
  their values on the strips.
-/

open Complex FloerAnalysis Manifold SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.HeegaardPlug

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The wide curve `X` consists of the strips `F i` with the frames `E i` of their normal planes and
the walls `m i`, `c i`. Over the pages its functions are read in the frame `G`, and behind the edges
they are multiples by `a`. The maps `k' i` belong to the values of the equation. -/
structure IsStripCurve (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K r ℓ : ℝ) (τ : Fin g ≃ Fin g) (a : Fin g → Bool → ℂ)
    (G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) (p q' : Fin g → Bool → ℝ)
    (F : Fin g → ℂ → ℝ × Y) (E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (m c : Fin g → ℂ → ℝ)
    (A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ) (π₀ : ℝ × Y → ℂ)
    (L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (n n' : Fin g → ℂ → ℂ) (S : Fin g → ℂ → ℂ →L[ℝ] ℂ) (X : WideCurve Y g) : Prop where
  isAtlas : (stripSheets τ a F (fun i z => (derivMap e X.σ (F i z)).comp (E i z)) k' n' S).IsAtlas
    he u X.v X.Ω X.σ X.P X.B X.d X.foot K r ℓ X.Z p q' π₀ L₀ L₀' X.S X.m X.c
  isJoined : (stripSheets τ a F (fun i z => (derivMap e X.σ (F i z)).comp (E i z)) k' n' S).IsJoined
    r ℓ q' π₀ L₀ L₀' X.π X.L X.L'
  zero (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r)) :
    F i z ∈ interior X.Ω ∧ X.σ (F i z).1 (F i z).2 = 0
  exists_eq (y : ℝ × Y) (hy : (π₀ y).re ∈ Icc 0 1) : ∃ i, F i (π₀ y) = y
  page (i : Fin g) (z : ℂ) (hz : z.re ∈ Icc 0 1) : π₀ (F i z) = z ∧
    ∀ b : EuclideanSpace ℂ (Fin g), L₀ (F i z) b = derivMap e X.σ (F i z) (E i z (G z.re b i)) ∧
      L₀' (F i z) b = k' i z (G z.re b i)
  factor (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (q' (τ i) false - r) (q' i true + r)) :
    ‖n i z - 1‖ ≤ 1 / 8 ∧
      (z.re ∈ Iic (p (τ i) false) ∪ Icc 0 1 ∪ Ici (p i true) → n i z = 1 ∧ n' i z = 1) ∧
      (∀ b, A i z b = n i z * (I * b) ∧ A' i z b = -(n i z * (n' i z * b)) ∧
        C i z b = n i z * S i z b) ∧
      ∀ (b : ℂ) (h : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F i) z (1 : ℂ) =
        tangentVector e (F i z) h → h * k' i z b =
          -(imQ (X.v (F i z).1 (F i z).2) * derivMap e X.σ (F i z) (E i z (n i z * b)))
  wall_left (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (q' (τ i) false - r) 0) :
    X.m (τ i) (z.re, z.im) = m i z ∧ X.c (τ i) (z.re, z.im) = c i z
  wall_right (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo 1 (q' i true + r)) :
    X.m i (z.re, z.im) = -m i z ∧ X.c i (z.re, z.im) = c i z
  wall_behind (i : Fin g) (x t : ℝ) : let x' := max (q' i false - r) (min x (q' i true + r))
    X.m i (x, t) = X.m i (x', t) ∧ X.c i (x, t) = X.c i (x', t)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K r ℓ : ℝ} {τ : Fin g ≃ Fin g} {a : Fin g → Bool → ℂ}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {p q' : Fin g → Bool → ℝ}
  {F : Fin g → ℂ → ℝ × Y} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c : Fin g → ℂ → ℝ}
  {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ} {π₀ : ℝ × Y → ℂ}
  {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n n' : Fin g → ℂ → ℂ} {S : Fin g → ℂ → ℂ →L[ℝ] ℂ} {X : WideCurve Y g}

/-- **Functions on the wide strip** have their values on the strips. -/
theorem IsStripCurve.exists_of_isOverStrip
    (h : IsStripCurve he u K r ℓ τ a G p q' F E m c A A' C π₀ L₀ L₀' k' n n' S X) (hr : 0 < r)
    (hℓ : ℓ ≤ 1) (hq : ∀ i, q' i false ≤ 0 ∧ 1 ≤ q' i true) {Z : StripSize g} {y : ℝ × Y}
    (hy : X.IsOverStrip Z y) :
    ∃ i z, z.re ∈ Ioo (q' (τ i) false - r) (q' i true + r) ∧ F i z = y := by
  obtain ⟨j, b, -, hb⟩ := hy
  obtain h1 | ⟨i, s, z, hz, -, h1⟩ | ⟨-, -, h1, h2⟩ := h.isJoined.cases y
  · obtain ⟨i, h2⟩ := h.exists_eq y (Ioo_subset_Icc_self h1)
    exact ⟨i, _, ⟨by linarith [h1.1, (hq (τ i)).1], by linarith [h1.2, (hq i).2]⟩, h2⟩
  · refine ⟨stripIndex τ i s, z, ?_, h1⟩
    cases s
    · have h2 : z.re ∈ Ioo (q' i false - r) ℓ := hz
      simp only [stripIndex, Bool.false_eq_true, if_false, Equiv.apply_symm_apply]
      exact ⟨h2.1, by linarith [h2.2, (hq (τ.symm i)).2]⟩
    · have h2 : z.re ∈ Ioo (1 - ℓ) (q' i true + r) := hz
      exact ⟨by linarith [h2.1, (hq (τ (stripIndex τ i true))).1], h2.2⟩
  · simp [h1, h2] at hb

end SeibergWitten.HeegaardPlug
