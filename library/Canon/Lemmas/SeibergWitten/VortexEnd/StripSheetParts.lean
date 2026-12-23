/-
The sheets of strips that end in a still set.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StripParts
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeRays
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets

/-!
# The sheets of strips

A surface may consist of several strips. We give what is known about their sheets over one wide
strip: they are far from the still set, and behind the barriers they run along rays.

## Main results

* `SeibergWitten.VortexSurface.hasRays_stripSheets`: the sheets run along rays.
* `SeibergWitten.VortexEnd.StillSet.hasStripParts_stripSheets`: pages and sheets are far from the
  still set.
-/

open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ} {τ : Fin g ≃ Fin g} {r ℓ : ℝ} {q : Fin g → Bool → ℝ}

/-- The parts of the strips that belong to the sheets of the wide strip. -/
theorem mem_Ioo_of_mem_sheetPart (τ : Fin g ≃ Fin g) (hr : 0 ≤ r) (hℓ : ℓ ≤ 1)
    (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) {i : Fin g} {s : Bool} {z : ℂ}
    (hz : z ∈ sheetPart r ℓ q i s) :
    z.re ∈ Ioo (q (τ (stripIndex τ i s)) false - r) (q (stripIndex τ i s) true + r) := by
  cases s
  · have h1 := (hq (τ.symm i)).2
    simp only [sheetPart, stripIndex, Bool.false_eq_true, if_false, mem_ofPred_eq,
      Equiv.apply_symm_apply] at hz ⊢
    exact ⟨hz.1, by linarith [hz.2]⟩
  · have h1 := (hq (τ i)).1
    simp only [sheetPart, stripIndex, if_true, mem_ofPred_eq] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {a : Fin g → Bool → ℂ} {F : Fin g → ℂ → ℝ × Y}
  {k k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n : Fin g → ℂ → ℂ} {S₀ : Fin g → ℂ → ℂ →L[ℝ] ℂ}

/-- **The sheets of strips that run along rays.** -/
theorem hasRays_stripSheets [MeasurableSpace Y] [BorelSpace Y] {v : ℝ → Y → Fin 3 → ℝ}
    {σ P B : ℝ → Y → ℍ[ℝ]} {d Λ k₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {p₁ p' : Fin g → Bool → ℝ}
    {S : Set Y} {ψ θ : Y → ℝ} (hr : r ∈ Ioc 0 (1 / 2)) (hℓ : ℓ ∈ Ioc 0 (1 / 2))
    (hq : ∀ i, q i false ≤ p₁ i false ∧ p₁ i false ≤ 0 ∧ 1 ≤ p₁ i true ∧ p₁ i true ≤ q i true)
    (hp' : ∀ i, p' i false ≤ 0 ∧ 1 ≤ p' i true)
    (hF : ∀ i z, z.re ∈ Ioo (q (τ i) false - r) (q i true + r) → (F i z).1 = k₀ * z.im ∧
      (z.re ∉ Icc (q (τ i) false + r) (q i true - r) → (F i z).2 ∈ S))
    (hU : ∀ i s, ∃ (U : Set ℂ) (A A' C : ℂ → ℂ →L[ℝ] ℂ),
      sheetPart r ℓ q i s \ {z | z.re ∈ Ioo (p' i false) (p' i true)} ⊆ interior U ∧
        IsCurveChart he u v σ P B d foot Λ U (F (stripIndex τ i s))
          (fun z => (k (stripIndex τ i s) z).comp (.mul ℝ ℂ (a (stripIndex τ i s) s)))
          (fun z => (k' (stripIndex τ i s) z).comp (.mul ℝ ℂ (a (stripIndex τ i s) s))) A A' C)
    (hψ : ∀ t y, σ t y = 0 → ψ y ≠ 0 → ∃ i z, F i z = (t, y) ∧
      (z.re ∈ Icc (q (τ i) false + r) (p' (τ i) false - r) ∨
        z.re ∈ Icc (p' i true + r) (q i true - r)))
    (hθ : ∀ t y, σ t y = 0 → θ y ≠ 0 → ∃ i z, F i z = (t, y) ∧
      (z.re ∈ Icc (p₁ (τ i) false) (ℓ / 8) ∨ z.re ∈ Icc (1 - ℓ / 8) (p₁ i true))) :
    (stripSheets τ a F k k' n S₀).HasRays he u v σ P B d foot Λ r ℓ k₀ p₁ p' q S ψ θ := by
  have hr0 := hr.1
  have hr1 := hr.2
  have hℓ0 := hℓ.1
  have hℓ1 := hℓ.2
  have hq' (i : Fin g) : q i false ≤ 0 ∧ 1 ≤ q i true :=
    ⟨(hq i).1.trans (hq i).2.1, (hq i).2.2.1.trans (hq i).2.2.2⟩
  have hpart {i : Fin g} {s : Bool} {z : ℂ} (hz : z ∈ sheetPart r ℓ q i s) :=
    mem_Ioo_of_mem_sheetPart τ hr0.le (by linarith) hq' hz
  -- the sheets of a strip
  have hleft {i : Fin g} {z : ℂ} (h1 : q (τ i) false - r < z.re) (h2 : z.re < ℓ) :
      z ∈ sheetPart r ℓ q (τ i) false ∧ (stripSheets τ a F k k' n S₀).point (τ i) false z = F i z :=
    ⟨⟨h1, h2⟩, by simp [stripSheets, stripIndex]⟩
  have hright {i : Fin g} {z : ℂ} (h1 : 1 - ℓ < z.re) (h2 : z.re < q i true + r) :
      z ∈ sheetPart r ℓ q i true ∧ (stripSheets τ a F k k' n S₀).point i true z = F i z :=
    ⟨⟨h1, h2⟩, rfl⟩
  exact {
    fst_eq := fun i s z hz => (hF _ z (hpart hz)).1
    exists_isCurveChart := hU
    mem := fun i s z hz h => by
      refine (hF _ z (hpart hz)).2 fun h1 => h ?_
      have h2 := hq' i
      cases s
      · simp only [sheetPart, stripIndex, Bool.false_eq_true, if_false, mem_ofPred_eq,
          Equiv.apply_symm_apply] at hz h1
        exact ⟨h1.1, by linarith [hz.2]⟩
      · simp only [sheetPart, stripIndex, if_true, mem_ofPred_eq] at hz h1
        exact ⟨by linarith [hz.1], h1.2⟩
    exists_end := fun t y h0 h => by
      obtain ⟨i, z, h1, h2 | h2⟩ := hψ t y h0 h
      · obtain ⟨h3, h4⟩ := hleft (i := i) (z := z) (by linarith [h2.1])
          (by linarith [h2.2, (hp' (τ i)).1])
        exact ⟨τ i, false, z, h3, h4.trans h1, .inl h2⟩
      · obtain ⟨h3, h4⟩ := hright (i := i) (z := z) (by linarith [h2.1, (hp' i).2])
          (by linarith [h2.2])
        exact ⟨i, true, z, h3, h4.trans h1, .inr h2⟩
    exists_edge := fun t y h0 h => by
      obtain ⟨i, z, h1, h2 | h2⟩ := hθ t y h0 h
      · have h5 := hq (τ i)
        obtain ⟨h3, h4⟩ := hleft (i := i) (z := z) (by linarith [h2.1]) (by linarith [h2.2])
        exact ⟨τ i, false, z, h3, h4.trans h1, ⟨h2.1, by linarith [h2.2]⟩,
          fun h6 => by linarith [h2.2, h6.1]⟩
      · have h5 := hq i
        obtain ⟨h3, h4⟩ := hright (i := i) (z := z) (by linarith [h2.1]) (by linarith [h2.2])
        exact ⟨i, true, z, h3, h4.trans h1, ⟨by linarith [h2.1], h2.2⟩,
          fun h6 => by linarith [h2.1, h6.2]⟩ }

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {g : ℕ}

/-- **Strips that are far from the still set.** -/
theorem StillSet.hasStripParts_stripSheets (N : StillSet he u J) {χ : J → Y → ℝ}
    {T : ι → LinearTube e} {m₀ m m' : ι → ℕ} {O W : Set Y} {S r' r ℓ : ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    {q q' : Fin g → Bool → ℝ} {π₀ : ℝ × Y → ℂ} {τ : Fin g ≃ Fin g} {a : Fin g → Bool → ℂ}
    {F : Fin g → ℂ → ℝ × Y} {k k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n : Fin g → ℂ → ℂ}
    {S₀ : Fin g → ℂ → ℂ →L[ℝ] ℂ} (hW : IsOpen W) (hNW : N.carrier ⊆ W) (hr : 0 ≤ r) (hℓ : ℓ ≤ 1)
    (hq : ∀ i, q i false < 0 ∧ 1 < q i true) (hq' : ∀ i, q' i false ≤ 0 ∧ 1 ≤ q' i true)
    (hπ : ∀ y, (π₀ y).re ∈ Icc 0 1 → ∃ i, F i (π₀ y) = y)
    (hF : ∀ i z, z.re ∈ Ioo (q' (τ i) false - r) (q' i true + r) →
      F i z ∈ simpleRegion T m₀ m m' S (2 * r') (2 / 3) ∧ (F i z).2 ∉ W ∧ (F i z).2 ∉ O)
    (hχ : ∀ i z, z.re ∈ Ioo (q (τ i) false) (q i true) → ∀ j, χ j (F i z).2 = 0) :
    N.HasStripParts χ T m₀ m m' O W S r' σ r ℓ ∅ q q' π₀ (stripSheets τ a F k k' n S₀) := by
  refine ⟨hW, hNW, fun t y h0 h => ?_, fun t y h0 h j => ?_⟩
  · obtain ⟨h1, -⟩ | ⟨i, s, z, hz, h1⟩ := h
    · obtain ⟨i, h2⟩ := hπ _ (Ioo_subset_Icc_self h1)
      have h3 := hF i _ ⟨by linarith [h1.1, (hq' (τ i)).1], by linarith [h1.2, (hq' i).2]⟩
      rwa [h2] at h3
    · have h2 := hF _ z (mem_Ioo_of_mem_sheetPart τ hr hℓ hq' hz)
      have h3 : F (stripIndex τ i s) z = (t, y) := h1
      rwa [h3] at h2
  · obtain ⟨h1, -⟩ | ⟨i, s, z, hz, h2, h1⟩ := h
    · obtain ⟨i, h2⟩ := hπ _ (Ioo_subset_Icc_self h1)
      have h3 := hχ i _ ⟨(hq (τ i)).1.trans h1.1, h1.2.trans (hq i).2⟩ j
      rwa [h2] at h3
    · have h3 : χ j (F (stripIndex τ i s) z).2 = 0 := by
        cases s
        · simp only [sheetPart, stripIndex, Bool.false_eq_true, if_false, mem_ofPred_eq] at hz ⊢
          exact hχ _ z ⟨by simpa using h2.1, by linarith [hz.2, (hq (τ.symm i)).2]⟩ j
        · simp only [sheetPart, stripIndex, if_true, mem_ofPred_eq] at hz ⊢
          exact hχ _ z ⟨by linarith [hz.1, (hq (τ i)).1], h2.2⟩ j
      have h4 : F (stripIndex τ i s) z = (t, y) := h1
      rwa [h4] at h3

end SeibergWitten.VortexEnd
