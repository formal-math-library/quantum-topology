/-
Limit currents on the pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatShells
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesOfCurrent

/-!
# Currents on the pages of a disc

If the zeros of solutions tend to the points of a holomorphic disc over the pages of a plug, then
there the limit current vanishes off the surface of this disc. The gap between the zeros of the
field meets neither the pages nor the set where the field moves.

## Main result

* `SeibergWitten.HeegaardPlug.HasFieldLimit.vanishesOn_page`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Set SymmetricProductSpace
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A A' : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B D ℓ s₂ : ℝ}

/-- The lines near the edges of the pages do not meet the gap. -/
theorem AlignedField.pageLine_notMem_gap (N : AlignedField F A H P ν ε δ μ B) (hT : 6 < T)
    (hε : 0 < ε) (hs : 0 < s₂) (hεℓ : ε + ℓ ≤ 1 / 2) {j : Fin g ⊕ Fin g} {z : ℂ}
    (hz : P j z ≠ c.symm 0) {t : ℝ} (ht : t ∈ Ioo (-ℓ) 0) : N.pageLine j (z, t) ∉ F.gap s₂ := by
  rintro ⟨h, t', ht', h1⟩
  have h2 : 3 / 2 - zeroSign j * (1 / 2 - ε + t) ∈ Ioo 1 2 := by
    rcases zeroSign_eq j with h3 | h3 <;> rw [h3] <;> constructor <;> linarith [ht.1, ht.2]
  have h3 := F.winding_page _ (F.mem_page_source_of_mem_Ioo
    (q := (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t))) hz h2)
  have h4 := eq_of_exp_eq (by linarith) (abs_lt.2 ?_) (h3.symm.trans h1)
  · simp only at h4
    rcases ht' with ht' | ht' <;> linarith [h2.1, h2.2, ht'.1, ht'.2]
  · simp only
    rcases ht' with ht' | ht' <;> constructor <;> linarith [h2.1, h2.2, ht'.1, ht'.2]

/-- The set where the field moves does not meet the gap, if it lies at times near those of the
zeros. -/
theorem PlugField.notMem_gap (F : PlugField o ι a b c thin T L) (hT : 6 < T)
    (hA : ∀ x ∈ A, ∃ t : ℝ, (|t - 1| < s₂ ∨ |t - 2| < s₂) ∧
      F.winding x = exp (2 * π / T * (t * I))) {x : M} (hx : x ∈ A) : x ∉ F.gap s₂ := by
  rintro ⟨h, t', ht', h2⟩
  obtain ⟨t, ht, h1⟩ := hA x hx
  rw [h1] at h2
  have h3 : |t - t'| < T := by
    rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> rw [abs_lt] at ht ⊢ <;>
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have h4 := eq_of_exp_eq (by linarith) h3 (h := 0) (by simpa using h2)
  rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> rw [abs_lt] at ht <;>
    linarith [ht.1, ht.2, ht'.1, ht'.2]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  {Q : PathSequence o} {K : ℂ → S → ℕ∞} {B' E : ℂ → ℂ → ℕ∞}

open Classical in
/-- **Currents on the pages of a disc**: if the zeros over the pages are the points of the disc `q`,
then the current vanishes on the pages off its surface. -/
theorem HasFieldLimit.vanishesOn_page {N : AlignedField F A H P ν ε δ μ B}
    (hL : HasFieldLimit Q F ε K B' E) (h : IsFieldSequence F A' ε D Q) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) (hAA : A ⊆ A') {q : ℂ → SymmetricProductSpace S g}
    (hq : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ p ≠ c.symm 0,
      K ζ p = (points (narrowDisc ε μ q ζ)).count p)
    {G : ℝ → M → Fin 3 → ℝ} {l : Filter ℕ} [l.NeBot]
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hτ : ∀ᶠ n in l, ∀ p : ℝ × M, p.2 ∉ A → τ n p = Q.form n p) (hl : l ≤ atTop)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hΛ : TendsToCurrent e G l τ Λ)
    (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) :
    VanishesOn G Λ (univ ×ˢ (F.page '' (F.page.source ∩ univ ×ˢ Ioo (1 + ε) (2 - ε))) \
      N.surface q ξ) := by
  refine h.vanishesOn hA hFA hτ hl hΛ ?_
  rintro ⟨t, _⟩ ⟨⟨-, r, ⟨hr, -, hr2⟩, rfl⟩, hp⟩
  have h1 := h.isProductAt r hr hr2
  refine ⟨fun h2 => h1.1 (hAA h2), ?_⟩
  set ζ : ℂ := ⟨2 - r.2, t + F.height r.1⟩ with hζ
  have h2 : (r.1, 2 - ζ.re) ∈ F.page.source := by simpa [hζ] using hr
  have h3 : ζ.re ∈ Ioo ε (1 - ε) := ⟨by linarith [hr2.2], by linarith [hr2.1]⟩
  have h4 : F.pageMap (ζ, r.1) = (t, F.page r) := by simp [PlugField.pageMap, discMap, hζ]
  have h5 : r.1 ≠ c.symm 0 := fun h => (F.page_source ▸ hr : r ∈ pageDomain _ _ _ _ _).1 h
  have h6 := (hL.page (ζ, r.1) h5 h3).eq_zero_iff (D := D) (by
    rw [h4]
    exact h.isSteadyAt h1.1) (h.isBoxAt_pageMap h2 (by simpa [hζ] using hr2)).map_nhds
  rw [h4] at h6
  refine h6.1 ?_
  rw [hq ζ h3 _ h5, Nat.cast_eq_zero, Multiset.count_eq_zero]
  exact fun h7 => hp (.inl (.inl ⟨ζ, Ioo_subset_Icc_self h3, r.1, h7, h5, h4⟩))

end SeibergWitten.HeegaardPlug
