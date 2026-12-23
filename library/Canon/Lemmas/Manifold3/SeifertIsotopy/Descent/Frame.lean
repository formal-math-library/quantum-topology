/-
Coordinates on a middle level: the torus with two spots left by cutting along the bottom circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Frames of a middle level

A middle level `L` between a bottom side `A` and a top side `A'`, cut along the circle of a disc
`D` of the bottom side, is a torus less two spots. A frame unrolls it on the plane less the points
`(m/2, n)`: the circle of the dividing disc `D'` becomes the lines `re = k/2`, the strips between
them lie in the two parts of the top side in turn, and the banks of the circle of `D` are the
circles of directions at the spots. The windings about the cores are linear in the coordinates:
a vector `(m, n)` has winding `α 0 * m - β 0 * n` on the bottom side, and a path across a strip
in part `i` from height `n` to height `n'` has winding `α i + β i * (n' - n)`. The bottom disc has
a collar in the bottom side on which this winding has a lift; its positive side is the bank at
the spots with integral `re`.

## Main definitions

* `Manifold3.SeifertIsotopy.spots`
* `Manifold3.SeifertIsotopy.LevelFrame`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_image`,
  `Manifold3.SeifertIsotopy.LevelFrame.nonempty_image`: frames are carried by homeomorphisms.
-/

open Set Function Filter Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The points `(m/2, n)` of the plane, with integers `m` and `n`. -/
def spots : Set ℂ :=
  {z | ∃ m n : ℤ, z.re = m / 2 ∧ z.im = n}

/-- The closed strip `k/2 ≤ re ≤ (k+1)/2`. -/
def spotStrip (k : ℤ) : Set ℂ :=
  {z | z.re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)}

/-- The part of the top side in which the strip with index `k` lies: `1` and `2` in turn. -/
def stripPart (k : ℤ) : Fin 3 :=
  if Even k then 1 else 2

variable {M : Type*} [TopologicalSpace M]

/-- A frame of the level `L` with sides `A`, `A'`, cut along `D ∩ L`, with `D'` the dividing
disc and `part i` the two parts of `A'` at `D'`. -/
structure LevelFrame (L A A' D D' : Set M) (α β : Fin 3 → ℤ) where
  /-- The unrolled coordinates of the level less the circle of `D`. -/
  chart : ℂ → M
  /-- The two parts of the top side, with indices `1` and `2`. -/
  part : Fin 3 → Set M
  /-- The bank of the circle of `D` at a spot, by directions. -/
  bank : ℂ → C(Circle, M)
  level_subset : L ⊆ A ∩ A'
  image_chart : chart '' spotsᶜ = L \ D
  map_nhds : ∀ z ∉ spots, map chart (𝓝 z) = 𝓝[L] (chart z)
  chart_eq_iff : ∀ z ∉ spots, ∀ w ∉ spots,
    chart z = chart w ↔ ∃ m n : ℤ, w = z + (m + n * Complex.I)
  chart_mem_dividing : ∀ z ∉ spots, chart z ∈ D' ↔ ∃ k : ℤ, z.re = k / 2
  injective_bank : ∀ p ∈ spots, Injective (bank p)
  range_bank : ∀ p ∈ spots, range (bank p) = D ∩ L
  bank_add : ∀ p ∈ spots, ∀ m n : ℤ, bank (p + (m + n * Complex.I)) = bank p
  bank_mem_dividing : ∀ p ∈ spots, ∀ u : Circle, bank p u ∈ D' ↔ (u : ℂ).re = 0
  bank_half : ∀ p ∈ spots, ∀ u v : Circle, (v : ℂ).re = -(u : ℂ).re → (v : ℂ).im = (u : ℂ).im →
    bank (p + (1 / 2 : ℝ)) v = bank p u
  tendsto_bank : ∀ p ∈ spots, ∀ u : Circle,
    Tendsto (fun q : ℝ × Circle => chart (p + q.1 * q.2)) (𝓝[>] 0 ×ˢ 𝓝 u) (𝓝 (bank p u))
  union_part : part 1 ∪ part 2 = A'
  inter_part : part 1 ∩ part 2 = A' ∩ D'
  isClosed_part : ∀ i : Fin 3, i ≠ 0 → IsClosed (part i)
  image_strip : ∀ k : ℤ, chart '' (spotStrip k \ spots) ⊆ part (stripPart k)
  bottom_winding : ∃ (W : M → Circle) (ℓ : ℂ → ℝ) (N : Set M) (s m : M → ℝ),
    ContinuousOn W (A \ D) ∧ ContinuousOn ℓ spotsᶜ ∧
    (∀ z ∉ spots, W (chart z) = Circle.exp (2 * Real.pi * ℓ z)) ∧
    (∀ z ∉ spots, ∀ m n : ℤ, ℓ (z + (m + n * Complex.I)) = ℓ z + (α 0 * m - β 0 * n : ℤ)) ∧
    IsOpen N ∧ D ⊆ N ∧ ContinuousOn s (A ∩ N) ∧ (∀ x ∈ A ∩ N, s x = 0 ↔ x ∈ D) ∧
    ContinuousOn m ((A ∩ N) \ D) ∧
    (∀ x ∈ (A ∩ N) \ D, W x = Circle.exp (2 * Real.pi * m x)) ∧
    ∀ p ∈ spots, ∀ u : Circle, ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u,
      0 < s (chart (p + q.1 * q.2)) * (if p.re = ⌊p.re⌋ then 1 else -1)
  part_winding : ∀ i : Fin 3, i ≠ 0 → ∃ W : M → Circle, ContinuousOn W (part i) ∧
    (∀ x ∈ part i ∩ D', W x = 1) ∧ ∀ k : ℤ, stripPart k = i → ∃ ℓ : ℂ → ℝ,
      ContinuousOn ℓ (spotStrip k \ spots) ∧
      (∀ z ∈ spotStrip k \ spots, W (chart z) = Circle.exp (2 * Real.pi * ℓ z)) ∧
      ∀ z ∉ spots, (z.re = k / 2 → ℓ z = (β i * ⌊z.im⌋ : ℤ)) ∧
        (z.re = (k + 1) / 2 → ℓ z = (α i + β i * ⌊z.im⌋ : ℤ))

namespace LevelFrame

variable {L A A' D D' : Set M} {α β : Fin 3 → ℤ} (F : LevelFrame L A A' D D' α β)

/-- A chart point lies on the level off the bottom circle. -/
theorem chart_mem {z : ℂ} (hz : z ∉ spots) : F.chart z ∈ L \ D :=
  F.image_chart ▸ mem_image_of_mem _ hz

/-- The chart is continuous off the spots. -/
theorem continuousAt_chart {z : ℂ} (hz : z ∉ spots) : ContinuousAt F.chart z :=
  (F.map_nhds z hz).le.trans nhdsWithin_le_nhds

/-- Frames are carried by homeomorphisms, with their charts. -/
theorem exists_image {N : Type*} [TopologicalSpace N] (F : LevelFrame L A A' D D' α β)
    (h : M ≃ₜ N) : ∃ G : LevelFrame (h '' L) (h '' A) (h '' A') (h '' D) (h '' D') α β,
      G.chart = h ∘ F.chart := by
  refine ⟨⟨h ∘ F.chart, fun i => h '' F.part i,
    fun p => (⟨h, h.continuous⟩ : C(M, N)).comp (F.bank p), ?_, ?_, fun z hz => ?_,
    fun z hz w hw => h.injective.eq_iff.trans (F.chart_eq_iff z hz w hw), fun z hz => ?_,
    fun p hp => h.injective.comp (F.injective_bank p hp), fun p hp => ?_,
    fun p hp m n => by rw [F.bank_add p hp m n], fun p hp u => ?_,
    fun p hp u v hr hi => congrArg h (F.bank_half p hp u v hr hi),
    fun p hp u => (h.continuous.tendsto _).comp (F.tendsto_bank p hp u), ?_, ?_,
    fun i hi => h.isClosedMap _ (F.isClosed_part i hi), fun k => ?_, ?_, fun i hi => ?_⟩, rfl⟩
  · rw [← image_inter h.injective]
    exact image_mono F.level_subset
  · rw [image_comp, F.image_chart, image_sdiff h.injective]
  · rw [← Filter.map_map, F.map_nhds z hz, h.isEmbedding.map_nhdsWithin_eq]
    rfl
  · exact h.injective.mem_set_image.trans (F.chart_mem_dividing z hz)
  · rw [show ⇑((⟨h, h.continuous⟩ : C(M, N)).comp (F.bank p)) = h ∘ F.bank p from rfl,
      range_comp, F.range_bank p hp, image_inter h.injective]
  · exact h.injective.mem_set_image.trans (F.bank_mem_dividing p hp u)
  · rw [← image_union, F.union_part]
  · rw [← image_inter h.injective, F.inter_part, image_inter h.injective]
  · rw [image_comp]
    exact image_mono (F.image_strip k)
  · obtain ⟨W, ℓ, U, s, m, hW, hℓ, he, hadd, hU, hDU, hs, hs0, hm, hWm, hsign⟩ :=
      F.bottom_winding
    have hback : ∀ T : Set M, MapsTo h.symm (h '' T) T := fun T => by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    refine ⟨W ∘ h.symm, ℓ, h '' U, s ∘ h.symm, m ∘ h.symm, ?_, hℓ,
      fun z hz => by simpa using he z hz, hadd, h.isOpenMap _ hU, image_mono hDU, ?_, ?_, ?_, ?_,
      fun p hp u => ?_⟩
    · rw [← image_sdiff h.injective]
      exact hW.comp h.symm.continuous.continuousOn (hback _)
    · rw [← image_inter h.injective]
      exact hs.comp h.symm.continuous.continuousOn (hback _)
    · rw [← image_inter h.injective, forall_mem_image]
      intro x hx
      rw [h.injective.mem_set_image]
      simpa using hs0 x hx
    · rw [← image_inter h.injective, ← image_sdiff h.injective]
      exact hm.comp h.symm.continuous.continuousOn (hback _)
    · rw [← image_inter h.injective, ← image_sdiff h.injective, forall_mem_image]
      intro x hx
      simpa using hWm x hx
    · simpa using hsign p hp u
  · obtain ⟨W, hW, h1, hs⟩ := F.part_winding i hi
    refine ⟨W ∘ h.symm, hW.comp h.symm.continuous.continuousOn ?_, ?_, fun k hk => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    · rw [← image_inter h.injective]
      rintro _ ⟨x, hx, rfl⟩
      simpa using h1 x hx
    · obtain ⟨ℓ, hℓ, he, hends⟩ := hs k hk
      exact ⟨ℓ, hℓ, fun z hz => by simpa using he z hz, hends⟩

/-- Frames are carried by homeomorphisms. -/
theorem nonempty_image {N : Type*} [TopologicalSpace N] (F : LevelFrame L A A' D D' α β)
    (h : M ≃ₜ N) : Nonempty (LevelFrame (h '' L) (h '' A) (h '' A') (h '' D) (h '' D') α β) :=
  let ⟨G, _⟩ := F.exists_image h
  ⟨G⟩

end LevelFrame

end Manifold3.SeifertIsotopy
