/-
The height and the band of a core in the setting of the sporadic configurations.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Count

/-!
# The setting of the sporadic configurations for the band of a core

For a knot in general position for the height, the critical levels it meets are those of the two
saddles. The regular levels on which all arcs of the band of a core span lie between the saddles,
so they are connected surfaces of Euler characteristic `-2` with only regular levels between any
two of them; and the band parts the manifold into two solid tori, whose multiplicities with that
of the core make one of five triples.

## Main results

* `Manifold3.SeifertBlocks.IsSweep.mem_image_critical`
* `Manifold3.SeifertBlocks.IsSweep.middle_of_spanning`
* `Manifold3.SeifertBlocks.IsSweep.Icc_subset_regular_of_spanning`
* `Manifold3.SeifertBlocks.exists_sporadic_sides`
-/

open Set Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

open Port SeifertIsotopy SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε : ℝ}

namespace IsSweep

variable (hs : B.IsSweep ε) {γ : ℝ → M}
  (hγ : ∀ r, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) (γ r) ≠ 0)
include hs hγ

/-- A curve off the critical points has its heights strictly between the extreme values. -/
theorem range_height_subset_Ioo : range (B.height ε ∘ γ) ⊆ Ioo (-6 : ℝ) 6 := by
  rintro _ ⟨r, rfl⟩
  obtain ⟨hI, hlo, hhi⟩ := hs.range_bounds (γ r)
  have hne : ∀ j t, B.torus j (t, 0) ≠ γ r := fun j t he =>
    hγ r ((hs.mfderiv_eq_zero_iff _).2 (Or.inl ⟨j, t, he⟩))
  refine ⟨hI.1.lt_of_ne fun he => ?_, hI.2.lt_of_ne fun he => ?_⟩
  · obtain ⟨t, ht⟩ := hlo he.symm
    exact hne 0 t ht
  · obtain ⟨t, ht | ht⟩ := hhi he
    exacts [hne 1 t ht, hne 2 t ht]

/-- A height of the curve at no regular level is that of a saddle, a critical point. -/
theorem mem_image_critical {t : ℝ} (htr : t ∈ range (B.height ε ∘ γ))
    (ht : ¬(t ∈ Ioo (-6 : ℝ) 6 ∧ t ≠ Sweep.lowSaddle ε ∧ t ≠ Sweep.highSaddle ε)) :
    t ∈ B.height ε '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x = 0} := by
  simp only [hs.range_height_subset_Ioo hγ htr, true_and, not_and_or, not_not] at ht
  rcases ht with rfl | rfl
  exacts [⟨_, (hs.mfderiv_eq_zero_iff _).2 (Or.inr (Or.inr rfl)), (B.height_saddle ε).1⟩,
    ⟨_, (hs.mfderiv_eq_zero_iff _).2 (Or.inr (Or.inl rfl)), (B.height_saddle ε).2⟩]

end IsSweep

variable [T2Space M]

namespace IsSweep

variable (hs : B.IsSweep ε) (h8 : ε ≤ 1 / 8) (hp : IsSaddleProfile (Sweep.profile ε))
  (hβ2 : ∀ i, 2 ≤ β i) (hne : ∑ l, (α l : ℝ) / β l ≠ 0) {i : Fin 3} (hi : 3 ≤ β i)
  (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
include hs h8 hp hβ2 hne hi

/-- **A regular level on which all arcs of the band of a core span** lies between the saddles;
it is connected, so each of its components meets the core, and has Euler characteristic `-2`. -/
theorem middle_of_spanning {t : ℝ}
    (ht : t ∈ Ioo (-6 : ℝ) 6 ∧ t ≠ Sweep.lowSaddle ε ∧ t ≠ Sweep.highSaddle ε)
    (htr : t ∈ range (B.height ε ∘ Ψ ∘ B.coreCurve i))
    (hg : IsRegularLevel (B.height ε ∘ Ψ ∘ B.coreBand i) t)
    (hspan : ∀ w, IsBandArc (B.height ε ∘ Ψ ∘ B.coreBand i) t w → (w (-1)).1 ≠ (w 1).1) :
    t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε) ∧
      (∀ x : {y : M // B.height ε y = t}, ∃ y ∈ connectedComponent x,
        (y : M) ∈ range (Ψ ∘ B.coreCurve i)) ∧
      ∃ N, IsHomologyFinite {y : M // B.height ε y = t} N ∧
        eulerCharacteristic {y : M // B.height ε y = t} = -2 := by
  obtain ⟨hmid, -⟩ := hs.coreBand_count h8 hp hβ2 hne hi Ψ ht.1 ht.2.1 ht.2.2 htr hg hspan
  have : PreconnectedSpace {y : M // B.height ε y = t} :=
    Subtype.preconnectedSpace (hs.isConnected_middle h8 hp hmid).isPreconnected
  obtain ⟨s, hs'⟩ := htr
  exact ⟨hmid, fun x => ⟨⟨_, hs'⟩,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, s, rfl⟩,
    hs.euler_level_middle h8 hp hmid⟩

/-- The levels between two on which all arcs of the band of a core span are regular. -/
theorem Icc_subset_regular_of_spanning {t t' : ℝ}
    (ht : t ∈ Ioo (-6 : ℝ) 6 ∧ t ≠ Sweep.lowSaddle ε ∧ t ≠ Sweep.highSaddle ε)
    (ht' : t' ∈ Ioo (-6 : ℝ) 6 ∧ t' ≠ Sweep.lowSaddle ε ∧ t' ≠ Sweep.highSaddle ε)
    (htr : t ∈ range (B.height ε ∘ Ψ ∘ B.coreCurve i))
    (htr' : t' ∈ range (B.height ε ∘ Ψ ∘ B.coreCurve i))
    (hg : IsRegularLevel (B.height ε ∘ Ψ ∘ B.coreBand i) t)
    (hg' : IsRegularLevel (B.height ε ∘ Ψ ∘ B.coreBand i) t')
    (hspan : ∀ w, IsBandArc (B.height ε ∘ Ψ ∘ B.coreBand i) t w → (w (-1)).1 ≠ (w 1).1)
    (hspan' : ∀ w, IsBandArc (B.height ε ∘ Ψ ∘ B.coreBand i) t' w → (w (-1)).1 ≠ (w 1).1) :
    Icc t t' ⊆ {r | r ∈ Ioo (-6 : ℝ) 6 ∧ r ≠ Sweep.lowSaddle ε ∧ r ≠ Sweep.highSaddle ε} := by
  obtain ⟨hm, -⟩ := hs.coreBand_count h8 hp hβ2 hne hi Ψ ht.1 ht.2.1 ht.2.2 htr hg hspan
  obtain ⟨hm', -⟩ := hs.coreBand_count h8 hp hβ2 hne hi Ψ ht'.1 ht'.2.1 ht'.2.2 htr' hg' hspan'
  obtain ⟨h1, -, h3⟩ := hs.values_ordered
  exact fun r hr => ⟨⟨by linarith [hr.1, hm.1], by linarith [hr.2, hm'.2]⟩,
    (hm.1.trans_le hr.1).ne', (hr.2.trans_lt hm'.2).ne⟩

end IsSweep

omit [CompactSpace M] in
/-- **The sides of the band of a core at one of the sporadic triples.** -/
theorem exists_sporadic_sides (B : SeifertBlocks o α β a b) (hβ2 : ∀ i, 2 ≤ β i)
    (hne : ∑ l, (α l : ℝ) / β l ≠ 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (htriple : β i = 4 ∧ β j = 2 ∧ (β k = 3 ∨ β k = 4) ∨ β i = 3 ∧ β j = 2 ∧ (β k = 3 ∨ β k = 5) ∨
      β i = 3 ∧ β j = 3 ∧ (β k = 2 ∨ β k = 3))
    (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    ∃ (U U' : Set M) (Φ Φ' : C(SolidTorus, M)) (ψ ψ' : C(ℝ × ℝ, Cover))
      (δ δ' : ℝ) (q q' : ℕ) (t₀ t₀' e : ℤ),
      IsStripSide (Ψ ∘ B.coreBand i) U Φ ψ δ q t₀ ∧
      IsStripSide (Ψ ∘ B.coreBand i) U' Φ' ψ' δ' q' t₀' ∧
      Disjoint U U' ∧ U ∪ U' = ((Ψ ∘ B.coreBand i) '' strip)ᶜ ∧
      2 ≤ q ∧ 2 ≤ q' ∧ IsCoprime (q : ℤ) t₀ ∧ IsCoprime (q' : ℤ) t₀' ∧
      (δ - δ') * q * q' + ((t₀ : ℝ) * q' - t₀' * q) ≠ 0 ∧
      ((β i).natAbs : ℝ) * (δ - δ') = e ∧ IsCoprime e ((β i).natAbs : ℤ) ∧
      (((β i).natAbs, ({q, q'} : Set ℕ)) ∈
        ({(4, {2, 3}), (4, {2, 4}), (3, {2, 3}), (3, {2, 5}), (3, {3})} : Set (ℕ × Set ℕ))) := by
  obtain ⟨j', k', U, U', Φ, Φ', ψ, ψ', δ, δ', q, q', t₀, t₀', e, hji, hki, hjk', hq, hq', hS, hS',
    hUU, hcompl, hq2, hq2', hqt, hqt', heuler, he, hco⟩ := B.exists_coreBand_sides_comp hβ2 hne i Ψ
  have hperm : ∀ i j k j' k' : Fin 3, i ≠ j → i ≠ k → j ≠ k → j' ≠ i → k' ≠ i → j' ≠ k' →
      j' = j ∧ k' = k ∨ j' = k ∧ k' = j := by decide
  refine ⟨U, U', Φ, Φ', ψ, ψ', δ, δ', q, q', t₀, t₀', e, hS, hS', hUU, hcompl, hq2, hq2', hqt,
    hqt', heuler, he, hco, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = β i :=
    ⟨_, Int.natAbs_of_nonneg ((zero_le_two : (0 : ℤ) ≤ 2).trans (hβ2 i))⟩
  rw [← hn, Int.natAbs_natCast]
  rw [← hn] at htriple
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rcases hperm i j k j' k' hij hik hjk hji hki hjk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [← hq, ← hq'] at htriple <;>
    norm_cast at htriple <;>
    rcases htriple with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
    simp [pair_comm]

end Manifold3.SeifertBlocks

end
