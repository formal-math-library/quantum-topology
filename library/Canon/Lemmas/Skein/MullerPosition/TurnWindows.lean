/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.TurnAngles
import Canon.Lemmas.Skein.MullerPosition.WindowSystem

/-!
# A window for every turn

The free intervals of generic shadows hold any finite number of windows with disjoint charts.

## Main results

* `Skein.KRel.IsGenericShadows.exists_isTurnWindows`: the windows.
* `Skein.KRel.IsTurnWindows.not_sameParam_inner`: a window avoids the other inner windows.
* `Skein.KRel.IsTurnWindow.exists_height`: a smooth extension of the height of the core of a
  window.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {X : Set S} {o : Manifold.Orientation (𝓡∂ 2) S}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A window for every turn.** -/
theorem IsGenericShadows.exists_isTurnWindows [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hgen : IsGenericShadows c a) (hg : IsTangleGerm (𝓡∂ 2) X c a) (N : Fin n ⊕ Fin m → ℤ) :
    ∃ (σ ℓ : TurnIndex N → ℝ)
      (e : TurnIndex N → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : TurnIndex N → EuclideanSpace ℝ (Fin 3) → S × ℝ),
      IsTurnWindows o c a (fun i : TurnIndex N => i.1) σ ℓ e ψ ∧
      ∀ i, 1 / 4 ≤ σ i - 4 * ℓ i ∧ σ i + 4 * ℓ i ≤ 3 / 4 := by
  choose α β hα hαβ hβ hfree using hgen.exists_free_interval hg
  set σ : TurnIndex N → ℝ := fun i =>
    α i.1 + (β i.1 - α i.1) * ((i.2.val + 1 : ℝ) / ((N i.1).natAbs + 1)) with hσdef
  have hσ : ∀ i, σ i ∈ Ioo (α i.1) (β i.1) := fun i => by
    have h0 : (0 : ℝ) < (N i.1).natAbs + 1 := by positivity
    have h1 : (i.2.val : ℝ) < (N i.1).natAbs := by exact_mod_cast i.2.isLt
    have h2 : (i.2.val + 1 : ℝ) / ((N i.1).natAbs + 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one h0]; linarith⟩
    have h3 := sub_pos.2 (hαβ i.1)
    exact ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
  have hin : ∀ k, Icc (α k) (β k) ⊆ innerDom (n := n) (m := m) k := fun k s hs => by
    cases k with
    | inl i => exact mem_univ s
    | inr j => exact ⟨by linarith [hs.1, hα (Sum.inr j)], by linarith [hs.2, hβ (Sum.inr j)]⟩
  have hinj : Injective fun i => coreShadow c a i.1 (σ i) := by
    rintro ⟨k, l⟩ ⟨k', l'⟩ he
    obtain ⟨rfl, h⟩ := hfree k' _ (Ioo_subset_Icc_self (hσ ⟨k', l'⟩)) k (σ ⟨k, l⟩)
      (innerDom_subset k (hin k (Ioo_subset_Icc_self (hσ ⟨k, l⟩)))) he
    have hs : σ ⟨k, l⟩ = σ ⟨k, l'⟩ := by
      rcases h with h | ⟨-, z, hz⟩
      · exact h
      · have h1 : |(z : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;>
            linarith [(hσ ⟨k, l⟩).1, (hσ ⟨k, l⟩).2, (hσ ⟨k, l'⟩).1, (hσ ⟨k, l'⟩).2,
              hα k, hβ k]
        have h2 : z = 0 := by
          have : |z| < 1 := by exact_mod_cast h1
          simpa using this
        simpa [h2] using hz.symm
    simp only [hσdef, add_right_inj, mul_right_inj' (sub_ne_zero.2 (hαβ k).ne'),
      div_left_inj' (show ((N k).natAbs : ℝ) + 1 ≠ 0 by positivity), add_left_inj,
      Nat.cast_inj] at hs
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))
  obtain ⟨U, hU, hdisj⟩ := (finite_range fun i => coreShadow c a i.1 (σ i)).t2_separation
  have hwin : ∀ i : TurnIndex N, ∃ (ℓ : ℝ)
      (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ), IsTurnWindow o c a i.1 (σ i) ℓ e ψ ∧
        e.source ⊆ U (coreShadow c a i.1 (σ i)) ∧
        4 * ℓ ≤ min (σ i - α i.1) (β i.1 - σ i) := fun i =>
    exists_isTurnWindow hg (hσ i) (hin i.1)
      (fun s hs => hgen.immersed i.1 s (innerDom_subset _ (hin i.1 hs))) (hfree i.1)
      ((hU _).2.mem_nhds (hU _).1) (lt_min (sub_pos.2 (hσ i).1) (sub_pos.2 (hσ i).2))
  choose ℓ e ψ hw hsrc hℓ using hwin
  refine ⟨σ, ℓ, e, ψ, ⟨hw, fun i j hij => ?_⟩, fun i => ?_⟩
  · exact (hdisj (mem_range_self i) (mem_range_self j) (hinj.ne hij)).mono (hsrc i) (hsrc j)
  · have h1 := (hℓ i).trans (min_le_left _ _)
    have h2 := (hℓ i).trans (min_le_right _ _)
    constructor <;> linarith [hα i.1, hβ i.1]

variable {ι : Type*} {k : ι → Fin n ⊕ Fin m} {s ℓ : ι → ℝ}
  {e : ι → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : ι → EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- A window avoids the inner windows of the others. -/
theorem IsTurnWindows.not_sameParam_inner (hW : IsTurnWindows o c a k s ℓ e ψ)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) {i j : ι} (hij : i ≠ j) {x : ℝ} (hx : x ∈ Icc (-4 : ℝ) 4)
    {s' : ℝ} (hs' : s' ∈ Icc (s j - 2 * ℓ j) (s j + 2 * ℓ j)) :
    ¬SameParam (k i) (k j) (s i + ℓ i * x) s' := by
  obtain ⟨y, hy, rfl⟩ := (hW.window j).exists_coord hs'
  exact hW.not_sameParam hg hij hx ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- A point of the cores over the part of a chart above the rectangle lies in the window. -/
theorem IsAloneOver.of_core_mem {k₀ : Fin n ⊕ Fin m} {s₀ ℓ₀ : ℝ}
    {e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {W : Set S} (h : IsAloneOver c a e₀ k₀ s₀ ℓ₀)
    (hψ : IsWallChart o W e₀ ψ₀) {k' : Fin n ⊕ Fin m} {t : ℝ}
    (ht : t ∈ coreDom (n := n) (m := m) k')
    (hmem : core c a k' t ∈ ψ₀ '' {q | q 0 ∈ Icc (-3 : ℝ) 3 ∧ |q 1| ≤ 2}) :
    ∃ x ∈ Icc (-3 : ℝ) 3, SameParam k' k₀ t (s₀ + ℓ₀ * x) := by
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := hmem
  refine h k' t ht ⟨!₂[q 0, q 1], ⟨by simpa using abs_le.2 hq0, by simpa using hq1⟩, ?_⟩
  rw [coreShadow, ← hq, hψ.apply_eq]

/-- The height of the core along a window extends smoothly to the line. -/
theorem IsTurnWindow.exists_height {k₀ : Fin n ⊕ Fin m} {s₀ ℓ₀ : ℝ}
    {e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hw : IsTurnWindow o c a k₀ s₀ ℓ₀ e₀ ψ₀)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hlo : 1 / 4 ≤ s₀ - 4 * ℓ₀) (hhi : s₀ + 4 * ℓ₀ ≤ 3 / 4) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      ∀ x ∈ Icc (-4 : ℝ) 4, core c a k₀ (s₀ + ℓ₀ * x) = ψ₀ !₂[x, 0, h x] := by
  obtain ⟨χ, hχ, -, -, hid, hb, -, -⟩ :=
    exists_contDiff_monotone_clamp (δ := (8 : ℝ)) (by norm_num)
  have hℓ := hw.len_pos
  refine ⟨fun x => (core c a k₀ (s₀ + ℓ₀ * χ x)).2,
    (hg.contDiffOn_coreHeight k₀).comp_contDiff (contDiff_const.add (contDiff_const.mul hχ))
      fun x => ?_, fun x hx => ?_⟩
  · cases k₀ with
    | inl i => exact mem_univ _
    | inr j =>
      have h8 := abs_le.1 (hb x)
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h8.1 hℓ.le,
        mul_le_mul_of_nonneg_left h8.2 hℓ.le]
  · have hx' : |x| ≤ 8 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    rw [hw.wallChart.apply_eq]
    refine Prod.ext ?_ (by simp [hid x hx'])
    show coreShadow c a k₀ _ = _
    simp [hw.straight x hx]

end Skein.KRel
