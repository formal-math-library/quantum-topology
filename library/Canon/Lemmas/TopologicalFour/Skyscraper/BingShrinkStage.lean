/-
Stages of Bing and Whitehead doubling seen through slabs.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.BingShrinkSlab
import Mathlib.Tactic.IntervalCases

/-!
# Stages of Bing and Whitehead doubling seen through slabs

A twist of a solid torus makes every torus folded over one of the two halves of the circle
interlaced one time less, and every torus folded over the whole circle at most twice as often.

Route: the twist puts the clasps on the first and the middle cut.
-/

noncomputable section

open Set Function

namespace TopologicalFour.Skyscraper

variable {D X : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D] [TopologicalSpace X]
  {A B : Set X} {G : AddCircle (1 : ℝ) × D → X} {μ : D → ℝ} {η : ℝ} {n : ℕ} {o : D}

omit [TopologicalSpace D] [CompactSpace D] [T2Space D] [TopologicalSpace X] in
private lemma interlaced_comp_of_avoid (hGA : (∀ θ, ∀ x ∈ {x | μ x = 1}, G (θ, x) ∉ A) ∨
      ∀ θ, ∀ x ∈ {x | μ x = 1}, G (θ, x) ∉ B)
    {b : AddCircle (1 : ℝ) × D → AddCircle (1 : ℝ) × D} {p q : ℝ}
    (hb : IsFolded {x | μ x = 1} o b p q η) (k : ℕ) :
    Interlaced A B (G ∘ b) {o} k := by
  rcases hGA with h | h
  · exact Or.inl (Or.inl fun θ x _ => h _ _ (hb.1 (θ, x)))
  · exact Or.inl (Or.inr fun θ x _ => h _ _ (hb.1 (θ, x)))

/-- A stage of Bing doubling, every child being folded over one of the two halves of the circle. -/
theorem exists_twist_bing (hA : IsClosed A) (hB : IsClosed B) (hG : Continuous G)
    (hμ : Continuous μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (hη : 0 < η) (hη' : η < 1 / 4)
    (h : Interlaced A B G {x | μ x = 1} n) :
    ∃ T : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D,
      (∀ θ x, μ x = 0 → T (θ, x) = (θ, x)) ∧
      ∀ b, (IsFolded {x | μ x = 1} o b 0 (1 / 2) η ∨ IsFolded {x | μ x = 1} o b (1 / 2) 1 η) →
        Interlaced A B (G ∘ T ∘ b) {o} (n - 1) := by
  rcases h with hav | ⟨m, hm, hmn, c, hc⟩
  · refine ⟨Homeomorph.refl _, fun _ _ _ => rfl, fun b hb => ?_⟩
    rcases hb with hb | hb <;> exact interlaced_comp_of_avoid hav hb _
  obtain ⟨δ, hδ, hgap, hs⟩ :=
    hc.exists_margin hA hB hG (isClosed_eq hμ continuous_const) hm
  let u : ℕ → ℝ := fun j => match j with
    | 0 => -η | 1 => η | 2 => 1 / 2 - η | 3 => 1 / 2 + η | _ => 1 - η
  let v : ℕ → ℝ := fun j => match j with
    | 0 => c 0 - δ | 1 => c 0 + δ | 2 => c m - δ | 3 => c m + δ | _ => c 0 + 1 - δ
  have hcm : c (2 * (m : ℤ)) = c 0 + 1 := by simpa using hc.2.1 0
  have g0 : c 0 + δ < c m - δ := by
    have h1 := hgap 0
    have h2 : c (0 + 1) ≤ c m := hc.1.monotone (by omega)
    linarith
  have g1 : c m + δ < c 0 + 1 - δ := by
    have h1 := hgap m
    have h2 : c ((m : ℤ) + 1) ≤ c (2 * (m : ℤ)) := hc.1.monotone (by omega)
    linarith
  obtain ⟨φ, hφc, hφ, hper, hφu⟩ := exists_degreeOne_map u v 4
    (by intro j hj; interval_cases j <;> simp only [u] <;> linarith)
    (by intro j hj; interval_cases j <;> simp only [v] <;> linarith)
    (by simp only [u]; ring) (by simp only [v]; ring)
  obtain ⟨T, hT0, hT1⟩ := exists_twist hφc hφ hper hμ hμI
  refine ⟨T, hT0, fun b hb => ?_⟩
  have e0 : φ (-η) = c 0 - δ := hφu 0 (by norm_num)
  have e1 : φ η = c 0 + δ := hφu 1 (by norm_num)
  have e2 : φ (1 / 2 - η) = c m - δ := hφu 2 (by norm_num)
  have e3 : φ (1 / 2 + η) = c m + δ := hφu 3 (by norm_num)
  have e4 : φ (1 - η) = c 0 + 1 - δ := hφu 4 le_rfl
  have e5 : φ (1 + η) = c 0 + 1 + δ := by rw [add_comm, hper, e1]; ring
  rcases hb with hb | hb
  · exact (interlaced_of_isFolded hm hφc hφ.monotone (fun t x hx => hT1 t x hx) hb hc.1
      hgap hδ hs (by rw [zero_sub, e0]) (by rw [zero_add, e1]) e2.ge e3.le).mono subset_rfl
      (by omega)
  · have hgap' : ∀ j : ℤ, c (j + m) + δ < c (j + 1 + m) - δ := fun j => by
      rw [add_right_comm]; exact hgap _
    have hc' : StrictMono fun j : ℤ => c (j + m) := fun i j hij => hc.1 (by omega)
    have a1 : c ((0 : ℤ) + m) - δ ≤ φ (1 / 2 - η) := by rw [zero_add, e2]
    have a2 : φ (1 / 2 + η) ≤ c ((0 : ℤ) + m) + δ := by rw [zero_add, e3]
    have a3 : c ((m : ℤ) + m) - δ ≤ φ (1 - η) := by rw [← two_mul, hcm, e4]
    have a4 : φ (1 + η) ≤ c ((m : ℤ) + m) + δ := by rw [← two_mul, hcm, e5]
    have hs' : ∀ j : ℤ, ∀ t ∈ Icc (c (j + m) - δ) (c (j + 1 + m) + δ), ∀ x ∈ {x | μ x = 1},
        (Even (j + m) → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
          (Odd (j + m) → G ((t : AddCircle (1 : ℝ)), x) ∉ B) := fun j => by
      rw [add_right_comm]; exact hs _
    rcases Int.even_or_odd (m : ℤ) with hk | hk
    · exact (interlaced_of_isFolded (c := fun j => c (j + m)) hm hφc hφ.monotone
        (fun t x hx => hT1 t x hx) hb hc' hgap' hδ (fun j t ht x hx =>
          ⟨fun hj => (hs' j t ht x hx).1 (hj.add hk),
            fun hj => (hs' j t ht x hx).2 (hj.add_even hk)⟩) a1 a2 a3 a4).mono subset_rfl
        (by omega)
    · exact ((interlaced_of_isFolded (A := B) (B := A) (c := fun j => c (j + m)) hm
        hφc hφ.monotone (fun t x hx => hT1 t x hx) hb hc' hgap' hδ (fun j t ht x hx =>
          ⟨fun hj => (hs' j t ht x hx).2 (hj.add_odd hk),
            fun hj => (hs' j t ht x hx).1 (hj.add_odd hk)⟩) a1 a2 a3 a4).symm).mono subset_rfl
        (by omega)

/-- A stage of Whitehead doubling, every child being folded over the whole circle. -/
theorem exists_twist_whitehead (hA : IsClosed A) (hB : IsClosed B) (hG : Continuous G)
    (hμ : Continuous μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (hη : 0 < η) (hη' : η < 1 / 2)
    (h : Interlaced A B G {x | μ x = 1} n) :
    ∃ T : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D,
      (∀ θ x, μ x = 0 → T (θ, x) = (θ, x)) ∧
      ∀ b, IsFolded {x | μ x = 1} o b 0 1 η → Interlaced A B (G ∘ T ∘ b) {o} (2 * n) := by
  rcases h with hav | ⟨m, hm, hmn, c, hc⟩
  · exact ⟨Homeomorph.refl _, fun _ _ _ => rfl, fun b hb => interlaced_comp_of_avoid hav hb _⟩
  obtain ⟨δ, hδ, hgap, hs⟩ :=
    hc.exists_margin hA hB hG (isClosed_eq hμ continuous_const) hm
  let u : ℕ → ℝ := fun j => match j with
    | 0 => -η | 1 => η | _ => 1 - η
  let v : ℕ → ℝ := fun j => match j with
    | 0 => c 0 - δ | 1 => c 0 + δ | _ => c 0 + 1 - δ
  have hcm : c (2 * (m : ℤ)) = c 0 + 1 := by simpa using hc.2.1 0
  have g0 : c 0 + δ < c 0 + 1 - δ := by
    have h1 := hgap 0
    have h2 : c ((0 : ℤ) + 1) ≤ c (2 * (m : ℤ)) := hc.1.monotone (by omega)
    linarith
  obtain ⟨φ, hφc, hφ, hper, hφu⟩ := exists_degreeOne_map u v 2
    (by intro j hj; interval_cases j <;> simp only [u] <;> linarith)
    (by intro j hj; interval_cases j <;> simp only [v] <;> linarith)
    (by simp only [u]; ring) (by simp only [v]; ring)
  obtain ⟨T, hT0, hT1⟩ := exists_twist hφc hφ hper hμ hμI
  refine ⟨T, hT0, fun b hb => ?_⟩
  have e0 : φ (-η) = c 0 - δ := hφu 0 (by norm_num)
  have e1 : φ η = c 0 + δ := hφu 1 (by norm_num)
  have e2 : φ (1 - η) = c 0 + 1 - δ := hφu 2 le_rfl
  have e5 : φ (1 + η) = c 0 + 1 + δ := by rw [add_comm, hper, e1]; ring
  have hcm' : c ((2 * m : ℕ) : ℤ) = c 0 + 1 := by push_cast; exact hcm
  exact (interlaced_of_isFolded (m := 2 * m) (by omega) hφc hφ.monotone
    (fun t x hx => hT1 t x hx) hb hc.1 hgap hδ hs (by rw [zero_sub, e0]) (by rw [zero_add, e1])
    (by rw [hcm', e2]) (by rw [hcm', e5])).mono subset_rfl (by omega)

end TopologicalFour.Skyscraper

end
