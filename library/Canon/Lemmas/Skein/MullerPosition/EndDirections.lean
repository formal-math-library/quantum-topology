/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.PushEnds
import Canon.Lemmas.Skein.MullerPosition.VerticalEnds

/-!
# Ends with different directions

Every germ of a tangle with ends on the boundary of a surface has thin bands isotopic to those of
a germ which is vertical near the ends of its arcs and whose shadows leave the boundary
transversally, two of them at one point along different rays: the velocity at an end is pushed
along one of the two axes of the chart, and the amounts are chosen so that all slopes differ.

## Main results

* `Skein.KRel.exists_injective_mem_Ioc`: values of finitely many injective functions on `(0, 1]`
  can be chosen pairwise different.
* `Skein.KRel.IsTangleGerm.exists_thinIsotopic_transverseEnds`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- For finitely many functions, each injective on `(0, 1]`, one can choose an argument for each
of them such that the values are pairwise different. -/
theorem exists_injective_mem_Ioc {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ)
    (hg : ∀ k, InjOn (g k) (Ioc 0 1)) :
    ∃ x : ι → ℝ, (∀ k, x k ∈ Ioc (0 : ℝ) 1) ∧ Injective fun k => g k (x k) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, ∃ x : ι → ℝ, (∀ k, x k ∈ Ioc (0 : ℝ) 1) ∧
      Set.InjOn (fun k => g k (x k)) s by
    obtain ⟨x, hx, hinj⟩ := h Finset.univ
    exact ⟨x, hx, fun a b hab => hinj (Finset.mem_coe.2 (Finset.mem_univ a))
      (Finset.mem_coe.2 (Finset.mem_univ b)) hab⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ⟨one_pos, le_rfl⟩, by simp⟩
  | insert k s hk ih =>
    obtain ⟨x, hx, hinj⟩ := ih
    obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := ((Ioc_infinite (zero_lt_one' ℝ)).image (hg k)
      ).exists_notMem_finset (s.image fun k' => g k' (x k'))
    refine ⟨update x k r, fun k' => ?_, ?_⟩
    · rcases eq_or_ne k' k with rfl | hne
      · rwa [update_self]
      · rw [update_of_ne hne]
        exact hx k'
    · have heq : EqOn (fun k' => g k' (update x k r k')) (fun k' => g k' (x k')) s :=
        fun k' hk' => by
          show g k' (update x k r k') = g k' (x k')
          rw [update_of_ne (fun e => hk (by rw [← e]; exact hk'))]
      rw [Finset.coe_insert, Set.injOn_insert (by simpa using hk)]
      refine ⟨(heq.injOn_iff).2 hinj, ?_⟩
      rw [Set.EqOn.image_eq heq, update_self]
      rintro ⟨k', hk', e⟩
      exact hy (Finset.mem_image.2 ⟨k', hk', e⟩)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinate along which the velocity at an end is pushed, and the direction of the push:
if the velocity is not orthogonal to the boundary, the inward one, otherwise the tangent one. -/
theorem exists_push_data {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hv0 : 0 ≤ v 0) :
    ∃ (i : Fin 2) (e : EuclideanSpace ℝ (Fin 2)), 0 ≤ e 0 ∧ e i = 0 ∧ v i ≠ 0 ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, 0 < (v + r • e) 0) ∧
      InjOn (fun r : ℝ => (v + r • e) 1 / (v + r • e) 0) (Ioc 0 1) := by
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hv (by
      ext k
      fin_cases k <;> simp [h0, h1])
    have hpos : 0 < v 0 := hv0.lt_of_ne (Ne.symm h0)
    refine ⟨0, EuclideanSpace.single 1 1, by simp, by simp, h0, fun r _ => by simpa using hpos,
      fun r _ r' _ h => ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, h1] at h
    simpa [h0] using h
  · refine ⟨1, EuclideanSpace.single 0 1, by simp, by simp, h1,
      fun r hr => by simp; linarith [hr.1], fun r hr r' hr' h => ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at h
    have ha : v 0 + r ≠ 0 := by linarith [hr.1]
    have hb : v 0 + r' ≠ 0 := by linarith [hr'.1]
    simp only [if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero] at h
    rw [div_eq_div_iff ha hb] at h
    have h2 := mul_left_cancel₀ h1 h
    linarith

/-- **Ends with different directions.**  A germ of a tangle whose end locus lies on the boundary
has thin bands isotopic, for every labelling of the ends, to those of a germ which is vertical
of unit speed near the ends of its arcs and whose shadows leave the boundary transversally, two
of them at one point along different rays. -/
theorem IsTangleGerm.exists_thinIsotopic_transverseEnds (hg : IsTangleGerm (𝓡∂ 2) X c a)
    (hX : X ⊆ (𝓡∂ 2).boundary S) (L : Type*) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (w : ℝ),
      IsTangleGerm (𝓡∂ 2) X c' a' ∧ 0 < w ∧ w ≤ 1 / 4 ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
        a' j (t, s) = ((a' j (t, 0)).1, (a' j (t, 0)).2 + s)) ∧
      IsTransverseEnds a' ∧ ThinIsotopic (𝓡∂ 2) X L c c' a a' := by
  obtain ⟨c₁, a₁, w₀, hg₁, hw₀, -, hcore, hvert, hiso₁⟩ :=
    hg.exists_thinIsotopic_verticalEnds hX L
  have hvert₁ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w₀ ∨ 1 - w₀ ≤ t → ∀ s,
      a₁ j (t, s) = ((a₁ j (t, 0)).1, (a₁ j (t, 0)).2 + s) := fun j t ht hn s => by
    rw [hvert j t ht hn s, hvert j t ht hn 0, add_zero]
  choose i e he0 hei hvi hpos hinj using fun k : Fin m × Bool =>
    exists_push_data (hg₁.endVelocity_ne_zero k.1 k.2) (hg₁.endVelocity_zero_nonneg k.1 k.2)
  obtain ⟨r, hr, hrinj⟩ := exists_injective_mem_Ioc _ hinj
  obtain ⟨a', w, hg', hw, hw4, hvert', hshadow, hvel, hiso₂⟩ :=
    hg₁.exists_thinIsotopic_pushEnds hw₀ hvert₁ (fun k => r k • e k) i
      (fun k => by simpa using mul_nonneg (hr k).1.le (he0 k)) (fun k => by simp [hei k]) hvi L
  refine ⟨c₁, a', w, hg', hw, hw4, hvert', ⟨fun j b => ?_, fun j j' b b' _ hne s hs h => ?_⟩,
    hiso₁.trans hg₁ hiso₂⟩
  · rw [hvel]
    exact (hpos (j, b) _ (hr (j, b))).ne'
  · rw [hvel, hvel] at h
    refine hne (hrinj ?_)
    show (endVelocity a₁ j b + r (j, b) • e (j, b)) 1 / (endVelocity a₁ j b + r (j, b) • e (j, b)) 0
      = _
    rw [h]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hs.ne']

end Skein.KRel
