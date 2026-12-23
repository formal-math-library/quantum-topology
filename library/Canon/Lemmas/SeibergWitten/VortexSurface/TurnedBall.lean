/-
Turning a unit field until it is constant in a ball.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedDirection

/-!
# Turning a unit field in a ball

The ball is squeezed to its centre. So every unit field is conjugate, by a map to the unit
quaternions that is homotopic to a constant, to one that is constant in the ball.

## Main results

* `SeibergWitten.VortexSurface.exists_isUnitHomotopic_ball`: one ball.
* `SeibergWitten.VortexSurface.exists_isUnitHomotopic_balls`: disjoint balls.
-/

open Manifold Metric Set
open SeibergWitten.HeegaardPlug
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {m : M → Fin 3 → ℝ}

/-- **A unit field can be turned** so that it is constant in a ball. -/
theorem exists_isUnitHomotopic_ball {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) {ρ : ℝ} (hρ : 0 < ρ) (hfρ : closedBall 0 ρ ⊆ f.source)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ x, m x ⬝ᵥ m x = 1) :
    ∃ g, IsUnitHomotopic g ∧ ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧
      (∀ x, imQ (n x) = star (g x) * imQ (m x) * g x) ∧
        (∀ x ∈ f '' closedBall 0 (ρ / 2), n x = m (f 0)) ∧
          ∀ x ∉ f '' closedBall 0 ρ, n x = m x := by
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ × ℝ) (n := ⊤)
    (s := (ball (0 : ℂ × ℝ) ρ)ᶜ) (t := closedBall 0 (ρ / 2)) isOpen_ball.isClosed_compl
    isClosed_closedBall (disjoint_compl_left_iff_subset.2 (closedBall_subset_ball (by linarith)))
  let S (s : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (1 - Real.smoothTransition s * χ p) • p
  have hS0 (s : ℝ) (p : ℂ × ℝ) (hp : p ∉ closedBall 0 ρ) : S s p = p := by
    have h4 : χ p = 0 := h1 fun h => hp (ball_subset_closedBall h)
    simp [S, h4]
  have hS (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ closedBall 0 ρ) : S s p ∈ closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff] at hp ⊢
    have h4 := mul_nonneg (Real.smoothTransition.nonneg s) (h3 p).1
    have h5 := mul_le_one₀ (Real.smoothTransition.le_one s) (h3 p).1 (h3 p).2
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hp
  have hSf (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ f.source) : S s p ∈ f.source := by
    by_cases h : p ∈ closedBall 0 ρ
    · exact hfρ (hS s p h)
    · rwa [hS0 s p h]
  have hmf : ContDiffOn ℝ ∞ (fun p => m (f p)) f.source :=
    contMDiffOn_iff_contDiffOn.1 (hm.comp_contMDiffOn hf.contMDiffOn)
  have hSs : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => S q.1 q.2 := by
    have h4 : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
    exact (contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (h4.comp contDiff_snd))).smul contDiff_snd
  let G (s : ℝ) (x : M) (j : Fin 3) : ℝ :=
    m x j + f.target.indicator ((fun p => m (f (S s p)) j - m (f p) j) ∘ f.symm) x
  have hG (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ f.source) : G s (f p) = m (f (S s p)) := by
    funext j
    simp only [G, indicator_of_mem (f.map_source hp), Function.comp_apply, f.left_inv hp]
    ring
  have hG0 (s : ℝ) (x : M) (hx : x ∉ f '' closedBall 0 ρ) : G s x = m x := by
    by_cases h : x ∈ f.target
    · have h4 := hG s _ (f.map_target h)
      rwa [hS0 s _ fun h4 => hx ⟨_, h4, f.right_inv h⟩, f.right_inv h] at h4
    · funext j
      simp only [G, indicator_of_notMem h, add_zero]
  have hGs (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (G s) := by
    refine contMDiff_pi_space.2 fun j => (contMDiff_pi_space.1 hm j).add (hf.contMDiff_indicator
      ?_ (isCompact_closedBall (0 : ℂ × ℝ) ρ) hfρ fun p _ hp => ?_)
    · have h4 := contDiffOn_pi.1 hmf j
      exact (h4.comp (hSs.comp (contDiff_const.prodMk contDiff_id)).contDiffOn (hSf s)).sub h4
    · rw [hS0 s p hp, sub_self]
  have hG00 : G 0 = m := by
    funext x j
    simp [G, S, Function.comp_def]
  have hG1 (s : ℝ) (x : M) : G s x ⬝ᵥ G s x = 1 := by
    by_cases h : x ∈ f.target
    · rw [← f.right_inv h, hG s _ (f.map_target h), hm1]
    · rw [hG0 s x fun ⟨p, hp, h4⟩ => h (h4 ▸ f.map_source (hfρ hp)), hm1]
  obtain ⟨g, hg, hgG⟩ := exists_isUnitHomotopic_of_continuousOn (isCompact_closedBall (0 : ℂ × ℝ) ρ)
    (N := fun q => m (f (S q.1 q.2)))
    (hmf.continuousOn.comp hSs.continuous.continuousOn fun q hq => hfρ (hS _ _ hq.2)) hGs hG1
    fun x => (em (x ∈ f '' closedBall 0 ρ)).imp
      (fun ⟨p, hp, h⟩ => ⟨p, hp, fun s => h ▸ hG s p (hfρ hp)⟩)
      fun h s => (hG0 s x h).trans (hG0 0 x h).symm
  refine ⟨g, hg, G 1, hGs 1, hG00 ▸ hgG, ?_, hG0 1⟩
  rintro _ ⟨p, hp, rfl⟩
  have h4 : χ p = 1 := h2 hp
  rw [hG 1 p (hfρ (closedBall_subset_closedBall (by linarith) hp))]
  simp [S, h4]

/-- **A unit field can be turned** so that it is constant in each of some disjoint balls. -/
theorem exists_isUnitHomotopic_balls {ι : Type*} [Finite ι]
    {f : ι → OpenPartialHomeomorph (ℂ × ℝ) M} (hf : ∀ j, IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j))
    {ρ : ℝ} (hρ : 0 < ρ) (hfρ : ∀ j, closedBall 0 ρ ⊆ (f j).source)
    (hd : Pairwise fun i j => Disjoint (f i '' closedBall 0 ρ) (f j '' closedBall 0 ρ))
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ x, m x ⬝ᵥ m x = 1) :
    ∃ g, IsUnitHomotopic g ∧ ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧
      (∀ x, imQ (n x) = star (g x) * imQ (m x) * g x) ∧
        (∀ j, ∀ x ∈ f j '' closedBall 0 (ρ / 2), n x = m (f j 0)) ∧
          ∀ x, (∀ j, x ∉ f j '' closedBall 0 ρ) → n x = m x := by
  classical
  have := Fintype.ofFinite ι
  have h (s : Finset ι) : ∃ g, IsUnitHomotopic g ∧ ∃ n : M → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, imQ (n x) = star (g x) * imQ (m x) * g x) ∧
        (∀ j ∈ s, ∀ x ∈ f j '' closedBall 0 (ρ / 2), n x = m (f j 0)) ∧
          ∀ x, (∀ j ∈ s, x ∉ f j '' closedBall 0 ρ) → n x = m x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, ⟨fun _ => 1, contMDiff_const, by simp, by simp, by simp⟩, m, hm,
        by simp, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨g, hg, n, hn, hgn, h1, h2⟩ := ih
      obtain ⟨k, hk, n', hn', hkn, h3, h4⟩ := exists_isUnitHomotopic_ball (hf i) hρ (hfρ i) hn
        (dotProduct_self_of_imQ_eq hg hm1 hgn)
      have h5 : closedBall (0 : ℂ × ℝ) (ρ / 2) ⊆ closedBall 0 ρ :=
        closedBall_subset_closedBall (by linarith)
      refine ⟨_, hg.mul hk, n', hn', fun x => ?_, fun j hj x hx => ?_, fun x hx => ?_⟩
      · rw [hkn, hgn, star_mul]
        simp only [mul_assoc]
      · obtain rfl | hj := Finset.mem_insert.1 hj
        · rw [h3 x hx, h2]
          exact fun l hl => disjoint_left.1 (hd (ne_of_mem_of_not_mem hl hi).symm)
            (mem_image_of_mem _ (mem_closedBall_self hρ.le))
        · rw [h4, h1 j hj x hx]
          exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hj hi)) (image_mono h5 hx)
      · rw [h4 x (hx i (Finset.mem_insert_self i s)), h2 x fun j hj =>
          hx j (Finset.mem_insert_of_mem hj)]
  simpa using h Finset.univ

end SeibergWitten.VortexSurface
