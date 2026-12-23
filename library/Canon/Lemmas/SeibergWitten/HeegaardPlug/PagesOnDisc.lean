/-
Pages whose points lie on a disc near one edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageRigidity

/-!
# Pages with their points on a disc

Pages of a trajectory have one point in each collar near an edge. If these points lie on a
holomorphic disc with one point in each collar, then the pages are the disc.

## Main result

* `SeibergWitten.HeegaardPlug.eq_narrowDisc_of_forall_mem`
-/

open Complex FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Pages with their points on a disc** are the disc, if they have one point in each collar near
one edge. -/
theorem eq_narrowDisc_of_forall_mem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {ε μ s₀ : ℝ}
    (hε : ε ∈ Ioo 0 (1 / 4)) (hμ : μ ∈ Ioo 0 ε) (hs₀ : s₀ ∈ Ioo ε (1 / 2)) {z : S}
    {W : Fin g → Set S} (hW : Pairwise fun i j => Disjoint (W i) (W j)) (hz : ∀ i, z ∉ W i)
    {U : ℂ → SymmetricProductSpace S g} (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ)
    (h : let q := narrowDisc ε μ fun ζ => stripForm u (ζ.re, ζ.im)
      ∀ ζ : ℂ, ζ.re ∈ Ioo ε s₀ → U ζ ∈ SymmetricProductSpace.mk '' univ.pi W ∧
        q ζ ∈ SymmetricProductSpace.mk '' univ.pi W ∧
          ∀ p ∈ points (U ζ), p ≠ z → p ∈ points (q ζ)) (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε (1 - ε)) :
    U ζ = narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ := by
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  set l := 1 - 2 * ε + 2 * μ with hl'
  have h1 (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε s₀) :
      U ζ = narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ := by
    obtain ⟨⟨f, hf, hfU⟩, ⟨e, he, heq⟩, h2⟩ := h ζ hζ
    rw [← hfU, ← heq] at h2 ⊢
    refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
    obtain ⟨j, hj⟩ := mem_points_mk.1 (h2 (f i) (mem_points_mk.2 ⟨i, rfl⟩)
      (ne_of_mem_of_not_mem (hf i trivial) (hz i)))
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (hW hij) (he j trivial) (hj ▸ hf i trivial)
    exact hj.symm
  let m (ζ : ℂ) : ℂ := l * ζ + (ε - μ : ℝ)
  have hm (ζ : ℂ) : (m ζ).re = l * ζ.re + (ε - μ) := by
    simp [m, -ofReal_sub]
  have h2 (ζ : ℂ) : narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) (m ζ) =
      stripForm u (ζ.re, ζ.im) := by
    have h3 : (m ζ - (ε - μ : ℝ)) / (l : ℝ) = ζ := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hl.ne')]
    rw [narrowDisc, ← hl', h3]
  have h3 (x : ℝ) : x ∈ Ioo (μ / l) (1 - μ / l) ↔ l * x + (ε - μ) ∈ Ioo ε (1 - ε) := by
    rw [mem_Ioo, mem_Ioo, lt_sub_comm, div_lt_iff₀ hl, div_lt_iff₀ hl]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  have h4 : m ((ζ - (ε - μ : ℝ)) / (l : ℝ)) = ζ := by
    simp only [m]
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hl.ne'), sub_add_cancel]
  have h5 := eq_stripForm_of_forall hu (μ := μ / l) (U := fun ζ => U (m ζ)) (r := μ / l)
    (r' := (s₀ - ε + μ) / l) (div_nonneg hμ.1.le hl.le)
    (fun ζ hζ => (hU (m ζ) (hm ζ ▸ (h3 ζ.re).1 hζ)).comp ζ ?_) ?_ le_rfl ?_
    (fun ζ hζ => ?_) ((ζ - (ε - μ : ℝ)) / (l : ℝ)) ?_
  · rwa [h4] at h5
  · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffAt
  · gcongr
    linarith [hs₀.1]
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hl]
    linarith [hs₀.2, hε.2]
  · rw [← h2, h1 (m ζ)]
    rw [hm]
    have h6 := (div_lt_iff₀ hl).1 hζ.1
    have h7 := (lt_div_iff₀ hl).1 hζ.2
    constructor <;> linarith
  · rw [h3, ← hm, h4]
    exact hζ

end SeibergWitten.HeegaardPlug
