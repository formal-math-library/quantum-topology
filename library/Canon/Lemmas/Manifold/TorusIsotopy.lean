/-
Lemmas only: families of embeddings of the two-torus run one after the other.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Isotopies of tori run one after the other

Two embeddings of the two-torus in a vector space with the same image differ by a smooth bijection
of the torus with injective differentials, since an injective immersion of a compact manifold has a
smooth inverse on its image.  After this change of parameter two isotopies run one after the other
with a smooth change of time.

## Main results

* `Manifold.exists_torus_reparametrisation`: embeddings with the same image.
* `Manifold.exists_torus_isotopy_trans`: two isotopies by embeddings of one kind, one after the
  other.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Of two injective immersions of the two-torus with the same image, one is the other composed with
a smooth bijection of the torus with injective differentials. -/
theorem exists_torus_reparametrisation {φ ψ : Circle × Circle → E}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ) (hφi : Function.Injective φ)
    (hφd : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) φ x))
    (hψ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ ψ) (hψi : Function.Injective ψ)
    (hψd : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ψ x))
    (h : Set.range ψ = Set.range φ) :
    ∃ σ : Circle × Circle → Circle × Circle,
      ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ ∧ φ ∘ σ = ψ ∧ Function.Bijective σ ∧
        ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) σ x) := by
  have hmem : ∀ x, ∃ y, φ y = ψ x := fun x => by
    rw [← Set.mem_range, ← h]
    exact Set.mem_range_self x
  choose σ hσ using hmem
  have hcomp : φ ∘ σ = ψ := funext hσ
  have hcont : Continuous σ := by
    rw [(hφ.continuous.isClosedEmbedding hφi).isEmbedding.continuous_iff, hcomp]
    exact hψ.continuous
  have himm : Manifold.IsImmersion ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ := by
    rw [← modelWithCornersSelf_prod] at *
    let c : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
      prodChartedSpace _ _ _ _
    have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∞
        (Circle × Circle) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod Circle Circle
    exact Manifold.isImmersion_of_injective_mfderiv (by simp) hφ hφd
  have hsm : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ := fun x =>
    (ContMDiffAt.iff_comp_isImmersionAt (himm.isImmersionAt (σ x))).2
      ⟨hcont.continuousAt, hcomp ▸ hψ x⟩
  refine ⟨σ, hsm, hcomp, ⟨fun a b hab => hψi (by rw [← hσ, ← hσ, hab]), fun y => ?_⟩, fun x => ?_⟩
  · obtain ⟨x, hx⟩ : φ y ∈ Set.range ψ := h ▸ Set.mem_range_self y
    exact ⟨x, hφi (by rw [hσ, hx])⟩
  · have hd := hψd x
    rw [← hcomp, mfderiv_comp x ((hφ _).mdifferentiableAt (by simp))
      ((hsm x).mdifferentiableAt (by simp))] at hd
    exact Function.Injective.of_comp hd

/-- Two smooth families of embeddings of the two-torus, the second beginning with the image with
which the first ends, run one after the other as one smooth family.  Its members are embeddings of
the same kind `P` if a smooth injective immersion of the torus in itself does not change the
kind. -/
theorem exists_torus_isotopy_trans {P : (Circle × Circle → E) → Prop}
    (hs : ∀ φ, P φ → ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ ∧ Function.Injective φ ∧
      ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) φ x))
    (hP : ∀ φ (σ : Circle × Circle → Circle × Circle), P φ →
      ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ → Function.Injective σ →
      (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) σ x)) → P (φ ∘ σ))
    {Φ Ψ : ℝ → Circle × Circle → E}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, E) ∞
      fun p : ℝ × (Circle × Circle) => Φ p.1 p.2)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, E) ∞
      fun p : ℝ × (Circle × Circle) => Ψ p.1 p.2)
    (hΦP : ∀ t, P (Φ t)) (hΨP : ∀ t, P (Ψ t)) (h : Set.range (Ψ 0) = Set.range (Φ 1)) :
    ∃ Θ : ℝ → Circle × Circle → E,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, E) ∞
        (fun p : ℝ × (Circle × Circle) => Θ p.1 p.2) ∧
      (∀ t, P (Θ t)) ∧ Set.range (Θ 0) = Set.range (Φ 0) ∧ Set.range (Θ 1) = Set.range (Ψ 1) := by
  obtain ⟨hφ, hφi, hφd⟩ := hs _ (hΦP 1)
  obtain ⟨hψ, hψi, hψd⟩ := hs _ (hΨP 0)
  obtain ⟨σ, hσ, hcomp, hbij, hd⟩ := exists_torus_reparametrisation hφ hφi hφd hψ hψi hψd h
  have glue : ∀ u : ℝ, 1 / 3 ≤ u → u ≤ 2 / 3 → ∀ x,
      Φ (Real.smoothTransition (3 * u)) (σ x) = Ψ (Real.smoothTransition (3 * u - 2)) x := by
    intro u h1 h2 x
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), ← hcomp]
    rfl
  refine ⟨fun u x => if u < 1 / 2 then Φ (Real.smoothTransition (3 * u)) (σ x)
    else Ψ (Real.smoothTransition (3 * u - 2)) x, fun p => ?_, fun u => ?_, ?_, ?_⟩
  · have hA : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hB : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    rcases lt_or_ge p.1 (1 / 2) with hp | hp
    · refine (hΦ.comp ((hA.contMDiff.comp contMDiff_fst).prodMk (hσ.comp contMDiff_snd))
        |>.contMDiffAt (x := p)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt
        (continuousAt_const (y := (1 / 2 : ℝ))) hp] with q hq
      simp only [if_pos hq]
      rfl
    · refine (hΨ.comp ((hB.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
        |>.contMDiffAt (x := p)).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_const (y := (1 / 3 : ℝ))).eventually_lt
        continuous_fst.continuousAt (show (1 / 3 : ℝ) < p.1 by linarith)] with q hq
      rcases lt_or_ge q.1 (1 / 2) with hq' | hq'
      · simp only [if_pos hq']
        exact glue q.1 hq.le (by linarith) q.2
      · simp only [if_neg hq'.not_gt]
        rfl
  · by_cases hu : u < 1 / 2
    · simp only [if_pos hu]
      exact hP _ σ (hΦP _) hσ hbij.1 hd
    · simp only [if_neg hu]
      exact hΨP _
  · simp only [if_pos (show (0 : ℝ) < 1 / 2 by norm_num), mul_zero, Real.smoothTransition.zero]
    exact hbij.2.range_comp (Φ 0)
  · simp only [if_neg (show ¬ (1 : ℝ) < 1 / 2 by norm_num), show (3 : ℝ) * 1 - 2 = 1 by norm_num,
      Real.smoothTransition.one]

end Manifold

end
