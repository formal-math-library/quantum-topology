/-
Thinning tubes over finitely many patches.
-/
import Canon.Lemmas.TopologicalFour.Tower.PushOff.CutIn
import Canon.Lemmas.TopologicalFour.Tower.PushOff.Squash
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Thinning over patches

A family of tubes is changed over finitely many disjoint patches only by squashing the fibres:
the cores stay, and over the inner squares the tube is the old one read on a tiny fibre disc.

## Main results

* `TopologicalFour.PushOff.exists_thinning`: the thinned family.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour.PushOff

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (S i)] [∀ i, T2Space (S i)]

/-- **Thinning.** For patches with disjoint images of the ball of radius `7` a family of
immersed tubes has a family with the same cores which is the old one outside the images of the
balls of radius `6` and, over the balls of radius `5`, the old one read through
`squash ρ 1`. -/
theorem exists_thinning {t : ∀ i, S i × EuclideanSpace ℝ (Fin 2) → M}
    (ht : ∀ i, ContMDiff ((𝓡∂ 2).prod (𝓡 2)) IM ∞ (t i))
    (ht' : ∀ i p, Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) IM (t i) p))
    {J : Type*} [Finite J] {idx : J → ι} {c : ∀ j, ℝ × ℝ → S (idx j)}
    (hc : ∀ j, ∀ u ∈ ball (0 : ℝ × ℝ) 7, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (c j) u)
    (hinj : ∀ j, InjOn (c j) (ball (0 : ℝ × ℝ) 7))
    (hdisj : ∀ j k, ∀ u ∈ ball (0 : ℝ × ℝ) 7, ∀ v ∈ ball (0 : ℝ × ℝ) 7,
      (⟨idx j, c j u⟩ : Σ i, S i) = ⟨idx k, c k v⟩ → j = k)
    {ρ : J → ℝ} (hρ : ∀ j, 0 < ρ j) :
    ∃ G : ∀ i, S i × EuclideanSpace ℝ (Fin 2) → M,
      (∀ i, ContMDiff ((𝓡∂ 2).prod (𝓡 2)) IM ∞ (G i)) ∧
      (∀ i p, Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) IM (G i) p)) ∧
      (∀ x : Σ i, S i, G x.1 (x.2, 0) = t x.1 (x.2, 0)) ∧
      (∀ x : Σ i, S i, (∀ j, ∀ u ∈ closedBall (0 : ℝ × ℝ) 6, x ≠ ⟨idx j, c j u⟩) →
        ∀ w, G x.1 (x.2, w) = t x.1 (x.2, w)) ∧
      ∀ j, ∀ u ∈ closedBall (0 : ℝ × ℝ) 5, ∀ w,
        G (idx j) (c j u, w) = t (idx j) (c j u, squash (ρ j) 1 w) := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨5, 6, by norm_num, by norm_num⟩
  have hb : ∀ u, b u ∈ Icc (0 : ℝ) 1 := fun u => ⟨b.nonneg, b.le_one⟩
  let sq : J → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) :=
    fun j q => (q.1, squash (ρ j) (b q.1) q.2)
  have hsq : ∀ j p, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ∞ (sq j) p ∧
      Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (sq j) p) := by
    intro j p
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ⟨(contDiffAt_fst.prodMk (contDiffAt_squash (b.contDiff.contDiffAt.comp p contDiffAt_fst)
      contDiffAt_snd (hb _).1)).contMDiffAt, ?_⟩
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_squash (hρ j) b.contDiff hb p
  -- the patch times the fibre into the tube
  let g : ∀ j, (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) → M := fun j q =>
    t (idx j) (Prod.map (c j) id (sq j q))
  have hg : ∀ j, ∀ u ∈ ball (0 : ℝ × ℝ) 7, ∀ w,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) IM ∞ (g j) (u, w) ∧
        Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) IM (g j) (u, w)) := fun j u hu w => by
    have hm : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ((𝓡∂ 2).prod (𝓡 2)) ∞ (Prod.map (c j) id)
        (sq j (u, w)) := (hc j u hu).contMDiffAt.prodMap contMDiffAt_id
    refine ⟨((ht _) _).comp (u, w) (hm.comp (u, w) (hsq j _).1), ?_⟩
    rw [show g j = t (idx j) ∘ Prod.map (c j) id ∘ sq j from rfl,
      mfderiv_comp (u, w) ((ht _ _).mdifferentiableAt (by simp))
        ((hm.comp (u, w) (hsq j _).1).mdifferentiableAt (by simp)),
      mfderiv_comp (u, w) (hm.mdifferentiableAt (by simp))
        ((hsq j _).1.mdifferentiableAt (by simp))]
    have hB : Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ((𝓡∂ 2).prod (𝓡 2))
        (Prod.map (c j) id) (sq j (u, w))) := by
      rw [mfderiv_prodMap ((hc j _ hu).mdifferentiableAt (by simp)) mdifferentiableAt_id,
        mfderiv_id]
      intro v v' h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (((hc j u hu).mfderivToContinuousLinearEquiv (by simp)).injective h1) h2
    exact (ht' _ _).comp (hB.comp (hsq j (u, w)).2)
  obtain ⟨G, hG, hval, hout, himm⟩ := exists_cutInFamily ht (idx := idx) (c := c)
    (O := fun _ => ball (0 : ℝ × ℝ) 7) (fun _ => isOpen_ball) hc hinj hdisj
    (g := g) (fun j u hu w => (hg j u hu w).1)
    (K := fun _ => closedBall (0 : ℝ × ℝ) 6) (fun _ => isCompact_closedBall _ _)
    (fun _ => closedBall_subset_ball (by norm_num))
    (fun j u _ hu w => by
      rw [mem_closedBall, not_le] at hu
      show t (idx j) (c j u, squash (ρ j) (b u) w) = _
      rw [b.zero_of_le_dist hu.le, squash_amount_zero])
  refine ⟨G, hG, fun i p => himm ⟨i, p.1⟩ p.2 (fun j u hu _ => (hg j u hu p.2).2)
    (fun _ => ht' i p), fun x => ?_, hout, fun j u hu w => ?_⟩
  · by_cases hx : ∃ j, ∃ u ∈ closedBall (0 : ℝ × ℝ) 6, x = ⟨idx j, c j u⟩
    · obtain ⟨j, u, hu, rfl⟩ := hx
      rw [hval j u (closedBall_subset_ball (by norm_num) hu)]
      show t (idx j) (c j u, squash (ρ j) (b u) 0) = _
      rw [squash_zero]
    · push Not at hx
      exact hout x hx 0
  · rw [hval j u (closedBall_subset_ball (by norm_num) hu)]
    show t (idx j) (c j u, squash (ρ j) (b u) w) = _
    rw [b.one_of_mem_closedBall hu]

end TopologicalFour.PushOff
