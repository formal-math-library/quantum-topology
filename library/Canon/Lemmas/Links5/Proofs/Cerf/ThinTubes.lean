/-
Tubes from maps which embed their cores.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Level
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes

/-!
# Thin tubes

Maps into a regular level of a four-manifold which embed their cores and have injective
differentials along them are tubes once they are thin.

## Main results

* `Links5.Cerf.exists_isTubeSystem_of_cores`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {m : ℕ}

/-- **Maps into a regular level which embed their cores are tubes once they are thin.** -/
theorem exists_isTubeSystem_of_cores (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {K : Fin m → ℝ × ℂ → M}
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (K i))
    (hper : ∀ i t w, K i (t + 2 * π, w) = K i (t, w)) (hlev : ∀ i p, h (K i p) = 0)
    (hd : ∀ i s, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (K i) (s, 0)))
    (hinj : ∀ i j s t, K i (s, 0) = K j (t, 0) → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)) :
    ∃ r > (0 : ℝ), ∀ g : Fin m → ℂ → ℂ, (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, Injective (g i)) →
      (∀ i w, Injective (fderiv ℝ (g i) w)) → (∀ i w, ‖g i w‖ < r) →
      IsTubeSystem {x | h x = 0} fun i p => K i (p.1, g i p.2) := by
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  set L : Fin m → ℝ × ℂ → zeroSet (levelFun h 0) := fun i p =>
    ⟨K i p, mem_zeroSet_levelFun.2 (hlev i p)⟩
  have hL : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (L i) := fun i =>
    contMDiffOn_univ.1 (hZ.contMDiffOn_of_comp_val (hK i).contMDiffOn)
  have hcores : IsCores L := ⟨hL, fun i t w => Subtype.ext (hper i t w), fun i s => by
    have hi := hd i s
    rw [show K i = Subtype.val ∘ L i from rfl,
      mfderiv_comp (s, 0) ((hZ.contMDiff_val _).mdifferentiableAt (by simp))
        ((hL i).mdifferentiable (by simp) _)] at hi
    let D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (L i) (s, 0)).toLinearMap
    have hD : Injective D := Injective.of_comp hi
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hD⟩,
    fun i j s t e => hinj i j s t (congrArg Subtype.val e)⟩
  obtain ⟨U, -, hU, r, hr, H⟩ := exists_radius (P := ℝ) (K := fun _ => L) (S := {0})
    (fun i => (hL i).comp contMDiff_snd) (fun _ => hcores.periodic) isCompact_singleton
    fun _ _ => hcores
  obtain ⟨h1, h2⟩ := H 0 (hU rfl)
  refine ⟨r, hr, fun g hg hgi hgd hgr => ?_⟩
  have hT : IsTubes fun i => L i ∘ fun p : ℝ × ℂ => (p.1, g i p.2) :=
    isTubes_comp hL hcores.periodic (S := ball 0 r) h1 h2
      (fun i => contDiff_fst.prodMk ((hg i).comp contDiff_snd)) (fun i t w => by simp)
      (fun i p q e => Prod.ext (Prod.mk.inj e).1 (hgi i (Prod.mk.inj e).2))
      (fun i p => bijective_fderiv_normal (hg i) (hgd i) p)
      fun i p => mem_ball_zero_iff.2 (hgr i p.2)
  have key := (isTubes_iff_isTubeSystem hZ (τ := fun (a : Fin 0) _ => a.elim0)).1
    ⟨hT, fun _ a => a.elim0⟩
  exact key.mono sdiff_subset

end Links5.Cerf
