/-
Diffeomorphisms of a cylinder which change the time, depending on the place.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changes of the time which depend on the place

On the product of the line with a manifold the time can be changed by an increasing function which
depends on the point of the manifold.

## Main result

* `Manifold.exists_diffeomorph_time`
-/

open Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **Changes of the time** which depend on the place are diffeomorphisms of the cylinder. -/
theorem exists_diffeomorph_time {σ : N × ℝ → ℝ} (hσ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ σ)
    (hσ' : ∀ y t, 0 < deriv (fun t => σ (y, t)) t) (hs : ∀ y, Surjective fun t => σ (y, t)) :
    ∃ j : (ℝ × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × N),
      ∀ p, j p = (σ (p.2, p.1), p.2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by simp)
  let Φ : N × ℝ → N × ℝ := fun q => (q.1, σ q)
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ := contMDiff_fst.prodMk hσ
  have hloc : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ := fun q => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun p => hΦ p)
      (bijective_mfderiv_of_injective ((injective_mfderiv_iff_of_fst_eq
        (hΦ.mdifferentiableAt (by simp)) fun _ => rfl).2 ?_))
    show Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => σ (q.1, t)) q.2)
    rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero (fderiv ℝ (fun t => σ (q.1, t)) q.2)).2 fun v hv => ?_
    rw [fderiv_eq_smul_deriv, smul_eq_mul] at hv
    exact (mul_eq_zero.1 hv).resolve_right (hσ' q.1 q.2).ne'
  have hbij : Bijective Φ := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (show (p.1, σ p) = (q.1, σ q) from h)
      have h2 : σ (p.1, p.2) = σ (p.1, q.2) := h2.trans (by rw [h1])
      exact Prod.ext h1 ((strictMono_of_deriv_pos (hσ' p.1)).injective h2)
    · obtain ⟨t, ht⟩ := hs q.1 q.2
      exact ⟨(q.1, t), Prod.ext rfl ht⟩
  exact ⟨(Diffeomorph.prodComm _ _ _ _ _).trans ((hloc.diffeomorphOfBijective hbij).trans
    (Diffeomorph.prodComm _ _ _ _ _)), fun p => rfl⟩

end Manifold
