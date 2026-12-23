import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes

/-!
# The exchange of the two circles of a punctured solid torus

Off the core the exchange `(z, r u) ↦ (u, r z)` is a diffeomorphism which commutes with squeezing
the disc factor.

## Main results

* `Canon.isLocalDiffeomorphAt_exchangeCircles`
* `Canon.exchangeCircles_squeeze`
-/

noncomputable section

open Topology Set Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- The open solid torus without its core. -/
def offCore : TopologicalSpace.Opens (Circle × ℂ) :=
  ⟨{p | p.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩

/-- The second coordinate after the exchange has the same norm as before. -/
theorem norm_exchangeCircles_snd (p : Circle × ℂ) : ‖(exchangeCircles p).2‖ = ‖p.2‖ := by
  simp [exchangeCircles, Circle.norm_coe]

/-- The exchange is smooth off the core. -/
theorem contMDiffOn_exchangeCircles :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ exchangeCircles offCore := by
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
  · refine (contMDiffAt_subtype_iff (U := offCore) (x := ⟨p, hp⟩)).1 ?_
    refine ContMDiff.codRestrict_sphere (n := 1)
      (f := fun q : offCore => ((Circle.exp q.1.2.arg : Circle) : ℂ)) (fun q => ?_)
      (fun q => (Circle.exp q.1.2.arg).2) ⟨p, hp⟩
    refine ContMDiffAt.congr_of_eventuallyEq
      ((contMDiffAt_subtype_iff (U := offCore)
        (f := fun x : Circle × ℂ => ‖x.2‖⁻¹ • x.2) (x := q)).2 ?_) (.of_forall fun r => ?_)
    · exact (((contDiffAt_norm ℝ q.2).inv (norm_ne_zero_iff.2 q.2)).smul
        contDiffAt_id).contMDiffAt.comp _ contMDiffAt_snd
    · show ((Circle.exp r.1.2.arg : Circle) : ℂ) = ‖r.1.2‖⁻¹ • r.1.2
      rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv,
        eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 r.2))]
      exact Complex.norm_mul_exp_arg_mul_I _
  · have hn : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : Circle × ℂ => (‖q.2‖ : ℂ)) p :=
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p.2 (contDiffAt_norm ℝ hp))).contMDiffAt.comp p
        contMDiffAt_snd
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp p
      (hn.prodMk_space (((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst) p))

/-- The exchange is continuous off the core. -/
theorem continuousOn_exchangeCircles : ContinuousOn exchangeCircles (offCore : Set (Circle × ℂ)) :=
  contMDiffOn_exchangeCircles.continuousOn

/-- The exchange is a local diffeomorphism off the core. -/
theorem isLocalDiffeomorphAt_exchangeCircles {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ exchangeCircles p :=
  ⟨{ toFun := exchangeCircles
     invFun := exchangeCircles
     source := offCore
     target := offCore
     map_source' := fun _ hq => exchangeCircles_snd_ne_zero hq
     map_target' := fun _ hq => exchangeCircles_snd_ne_zero hq
     left_inv' := fun _ hq => exchangeCircles_exchangeCircles hq
     right_inv' := fun _ hq => exchangeCircles_exchangeCircles hq
     open_source := offCore.isOpen
     open_target := offCore.isOpen
     contMDiffOn_toFun := contMDiffOn_exchangeCircles
     contMDiffOn_invFun := contMDiffOn_exchangeCircles }, hp, fun _ _ => rfl⟩

/-- Multiplying the disc coordinate by a positive number commutes with the exchange. -/
theorem exchangeCircles_mul_pos {c : ℝ} (hc : 0 < c) (z : Circle) (w : ℂ) :
    exchangeCircles (z, (c : ℂ) * w) =
      ((exchangeCircles (z, w)).1, (c : ℂ) * (exchangeCircles (z, w)).2) := by
  simp [exchangeCircles, Complex.arg_real_mul _ hc, Complex.norm_real, abs_of_pos hc, mul_assoc]

/-- Squeezing the disc factor commutes with the exchange. -/
theorem exchangeCircles_squeeze {δ : ℝ} (hδ : 0 < δ) (z : Circle) (w : ℂ) :
    exchangeCircles (z, BorromeanTubes.squeeze δ w) =
      ((exchangeCircles (z, w)).1, BorromeanTubes.squeeze δ (exchangeCircles (z, w)).2) := by
  have h : ∀ x : ℂ, BorromeanTubes.squeeze δ x = ((δ * (√(1 + ‖x‖ ^ 2))⁻¹ : ℝ) : ℂ) * x := by
    intro x
    simp [BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul,
      mul_assoc]
  rw [h, h, norm_exchangeCircles_snd, exchangeCircles_mul_pos (mul_pos hδ (by positivity))]

end Canon
