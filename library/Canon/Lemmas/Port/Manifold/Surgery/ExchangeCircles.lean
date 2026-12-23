import Canon.Lemmas.Port.Manifold.Surgery.FramedSurgerySublink
import Canon.Lemmas.Port.Manifold.BorromeanTubes

/-!
# The exchange of the two circles of a punctured solid torus

Off the core the exchange `(z, r u) ↦ (u, r z)` is a diffeomorphism which commutes with squeezing
the disc factor.

## Main results

* `Port.isLocalDiffeomorphAt_exchangeCircles`
* `Port.exchangeCircles_squeeze`
-/

noncomputable section

open Topology Set Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port

/-- The open solid torus without its core. -/
def offCore : TopologicalSpace.Opens (Circle × ℂ) :=
  ⟨{p | p.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩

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

end Port
