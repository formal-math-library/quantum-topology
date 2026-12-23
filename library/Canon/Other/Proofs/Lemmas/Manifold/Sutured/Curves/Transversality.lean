import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.FibreDifferential

/-!
# Transversality read off crossing curve systems

Whether two regular zero sets on the edge cross depends on the sets alone: if the zero sets of two
functions lie in two systems that cross at a point, their differentials and that of the height are
independent there.

## Main results

* `Canon.Sutured.Piece.Crosses.surjective_mfderiv`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

namespace Sutured.Piece

variable {P : Piece N} {A B : Set N}

/-- If near a crossing point the levels of two functions on the edge lie in the crossing systems,
and each function is independent of the height there, so are both together. -/
theorem Crosses.surjective_mfderiv (hAB : P.Crosses A B) {s z : N → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {x : N}
    (hx : x ∈ A ∩ B) (hxE : P.height x = 0)
    (hA : ∀ᶠ y in 𝓝 x, P.height y = 0 → s y = s x → y ∈ A)
    (hB : ∀ᶠ y in 𝓝 x, P.height y = 0 → z y = z x → y ∈ B)
    (hsr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, s y)) x))
    (hzr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, s y, z y)) x) := by
  obtain ⟨q, p, U, hU, hxU, hq, hp, hAU, hBU, hqp⟩ := hAB x hx
  have hh := P.isCompactSide.contMDiff
  let E := EuclideanSpace ℝ (Fin 3)
  -- vectors killed by a pair kill what vanishes with it
  have hker : ∀ {f g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, f y)) x) → g x = 0 →
      (∀ᶠ y in 𝓝 x, P.height y = 0 → f y = f x → g y = 0) → ∀ v : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) P.height x v = 0 → mvfderiv (𝓡 3) f x v = 0 →
      mvfderiv (𝓡 3) g x v = 0 := fun {f g} hf hg hfr hg0 hev v hv hfv => by
    refine mfderiv_eq_zero_of_eventually_fibre (hh.prodMk_space hf) hg hfr (hev.mono fun y hy h =>
      (hy ((congrArg Prod.fst h).trans hxE) (congrArg Prod.snd h)).trans hg0.symm) ?_
    exact (mfderiv_pair_apply ((hh x).mdifferentiableAt (by simp))
      ((hf x).mdifferentiableAt (by simp)) v).trans (Prod.ext hv hfv)
  have htriple : ∀ {f g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      ∀ v : TangentSpace (𝓡 3) x,
      (show ℝ × ℝ × ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, f y, g y)) x v) =
        (mvfderiv (𝓡 3) P.height x v, mvfderiv (𝓡 3) f x v, mvfderiv (𝓡 3) g x v) :=
    fun {f g} hf hg v => (mfderiv_pair_apply ((hh x).mdifferentiableAt (by simp))
      ((hf.prodMk_space hg x).mdifferentiableAt (by simp)) v).trans (Prod.ext rfl
        (mfderiv_pair_apply ((hf x).mdifferentiableAt (by simp))
          ((hg x).mdifferentiableAt (by simp)) v))
  let D : E →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, s y, z y)) x
  let D' : E →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, q y, p y)) x
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ × ℝ) := by simp [E]
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := D.toLinearMap)).1 ((injective_iff_map_eq_zero D).2 fun v hv => ?_)
  have hv' : (mvfderiv (𝓡 3) P.height x v, mvfderiv (𝓡 3) s x v, mvfderiv (𝓡 3) z x v) =
      (0 : ℝ × ℝ × ℝ) := (htriple hs hz v).symm.trans hv
  have h0 := congrArg Prod.fst hv'
  have hq0 : mvfderiv (𝓡 3) q x v = 0 := hker hs hq hsr ((hAU.le ⟨hx.1, hxU⟩).2) (by
    filter_upwards [hA, hU.eventually_mem hxU] with y hy hyU he h
    exact (hAU.le ⟨hy he h, hyU⟩).2) v h0 (congrArg (·.2.1) hv')
  have hp0 : mvfderiv (𝓡 3) p x v = 0 := hker hz hp hzr ((hBU.le ⟨hx.2, hxU⟩).2) (by
    filter_upwards [hB, hU.eventually_mem hxU] with y hy hyU he h
    exact (hBU.le ⟨hy he h, hyU⟩).2) v h0 (congrArg (·.2.2) hv')
  refine (injective_iff_map_eq_zero D').1
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := D'.toLinearMap)).2 hqp)
    v ?_
  exact (htriple hq hp v).trans (Prod.ext h0 (Prod.ext hq0 hp0))

end Sutured.Piece

end Canon

end
