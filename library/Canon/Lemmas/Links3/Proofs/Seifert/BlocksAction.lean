/-
The circle action and the fibration of Seifert blocks are those of the presentation they give.
-/
import Canon.Lemmas.Links3.Proofs.Seifert.BlocksPresentation
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Published3.Seifert.OrbitFibration

/-!
# The circle action of Seifert blocks

The proofs about Seifert manifolds with three singular fibres let the angles act on the smooth
coordinates of the blocks.  This is the official circle action of the presentation that the blocks
give, and so the official fibration by the orbits is that of the blocks.

## Main results

* `Published3.Links.SeifertBlocks.exp_smul_eq_circleAction`: the actions agree.
* `Published3.Links.SeifertBlocks.fibration_eq`: the fibrations agree.
-/

open Manifold3
open scoped Manifold ContDiff

namespace Published3.Links.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b)

/-- **The circle action.** The point `exp (i s)` of the circle acts on the presentation given by the
blocks as the angle `s` does on the blocks. -/
theorem exp_smul_eq_circleAction (s : ℝ) (x : M) :
    letI := SeifertPresentation.circleAction (toPresentation B)
    Circle.exp s • x = Manifold3.SeifertBlocks.circleAction B s x := by
  let P := toPresentation B
  let := P.circleAction
  rcases P.exists_eq x with ⟨⟨z, v⟩, rfl⟩ | ⟨i, ⟨w, v⟩, rfl⟩
  · obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
    refine (P.circleAction_bundle _ _ _).trans ?_
    rw [← Circle.exp_add, add_comm]
    exact (bundle_exp B z _).trans ((B.circleAction_pants s φ
      (Manifold3.SeifertBlocks.holedAnnulus_subset_domain z.2)).symm.trans
        (congrArg (B.circleAction s) (bundle_exp B z φ).symm))
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    have h : Circle.exp s ^ (-β i) * Circle.exp t = Circle.exp (t - (β i : ℝ) * s) := by
      rw [← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
      congr 1
      push_cast
      ring
    refine (P.circleAction_tube _ _ _ _).trans ?_
    rw [h]
    refine (tube_exp B i _ _).trans (Eq.trans ?_
      (congrArg (B.circleAction s) (tube_exp B i w t).symm))
    rw [B.circleAction_torus]
    refine congrArg (B.torus i) (Prod.ext rfl ?_)
    show ((Circle.exp s ^ b i : Circle) : ℂ) * w =
      Complex.exp (((b i : ℝ) * s : ℝ) * Complex.I) * w
    rw [← Circle.exp_zsmul, Circle.coe_exp, zsmul_eq_mul]

/-- **The fibration.** The fibration of a compact manifold by the orbits of the blocks is that of
the presentation given by the blocks. -/
theorem fibration_eq [CompactSpace M] (hβ : ∀ i, 0 < β i) :
    Manifold3.SeifertBlocks.fibration B hβ =
      SeifertPresentation.fibration (toPresentation B) fun i => (hβ i).ne' := by
  have h : (B.fibration hβ).fibres =
      ((toPresentation B).fibration fun i => (hβ i).ne').fibres := by
    let := (toPresentation B).circleAction
    ext x y
    refine (B.fibration_fibres_iff hβ x y).trans (Iff.trans ?_ (Setoid.comm' _))
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨Circle.exp s, exp_smul_eq_circleAction B s x⟩
    · rintro ⟨θ, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
      exact ⟨s, (exp_smul_eq_circleAction B s x).symm⟩
  revert h
  cases B.fibration hβ
  cases (toPresentation B).fibration fun i => (hβ i).ne'
  rintro rfl
  rfl

end Published3.Links.SeifertBlocks
