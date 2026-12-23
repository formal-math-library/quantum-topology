/-
The square torus as a Riemann surface.
-/
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The complex torus `ℂ / (ℤ + iℤ)`

The torus with the charts that are local inverses of the projection from `ℂ`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The torus `ℂ / (ℤ + iℤ)`, as two circles: the real and the imaginary part modulo one. -/
def SquareTorus : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

namespace SquareTorus

instance : TopologicalSpace SquareTorus :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : AddCommGroup SquareTorus :=
  inferInstanceAs (AddCommGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : CompactSpace SquareTorus :=
  inferInstanceAs (CompactSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : T2Space SquareTorus :=
  inferInstanceAs (T2Space (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- The projection of `ℂ` to the torus. -/
def proj (z : ℂ) : SquareTorus := ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ)))

/-- The representative with both coordinates in `[0, 1)`. -/
def lift (q : SquareTorus) : ℂ :=
  ⟨AddCircle.equivIco (1 : ℝ) 0 q.1, AddCircle.equivIco (1 : ℝ) 0 q.2⟩

/-- It is a representative. -/
theorem proj_lift (q : SquareTorus) : proj (lift q) = q :=
  Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco

/-- The projection is additive. -/
theorem proj_add (z w : ℂ) : proj (z + w) = proj z + proj w :=
  Prod.ext (by simp [proj]; rfl) (by simp [proj]; rfl)

/-- `1` is a period. -/
theorem proj_one : proj 1 = 0 :=
  Prod.ext (by simp [proj, AddCircle.coe_period]; rfl) (by simp [proj]; rfl)

/-- `i` is a period. -/
theorem proj_I : proj I = 0 :=
  Prod.ext (by simp [proj]; rfl) (by simp [proj, AddCircle.coe_period]; rfl)

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj := by
  have h : IsLocalHomeomorph (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ))
      ((↑) : ℝ → AddCircle (1 : ℝ))) := by
    intro x
    obtain ⟨e, he, he'⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) x.1
    obtain ⟨f, hf, hf'⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) x.2
    exact ⟨e.prod f, ⟨he, hf⟩, funext fun y =>
      Prod.ext (congrFun he' y.1) (congrFun hf' y.2)⟩
  exact h.comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

/-- The charts of the torus: the local inverses of the projection. -/
instance : ChartedSpace ℂ SquareTorus :=
  isLocalHomeomorph_proj.chartedSpaceOfRightInverse proj_lift

/-- Two points with one image are exchanged by a translation over the torus. -/
theorem exists_translation {x y : ℂ} (h : proj x = proj y) (z : ℂ) :
    proj (z + (y - x)) = proj z := by
  have h0 : proj (y - x) = 0 := by
    have := proj_add x (y - x)
    rw [add_sub_cancel, ← h] at this
    exact add_eq_left.1 this.symm
  rw [proj_add, h0, add_zero]

/-- These translations are holomorphic. -/
theorem exists_deck (n : WithTop ℕ∞) (x y : ℂ) (h : proj x = proj y) :
    ∃ φ : ℂ → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, proj (φ z) = proj z :=
  ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
    Eventually.of_forall (exists_translation h)⟩

/-- The changes of coordinates are translations, so the torus is a complex manifold. -/
instance : IsManifold 𝓘(ℂ) ω SquareTorus :=
  isLocalHomeomorph_proj.isManifold_chartedSpaceOfRightInverse proj_lift (exists_deck ω)

/-- The chart at a point is the inverse of the projection near its representative. -/
theorem chartAt_eq (q : SquareTorus) :
    chartAt ℂ q = (isLocalHomeomorph_proj.localInverseAt (lift q)).trans
      (OpenPartialHomeomorph.refl ℂ) :=
  rfl

end SquareTorus

end Manifold

end
