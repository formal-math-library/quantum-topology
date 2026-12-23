/-
Normal multicurves of an ideal triangulation: two cut closed curves with the same faces and
sides are freely homotopic.
-/
import Canon.Lemmas.Surface.NormalCurve.Reparam
import Canon.Lemmas.Surface.NormalCurve.StripHomotopy
import Canon.Lemmas.Surface.NormalCurveCores

/-!
# Cut curves with the same faces and sides are freely homotopic

Two closed curves with cut structures that have the same number of pieces, the same faces and
the same sides run through the same triangles in the same order.  A reparametrisation `φ` of
the line sends the cut times of the first to the cut times of the second; the first curve is
freely homotopic to the second one reparametrised by `φ`, by the straight homotopy in every
triangle, and the reparametrised curve to the second curve itself.

* `Surface.IdealTriangulation.IsCutStructure.loopHomotopic`: the free homotopy.
-/

open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- Two closed curves with cut structures with the same number of pieces, the same faces and
the same sides (the cut times and the lifts may differ) are freely homotopic. -/
theorem IsCutStructure.loopHomotopic {γ γ' : ℝ → S} {m : ℕ} {t t' : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y y' : ℤ → ℝ → Fin 3 → ℝ} (_hγ : Continuous γ) (hγ' : Continuous γ')
    (_hp : Function.Periodic γ 1) (hp' : Function.Periodic γ' 1)
    (h : lam.IsCutStructure γ m t f a b y) (h' : lam.IsCutStructure γ' m t' f a b y') :
    LoopHomotopic γ γ' := by
  obtain ⟨φ, hφ, hφt, hφI, hφ1⟩ :=
    exists_reparam h.pos h.strictMono h'.strictMono h.t_add h'.t_add
  exact (h.loopHomotopic_comp h' hφ hφt hφI hφ1).trans
    (LoopHomotopic.comp_reparam hγ' hp' hφ hφ1)

end IdealTriangulation

end Surface
