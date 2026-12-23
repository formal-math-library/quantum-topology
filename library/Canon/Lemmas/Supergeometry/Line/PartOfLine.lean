import Canon.Lemmas.Supergeometry.Line.Domain
import Canon.Lemmas.Supergeometry.OddCoefficient

/-!
# Open parts of the super Euclidean line

## Main definitions

* `Supermanifold.partOfLine V`: an open part of the line as a family over the point.

## Main results

* `Supermanifold.restrict_timesOdd_eq_iff`: when the odd function `f θ` is a multiple of `θ`.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

instance {q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin 0))} : Subsingleton (superDomain 0 q W).space :=
  inferInstanceAs (Subsingleton W)

instance {p q : ℕ} : Nonempty (superDomain p q ⊤).space :=
  ⟨(⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin p))))⟩

variable {V : Opens (EuclideanSpace ℝ (Fin 1))}

/-- An open part of the super Euclidean line as a family over the point. -/
abbrev partOfLine (V : Opens (EuclideanSpace ℝ (Fin 1))) : LineFamily (superDomain 0 0 ⊤) :=
  .ofDomain 0 (W := ⊤) (V := V) fun _ _ => trivial

/-- The function `f θ` is `r θ` on an open set exactly if `f` has the value `r` there. -/
theorem restrict_timesOdd_eq_iff {U W : Opens V} (h : W ≤ U) (f : smoothFunctions (openImage U))
    (r : ℝ) : (superDomain 1 1 V).restrict h (timesOdd (W := V) f) = r • oddCoordinate 0 ↔
      ∀ z (hz : z ∈ W), f.1 ⟨z.1, z, h hz, rfl⟩ = r := by
  constructor
  · intro e z hz
    have := congrArg (fun a => ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) a 0)
      (congrFun (congrArg Subtype.val e) ⟨z.1, z, hz, rfl⟩)
    change ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) (algebraMap ℝ _ (f.1 _) *
      ExteriorAlgebra.ι ℝ _) 0 = ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ)
        (r • ExteriorAlgebra.ι ℝ _) 0 at this
    rw [← Algebra.smul_def, map_smul, map_smul, ExteriorAlgebra.ι_leftInverse] at this
    simpa using this
  · intro e
    refine Subtype.ext (funext ?_)
    rintro ⟨_, z, hz, rfl⟩
    change algebraMap ℝ _ (f.1 _) * ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ) =
      r • ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ)
    rw [← Algebra.smul_def, e z hz]

/-- A smooth function on an open set of the line whose derivative is zero is constant on connected
open subsets. -/
theorem eq_of_partialDeriv_eq_zero {f : smoothFunctions V} (h : partialDeriv 0 f = 0)
    {B : Set (EuclideanSpace ℝ (Fin 1))} (hB : IsOpen B) (hB' : IsPreconnected B) (hV : B ⊆ V)
    {x y : V} (hx : x.1 ∈ B) (hy : y.1 ∈ B) : f.1 x = f.1 y := by
  rw [← extendByZero_apply f.1, ← extendByZero_apply f.1]
  refine hB.is_const_of_fderiv_eq_zero hB' (fun z hz =>
    (differentiableAt_extendByZero f ⟨z, hV hz⟩).differentiableWithinAt)
    (fun z hz => ContinuousLinearMap.ext fun v => ?_) hx hy
  have hv : v = v 0 • EuclideanSpace.single 0 1 := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  rw [hv, map_smul]
  exact (congrArg (v 0 • ·) (congrFun (congrArg Subtype.val h) ⟨z, hV hz⟩)).trans (smul_zero _)

end Supermanifold

end
