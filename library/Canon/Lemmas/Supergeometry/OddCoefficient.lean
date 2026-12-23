import Canon.Lemmas.Supergeometry.DomainPoints

/-!
# Odd functions of one odd coordinate

The odd functions on a superdomain of dimension `p|1` are the products `f θ` with a smooth function
`f`, their coefficient.

## Main definitions

* `Supermanifold.timesOdd f`: the odd function `f θ`.
* `Supermanifold.oddCoefficient a`: the coefficient of `a`.
-/

open TopologicalSpace

noncomputable section

namespace Supermanifold

/-- The elements of the exterior algebra of a line. -/
theorem exists_eq_add_smul_ι (w : ExteriorAlgebra ℝ (Fin 1 → ℝ)) :
    ∃ r s : ℝ, w = algebraMap ℝ _ r + s • ExteriorAlgebra.ι ℝ (Pi.single 0 1) := by
  set θ := ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ)
  have hθ : θ * θ = 0 := ExteriorAlgebra.ι_sq_zero _
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | ι v =>
    refine ⟨0, v 0, ?_⟩
    rw [map_zero, zero_add, ← map_smul]
    refine congrArg _ (funext fun i => ?_)
    simp [Subsingleton.elim i 0]
  | mul a b ha hb =>
    obtain ⟨r, s, rfl⟩ := ha
    obtain ⟨r', s', rfl⟩ := hb
    refine ⟨r * r', r * s' + r' * s, ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hθ, smul_zero, add_zero, smul_smul, add_smul]
    module
  | add a b ha hb =>
    obtain ⟨r, s, rfl⟩ := ha
    obtain ⟨r', s', rfl⟩ := hb
    exact ⟨r + r', s + s', by rw [map_add, add_smul]; abel⟩

variable {p : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {V V' : Opens (superDomain p 1 W).space}

/-- The odd function `f θ`. -/
def timesOdd : smoothFunctions (openImage V) →ₗ[ℝ] (superDomain p 1 W).functions V :=
  (LinearMap.mulRight ℝ (oddCoordinate 0)).comp (ofSmooth 1).toLinearMap

/-- The coefficient of an odd function in the odd coordinate. -/
def oddCoefficient : (superDomain p 1 W).functions V →ₗ[ℝ] smoothFunctions (openImage V) :=
  applyForm ((LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).comp ExteriorAlgebra.ιInv)

theorem parity_timesOdd (f : smoothFunctions (openImage V)) :
    ((superDomain p 1 W).functions V).parity (timesOdd f) = -timesOdd f := by
  refine (map_mul _ _ _).trans ?_
  rw [parity_oddCoordinate, mul_neg]
  exact congrArg (fun a => -(a * oddCoordinate 0)) (Subtype.ext (funext fun _ =>
    AlgHom.commutes CliffordAlgebra.involute _))

theorem oddCoefficient_timesOdd (f : smoothFunctions (openImage V)) :
    oddCoefficient (W := W) (timesOdd f) = f := by
  refine Subtype.ext (funext fun x => ?_)
  change ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ)
    (algebraMap ℝ _ (f.1 x) * ExteriorAlgebra.ι ℝ _) 0 = f.1 x
  rw [← Algebra.smul_def, map_smul, ExteriorAlgebra.ι_leftInverse]
  simp

theorem timesOdd_oddCoefficient {a : (superDomain p 1 W).functions V}
    (ha : ((superDomain p 1 W).functions V).parity a = -a) :
    timesOdd (oddCoefficient a) = a := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨r, s, hrs⟩ := exists_eq_add_smul_ι (a.1 x)
  have h : CliffordAlgebra.involute (a.1 x) = -a.1 x := congrFun (congrArg Subtype.val ha) x
  have hι : CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ)) =
      -ExteriorAlgebra.ι ℝ (Pi.single 0 1) := CliffordAlgebra.involute_ι _
  rw [hrs, map_add, AlgHom.commutes, map_smul, hι, smul_neg, neg_add, add_left_inj] at h
  have hr : r = 0 := self_eq_neg.1 (by
    have := congrArg ExteriorAlgebra.algebraMapInv h
    rwa [map_neg, AlgHom.commutes] at this)
  change algebraMap ℝ _ (ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) (a.1 x) 0) *
    ExteriorAlgebra.ι ℝ _ = a.1 x
  rw [hrs, hr, map_zero, zero_add, map_smul, ExteriorAlgebra.ι_leftInverse, ← Algebra.smul_def]
  simp

end Supermanifold

end
