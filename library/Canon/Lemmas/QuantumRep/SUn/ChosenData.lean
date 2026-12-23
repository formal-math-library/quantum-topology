/-
Choices in the moduli space of flat connections do not matter.
-/
import Canon.Lemmas.FurtherNotions.OperatorForm.Products

/-!
# Choices on the moduli space

The covariant derivative of a section along a tangent vector of the moduli space is taken along a
chosen vector of the circle bundle above it, and the complex structure of a point of Teichmüller
space is chosen among the rotations of its harmonic forms.  Every other choice gives the same.

## Main results

* `QuantumRep.SUn.QuantumModuli.covAlong_eq_cov`: the covariant derivative along any vector above.
* `QuantumRep.SUn.eq_moduliComplexStructure`: the complex structure is the only rotation.
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.OperatorForm
open scoped Manifold MatrixGroups

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n}

/-- The covariant derivative of a smooth section along a tangent vector `X` of the moduli space is
that along **every** vector of the circle bundle above `X`. -/
theorem QuantumModuli.covAlong_eq_cov {Q : QuantumModuli g n d} {k : ℕ+} {s : Q.CircleBundle → ℂ}
    (hs : s ∈ Q.smoothSections k) (p : Q.CircleBundle)
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))} {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hv : Q.dproj p v = X) : Q.covAlong k s p X = Q.cov k s p v := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨α, hα⟩ := FurtherNotions.HitchinFormula.exists_covector
    (isCircleConnection Q.toPrequantumModuli) rfl hs.1 (k := k) (fun t p => by
      rw [← hs.2 (Circle.exp t) p (rotation Q.toPrequantumModuli t p) rfl, Circle.coe_exp,
        ← Complex.exp_nat_mul, mul_assoc]) p
  refine (hα _).trans (Eq.trans (congrArg α ?_) (hα v).symm)
  exact (Function.surjInv_eq (Q.surjective_mfderiv_proj p) X).trans hv.symm

/-- A rotation is determined by its pairs. -/
private theorem IsRotationBy.eq {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {pair : E → E → Prop} {L L' : E →L[ℝ] E} (h : IsRotationBy pair L) (h' : IsRotationBy pair L') :
    L = L' :=
  ContinuousLinearMap.ext fun v => by
    obtain ⟨w, hw⟩ := h.2.1 v
    exact (h.2.2 v w hw).trans (h'.2.2 v w hw).symm

/-- A family of endomorphisms of the tangent spaces that are the rotations by `-*` of the harmonic
forms of a point of Teichmüller space is its complex structure. -/
theorem eq_moduliComplexStructure (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {J : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ m, IsRotationBy (@IsHarmonicPair g n d (moduliAtlas hg n d).1 h hh m) (J m)) :
    J = (moduliComplexStructure hg h hh).1 :=
  funext fun m => (hJ m).eq ((moduliComplexStructure hg h hh).2.1 m)

end QuantumRep.SUn
