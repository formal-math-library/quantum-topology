/-
The colourings of the Hopf link in a cyclic pointed category with two lines.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.TensorCat.PointedCyclicModular

/-!
# The Hopf link in a category with two lines

In a cyclic pointed category of two lines with twists `1` and `i` the invariants of the framed
Hopf link with framings `0` are `1` unless both components have the nontrivial line, when the
invariant is `-1`.

* `ReshetikhinTuraev.sum_endScalar_colouredTrace_hopf_cyclic`: their sum is `2`.
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {V : ZMod 2 → C} [HasBiproduct V]

/-- Over every braid word whose framed closure is the Hopf link with framings `0`, the invariants
of the colourings by the two lines add up to `2`. -/
theorem sum_endScalar_colouredTrace_hopf_cyclic (hP : IsPremodular ℂ θ)
    (hd : ∀ S : C, Simple S → ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, twistScalar ℂ θ (V x) = Complex.I ^ (x.val ^ 2))
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 2 → Component w}
    (h : Braid.IsFramedClosure w
      (⟨(Braid.ClosedBraid.closedBraid _ id Braid.existsUnique_sameCycle_sq).toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) e) :
    ∑ col : Component w → ZMod 2,
      endScalar ℂ (braidClosureValue.colouredTrace θ V w col) = 2 := by
  have hI : Complex.I ^ (2 * 2) = 1 := Complex.I_pow_four
  have hA : ∀ a b : Fin 2, linkingMatrix w (e a) (e b) = if a = b then 0 else 1 := fun a b => by
    rw [← h.linkingMatrix_apply a b, (Braid.isFramedClosure_sq _).linkingMatrix_apply a b,
      Braid.linkingMatrix_sq]
  let E := Equiv.ofBijective e h.bijective
  have hx : ∀ x : Fin 2 → ZMod 2,
      endScalar ℂ (braidClosureValue.colouredTrace θ V w fun c => x (E.symm c)) =
        Complex.I ^ (2 * ((x 0).val : ℤ) * (x 1).val) := fun x => by
    rw [endScalar_colouredTrace_of_cyclic hP hd hs hu hadd htw hI hI]
    congr 1
    simp only [dotProduct, Matrix.mulVec]
    rw [← E.sum_comp, Fin.sum_univ_two, ← E.sum_comp, ← E.sum_comp]
    simp only [Fin.sum_univ_two, Equiv.symm_apply_apply]
    simp only [E, Equiv.ofBijective_apply, hA]
    simp
    ring
  rw [← (E.arrowCongr (Equiv.refl (ZMod 2))).sum_comp]
  change ∑ x : Fin 2 → ZMod 2,
    endScalar ℂ (braidClosureValue.colouredTrace θ V w fun c => x (E.symm c)) = 2
  simp only [hx]
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have h1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  simp [finTwoArrowEquiv, h1, -ZMod.natCast_val]
  norm_num

end ReshetikhinTuraev
