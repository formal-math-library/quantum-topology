/-
The reflection of the stated skein algebra.
-/
import Canon.Lemmas.Skein.StatedReflection.Exchange

/-!
# The reflection of the stated skein module

The mirror image in the height of stated tangles induces, for a Hausdorff surface, an
`R`-linear equivalence of the stated skein module at the parameter `r` with that at the
parameter `r⁻¹`.  It keeps the unit and reverses products.

## Main statements

* `Skein.StatedSkein.exists_reflectEquiv`: the equivalence.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R]

namespace StatedSkein

/-- There is a linear map from the stated skein module at `r` to that at `s = r⁻¹` which sends
the class of each stated tangle to the class of its mirror image. -/
theorem exists_reflectMap [T2Space S] (r s : Rˣ) (hs : s = r⁻¹) :
    ∃ F : StatedSkein o R r →ₗ[R] StatedSkein o R s,
      ∀ T, F (mk o R r T) = mk o R s T.reflect := by
  subst hs
  refine exists_lift o R r (fun T => mk o R r⁻¹ T.reflect)
    (fun T T' h => mk_eq_of_isotopic h.reflect) (fun Tp T0 Ti h => ?_) (fun T T' h => ?_)
    (fun T T' h => ?_) (fun T T' h => ?_) (fun T₁ T₂ T₃ h => ?_)
  · rw [mk_skein h.reflect, add_comm, inv_pow, inv_inv]
  · rw [mk_loop h.reflect, inv_pow, inv_inv, add_comm]
  · rw [mk_reflect_trivialArc h]
    simp [IsQuantumTrace.returnValue]
  · rcases h with h | h <;>
    · rw [mk_reflect_trivialArc h]
      simp [IsQuantumTrace.returnValue]
  · have h' := mk_reflect_stateExchange (R := R) (r := r⁻¹) h
    rwa [inv_inv] at h'

/-- **The reflection of the stated skein algebra.**  For an oriented Hausdorff surface there is a
linear equivalence of the stated skein module at `r` with that at `r⁻¹` which sends the class of
each stated tangle to the class of its mirror image under `(x, h) ↦ (x, -h)`; it sends `1` to
`1` and a product to the product of the images in the opposite order. -/
theorem exists_reflectEquiv [T2Space S] (r : Rˣ) :
    ∃ F : StatedSkein o R r ≃ₗ[R] StatedSkein o R r⁻¹,
      (∀ T, F (mk o R r T) = mk o R r⁻¹ T.reflect) ∧ F 1 = 1 ∧
        ∀ x y, F (x * y) = F y * F x := by
  obtain ⟨F, hF⟩ := exists_reflectMap o R r r⁻¹ rfl
  obtain ⟨G, hG⟩ := exists_reflectMap o R r⁻¹ r (inv_inv r).symm
  have h1 : ∀ x, G (F x) = x := fun x => by
    induction x using StatedSkein.induction_on with
    | hmk T => rw [hF, hG, StatedTangle.reflect_reflect]
    | hzero => simp
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, ha]
  have h2 : ∀ x, F (G x) = x := fun x => by
    induction x using StatedSkein.induction_on with
    | hmk T => rw [hG, hF, StatedTangle.reflect_reflect]
    | hzero => simp
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, ha]
  refine ⟨{ F with invFun := G, left_inv := h1, right_inv := h2 }, hF, ?_, fun x y => ?_⟩
  · change F (mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) = _
    rw [hF, StatedTangle.reflect_empty]
    rfl
  · change F (x * y) = F y * F x
    induction x using StatedSkein.induction_on with
    | hmk T =>
      induction y using StatedSkein.induction_on with
      | hmk T' => rw [mk_mul_mk, hF, hF, hF, mk_mul_mk, StatedTangle.reflect_stack]
      | hzero => simp
      | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, add_mul]
      | hsmul c a ha => rw [mul_smul_comm, map_smul, ha, map_smul, smul_mul_assoc]
    | hzero => simp
    | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, mul_add]
    | hsmul c a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, mul_smul_comm]

end StatedSkein

end Skein
