/-
Reflections in the walls of the linkage relation: lengths, the order of the weights and
regular weights.
-/
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Reflections in walls

Let `C` be a Cartan datum and `ℓ` a natural number, with the walls `⟨v, β^∨⟩ = n` of the
linkage relation at `ℓ` (`QuantumGroup.CartanDatum.IsWallAt`).

* `QuantumGroup.CartanDatum.scaledWeightForm_wallReflection_sub_lt`: in finite type the
  reflection in a wall that separates two points strictly brings the reflected point strictly
  closer to the other one.
* `QuantumGroup.CartanDatum.StronglyLinkedAt.sub_mem_closure`: a weight strongly linked to `x`
  is `x` minus a sum of simple roots.
* `QuantumGroup.CartanDatum.isRegularAt_iff_forall_not_dvd_form`: a weight `x` is regular
  exactly when `ℓ` divides none of the integers `(β, x + ρ)`, `β` a positive root.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The weight of an element of the root lattice with nonnegative coefficients is a sum of
simple roots. -/
theorem toWeight_mem_closure_simpleRoot {β : I → ℤ} (hβ : 0 ≤ β) :
    C.toWeight β ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  rw [toWeight]
  refine AddSubmonoid.sum_mem _ fun i _ => ?_
  have h : β i • C.simpleRoot i = (β i).toNat • C.simpleRoot i := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hβ i)]
  rw [h]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

/-- A weight strongly linked to `x` lies below `x`: the difference is a sum of simple roots.
Each reflection of the chain subtracts a nonnegative multiple of a positive root. -/
theorem StronglyLinkedAt.sub_mem_closure {ℓ : ℕ} {x y : I → ℤ}
    (h : C.StronglyLinkedAt ℓ y x) :
    x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [sub_self]; exact zero_mem _
  | @head a c hstep _ ih =>
    obtain ⟨β, n, hw, hn, hy⟩ := hstep
    have hca : c - a = (C.corootPairing β (c + C.rho) - n) • C.toWeight β := by
      have h1 : a = C.wallReflection β n (c + C.rho) - C.rho := by
        rw [← hy, add_sub_cancel_right]
      rw [h1, wallReflection]
      abel
    have hmem : c - a ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
      rw [hca]
      have h2 : (C.corootPairing β (c + C.rho) - n) • C.toWeight β =
          (C.corootPairing β (c + C.rho) - n).toNat • C.toWeight β := by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (sub_nonneg.2 hn)]
      rw [h2]
      exact AddSubmonoid.nsmul_mem _ (C.toWeight_mem_closure_simpleRoot hw.1.2) _
    have : x - a = (x - c) + (c - a) := by abel
    rw [this]
    exact add_mem ih hmem

/-- A weight `x` is regular at `ℓ` exactly when `ℓ` divides none of the integers
`(β, x + ρ)`, `β` a positive root: the point `x + ρ` lies on the wall `⟨v, β^∨⟩ = n` of `β`
with `n = ⟨x + ρ, β^∨⟩`, and `n (β, β) = 2 (β, x + ρ)`. -/
theorem isRegularAt_iff_forall_not_dvd_form {ℓ : ℕ} {x : I → ℤ} :
    C.IsRegularAt ℓ x ↔ ∀ β ∈ C.positiveRoots, ¬ (ℓ : ℤ) ∣ C.form β (x + C.rho) := by
  constructor
  · intro h β hβ hdvd
    refine h β (C.corootPairing β (x + C.rho)) ⟨hβ, ?_⟩ rfl
    rw [C.corootPairing_mul_rootNorm hβ.1]
    exact mul_dvd_mul_left 2 hdvd
  · intro h β n hw hn
    refine h β hw.1 ?_
    have h2 := hw.2
    rw [← hn, C.corootPairing_mul_rootNorm hw.1.1] at h2
    exact Int.dvd_of_mul_dvd_mul_left two_ne_zero h2

variable [DecidableEq I]

/-- The square length of a weight after subtracting a multiple of a root:
`|y - u β|² = |y|² - 2 u (β, y) + u² (β, β)`, for the integer form `D (·, ·)` of the weight
lattice, `D` the determinant of the Cartan matrix. -/
theorem scaledWeightForm_sub_smul_toWeight (u : ℤ) (β y : I → ℤ) :
    C.scaledWeightForm (y - u • C.toWeight β) (y - u • C.toWeight β) =
      C.scaledWeightForm y y - 2 * u * (C.index * C.form β y) +
        u ^ 2 * (C.index * C.rootNorm β) := by
  have h1 : C.scaledWeightForm y (C.toWeight β) = C.index * C.form β y := by
    rw [scaledWeightForm_comm, scaledWeightForm_toWeight_left]
  have h2 : C.scaledWeightForm (C.toWeight β) (C.toWeight β) = C.index * C.rootNorm β := by
    rw [scaledWeightForm_toWeight_left, rootNorm]
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [scaledWeightForm_add_left, scaledWeightForm_add_right, scaledWeightForm_smul_left,
    scaledWeightForm_smul_right, scaledWeightForm_toWeight_left, h1, h2]
  ring

/-- The reflection in a wall that separates `z + ρ` from `x + ρ` strictly brings `z + ρ`
strictly closer to `x + ρ`: with `u = ⟨z + ρ, β^∨⟩ - n` and `v = n - ⟨x + ρ, β^∨⟩`, of the
same sign, the square length of the difference drops by `u v (β, β)`. -/
theorem scaledWeightForm_wallReflection_sub_lt (hC : C.IsFiniteType) {ℓ : ℕ} {β : I → ℤ}
    {n : ℤ} (h : C.IsWallAt ℓ β n) {x z z' : I → ℤ}
    (hz : z' + C.rho = C.wallReflection β n (z + C.rho))
    (hsep : (C.corootPairing β (x + C.rho) < n ∧ n < C.corootPairing β (z + C.rho)) ∨
      (C.corootPairing β (z + C.rho) < n ∧ n < C.corootPairing β (x + C.rho))) :
    C.scaledWeightForm (z' - x) (z' - x) < C.scaledWeightForm (z - x) (z - x) := by
  have hβ : β ∈ C.roots := h.1.1
  have hN := C.rootNorm_pos_of_mem_roots hβ
  have hD : 0 < C.index := hC.det_cartan_pos
  have hZ := C.corootPairing_mul_rootNorm hβ (z + C.rho)
  have hX := C.corootPairing_mul_rootNorm hβ (x + C.rho)
  have hzx : z' - x = (z - x) - (C.corootPairing β (z + C.rho) - n) • C.toWeight β := by
    have h1 : z' = C.wallReflection β n (z + C.rho) - C.rho := by rw [← hz, add_sub_cancel_right]
    rw [h1, wallReflection]
    abel
  have hf : C.form β (z - x) = C.form β (z + C.rho) - C.form β (x + C.rho) := by
    rw [← form_sub_right]
    congr 1
    abel
  rw [hzx, scaledWeightForm_sub_smul_toWeight, hf]
  set u := C.corootPairing β (z + C.rho) - n with hu
  set cX := C.corootPairing β (x + C.rho) with hcX
  have key : 2 * (-(2 * u * (C.index * (C.form β (z + C.rho) - C.form β (x + C.rho)))) +
      u ^ 2 * (C.index * C.rootNorm β)) = 2 * (C.index * C.rootNorm β) * (u * (cX - n)) := by
    have e1 : C.form β (z + C.rho) * 2 = (u + n) * C.rootNorm β := by
      rw [hu, sub_add_cancel, hZ]; ring
    have e2 : C.form β (x + C.rho) * 2 = cX * C.rootNorm β := by
      rw [hcX, hX]; ring
    linear_combination (-(2 * u * C.index)) * e1 + (2 * u * C.index) * e2
  have hneg : u * (cX - n) < 0 := by
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_pos_of_neg (sub_pos.2 h2) (sub_neg.2 h1)
    · exact mul_neg_of_neg_of_pos (sub_neg.2 h1) (sub_pos.2 h2)
  have hpos : 0 < 2 * (C.index * C.rootNorm β) := by positivity
  nlinarith [mul_neg_of_pos_of_neg hpos hneg]

end QuantumGroup.CartanDatum
