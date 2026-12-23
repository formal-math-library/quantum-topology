/-
The twist of a loop at the matrices over the ground ring.
-/
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The twist of a loop at the matrices over the ground ring

Let the moment map `m = (l ∘ j) * r` be a convolution product of two algebra maps that commute, and
let `π` be a retraction of `l` that carries `r` to `θ ∘ S`.  If the values of `m` at the two halves
of the R-matrix of an object lie in the range of `l`, then `θ` of the double braiding is `j` of it,
up to these values.

## Main results

* `StatementNotions.GenusOne.IsRMatrixOn.mul_secondLeg_mul`
-/

open TensorProduct Coalgebra HopfAlgebra WithConv
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.GenusOne

variable {k E H F B : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H] [Ring F]
  [Algebra k F] [Ring B] [Algebra k B] {ρ : H →ₐ[k] E} {L L' : E ⊗[k] H}

private theorem secondLeg_comp {G : Type*} [Ring G] [Algebra k G] (f : F →ₐ[k] B) (g : B →ₐ[k] G)
    (x : E ⊗[k] F) : secondLeg E g (secondLeg E f x) = secondLeg E (g.comp f) x := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- The counit, with values in the Hopf algebra. -/
private abbrev unitCounit (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] : H →ₐ[k] H :=
  (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)

/-- The counit of the second leg. -/
private theorem secondLeg_counit (h : IsRMatrixOn ρ L L') :
    secondLeg E (unitCounit k H) L = 1 ∧ secondLeg E (unitCounit k H) L' = 1 := by
  let g : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (.id k H) (Bialgebra.counitAlgHom k H))
  have hg : g.comp (Bialgebra.comulAlgHom k H) = .id k H := by
    ext u
    change Algebra.TensorProduct.rid k k H (LinearMap.lTensor H counit (comul u)) = u
    simp
  have hl : g.comp includeLeft = .id k H := by
    ext u
    simp [g]
  have hr : g.comp includeRight = unitCounit k H := by
    ext u
    simp [g, Algebra.algebraMap_eq_smul_one, Algebra.ofId_apply]
  have h₁ := congrArg (secondLeg E g) h.comul_lower
  have h₂ := congrArg (secondLeg E g) h.comul_upper
  rw [map_mul, secondLeg_comp, secondLeg_comp, secondLeg_comp, hg, hl, hr, secondLeg,
    Algebra.TensorProduct.map_id] at h₁ h₂
  exact ⟨h.isUnit_lower.mul_right_cancel ((one_mul L).trans h₁).symm,
    h.isUnit_upper.mul_left_cancel ((mul_one L').trans h₂).symm⟩

/-- The map `x ⊗ y ↦ x S(y)` on the second and third leg. -/
private abbrev mulAntipode (E k H : Type*) [CommRing k] [Ring E] [Algebra k E] [Ring H]
    [HopfAlgebra k H] : E ⊗[k] (H ⊗[k] H) →ₗ[k] E ⊗[k] H :=
  LinearMap.lTensor E (LinearMap.mul' k H ∘ₗ LinearMap.lTensor H (antipode k))

private theorem mulAntipode_comul (x : E ⊗[k] H) :
    mulAntipode E k H (secondLeg E (Bialgebra.comulAlgHom k H) x) =
      secondLeg E (unitCounit k H) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a u => simp [Algebra.ofId_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem mulAntipode_left_mul_right (x y : E ⊗[k] H) :
    mulAntipode E k H (secondLeg E includeLeft x * secondLeg E includeRight y) =
      x * LinearMap.lTensor E (antipode k) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul b v => simp

private theorem antipode_mulAntipode_right_mul_left (x y : E ⊗[k] H) :
    LinearMap.lTensor E (antipode k)
        (mulAntipode E k H (secondLeg E includeRight x * secondLeg E includeLeft y)) =
      LinearMap.lTensor E (antipode k ∘ₗ antipode k) x * LinearMap.lTensor E (antipode k) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul b v => simp [antipode_mul_antidistrib]

/-- The antipode on the second leg inverts the R-matrix. -/
private theorem mul_lTensor_antipode (h : IsRMatrixOn ρ L L')
    (hL : LinearMap.lTensor E (antipode k ∘ₗ antipode k) L = L) :
    L * LinearMap.lTensor E (antipode k) L = 1 ∧ L' * LinearMap.lTensor E (antipode k) L' = 1 := by
  have h₁ := congrArg (mulAntipode E k H) h.comul_lower
  have h₂ := congrArg (mulAntipode E k H) h.comul_upper
  rw [mulAntipode_comul, (secondLeg_counit h).1] at h₁
  rw [mulAntipode_comul, (secondLeg_counit h).2, mulAntipode_left_mul_right] at h₂
  have h₃ := congrArg (LinearMap.lTensor E (antipode k)) h₁
  rw [antipode_mulAntipode_right_mul_left, hL, Algebra.TensorProduct.one_def,
    LinearMap.lTensor_tmul, antipode_one] at h₃
  exact ⟨h₃.symm, h₂.symm⟩

/-- **The twist of a loop at the matrices over the ground ring**: `θ` multiplies the double braiding
by the inverses of the two halves of the moment map. -/
theorem IsRMatrixOn.mul_secondLeg_mul (h : IsRMatrixOn ρ L L') {l : F →ₐ[k] B} {j : H →ₐ[k] F}
    {r m : H →ₐ[k] B}
    (hm : toConv m.toLinearMap = toConv (l.comp j).toLinearMap * toConv r.toLinearMap)
    (hlr : ∀ f u, Commute (l f) (r u)) {π : B →ₗ[k] F} (hπl : ∀ f, π (l f) = f) {θ : H →ₐ[k] F}
    (hθ : ∀ u, π (r u) = θ (antipode k u))
    (hL : TensorProduct.map .id (antipode k ∘ₗ antipode k) L = L) {u p : E ⊗[k] F}
    (hu : secondLeg E l u = secondLeg E m L) (hp : secondLeg E l p = secondLeg E m L') :
    p * secondLeg E θ (L' * L) * u = secondLeg E j (L' * L) := by
  obtain ⟨hS, hS'⟩ := mul_lTensor_antipode h hL
  have hS'' : LinearMap.lTensor E (antipode k) L' * L' = 1 :=
    h.isUnit_upper.mul_left_cancel (by rw [← mul_assoc, hS', one_mul, mul_one])
  have hlr' (x u) : Commute ((l.comp j) x) (r u) := hlr (j x) u
  let f := Algebra.TensorProduct.lift (l.comp j) r hlr'
  have h₁ : m = f.comp (Bialgebra.comulAlgHom k H) := by
    ext u
    have e := congrArg (fun f : WithConv (H →ₗ[k] B) => f u) hm
    refine e.trans ?_
    rw [(ℛ k u).convMul_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    conv_rhs => rw [← (ℛ k u).eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [f]
  have h₂ : f.comp includeLeft = l.comp j := Algebra.TensorProduct.lift_comp_includeLeft ..
  have h₃ : f.comp includeRight = r := AlgHom.ext fun u => by simp [f]
  rw [h₁, ← secondLeg_comp, h.comul_lower, map_mul, secondLeg_comp, secondLeg_comp, h₂, h₃,
    ← secondLeg_comp] at hu
  rw [h₁, ← secondLeg_comp, h.comul_upper, map_mul, secondLeg_comp, secondLeg_comp, h₂, h₃,
    ← secondLeg_comp] at hp
  have hl (x : E ⊗[k] F) : LinearMap.lTensor E π (secondLeg E l x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [hπl]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr (x : E ⊗[k] H) : LinearMap.lTensor E π (secondLeg E r x) =
      secondLeg E θ (LinearMap.lTensor E (antipode k) x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [hθ]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨v, hv⟩ := h.isUnit_lower.map (secondLeg E j)
  obtain ⟨v', hv'⟩ := h.isUnit_upper.map (secondLeg E j)
  have hv₁ : secondLeg E θ L * u = v := by
    have e : secondLeg E r L = secondLeg E l (u * ↑v⁻¹) := by
      rw [map_mul, hu, ← hv, mul_assoc, ← map_mul, v.mul_inv, map_one, mul_one]
    have e' := (hr L).symm.trans ((congrArg (LinearMap.lTensor E π) e).trans (hl _))
    rw [← Units.mul_inv_eq_one, mul_assoc, ← e', ← map_mul, hS, map_one]
  have hv₂ : p * secondLeg E θ L' = v' := by
    have e : secondLeg E r L' = secondLeg E l (↑v'⁻¹ * p) := by
      rw [map_mul, hp, ← hv', ← mul_assoc, ← map_mul, v'.inv_mul, map_one, one_mul]
    have e' := (hr L').symm.trans ((congrArg (LinearMap.lTensor E π) e).trans (hl _))
    rw [eq_comm, ← Units.inv_mul_eq_one, ← mul_assoc, ← e', ← map_mul, hS'', map_one]
  rw [map_mul, map_mul, ← hv, ← hv', ← hv₁, ← hv₂]
  simp only [mul_assoc]

end StatementNotions.GenusOne
