/-
The spin representation of the h-adic quantum group of `SO₅` as a weight representation.
-/
import Canon.Lemmas.QuantumGroup.B2SpinModule
import Canon.Lemmas.QuantumGroup.HadicDiagRep

/-!
# The spin representation of the h-adic quantum group of type `B₂`

The Cartan subalgebra of `𝔰𝔬₅` is `ℂ²`; every linear form is allowed as a weight.

* `QuantumGroup.HadicWeightRep.b2Form`: the form `(l, m) = ∑ a, l e_a * m e_a` on its dual;
* `QuantumGroup.HadicWeightRep.b2Root`: the short root `x ↦ x 1`, of square length `1`, and the
  long root `x ↦ x 0 - x 1`, of square length `2`;
* `QuantumGroup.HadicWeightRep.b2Spin`: the weight representation on `ℂ⟦X⟧⁴` of weights
  `(±1/2, ±1/2)`, with the matrices of `QuantumGroup.B2Spin`.
-/

open PowerSeries

noncomputable section

namespace QuantumGroup

namespace HadicWeightRep

/-- The form on the dual of `ℂ²` with `(l, m) = ∑ a, l e_a * m e_a`, for the basis vectors
`e_a`. -/
def b2Form : LinearMap.BilinForm ℂ (Module.Dual ℂ (Fin 2 → ℂ)) :=
  ∑ a : Fin 2, (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (Pi.single a (1 : ℂ)))
    (LinearMap.applyₗ (Pi.single a (1 : ℂ)))

/-- The form is the sum over the two coordinates of the products of values. -/
theorem b2Form_apply (l m : Module.Dual ℂ (Fin 2 → ℂ)) :
    b2Form l m = l (Pi.single 0 1) * m (Pi.single 0 1) +
      l (Pi.single 1 1) * m (Pi.single 1 1) := by
  simp [b2Form, Fin.sum_univ_two]

/-- The pairing of two weights is the form. -/
theorem pairing_b2Form (l m : Module.Dual ℂ (Fin 2 → ℂ)) : pairing b2Form l m = b2Form l m := by
  rw [pairing, b2Form_apply, b2Form_apply]
  ring

/-- The short root `x ↦ x 1` and the long root `x ↦ x 0 - x 1`. -/
def b2Root : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ) :=
  ![LinearMap.proj 1, (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) - LinearMap.proj 1]

/-- The values of the short and the long root. -/
theorem b2Root_apply (i : Fin 2) (x : Fin 2 → ℂ) : b2Root i x = ![x 1, x 0 - x 1] i := by
  fin_cases i <;> rfl

/-- The values of the form on the two simple roots. -/
theorem b2Form_root_root (i j : Fin 2) :
    b2Form (b2Root i) (b2Root j) = ![![1, -1], ![-1, 2]] i j := by
  fin_cases i <;> fin_cases j <;> simp [b2Form_apply, b2Root_apply]
  norm_num

/-- The two simple roots have non-zero square length. -/
theorem b2Form_root_self_ne_zero (i : Fin 2) : b2Form (b2Root i) (b2Root i) ≠ 0 := by
  rw [b2Form_root_root]
  fin_cases i <;> simp

/-- The form and the roots are those of a Cartan matrix of type `B₂`. -/
instance isCartanForm_b2 : IsCartanForm b2Form b2Root where
  isSymm := ⟨fun l m => by rw [b2Form_apply, b2Form_apply]; ring⟩
  linearIndependent := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
    have h1 := LinearMap.congr_fun hc (Pi.single 1 1)
    simp [b2Root_apply, Fin.sum_univ_two] at h0 h1
    intro i
    fin_cases i
    · simpa [h0] using h1
    · exact h0
  root_self_ne_zero := b2Form_root_self_ne_zero
  exists_coroot i := exists_coroot_of_finiteDimensional _ (b2Form_root_self_ne_zero i)
  cartan_nonpos i j hij := by
    refine ⟨![2, 1] i, ?_⟩
    rw [b2Form_root_root, b2Form_root_root]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp

/-- The exponent of the quantum Serre relation is `3` at the short and `2` at the long root. -/
theorem eq_of_b2Root {i j : Fin 2} (hij : i ≠ j) {n : ℕ}
    (hn : (n : ℂ) = 1 - 2 * pairing b2Form (b2Root i) (b2Root j) /
      b2Form (b2Root i) (b2Root i)) : n = ![3, 2] i := by
  rw [pairing_b2Form, b2Form_root_root, b2Form_root_root] at hn
  have h : (n : ℂ) = (![3, 2] i : ℕ) := by
    rw [hn]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; norm_num)
  exact_mod_cast h

/-- The weights `(±1/2, ±1/2)` of the spin representation. -/
def b2Weight (s : Fin 4) : Module.Dual ℂ (Fin 2 → ℂ) :=
  (![1, 1, -1, -1] s / 2 : ℂ) • LinearMap.proj 0 +
    (![1, -1, 1, -1] s / 2 : ℂ) • LinearMap.proj 1

/-- The values of the four spin weights. -/
theorem b2Weight_apply (s : Fin 4) (x : Fin 2 → ℂ) :
    b2Weight s x = (![1, 1, -1, -1] s / 2 : ℂ) * x 0 + (![1, -1, 1, -1] s / 2 : ℂ) * x 1 :=
  rfl

/-- The operators `E_i` of the spin representation on `ℂ⟦X⟧⁴`. -/
def b2E (i : Fin 2) : Module.End ℂ⟦X⟧ (Fin 4 → ℂ⟦X⟧) :=
  Matrix.toLin' (B2Spin.E i)

/-- The operators `F_i` of the spin representation on `ℂ⟦X⟧⁴`. -/
def b2F (i : Fin 2) : Module.End ℂ⟦X⟧ (Fin 4 → ℂ⟦X⟧) :=
  Matrix.toLin' (B2Spin.F i)

/-- The raising operators on the four coordinates. -/
theorem b2E_apply (i : Fin 2) (v : Fin 4 → ℂ⟦X⟧) :
    b2E i v = ![![v 1, 0, v 3, 0], ![0, v 2, 0, 0]] i := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [b2E, B2Spin.E, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The lowering operators on the four coordinates. -/
theorem b2F_apply (i : Fin 2) (v : Fin 4 → ℂ⟦X⟧) :
    b2F i v = ![![0, v 0, 0, v 2], ![0, 0, v 1, 0]] i := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [b2F, B2Spin.F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The spin representation of the h-adic quantum group of type `B₂`. -/
def b2Spin : HadicWeightRep ⊤ b2Form b2Root where
  M := Fin 4 → ℂ⟦X⟧
  H :=
    { toFun := fun x => diagEnd fun s => C (b2Weight s x)
      map_add' := fun x y => LinearMap.ext fun f => funext fun s => by
        simp [diagEnd_apply, add_mul]
      map_smul' := fun c x => LinearMap.ext fun f => funext fun s => by
        simp [diagEnd_apply, mul_assoc] }
  E := b2E
  F := b2F
  K := fun μ => diagEnd fun s => (hadicPow (pairing b2Form (b2Weight s) μ) : ℂ⟦X⟧)
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun f _ => ?_
    rw [← Finset.univ_sum_single f]
    exact Submodule.sum_mem _ fun s _ => Submodule.mem_iSup_of_mem (b2Weight s)
      (single_mem_weightSpace_diagEnd b2Weight s (f s))
  mem_of_weightSpace_ne_bot := fun l _ => AddSubgroup.mem_top l
  K_apply := fun μ l f hf => funext fun s => by
    by_cases hs : f s = 0
    · simp [diagEnd_apply, hs]
    · rw [diagEnd_apply, exists_eq_of_mem_weightSpace_diagEnd b2Weight hf hs, Pi.smul_apply,
        smul_eq_mul]
  lie_H_E := by
    intro x i
    refine LinearMap.ext fun v => funext fun a => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    fin_cases i <;> fin_cases a <;>
      simp [diagEnd_apply, b2E_apply, b2Root_apply, -map_sub] <;>
      (rw [← sub_mul, ← map_sub]; congr 2; simp [b2Weight_apply]; ring)
  lie_H_F := by
    intro x i
    refine LinearMap.ext fun v => funext fun a => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    fin_cases i <;> fin_cases a <;>
      simp [diagEnd_apply, b2F_apply, b2Root_apply, -map_sub] <;>
      (rw [← sub_mul, ← map_sub, ← neg_mul, ← map_neg]; congr 2; simp [b2Weight_apply]; ring)
  lie_E_F := by
    intro i j
    refine LinearMap.ext fun v => funext fun a => ?_
    fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [diagEnd_apply, b2E_apply, b2F_apply, pairing_b2Form, b2Form_apply,
        b2Root_apply, b2Weight_apply, hadicPow_zero] <;> norm_num <;> ring
  serre_E := by
    intro i j hij n hn
    rw [eq_of_b2Root hij hn]
    have h0 : ∀ k, b2E k * b2E k = 0 := fun k => by
      rw [b2E, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, B2Spin.E_mul_E_self, map_zero]
    refine qSerre_eq_zero_of_mul_self_eq_zero _ (by fin_cases i <;> simp) _ _ (h0 i) fun hn2 => ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hn2; done) |
      rw [b2E, b2E, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
        ← Matrix.toLin'_mul]
      exact (congrArg Matrix.toLin' B2Spin.E_one_mul_E_zero_mul_E_one).trans (map_zero _)
  serre_F := by
    intro i j hij n hn
    rw [eq_of_b2Root hij hn]
    have h0 : ∀ k, b2F k * b2F k = 0 := fun k => by
      rw [b2F, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, B2Spin.F_mul_F_self, map_zero]
    refine qSerre_eq_zero_of_mul_self_eq_zero _ (by fin_cases i <;> simp) _ _ (h0 i) fun hn2 => ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hn2; done) |
      rw [b2F, b2F, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
        ← Matrix.toLin'_mul]
      exact (congrArg Matrix.toLin' B2Spin.F_one_mul_F_zero_mul_F_one).trans (map_zero _)

/-- On the spin representation the square of `E_0`, the operator of the short root, is zero. -/
theorem b2Spin_E_zero_mul_self : b2Spin.E 0 * b2Spin.E 0 = 0 := by
  show b2E 0 * b2E 0 = 0
  rw [b2E, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, B2Spin.E_mul_E_self, map_zero]

/-- On the spin representation `E_0 E_1 E_0` is not zero. -/
theorem b2Spin_E_zero_one_zero_ne : b2Spin.E 0 * b2Spin.E 1 * b2Spin.E 0 ≠ 0 := by
  intro h
  have h1 : b2E 0 (b2E 1 (b2E 0 ![0, 0, 0, 1])) = 0 := LinearMap.congr_fun h ![0, 0, 0, 1]
  rw [b2E_apply, b2E_apply, b2E_apply] at h1
  simpa using congrFun h1 0

end HadicWeightRep

end QuantumGroup
