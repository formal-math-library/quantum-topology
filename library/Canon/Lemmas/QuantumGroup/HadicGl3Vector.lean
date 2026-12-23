/-
The vector representation of the h-adic quantum group of `GL₃` as a weight representation.
-/
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.Lemmas.QuantumGroup.Sl3VectorModule

/-!
# The vector representation of the h-adic quantum group of `GL₃`

The Cartan subalgebra of `𝔤𝔩₃` is `ℂ³`, the diagonal matrices.

* `QuantumGroup.HadicWeightRep.gl3Form`: the form `(l, m) = ∑ a, l e_a * m e_a` on its dual;
* `QuantumGroup.HadicWeightRep.gl3Root`: the simple roots `x ↦ x 0 - x 1` and `x ↦ x 1 - x 2`,
  with `(α_i, α_i) = 2` (`gl3Form_root_self`) and `(α_0, α_1) = -1`
  (`pairing_gl3Form_root_root_of_ne`);
* `QuantumGroup.HadicWeightRep.gl3Lattice`: the linear forms with integer values at the basis
  vectors, the characters of the diagonal torus of `GL₃`;
* `QuantumGroup.HadicWeightRep.gl3Vector`: the weight representation on `ℂ⟦X⟧³` on which `x`
  acts by `diag (x 0, x 1, x 2)`, `E_0`, `E_1` by the matrix units `e_(01)`, `e_(12)` and
  `F_0`, `F_1` by `e_(10)`, `e_(21)`.
-/

open PowerSeries

noncomputable section

namespace QuantumGroup

namespace HadicWeightRep

/-- The form on the dual of `ℂ³` with `(l, m) = ∑ a, l e_a * m e_a`, for the basis vectors
`e_a`. -/
def gl3Form : LinearMap.BilinForm ℂ (Module.Dual ℂ (Fin 3 → ℂ)) :=
  ∑ a : Fin 3, (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (Pi.single a (1 : ℂ)))
    (LinearMap.applyₗ (Pi.single a (1 : ℂ)))

theorem gl3Form_apply (l m : Module.Dual ℂ (Fin 3 → ℂ)) :
    gl3Form l m = ∑ a : Fin 3, l (Pi.single a 1) * m (Pi.single a 1) := by
  simp [gl3Form]

theorem pairing_gl3Form (l m : Module.Dual ℂ (Fin 3 → ℂ)) :
    pairing gl3Form l m = ∑ a : Fin 3, l (Pi.single a 1) * m (Pi.single a 1) := by
  rw [pairing, gl3Form_apply, gl3Form_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-- The pairing of the coordinate `x ↦ x a` with a linear form `μ` is `μ e_a`. -/
theorem pairing_gl3Form_proj (a : Fin 3) (μ : Module.Dual ℂ (Fin 3 → ℂ)) :
    pairing gl3Form (LinearMap.proj a) μ = μ (Pi.single a 1) := by
  rw [pairing_gl3Form]
  fin_cases a <;> simp [Fin.sum_univ_three]

/-- The simple roots of `GL₃`: the linear forms `x ↦ x 0 - x 1` and `x ↦ x 1 - x 2` on `ℂ³`. -/
def gl3Root (i : Fin 2) : Module.Dual ℂ (Fin 3 → ℂ) :=
  (LinearMap.proj i.castSucc : Module.Dual ℂ (Fin 3 → ℂ)) - LinearMap.proj i.succ

theorem gl3Root_apply (i : Fin 2) (x : Fin 3 → ℂ) : gl3Root i x = x i.castSucc - x i.succ :=
  rfl

/-- The values of the simple roots at the basis vectors: `(1, -1, 0)` and `(0, 1, -1)`. -/
theorem gl3Root_single (i : Fin 2) (a : Fin 3) :
    gl3Root i (Pi.single a 1) = ![![1, -1, 0], ![0, 1, -1]] i a := by
  fin_cases i <;> fin_cases a <;> simp [gl3Root_apply]

/-- The form on the simple roots is the Cartan matrix of type `A₂`. -/
theorem gl3Form_root_root (i j : Fin 2) :
    gl3Form (gl3Root i) (gl3Root j) = ![![2, -1], ![-1, 2]] i j := by
  rw [gl3Form_apply, Fin.sum_univ_three]
  simp only [gl3Root_single]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The weights of `GL₃`: the linear forms on `ℂ³` with integer values at the three basis
vectors. -/
def gl3Lattice : AddSubgroup (Module.Dual ℂ (Fin 3 → ℂ)) where
  carrier := {l | ∀ a : Fin 3, ∃ k : ℤ, l (Pi.single a 1) = k}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro l m hl hm a
    obtain ⟨p, hp⟩ := hl a
    obtain ⟨r, hr⟩ := hm a
    exact ⟨p + r, by simp [hp, hr]⟩
  neg_mem' := by
    intro l hl a
    obtain ⟨p, hp⟩ := hl a
    exact ⟨-p, by simp [hp]⟩

/-- The simple roots of `GL₃` lie in the lattice of integral weights. -/
instance fact_gl3Root_mem : Fact (∀ i, gl3Root i ∈ gl3Lattice) :=
  ⟨fun i a => ⟨(if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0), by
    rw [gl3Root_apply, Pi.single_apply, Pi.single_apply]
    push_cast
    fin_cases i <;> fin_cases a <;> simp⟩⟩

/-- The action of the diagonal matrix `x` on `ℂ⟦X⟧³`: the matrix `diag (x 0, x 1, x 2)`. -/
def gl3H (x : Fin 3 → ℂ) : Module.End ℂ⟦X⟧ (Fin 3 → ℂ⟦X⟧) :=
  Matrix.toLin' (Matrix.diagonal fun a => C (x a))

/-- The action of `E_0`, `E_1` on `ℂ⟦X⟧³`: the matrix units `e_(01)` and `e_(12)`. -/
def gl3E (i : Fin 2) : Module.End ℂ⟦X⟧ (Fin 3 → ℂ⟦X⟧) :=
  Matrix.toLin' (Sl3Vector.E i)

/-- The action of `F_0`, `F_1` on `ℂ⟦X⟧³`: the matrix units `e_(10)` and `e_(21)`. -/
def gl3F (i : Fin 2) : Module.End ℂ⟦X⟧ (Fin 3 → ℂ⟦X⟧) :=
  Matrix.toLin' (Sl3Vector.F i)

/-- The action of `K_μ` on `ℂ⟦X⟧³`: the matrix `diag (q ^ μ e_0, q ^ μ e_1, q ^ μ e_2)`. -/
def gl3K (μ : Module.Dual ℂ (Fin 3 → ℂ)) : Module.End ℂ⟦X⟧ (Fin 3 → ℂ⟦X⟧) :=
  Matrix.toLin' (Matrix.diagonal fun a => (hadicPow (μ (Pi.single a 1)) : ℂ⟦X⟧))

theorem gl3H_apply (x : Fin 3 → ℂ) (v : Fin 3 → ℂ⟦X⟧) (a : Fin 3) :
    gl3H x v a = C (x a) * v a := by
  simp [gl3H, Matrix.mulVec_diagonal]

theorem gl3K_apply (μ : Module.Dual ℂ (Fin 3 → ℂ)) (v : Fin 3 → ℂ⟦X⟧) (a : Fin 3) :
    gl3K μ v a = (hadicPow (μ (Pi.single a 1)) : ℂ⟦X⟧) * v a := by
  simp [gl3K, Matrix.mulVec_diagonal]

theorem gl3E_apply (i : Fin 2) (v : Fin 3 → ℂ⟦X⟧) :
    gl3E i v = ![![v 1, 0, 0], ![0, v 2, 0]] i := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [gl3E, Sl3Vector.E, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem gl3F_apply (i : Fin 2) (v : Fin 3 → ℂ⟦X⟧) :
    gl3F i v = ![![0, v 0, 0], ![0, 0, v 1]] i := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [gl3F, Sl3Vector.F, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem gl3E_mul_self (i : Fin 2) : gl3E i * gl3E i = 0 := by
  rw [gl3E, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Sl3Vector.E_mul_E_self, map_zero]

theorem gl3F_mul_self (i : Fin 2) : gl3F i * gl3F i = 0 := by
  rw [gl3F, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Sl3Vector.F_mul_F_self, map_zero]

theorem gl3E_mul_mul (i j : Fin 2) : gl3E i * gl3E j * gl3E i = 0 := by
  rw [gl3E, gl3E, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    ← Matrix.toLin'_mul, Sl3Vector.E_mul_E_mul_E, map_zero]

theorem gl3F_mul_mul (i j : Fin 2) : gl3F i * gl3F j * gl3F i = 0 := by
  rw [gl3F, gl3F, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    ← Matrix.toLin'_mul, Sl3Vector.F_mul_F_mul_F, map_zero]

/-- A vector supported at the coordinate `a` has the weight `x ↦ x a`. -/
theorem single_mem_weightSpace_gl3H (a : Fin 3) (c : ℂ⟦X⟧) :
    Pi.single a c ∈ weightSpace gl3H (LinearMap.proj a) := by
  refine mem_weightSpace.mpr fun x => funext fun b => ?_
  rw [gl3H_apply, Pi.smul_apply, smul_eq_mul, LinearMap.proj_apply]
  by_cases h : b = a
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- A weight vector with a nonzero coordinate `a` has the weight `x ↦ x a`. -/
theorem eq_proj_of_mem_weightSpace_gl3H {l : Module.Dual ℂ (Fin 3 → ℂ)} {v : Fin 3 → ℂ⟦X⟧}
    (hv : v ∈ weightSpace gl3H l) {a : Fin 3} (ha : v a ≠ 0) : l = LinearMap.proj a := by
  refine LinearMap.ext fun x => ?_
  have h := congrFun (mem_weightSpace.mp hv x) a
  rw [gl3H_apply, Pi.smul_apply, smul_eq_mul] at h
  have h2 : (C (x a) - C (l x)) * v a = 0 := by rw [sub_mul, h, sub_self]
  have h3 := (mul_eq_zero.mp h2).resolve_right ha
  rw [LinearMap.proj_apply]
  exact (PowerSeries.C_injective (sub_eq_zero.mp h3)).symm

/-- The simple roots of `GL₃` have square length `2`. -/
theorem gl3Form_root_self (i : Fin 2) : gl3Form (gl3Root i) (gl3Root i) = 2 := by
  rw [gl3Form_root_root]
  fin_cases i <;> simp

/-- The two simple roots of `GL₃` have the pairing `-1`. -/
theorem pairing_gl3Form_root_root_of_ne {i j : Fin 2} (hij : i ≠ j) :
    pairing gl3Form (gl3Root i) (gl3Root j) = -1 := by
  rw [pairing, gl3Form_root_root, gl3Form_root_root]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | simp

/-- The number `1 - 2 (α_i, α_j) / (α_i, α_i)` of two different simple roots of `GL₃` is
`2`. -/
theorem eq_two_of_gl3Root {i j : Fin 2} (hij : i ≠ j) {n : ℕ}
    (hn : (n : ℂ) = 1 - 2 * pairing gl3Form (gl3Root i) (gl3Root j) /
      gl3Form (gl3Root i) (gl3Root i)) : n = 2 := by
  have h : (n : ℂ) = 2 := by
    rw [hn, pairing_gl3Form_root_root_of_ne hij, gl3Form_root_self]
    norm_num
  exact_mod_cast h

/-- The two simple roots of `GL₃` are linearly independent. -/
theorem linearIndependent_gl3Root : LinearIndependent ℂ gl3Root := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
  have h2 := LinearMap.congr_fun hc (Pi.single 2 1)
  simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, gl3Root_apply,
    LinearMap.zero_apply, smul_eq_mul] at h0 h2
  intro i
  fin_cases i
  · simpa [Pi.single_apply] using h0
  · simpa [Pi.single_apply] using h2

/-- The form, the simple roots and the characters of `GL₃` are those of the Cartan matrix of
type `A₂`. -/
instance isCartanForm_gl3 : IsCartanForm gl3Form gl3Root where
  isSymm := ⟨fun l m => by
    rw [gl3Form_apply, gl3Form_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
  linearIndependent := linearIndependent_gl3Root
  root_self_ne_zero i := by
    rw [gl3Form_root_self]
    exact two_ne_zero
  exists_coroot i := exists_coroot_of_finiteDimensional _ (by
    rw [gl3Form_root_self]
    exact two_ne_zero)
  cartan_nonpos i j hij := by
    refine ⟨1, ?_⟩
    rw [gl3Form_root_self, gl3Form_root_root]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp

/-- The vector representation of the h-adic quantum group of `GL₃` on `ℂ⟦X⟧³`: `x` acts by
`diag (x 0, x 1, x 2)`, `E_0` and `E_1` send the second basis vector to the first and the third
to the second, `F_0` and `F_1` the first to the second and the second to the third, and `K μ`
acts by `diag (q ^ μ e_0, q ^ μ e_1, q ^ μ e_2)`. -/
def gl3Vector : HadicWeightRep gl3Lattice gl3Form gl3Root where
  M := Fin 3 → ℂ⟦X⟧
  H :=
    { toFun := gl3H
      map_add' := fun x y => LinearMap.ext fun v => funext fun a => by
        simp [gl3H_apply, add_mul]
      map_smul' := fun c x => LinearMap.ext fun v => funext fun a => by
        simp [gl3H_apply, mul_assoc] }
  E := gl3E
  F := gl3F
  K := gl3K
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [← Finset.univ_sum_single v]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.mem_iSup_of_mem (LinearMap.proj a) (single_mem_weightSpace_gl3H a (v a))
  mem_of_weightSpace_ne_bot := by
    intro l hl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv0
    rw [eq_proj_of_mem_weightSpace_gl3H hv ha]
    intro b
    by_cases h : a = b
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  K_apply := by
    intro μ l v hv
    funext a
    rw [gl3K_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha : v a = 0
    · rw [ha, mul_zero, mul_zero]
    · rw [eq_proj_of_mem_weightSpace_gl3H hv ha, pairing_gl3Form_proj]
  lie_H_E := by
    intro x i
    refine LinearMap.ext fun v => funext fun a => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, gl3H_apply, gl3E_apply, gl3Root_apply, smul_eq_mul, map_sub]
    fin_cases i <;> fin_cases a <;> simp <;> ring
  lie_H_F := by
    intro x i
    refine LinearMap.ext fun v => funext fun a => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, LinearMap.coe_mk, AddHom.coe_mk,
      gl3H_apply, gl3F_apply,
      gl3Root_apply, smul_eq_mul, map_sub]
    fin_cases i <;> fin_cases a <;> simp <;> ring
  lie_E_F := by
    intro i j
    have hB : gl3Form (gl3Root i) (gl3Root i) / 2 = 1 := by
      rw [gl3Form_root_self, div_self two_ne_zero]
    rw [hB]
    refine LinearMap.ext fun v => funext fun a => ?_
    fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [gl3E_apply, gl3F_apply, gl3K_apply, gl3Root_single, hadicPow_zero] <;> ring
  serre_E := by
    intro i j hij n hn
    rw [eq_two_of_gl3Root hij hn]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (gl3E_mul_self i) (gl3E_mul_mul i j)
  serre_F := by
    intro i j hij n hn
    rw [eq_two_of_gl3Root hij hn]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (gl3F_mul_self i) (gl3F_mul_mul i j)

end HadicWeightRep

end QuantumGroup
