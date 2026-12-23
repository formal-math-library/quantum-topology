import Canon.RingTheory.HopfAlgebra.Spherical
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Representations of the restricted quantum group on which `E` and `F` act by zero

Two commuting endomorphisms `A` and `B` of a vector space with `B * B = 1` give a representation
of the restricted quantum group `QuantumSl2.Restricted 𝕜 q N`, for `N ≠ 0`, in which `H` acts by
`A`, both `K` and `K⁻¹` act by `B`, and `E` and `F` act by zero.

* `QuantumSl2.Restricted.abelianRep`: this representation, with its values on the generators.
* `QuantumSl2.Restricted.jordan`: the nilpotent Jordan block on `𝕜²`, whose eigenvectors all lie
  on the first coordinate axis, so that they do not span `𝕜²`.
* `QuantumSl2.Restricted.diag`: the diagonal endomorphism of `𝕜ⁿ` with given entries, with its
  eigenspaces and eigenvalues.
-/

namespace QuantumSl2.Restricted

variable {𝕜 : Type*} [Field 𝕜]

section Rep

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- The action of the generators in which `E` and `F` act by zero, `H` acts by `A`, and `K` and
`K⁻¹` both act by `B`. -/
def abelianAction (A B : Module.End 𝕜 V) : GeneratorH → Module.End 𝕜 V
  | .E => 0
  | .F => 0
  | .K => B
  | .Kinv => B
  | .H => A

/-- The representation of the restricted quantum group given by two commuting endomorphisms `A`
and `B` with `B * B = 1`: `H` acts by `A`, `K` and `K⁻¹` act by `B`, and `E` and `F` act by
zero. -/
noncomputable def abelianRep (q : 𝕜ˣ) {N : ℕ} (hN : N ≠ 0) (A B : Module.End 𝕜 V)
    (hAB : A * B = B * A) (hB : B * B = 1) : Restricted 𝕜 q N →ₐ[𝕜] Module.End 𝕜 V :=
  RingQuot.liftAlgHom 𝕜 ⟨FreeAlgebra.lift 𝕜 (abelianAction A B), by
    intro x y h
    cases h <;> simp only [map_mul, map_sub, map_neg, map_smul, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply, abelianAction, mul_zero, zero_mul, sub_self, smul_zero, neg_zero,
      ne_eq, hN, not_false_eq_true, zero_pow, hAB, hB]⟩

/-- The generators act by `abelianAction`. -/
theorem abelianRep_gen (q : 𝕜ˣ) {N : ℕ} (hN : N ≠ 0) (A B : Module.End 𝕜 V)
    (hAB : A * B = B * A) (hB : B * B = 1) (g : GeneratorH) :
    abelianRep q hN A B hAB hB (gen g) = abelianAction A B g := by
  simp only [abelianRep, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- In the restricted quantum group `K⁻¹ K = 1`. -/
theorem gen_Kinv_mul_gen_K (q : 𝕜ˣ) (N : ℕ) :
    (gen .Kinv * gen .K : Restricted 𝕜 q N) = 1 := by
  have h := RingQuot.mkAlgHom_rel 𝕜 (RestrictedRel.kinvK (k := 𝕜) (q := q) (r := N))
  rwa [map_mul, map_one] at h

/-- In a representation of the restricted quantum group `K` has no kernel. -/
theorem eq_zero_of_gen_K_apply_eq_zero {q : 𝕜ˣ} {N : ℕ}
    (ρ : Restricted 𝕜 q N →ₐ[𝕜] Module.End 𝕜 V) {v : V} (hv : ρ (gen .K) v = 0) : v = 0 := by
  have h : ρ (gen .Kinv * gen .K) v = v := by
    rw [gen_Kinv_mul_gen_K, map_one, Module.End.one_apply]
  rw [← h, map_mul, Module.End.mul_apply, hv, map_zero]

end Rep

section Jordan

/-- The nilpotent Jordan block on `𝕜²`: it sends `(x, y)` to `(y, 0)`. -/
def jordan : Module.End 𝕜 (Fin 2 → 𝕜) where
  toFun v := ![v 1, 0]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' c v := by
    funext i
    fin_cases i <;> simp

theorem jordan_apply (v : Fin 2 → 𝕜) : jordan v = ![v 1, 0] := rfl

/-- An eigenvector of the Jordan block lies on the first coordinate axis. -/
theorem apply_one_eq_zero_of_mem_eigenspace_jordan {μ : 𝕜} {v : Fin 2 → 𝕜}
    (hv : v ∈ (jordan : Module.End 𝕜 (Fin 2 → 𝕜)).eigenspace μ) : v 1 = 0 := by
  rw [Module.End.mem_eigenspace_iff, jordan_apply] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [h0, zero_mul]
  · exact (mul_eq_zero.mp h1.symm).resolve_left hμ

/-- The only eigenvalue of the Jordan block is `0`. -/
theorem eq_zero_of_mem_eigenspace_jordan {μ : 𝕜} (hμ : μ ≠ 0) {v : Fin 2 → 𝕜}
    (hv : v ∈ (jordan : Module.End 𝕜 (Fin 2 → 𝕜)).eigenspace μ) : v = 0 := by
  have h1 := apply_one_eq_zero_of_mem_eigenspace_jordan hv
  rw [Module.End.mem_eigenspace_iff, jordan_apply] at hv
  have h0 := congrFun hv 0
  simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, h1] at h0
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_left hμ
  · exact h1

/-- Every eigenspace of the Jordan block lies in the first coordinate axis. -/
theorem eigenspace_jordan_le (μ : 𝕜) :
    (jordan : Module.End 𝕜 (Fin 2 → 𝕜)).eigenspace μ ≤
      LinearMap.ker (LinearMap.proj 1 : (Fin 2 → 𝕜) →ₗ[𝕜] 𝕜) := fun _ hv =>
  LinearMap.mem_ker.mpr (apply_one_eq_zero_of_mem_eigenspace_jordan hv)

/-- The second basis vector does not lie in the first coordinate axis. -/
theorem single_one_notMem_ker_proj :
    (Pi.single 1 1 : Fin 2 → 𝕜) ∉ LinearMap.ker (LinearMap.proj 1 : (Fin 2 → 𝕜) →ₗ[𝕜] 𝕜) := by
  rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same]
  exact one_ne_zero

end Jordan

section Diag

variable {n : ℕ}

/-- The diagonal endomorphism of `𝕜ⁿ` with the entries `h`. -/
def diag (h : Fin n → 𝕜) : Module.End 𝕜 (Fin n → 𝕜) :=
  LinearMap.pi fun i => h i • LinearMap.proj i

theorem diag_apply (h v : Fin n → 𝕜) (i : Fin n) : diag h v i = h i * v i := rfl

theorem diag_mul_diag (h h' : Fin n → 𝕜) : diag h * diag h' = diag (h * h') := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [Module.End.mul_apply, diag_apply, diag_apply, diag_apply, Pi.mul_apply, mul_assoc]

theorem diag_one : diag (1 : Fin n → 𝕜) = 1 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [diag_apply, Pi.one_apply, one_mul, Module.End.one_apply]

/-- Diagonal endomorphisms commute. -/
theorem diag_mul_diag_comm (h h' : Fin n → 𝕜) : diag h * diag h' = diag h' * diag h := by
  rw [diag_mul_diag, diag_mul_diag, mul_comm]

/-- A diagonal endomorphism whose entries square to `1` squares to `1`. -/
theorem diag_mul_self_eq_one {κ : Fin n → 𝕜} (hκ : ∀ i, κ i * κ i = 1) :
    diag κ * diag κ = 1 := by
  rw [diag_mul_diag, ← diag_one]
  exact congrArg diag (funext hκ)

/-- A vector is an eigenvector of eigenvalue `μ` of the diagonal endomorphism exactly when its
coordinates vanish at the places where the entry is not `μ`. -/
theorem mem_eigenspace_diag_iff {h : Fin n → 𝕜} {μ : 𝕜} {v : Fin n → 𝕜} :
    v ∈ (diag h).eigenspace μ ↔ ∀ i, h i ≠ μ → v i = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hv i hi
    have e := congrFun hv i
    rw [diag_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hi)
  · intro hv
    funext i
    rw [diag_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (h i) μ with e | e
    · rw [e]
    · rw [hv i e, mul_zero, mul_zero]

/-- The basis vectors are eigenvectors of the diagonal endomorphism. -/
theorem single_mem_eigenspace_diag (h : Fin n → 𝕜) (i : Fin n) :
    (Pi.single i 1 : Fin n → 𝕜) ∈ (diag h).eigenspace (h i) :=
  mem_eigenspace_diag_iff.mpr fun _ hj => Pi.single_eq_of_ne (fun e => hj (congrArg h e)) 1

/-- The eigenspaces of a diagonal endomorphism span the whole space. -/
theorem iSup_eigenspace_diag (h : Fin n → 𝕜) : ⨆ μ : 𝕜, (diag h).eigenspace μ = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  rw [pi_eq_sum_univ v]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (h j)
    (mem_eigenspace_diag_iff.mpr fun i hi => if_neg fun e : j = i => hi (congrArg h e.symm)))

/-- On the eigenspace of eigenvalue `μ` of the diagonal endomorphism with entries `h`, the
diagonal endomorphism with entries `c (h i)` is multiplication by `c μ`. -/
theorem diag_comp_apply_of_mem_eigenspace (h : Fin n → 𝕜) (c : 𝕜 → 𝕜) {μ : 𝕜} {v : Fin n → 𝕜}
    (hv : v ∈ (diag h).eigenspace μ) : diag (c ∘ h) v = c μ • v := by
  funext i
  rw [diag_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rcases eq_or_ne (h i) μ with e | e
  · rw [e]
  · rw [mem_eigenspace_diag_iff.mp hv i e, mul_zero, mul_zero]

/-- The eigenvalues of a diagonal endomorphism are its entries. -/
theorem hasEigenvalue_diag_iff {h : Fin n → 𝕜} {μ : 𝕜} :
    (diag h).HasEigenvalue μ ↔ ∃ i, h i = μ := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    by_contra hne
    exact hv.2 (funext fun i => mem_eigenspace_diag_iff.mp hv.1 i fun e => hne ⟨i, e⟩)
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨single_mem_eigenspace_diag h i, fun e => ?_⟩
    have := congrFun e i
    rw [Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this

end Diag

end QuantumSl2.Restricted
