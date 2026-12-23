import Canon.Lemmas.Quantum.Register.Place
import Canon.Lemmas.JonesRep.LieClosure
import Canon.Lemmas.JonesRep.SuGenerate
import Canon.Lemmas.JonesRep.UnitaryExp
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Monoid

/-!
# The closure of the circuits over a family of matrices and its Lie algebra

For a family `G` of matrices on qubits, `Quantum.Register.closed G n` is the closure of the set
of the matrices `z • U` on `n` qubits, with `U` a product of members of `G` placed on the
register and `z` a complex number of absolute value `1`; it is a closed submonoid of the
matrices. Its Lie algebra `Quantum.Register.lie G n`, in the sense of `JonesRep.lieSet`, is a
real subspace closed under commutators (`lieClosed_lie`) and under conjugation by invertible
elements of the closure (`conj_mem_lie`), and placing maps the Lie algebra on `k` qubits into the
Lie algebra on `n` qubits (`place_mem_lie`). If it contains all traceless skew-Hermitian
matrices, the closure contains the special unitary group (`mem_closed_of_forall_mem_lie`).
-/

namespace Quantum.Register

open Matrix NormedSpace JonesRep
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} (G : ι → Σ k : ℕ, Matrix (Fin k → Bool) (Fin k → Bool) ℂ)

/-- The matrices `Id_p ⊗ g ⊗ Id_q` on `n` qubits for the members `g` of the family `G`. -/
def placed (n : ℕ) : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  {M | ∃ (i : ι) (p : ℕ) (h : p + (G i).1 ≤ n), M = place (G i).2 n p h}

/-- The matrices `z • U` on `n` qubits with `U` a product of placed members of `G` and `z` a
complex number of absolute value `1`. -/
def phased (n : ℕ) : Submonoid (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) where
  carrier := {V | ∃ z : ℂ, ∃ U ∈ Submonoid.closure (placed G n), ‖z‖ = 1 ∧ V = z • U}
  one_mem' := ⟨1, 1, one_mem _, norm_one, (one_smul _ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨z, U, hU, hz, rfl⟩ ⟨z', U', hU', hz', rfl⟩
    exact ⟨z * z', U * U', mul_mem hU hU', by rw [norm_mul, hz, hz', one_mul],
      by rw [smul_mul_smul_comm]⟩

/-- The closure of the set of the matrices `z • U`. -/
noncomputable def closed (n : ℕ) : Submonoid (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  (phased G n).topologicalClosure

variable {G} {n : ℕ}

theorem isClosed_closed : IsClosed (closed G n : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :=
  Submonoid.isClosed_topologicalClosure _

/-- The placed members of `G` lie in the closure. -/
theorem place_mem_closed (i : ι) (p : ℕ) (h : p + (G i).1 ≤ n) :
    place (G i).2 n p h ∈ closed G n :=
  Submonoid.le_topologicalClosure _
    ⟨1, _, Submonoid.subset_closure ⟨i, p, h, rfl⟩, norm_one, (one_smul _ _).symm⟩

/-- The closure is stable under multiplication by phases. -/
theorem smul_mem_closed {z : ℂ} (hz : ‖z‖ = 1) {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hV : V ∈ closed G n) : z • V ∈ closed G n := by
  have h1 : z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈ closed G n :=
    Submonoid.le_topologicalClosure _ ⟨z, 1, one_mem _, hz, rfl⟩
  have h2 := mul_mem h1 hV
  rwa [smul_mul_assoc, one_mul] at h2

/-- Placing maps the closure on `k` qubits into the closure on `n` qubits. -/
theorem place_mem_closed_of_mem {k p : ℕ} (h : p + k ≤ n)
    {V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (hV : V ∈ closed G k) :
    place V n p h ∈ closed G n := by
  have hle : closed G k ≤ (closed G n).comap
      ((placeHom n p h : Matrix (Fin k → Bool) (Fin k → Bool) ℂ →+* _) : _ →* _) := by
    refine Submonoid.topologicalClosure_minimal _ ?_ ?_
    · rintro _ ⟨z, U, hU, hz, rfl⟩
      show place (z • U) n p h ∈ closed G n
      rw [place_smul]
      refine smul_mem_closed hz ?_
      induction hU using Submonoid.closure_induction with
      | mem M hM =>
        obtain ⟨i, p', h', rfl⟩ := hM
        rw [place_place]
        exact place_mem_closed i _ _
      | one =>
        rw [place_one]
        exact one_mem _
      | mul M N _ _ hM hN =>
        rw [place_mul]
        exact mul_mem hM hN
    · exact isClosed_closed.preimage (continuous_place h)
  exact hle hV

variable (G n) in
/-- The Lie algebra of the closure: the matrices `X` with `exp (t X)` in the closure for all real
`t`, a real subspace. -/
noncomputable def lie : Submodule ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) where
  carrier := lieSet (closed G n : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
  zero_mem' := by
    intro t
    rw [smul_zero, exp_zero]
    exact one_mem _
  add_mem' hX hY := lieSet_add_mem isClosed_closed (fun _ ha _ hb => mul_mem ha hb) hX hY
  smul_mem' c _ hX := lieSet_smul_mem c hX

/-- The Lie algebra of the closure is closed under commutators. -/
theorem lieClosed_lie : LieClosed (lie G n) := fun _ hX _ hY =>
  lieSet_bracket_mem isClosed_closed (fun _ ha _ hb => mul_mem ha hb) hX hY

/-- The Lie algebra is stable under conjugation by an invertible element of the closure whose
inverse lies in the closure. -/
theorem conj_mem_lie {u v X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hu : u ∈ closed G n)
    (hv : v ∈ closed G n) (huv : u * v = 1) (hvu : v * u = 1) (hX : X ∈ lie G n) :
    u * X * v ∈ lie G n :=
  lieSet_conj_mem (fun _ ha _ hb => mul_mem ha hb) hu hv huv hvu hX

/-- Placing maps the Lie algebra on `k` qubits into the Lie algebra on `n` qubits. -/
theorem place_mem_lie {k p : ℕ} (h : p + k ≤ n) {X : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hX : X ∈ lie G k) : place X n p h ∈ lie G n := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :=
    .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    .restrictScalars ℚ ℂ _
  intro t
  have h1 := place_mem_closed_of_mem h (hX t)
  have h2 : place (exp (t • X)) n p h = exp (t • place X n p h) := by
    have h3 := map_exp (placeHom n p h) (continuous_place h) (t • X)
    have h4 : (placeHom n p h) (t • X) = t • place X n p h := by
      show place (t • X) n p h = t • place X n p h
      rw [← Complex.coe_smul, place_smul, Complex.coe_smul]
    rw [h4] at h3
    exact h3
  rwa [h2] at h1

/-- If the Lie algebra of the closure contains all traceless skew-Hermitian matrices, then the
closure contains the special unitary group. -/
theorem mem_closed_of_forall_mem_lie
    (h : ∀ X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, Xᴴ = -X → X.trace = 0 → X ∈ lie G n)
    {u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup (Fin n → Bool) ℂ) : u ∈ closed G n := by
  obtain ⟨X, hX, hX0, rfl⟩ := exists_exp_eq_of_mem_specialUnitaryGroup hu
  exact exp_mem_of_mem_lieSet (h X hX hX0)

end Quantum.Register
