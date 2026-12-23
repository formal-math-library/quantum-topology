/-
The vector representation of U_q(gl_N) on coordinates.
-/
import Canon.Hopf.Irreducible
import Canon.QuantumGroup.GlVector

/-!
# The vector representation of `U_q(gl_N)` on coordinates

* `QuantumGroup.GlVectorRep.vector_K`, `vector_E`, `vector_F`: the generators on coordinates.
* `QuantumGroup.GlVectorRep.isIrreducible_vector`: the representation is irreducible.
-/

namespace QuantumGroup.GlVectorRep

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ}

/-- The torus in the vector representation. -/
theorem vector_K (hq : q ^ 2 ≠ 1) (j : Fin N) (w : Fin N → k) (b : Fin N) :
    glVectorRep q N hq (Uq.K k q (glLattice N) (Pi.single j 1)) w b =
      (if j = b then (q : k) else 1) * w b := by
  rcases eq_or_ne j b with rfl | h
  · simp [glVectorRep, Uq.lift_K, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  · simp [glVectorRep, Uq.lift_K, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, h, h.symm]

/-- `E_i` reads the coordinate `i + 1` into the coordinate `i`. -/
theorem vector_E (hq : q ^ 2 ≠ 1) (i : Fin (N - 1)) (w : Fin N → k) :
    glVectorRep q N hq (Uq.E k q (glLattice N) i) w =
      Pi.single ⟨i, by have := i.isLt; omega⟩ (w ⟨i + 1, by have := i.isLt; omega⟩) := by
  ext b
  simp [glVectorRep, Uq.lift_E, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply,
    eq_comm]
  split_ifs with h <;> simp [h]

/-- `F_i` reads the coordinate `i` into the coordinate `i + 1`. -/
theorem vector_F (hq : q ^ 2 ≠ 1) (i : Fin (N - 1)) (w : Fin N → k) :
    glVectorRep q N hq (Uq.F k q (glLattice N) i) w =
      Pi.single ⟨i + 1, by have := i.isLt; omega⟩ (w ⟨i, by have := i.isLt; omega⟩) := by
  ext b
  simp [glVectorRep, Uq.lift_F, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply,
    eq_comm]
  split_ifs with h <;> simp [h]

/-- The vector representation is irreducible. -/
theorem isIrreducible_vector (hq : q ^ 2 ≠ 1) (hN : 0 < N) :
    Hopf.IsIrreducibleRep (glVectorRep q N hq) := by
  have hq1 : (q : k) ≠ 1 := fun h => hq (by rw [show q = 1 from Units.ext h, one_pow])
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine ⟨inferInstanceAs (Nontrivial (Fin N → k)), fun W hW => or_iff_not_imp_left.2 fun h0 => ?_⟩
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw0
  have hbasis : Pi.single a (1 : k) ∈ W := by
    have h := W.sub_mem (hW (Uq.K k q (glLattice N) (Pi.single a 1)) w hw) hw
    have e : glVectorRep q N hq (Uq.K k q (glLattice N) (Pi.single a 1)) w - w =
        ((q : k) - 1) • w a • Pi.single a 1 := by
      ext b
      rw [Pi.sub_apply, vector_K]
      rcases eq_or_ne a b with rfl | hb
      · simp [sub_mul]
      · simp [hb, hb.symm]
    rw [e] at h
    exact (W.smul_mem_iff ha).1 ((W.smul_mem_iff (sub_ne_zero.2 hq1)).1 h)
  have hzero : ∀ m (hm : m < N), m ≤ a.1 → Pi.single (⟨a.1 - m, by omega⟩ : Fin N) (1 : k) ∈ W := by
    intro m hm hma
    induction m with
    | zero => simpa using hbasis
    | succ m ih =>
      have h := hW (Uq.E k q (glLattice N) ⟨a.1 - (m + 1), by omega⟩) _ (ih (by omega) (by omega))
      rw [vector_E] at h
      simpa [show a.1 - (m + 1) + 1 = a.1 - m by omega] using h
  have hall : ∀ b (hb : b < N), Pi.single (⟨b, hb⟩ : Fin N) (1 : k) ∈ W := by
    intro b hb
    induction b with
    | zero => simpa using hzero a.1 a.2 le_rfl
    | succ b ih =>
      have h := hW (Uq.F k q (glLattice N) ⟨b, by omega⟩) _ (ih (by omega))
      rw [vector_F] at h
      simpa using h
  refine eq_top_iff.2 fun x _ => ?_
  rw [pi_eq_sum_univ' x]
  exact W.sum_mem fun b _ => W.smul_mem _ (hall b.1 b.2)

end QuantumGroup.GlVectorRep
