/-
Root lengths for symmetric Cartan matrices.
-/
import Canon.Lemmas.RootSystem.RootNorm

/-!
# Root lengths for symmetric Cartan matrices
-/

namespace QuantumGroup

namespace CartanDatum

/-! ### The quotient of the square lengths -/

/-- On an indecomposable Cartan datum whose Cartan matrix is symmetric all roots have the same
square length. -/
theorem IsIndecomposable.sSup_div_sInf_rootNorm_roots_of_isSymm {I : Type*} [Fintype I]
    {C : CartanDatum I} (hC : C.IsIndecomposable) (h : C.cartan.IsSymm) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 1 := by
  obtain ⟨i₀⟩ := hC.1
  exact hC.sSup_div_sInf_rootNorm_roots (fun _ => 1) (fun _ => Nat.one_pos)
    (fun i j => by rw [h.apply i j]) (i₀ := i₀) (j₀ := i₀) (fun _ => le_rfl) (fun _ => le_rfl)

/-! ### The symmetrizers of the Cartan matrices of finite type -/

/-- On an indecomposable Cartan datum whose Cartan matrix is symmetric all symmetrizers are
equal. -/
theorem IsIndecomposable.d_eq_of_isSymm {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsIndecomposable) (h : C.cartan.IsSymm) (i j : I) : C.d i = C.d j := by
  simpa using hC.d_mul_eq (fun _ => 1) (fun i j => by rw [h.apply i j]) i j

end CartanDatum

end QuantumGroup
