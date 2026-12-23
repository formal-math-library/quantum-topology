/-
The quantum Frobenius homomorphism is the homomorphism with its laws.
-/
import Canon.Lemmas.QuantumGroup.FullForm.Frobenius

/-!
# The quantum Frobenius homomorphism: uniqueness and existence

* `IsLusztigFrobenius.eq_lusztigFrobenius`: a homomorphism with the laws of the quantum Frobenius
  homomorphism is the quantum Frobenius homomorphism.
* `isLusztigFrobenius_of_orderOf_eq_zero`: when `q` is not a root of unity it is the composite of
  the counit and the unit.
* `IsQuantumFrobenius.isLusztigFrobenius`, `IsQuantumFrobenius.eq_restrictedFrobenius`: if the order
  of `q` is odd and prime to the symmetrizers, it is enough to have a homomorphism on the restricted
  quantum group with the laws for the `E_i^(n)` and `F_i^(n)`; this is then the restriction of the
  quantum Frobenius homomorphism.
-/

noncomputable section

namespace QuantumGroup.ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace IsLusztigFrobenius

variable {Fr Fr' : LusztigUq G.latticeDatum q →ₐc[ℂ] G.envelopingAlgebra ℂ}

/-- The restriction of a homomorphism with the laws has the two laws on the restricted quantum
group. -/
theorem isQuantumFrobenius (h : G.IsLusztigFrobenius q Fr) :
    G.IsQuantumFrobenius q (Fr.comp (LusztigUq.ofRestricted G.latticeDatum q)) :=
  ⟨fun i n => (congrArg Fr (LusztigUq.ofRestricted_E _ q i n)).trans (h.map_E i n),
    fun i n => (congrArg Fr (LusztigUq.ofRestricted_F _ q i n)).trans (h.map_F i n)⟩

/-- Two homomorphisms with the laws of the quantum Frobenius homomorphism are equal. -/
theorem eq (h : G.IsLusztigFrobenius q Fr) (h' : G.IsLusztigFrobenius q Fr') : Fr = Fr' := by
  have h1 := h.isQuantumFrobenius.eq h'.isQuantumFrobenius
  have hhom : (Fr : LusztigUq G.latticeDatum q →ₐ[ℂ] G.envelopingAlgebra ℂ) = Fr' := by
    refine AlgHom.ext_of_adjoin_eq_top
      (LusztigUq.adjoin_range_ofRestricted_union G.latticeDatum q) ?_
    rintro _ (⟨x, rfl⟩ | ⟨μ, n, rfl⟩)
    · exact DFunLike.congr_fun h1 x
    · exact (h.map_binom μ n).trans (h'.map_binom μ n).symm
  exact DFunLike.ext _ _ fun x => AlgHom.congr_fun hhom x

/-- A homomorphism with the laws of the quantum Frobenius homomorphism is the quantum Frobenius
homomorphism. -/
theorem eq_lusztigFrobenius (h : G.IsLusztigFrobenius q Fr) : Fr = G.lusztigFrobenius q := by
  have hu : ∃! Fr : LusztigUq G.latticeDatum q →ₐc[ℂ] G.envelopingAlgebra ℂ,
    G.IsLusztigFrobenius q Fr := ⟨Fr, h, fun _ h' => h'.eq h⟩
  rw [lusztigFrobenius, dif_pos hu]
  exact h.eq hu.exists.choose_spec

end IsLusztigFrobenius

/-- When some homomorphism has the laws of the quantum Frobenius homomorphism, the quantum
Frobenius homomorphism has them. -/
theorem isLusztigFrobenius_lusztigFrobenius
    (h : ∃ Fr : LusztigUq G.latticeDatum q →ₐc[ℂ] G.envelopingAlgebra ℂ,
      G.IsLusztigFrobenius q Fr) : G.IsLusztigFrobenius q (G.lusztigFrobenius q) := by
  obtain ⟨Fr, hFr⟩ := h
  exact hFr.eq_lusztigFrobenius ▸ hFr

/-- When no homomorphism has the laws of the quantum Frobenius homomorphism, its value is the
composite of the counit and the unit. -/
theorem lusztigFrobenius_apply_of_not_exists
    (h : ¬ ∃ Fr : LusztigUq G.latticeDatum q →ₐc[ℂ] G.envelopingAlgebra ℂ,
      G.IsLusztigFrobenius q Fr) (x : LusztigUq G.latticeDatum q) :
    G.lusztigFrobenius q x = algebraMap ℂ (G.envelopingAlgebra ℂ) (Coalgebra.counit x) := by
  rw [lusztigFrobenius, dif_neg fun hu => h hu.exists]
  rfl

variable (G) in
/-- When `q` is not a root of unity, the composite of the counit and the unit has the laws of the
quantum Frobenius homomorphism: all `E_i^(n)`, `F_i^(n)` and `[K_μ; 0 choose n]` with `n > 0` go to
`0`. -/
theorem isLusztigFrobenius_of_orderOf_eq_zero (hq : orderOf q = 0) :
    G.IsLusztigFrobenius q ((Bialgebra.unitBialgHom ℂ (G.envelopingAlgebra ℂ)).comp
      (Bialgebra.counitBialgHom ℂ (LusztigUq G.latticeDatum q))) := by
  have h := isQuantumFrobenius_counitHom_of_orderOf_eq_zero G q hq
  have hε : ∀ x, Coalgebra.counit (R := ℂ) (LusztigUq.ofRestricted G.latticeDatum q x) =
      Coalgebra.counit (R := ℂ) x :=
    CoalgHomClass.counit_comp_apply (LusztigUq.ofRestricted G.latticeDatum q)
  refine ⟨fun i n => ?_, fun i n => ?_, fun μ n => ?_⟩
  · rw [← LusztigUq.ofRestricted_E]
    exact (congrArg (algebraMap ℂ _) (hε _)).trans (h.map_E i n)
  · rw [← LusztigUq.ofRestricted_F]
    exact (congrArg (algebraMap ℂ _) (hε _)).trans (h.map_F i n)
  refine (congrArg (algebraMap ℂ _) (LusztigUq.counit_binom _ q μ n)).trans ?_
  rw [hq, Nat.div_zero]
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos (hn.symm ▸ dvd_zero 0), map_one, envelopingAlgebra.binom,
      descPochhammer_zero, map_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  · rw [if_neg hn, if_neg fun h => hn (zero_dvd_iff.1 h), map_zero]

namespace IsQuantumFrobenius

variable {Fr : G.HopfHom q} (h : G.IsQuantumFrobenius q Fr) (hodd : Odd (orderOf q))
  (hd : ∀ i, Nat.Coprime (orderOf q) (G.cartan.d i))
include h hodd hd

/-- If some homomorphism on the restricted quantum group has the two laws of the quantum Frobenius
homomorphism, the quantum Frobenius homomorphism has its laws. -/
theorem isLusztigFrobenius : G.IsLusztigFrobenius q (G.lusztigFrobenius q) :=
  isLusztigFrobenius_lusztigFrobenius (h.exists_isLusztigFrobenius hodd hd)

/-- A homomorphism on the restricted quantum group with the two laws of the quantum Frobenius
homomorphism is the restriction of the quantum Frobenius homomorphism. -/
theorem eq_restrictedFrobenius : Fr = G.restrictedFrobenius q :=
  h.eq (h.isLusztigFrobenius hodd hd).isQuantumFrobenius

/-- If some homomorphism on the restricted quantum group has the two laws of the quantum Frobenius
homomorphism, the restriction of the quantum Frobenius homomorphism has them. -/
theorem restrictedFrobenius : G.IsQuantumFrobenius q (G.restrictedFrobenius q) :=
  (h.isLusztigFrobenius hodd hd).isQuantumFrobenius

end IsQuantumFrobenius

end QuantumGroup.ReductiveDatum

end
