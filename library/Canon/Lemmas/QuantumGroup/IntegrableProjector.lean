/-
An element of the torus of the quantum group that projects `V(λ)` onto its highest weight line.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRootForm
import Canon.Lemmas.QuantumGroup.IntegrableRep

/-!
# The projector onto the highest weight line of `V(λ)`

For a Cartan datum of finite type the module `V(λ) = IntegrableModule.RootForm C n` has finitely many
weights `λ - ν`, and the torus of the quantum group of the root lattice datum tells them apart.
A product of factors `(K_μ - q ^ a) / (q ^ b - q ^ a)`, one for each weight `λ - ν` with `ν ≠ 0`,
is then an element of the quantum group that fixes the highest weight vector and kills the
other weight spaces.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.exists_smul_vector_eq_and_smul_eq_zero`: the element.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The generator `K_μ` of the quantum group multiplies the vectors of weight `λ - ν` by
`q ^ ((μ | λ) - (μ | ν))`. -/
theorem K_smul_of_mem_weightSpace (μ : I →₀ ℤ) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) μ • x =
      ((RatFunc.X : RatFunc ℚ) ^
        torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν) • x := by
  change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x = _
  rw [rep_K, opTorus_of_mem C n (RootDatum.rootLattice C) (rootWeight C n) μ hx]

variable [Fintype I]

/-- **The projector onto the highest weight line.**  For a Cartan datum of finite type some
element `p` of the quantum group fixes the highest weight vector of `V(λ)` and kills the
vectors of every other weight `λ - ν`, `ν ≠ 0`. -/
theorem exists_smul_vector_eq_and_smul_eq_zero (hC : C.IsFiniteType) :
    ∃ p : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C),
      p • vector C n = vector C n ∧
        ∀ ν : I →₀ ℕ, ν ≠ 0 → ∀ x ∈ weightSpace C n ν, p • x = 0 := by
  classical
  have hfd : FiniteDimensional (RatFunc ℚ) (IntegrableModule.RootForm C n) := finiteDimensional C n hC
  have hfin : {ν : I →₀ ℕ | weightSpace C n ν ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace C n)
  have hsep : ∀ ν : I →₀ ℕ, ν ≠ 0 → ∃ μ : I →₀ ℤ,
      torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν ≠
        torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ 0 :=
    fun ν hν => exists_torusExp_ne C hC _ hν
  choose! μ hμ using hsep
  -- the scalar by which the factor of `ν` acts on the weight `λ - ν'`
  let a : (I →₀ ℕ) → (I →₀ ℕ) → RatFunc ℚ := fun ν ν' =>
    ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n) (μ ν) 0 -
      (RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n) (μ ν) ν)⁻¹ *
    ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n) (μ ν) ν' -
      (RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n) (μ ν) ν)
  let fac : (I →₀ ℕ) → Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) := fun ν =>
    ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n) (μ ν) 0 -
      (RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n) (μ ν) ν)⁻¹ •
    (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (μ ν) -
      algebraMap (RatFunc ℚ) _
        ((RatFunc.X : RatFunc ℚ) ^
          torusExp C (RootDatum.rootLattice C) (rootWeight C n) (μ ν) ν))
  have hfac : ∀ (ν ν' : I →₀ ℕ) (x : IntegrableModule.RootForm C n), x ∈ weightSpace C n ν' →
      fac ν • x = a ν ν' • x := by
    intro ν ν' x hx
    change (_ • (_ - _)) • x = (_ * _) • x
    rw [smul_assoc, sub_smul, K_smul_of_mem_weightSpace C n (μ ν) hx, algebraMap_smul, ← sub_smul,
      smul_smul]
  have hprod : ∀ (L : List (I →₀ ℕ)) (ν' : I →₀ ℕ) (x : IntegrableModule.RootForm C n),
      x ∈ weightSpace C n ν' → (L.map fac).prod • x = (L.map fun ν => a ν ν').prod • x := by
    intro L ν' x hx
    induction L with
    | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, one_smul, one_smul]
    | cons ν L ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_smul, ih,
        hfac ν ν' _ (Submodule.smul_mem _ _ hx), smul_smul]
  refine ⟨(((hfin.toFinset.erase 0).toList).map fac).prod, ?_, fun ν' hν' x hx => ?_⟩
  · rw [hprod _ 0 _ (vector_mem_weightSpace C n)]
    have h1 : (((hfin.toFinset.erase 0).toList).map fun ν => a ν 0).prod = 1 := by
      refine List.prod_eq_one fun c hc => ?_
      obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hc
      have hν0 : ν ≠ 0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hν)).1
      exact inv_mul_cancel₀ (sub_ne_zero.mpr fun h =>
        hμ ν hν0 (ratFunc_X_zpow_injective h).symm)
    rw [h1, one_smul]
  · by_cases hbot : weightSpace C n ν' = ⊥
    · rw [hbot, Submodule.mem_bot] at hx
      rw [hx, smul_zero]
    · rw [hprod _ ν' _ hx]
      have hmem : ν' ∈ (hfin.toFinset.erase 0).toList :=
        Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hν', hfin.mem_toFinset.mpr hbot⟩)
      have h0 : (((hfin.toFinset.erase 0).toList).map fun ν => a ν ν').prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨ν', hmem, by
          change _ * (_ - _) = 0
          rw [sub_self, mul_zero]⟩)
      rw [h0, zero_smul]

end IntegrableModule.RootForm

end QuantumGroup
