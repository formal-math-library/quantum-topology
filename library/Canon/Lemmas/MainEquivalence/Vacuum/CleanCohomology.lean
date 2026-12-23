import Canon.Lemmas.MainEquivalence.Koszul.Copies
import Canon.Lemmas.MainEquivalence.Koszul.Elimination
import Canon.Lemmas.MainEquivalence.Koszul.SymbolCohomology
import Canon.Lemmas.MainEquivalence.Vacuum.CleanFinite

/-!
# Koszul complexes that meet the characteristic variety cleanly

Let the operators of weighted coordinates meet the characteristic variety of a module cleanly, and
let the eigenvectors of the Euler operator span the module. Then the cohomology of the Koszul
complex of the operators is finitely generated over the constants.

## Main results

* `WeightedCoordinates.exists_quasiIso_endKoszul`: the Koszul complex in terms of polynomials.
* `WeightedCoordinates.IsClean.finite_homology`: its cohomology is finitely generated.
-/

noncomputable section

open CategoryTheory Koszul MvPolynomialModule

universe u v

namespace DifferentialFrame.WeightedCoordinates

section Elimination

variable {A : Type u} {R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D]
  {n d : ℕ} {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} {ι : Fin d ↪ Fin n}
  (M : Type v) [AddCommGroup M] [Module A M] [Module D M] [IsScalarTower A D M]

/-- **The Koszul complex of the operators** is that of the operators on polynomials. -/
theorem exists_quasiIso_endKoszul (hι : ∀ l, W.weight (ι l) ≤ 0) :
    ∃ φ : CochainComplex.endKoszul (W.cleanOperator ι M) (commute_cleanOperator M hι) ⟶
      CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i)) W.ofHom_toEnd_comm,
      QuasiIso φ := by
  have h1 : (fun i => ModuleCat.ofHom (W.cleanOperator ι M i)) =
      Fin.append (fun l => ModuleCat.ofHom (shiftedOp A Φ ι M l))
        fun i => ModuleCat.ofHom (W.polyOperator ι M i) := by
    funext i
    induction i using Fin.addCases <;> simp [cleanOperator]
  have h2 : ∀ (g : Fin (d + n) → (ModuleCat.of A (MvPolynomialModule (Fin d) M) ⟶
      ModuleCat.of A (MvPolynomialModule (Fin d) M))) (hg : ∀ i j, g i ≫ g j = g j ≫ g i),
      g = Fin.append (fun l => ModuleCat.ofHom (shiftedOp A Φ ι M l))
        (fun i => ModuleCat.ofHom (W.polyOperator ι M i)) →
      ∃ φ : CochainComplex.koszulComplex (d + n) g hg ⟶ CochainComplex.koszulComplex n
        (fun i => ModuleCat.ofHom (W.toEnd M i)) W.ofHom_toEnd_comm, QuasiIso φ := by
    rintro _ hg rfl
    refine exists_quasiIso_koszulComplex (fun i j => (Φ.op_commute _ _).map (Algebra.lsmul A A M))
      (fun i j => (commute_shiftedOp_polyOperator M hι j i).symm) (fun i x => ?_) hg _
    by_cases hi : ∃ l, ι l = i
    · obtain ⟨l, rfl⟩ := hi
      simp [polyOperator, indexDer_apply]
    · simp [polyOperator, indexDer_eq_zero (not_exists.1 hi)]
  exact h2 _ _ h1

end Elimination

section Ring

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} {J : Finset (Fin n)} {M : Type*}
  [AddCommGroup M] [Module A M] [Module D M] [IsScalarTower A D M] [Algebra ℚ A] [Module ℚ M]
  [IsNoetherianRing R]

/-- **The cohomology is finitely generated** over the constants. -/
theorem IsClean.finite_homology [IsNoetherianRing A] [Module.Finite D M]
    (hM : W.IsClean J M) (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) (m : ℤ) :
    Module.Finite A ((CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).homology m) := by
  obtain ⟨ι, hM⟩ := hM.exists_embedding
  have hι (l : Fin J.card) : W.weight (ι l) ≤ 0 :=
    hM.weight_nonpos _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))
  obtain ⟨G, hG, h⟩ := exists_hasSymbols hE hι
  let T := W.oneAtOrigin
  let : Module A G.Gr := Module.compHom _ (algebraMap A (MvPolynomial (Fin n) R))
  have : IsScalarTower A (MvPolynomial (Fin n) R) G.Gr := .of_algebraMap_smul fun _ _ => rfl
  let : Module ℚ (LocalizedModule T G.Gr) := Module.compHom _ (algebraMap ℚ A)
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  have hB := hM.finite_quotient (B := Localization T) hG (fun _ => mem_oneAtOrigin.2)
    (fun _ => exists_mul_sub_one_mem) (LocalizedModule.mkLinearMap T G.Gr)
  obtain ⟨F, e, p, σ, hF, hF'⟩ := h 1
  obtain ⟨e₁⟩ := hM.nonempty_cohomologyEquiv hG (fun _ => mem_oneAtOrigin.2)
    (fun _ => exists_mul_sub_one_mem) (LocalizedModule.mkLinearMap T G.Gr) 1 (m + (J.card + n : ℕ))
  have := finite_cohomology_of_finite_quotient (A := A) (B := Localization T)
    (Q := LocalizedModule T G.Gr) (W.cleanSymbol ι) (m + (J.card + n : ℕ))
  rw [funext fun i => congrArg (Algebra.lsmul A A _) (pow_one (W.cleanSymbol ι i))] at e₁
  have := Module.Finite.equiv e₁.symm
  have := hF.finite_cohomology (fun i j => (commute_cleanOperator M hι i j).pow_pow _ _) hF'
    (m + (J.card + n : ℕ))
  have h1 : (fun i => W.cleanOperator ι M i ^ exponent ι 1 i) = W.cleanOperator ι M := by
    funext i
    induction i using Fin.addCases <;> simp [exponent]
  rw [h1] at this
  have := Module.Finite.equiv (homologyEquiv (fun i => ModuleCat.ofHom (W.cleanOperator ι M i))
    (fun i j => CochainComplex.ofHom_comm (commute_cleanOperator M hι i j)) (m := m) rfl).symm
  obtain ⟨φ, hφ⟩ := exists_quasiIso_endKoszul M hι
  exact Module.Finite.equiv (asIso (HomologicalComplex.homologyMap φ m)).toLinearEquiv

end Ring

end DifferentialFrame.WeightedCoordinates

end
