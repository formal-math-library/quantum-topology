/-
Simplicity of the tensor products of two evaluation modules of quantum affine sl(2).
-/
import Canon.Lemmas.QuantumAffine.DrinfeldJimboGeneration
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorOrder
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules

/-!
# When is a product of two evaluation modules simple

At `q = 2` the Drinfeld–Jimbo product `E(a) ⊗ E(b)` of evaluation modules is simple when neither
`b = 4 a` nor `a = 4 b`, and `E(1) ⊗ E(4)` is not.

* `EvalTensor.isSimpleModule_of_isTensorProduct`: simplicity away from the ratios `q^{±2}`.
* `EvalTensor.exists_isTensorProduct_simple_square`: `E(1) ⊗ E(1)` exists and is simple.
* `EvalTensor.exists_isTensorProduct_not_simple`: `E(1) ⊗ E(4)` exists and is not simple.
-/

noncomputable section

open TensorProduct Matrix

namespace QuantumGroup.QuantumAffine.EvalTensor

/-- The vector with coordinates `A` at `(+,+)`, `B` at `(+,-)`, `C` at `(-,+)`, `D` at `(-,-)`. -/
def vec (A B C D : ℂ) : Fin 2 × Fin 2 → ℂ :=
  fun p => !![A, B; C, D] p.1 p.2

/-- Every vector is given by its four coordinates. -/
theorem eq_vec (v : Fin 2 × Fin 2 → ℂ) : v = vec (v (0, 0)) (v (0, 1)) (v (1, 0)) (v (1, 1)) := by
  funext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> simp [vec]

/-- An evaluation module is simple. -/
theorem isSimpleModule_evalTypeOne (u : ℂˣ) :
    IsSimpleModule (QuantumAffine CartanDatum.slTwo two) (evalTypeOne u) :=
  QuantumAffineExampleModules.eval_isSimpleModule _ two u two_sub_inv

/-- An evaluation module is not trivial. -/
theorem not_isTrivialModule_evalTypeOne (u : ℂˣ) :
    ¬ IsTrivialModule CartanDatum.slTwo two (evalTypeOne u) := fun h =>
  absurd (h.1.symm.trans (Module.finrank_fin_fun ℂ : Module.finrank ℂ (Fin 2 → ℂ) = 2))
    (by norm_num)

/-- The four generators in coordinates. -/
theorem mulVec_vec (a b : ℂˣ) (A B C D : ℂ) :
    raiseMatrix a b *ᵥ vec A B C D = vec (B + 2 * C) (D / 2) D 0 ∧
      lowerMatrix a b *ᵥ vec A B C D = vec 0 (A / 2) A (B + 2 * C) ∧
      nodeZeroMatrix a b *ᵥ vec A B C D =
        vec 0 ((b : ℂ) * A / 2) ((a : ℂ) * A / 4) ((a : ℂ) * B + (b : ℂ) * C / 2) ∧
      nodeZeroLowerMatrix a b *ᵥ vec A B C D =
        vec (4 * B / (b : ℂ) + 2 * C / (a : ℂ)) (2 * D / (a : ℂ)) (D / (b : ℂ)) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [raiseMatrix, nodeZeroMatrix, lowerMatrix, nodeZeroLowerMatrix, map_mul, map_one,
      evalRep, x, k, lift_mk, freeX, freeK, FreeAlgebra.lift_ι_apply, evalGen, qPow_two]
  all_goals funext ⟨i, j⟩
  all_goals fin_cases i <;> fin_cases j <;>
    simp [vec, two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply,
      Matrix.one_apply, Matrix.vecMul_diagonal, Units.val_inv_eq_inv_val] <;> ring

/-- A product in coordinates. -/
theorem exists_coordEquiv {a b : ℂˣ} {T : TypeOneModule CartanDatum.slTwo two}
    (H : IsTensorProduct CartanDatum.slTwo two (evalTypeOne a) (evalTypeOne b) T) :
    ∃ ψ : (Fin 2 × Fin 2 → ℂ) ≃ₗ[ℂ] T, ∀ v,
      x CartanDatum.slTwo two 1 0 0 • ψ v = ψ (raiseMatrix a b *ᵥ v) ∧
      eZero CartanDatum.slTwo two [] 0 • ψ v = ψ (nodeZeroMatrix a b *ᵥ v) ∧
      x CartanDatum.slTwo two (-1) 0 0 • ψ v = ψ (lowerMatrix a b *ᵥ v) ∧
      fZero CartanDatum.slTwo two [] 0 • ψ v = ψ (nodeZeroLowerMatrix a b *ᵥ v) ∧
      ∀ s, k CartanDatum.slTwo two s 0 • ψ v = ψ (cartanMatrix a b s *ᵥ v) := by
  obtain ⟨φ, hφ⟩ := exists_equiv_of_isTensorProduct H
  set B := basis.tensorProduct basis
  have hB : ∀ M v, pairEnd M (B.equivFun.symm v) = B.equivFun.symm (M *ᵥ v) := fun M v => by
    apply B.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    show B.equivFun (Matrix.toLin B B M _) = _
    rw [Module.Basis.equivFun_apply, Matrix.repr_toLin, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]
  refine ⟨B.equivFun.symm.trans φ, fun v => ?_⟩
  simpa only [LinearEquiv.trans_apply, hB] using hφ (B.equivFun.symm v)

/-- **`E(a) ⊗ E(b)` is simple** unless `b = q² a` or `a = q² b`. -/
theorem isSimpleModule_of_isTensorProduct {a b : ℂˣ} (hb : (b : ℂ) ≠ 4 * a)
    (ha : (a : ℂ) ≠ 4 * b) {T : TypeOneModule CartanDatum.slTwo two}
    (H : IsTensorProduct CartanDatum.slTwo two (evalTypeOne a) (evalTypeOne b) T) :
    IsSimpleModule (QuantumAffine CartanDatum.slTwo two) T := by
  obtain ⟨ψ, hψ⟩ := exists_coordEquiv H
  have : Nontrivial T := ψ.toEquiv.symm.nontrivial
  rw [isSimpleModule_iff]
  refine ⟨fun N => or_iff_not_imp_left.2 fun hN => ?_⟩
  set N' : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := (N.restrictScalars ℂ).comap ψ.toLinearMap with hN'
  have he : ∀ v ∈ N', raiseMatrix a b *ᵥ v ∈ N' := fun v hv => by
    show ψ _ ∈ N
    rw [← (hψ v).1]; exact N.smul_mem _ hv
  have he₀ : ∀ v ∈ N', nodeZeroMatrix a b *ᵥ v ∈ N' := fun v hv => by
    show ψ _ ∈ N
    rw [← (hψ v).2.1]; exact N.smul_mem _ hv
  have hf : ∀ v ∈ N', lowerMatrix a b *ᵥ v ∈ N' := fun v hv => by
    show ψ _ ∈ N
    rw [← (hψ v).2.2.1]; exact N.smul_mem _ hv
  have hf₀ : ∀ v ∈ N', nodeZeroLowerMatrix a b *ᵥ v ∈ N' := fun v hv => by
    show ψ _ ∈ N
    rw [← (hψ v).2.2.2.1]; exact N.smul_mem _ hv
  have scale : ∀ (A : ℂ) (A' B C D : ℂ),
      vec (A * A') (A * B) (A * C) (A * D) = A • vec A' B C D := fun A A' B C D => by
    funext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> simp [vec]
  -- the top vector lies in every nonzero submodule
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨v, rfl⟩ := ψ.surjective t
  have hv : v ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hvN : vec (v (0, 0)) (v (0, 1)) (v (1, 0)) (v (1, 1)) ∈ N' := eq_vec v ▸ ht
  rw [eq_vec v] at hv
  generalize v (0, 0) = A, v (0, 1) = B, v (1, 0) = C, v (1, 1) = D at hv hvN
  have htop : vec 1 0 0 0 ∈ N' := by
    have of_top : ∀ c : ℂ, c ≠ 0 → vec c 0 0 0 ∈ N' → vec 1 0 0 0 ∈ N' := fun c hc h => by
      refine (N'.smul_mem_iff hc).1 ?_
      rw [← scale]
      simpa using h
    by_cases hD : D = 0
    · subst hD
      by_cases h1 : B + 2 * C = 0
      · by_cases h2 : 4 * B / (b : ℂ) + 2 * C / (a : ℂ) = 0
        · have hC : C = 0 := by
            by_contra hC
            refine hb ?_
            have hB : B = -2 * C := by linear_combination h1
            rw [hB] at h2
            field_simp at h2
            have : C * ((b : ℂ) - 4 * a) = 0 := by linear_combination h2 / 2
            exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hC)
          subst hC
          obtain rfl : B = 0 := by simpa using h1
          refine of_top A (fun h => hv ?_) hvN
          subst h
          funext ⟨i, k⟩
          fin_cases i <;> fin_cases k <;> simp [vec]
        · refine of_top _ h2 ?_
          simpa [(mulVec_vec a b _ _ _ _).2.2.2] using hf₀ _ hvN
      · refine of_top _ h1 ?_
        simpa [(mulVec_vec a b _ _ _ _).1] using he _ hvN
    · refine of_top (D / 2 + 2 * D) (fun h => hD (by linear_combination (2 / 5 : ℂ) * h)) ?_
      simpa [(mulVec_vec a b _ _ _ _).1] using he _ (he _ hvN)
  -- the top vector generates
  have h1 : vec 0 (1 / 2) 1 0 ∈ N' := by
    simpa [(mulVec_vec a b _ _ _ _).2.1] using hf _ htop
  have h2 : vec 0 ((b : ℂ) / 2) ((a : ℂ) / 4) 0 ∈ N' := by
    simpa [(mulVec_vec a b _ _ _ _).2.2.1] using he₀ _ htop
  have h3 : vec 0 0 1 0 ∈ N' := by
    have hne : (a : ℂ) / 4 - b ≠ 0 := fun h => ha (by linear_combination 4 * h)
    refine (N'.smul_mem_iff hne).1 ?_
    have h := N'.sub_mem h2 (N'.smul_mem (b : ℂ) h1)
    convert h using 1
    funext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> simp [vec]; ring
  have h4 : vec 0 1 0 0 ∈ N' := by
    have h := N'.smul_mem 2 (N'.sub_mem h1 h3)
    convert h using 1
    funext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> simp [vec]
  have h5 : vec 0 0 0 1 ∈ N' := by simpa [(mulVec_vec a b _ _ _ _).2.1] using hf _ h4
  refine Submodule.eq_top_iff'.2 fun t => ?_
  obtain ⟨w, rfl⟩ := ψ.surjective t
  show w ∈ N'
  have hw : w = w (0, 0) • vec 1 0 0 0 + w (0, 1) • vec 0 1 0 0 + w (1, 0) • vec 0 0 1 0 +
      w (1, 1) • vec 0 0 0 1 := by
    funext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> simp [vec]
  rw [hw]
  exact N'.add_mem (N'.add_mem (N'.add_mem (N'.smul_mem _ htop) (N'.smul_mem _ h4))
    (N'.smul_mem _ h3)) (N'.smul_mem _ h5)

/-- **A real simple product**: `E(1) ⊗ E(1)` exists and is simple. -/
theorem exists_isTensorProduct_simple_square :
    ∃ T, IsTensorProduct CartanDatum.slTwo two (evalTypeOne 1) (evalTypeOne 1) T ∧
      IsSimpleModule (QuantumAffine CartanDatum.slTwo two) T := by
  have hq : ¬ IsOfFinOrder two := fun h => qPow_two_not_isOfFinOrder 0 (by rwa [qPow_two])
  obtain ⟨T, hT⟩ := exists_isTensorProduct slTwo_isFiniteType slTwo_isIndecomposable hq
    (evalTypeOne 1) (evalTypeOne 1)
  exact ⟨T, hT, isSimpleModule_of_isTensorProduct (by norm_num) (by norm_num) hT⟩

/-- The singlet is fixed by `k^{±1}`. -/
theorem cartanMatrix_singlet (s : ℤˣ) :
    cartanMatrix 1 four s *ᵥ vec 0 (-2) 1 0 = vec 0 (-2) 1 0 := by
  simp only [cartanMatrix, evalRep, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply, evalGen, qPow_two]
  funext ⟨i, j⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [vec, two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Units.val_inv_eq_inv_val]

/-- **`E(1) ⊗ E(4)` is not simple**: the singlet spans a submodule. -/
theorem not_isSimpleModule_of_isTensorProduct {T : TypeOneModule CartanDatum.slTwo two}
    (H : IsTensorProduct CartanDatum.slTwo two (evalTypeOne 1) (evalTypeOne four) T) :
    ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo two) T := by
  intro hT
  obtain ⟨ψ, hψ⟩ := exists_coordEquiv H
  set y := ψ (vec 0 (-2) 1 0) with hy
  have hy0 : y ≠ 0 := fun h => by
    have := congrFun ((LinearEquiv.map_eq_zero_iff ψ).1 h) (1, 0)
    simp [vec] at this
  let S : Subalgebra ℂ (Module.End ℂ T) :=
    { carrier := {f | ∃ c : ℂ, f y = c • y}
      mul_mem' := fun {f g} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨d * c, by
        rw [Module.End.mul_apply, hd, map_smul, hc, smul_smul]⟩
      add_mem' := fun {f g} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by
        rw [LinearMap.add_apply, hc, hd, add_smul]⟩
      algebraMap_mem' := fun r => ⟨r, rfl⟩ }
  have zero : ∀ {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
      {z : QuantumAffine CartanDatum.slTwo two},
      z • y = ψ (M *ᵥ vec 0 (-2) 1 0) → M *ᵥ vec 0 (-2) 1 0 = 0 →
        (Algebra.lsmul ℂ ℂ T : QuantumAffine CartanDatum.slTwo two →ₐ[ℂ] _) z ∈ S :=
    fun h h0 => ⟨0, by rw [zero_smul]; exact h.trans (by rw [h0, map_zero])⟩
  have hz : vec 0 0 0 0 = 0 := by
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [vec]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hψ (vec 0 (-2) 1 0)
  obtain ⟨m1, m2, m3, m4⟩ := mulVec_vec 1 four 0 (-2) 1 0
  have hgen := map_mem_of_drinfeldJimbo (π := Algebra.lsmul ℂ ℂ T) (LinearMap.ext T.typeOne.1)
    slTwo_isFiniteType slTwo_isIndecomposable qPow_two_not_isOfFinOrder isHighestRootPath_nil
    (S := S) (fun s i => by
      obtain rfl := Subsingleton.elim i 0
      exact ⟨1, by rw [one_smul]; exact (h5 s).trans (by rw [cartanMatrix_singlet])⟩)
    (fun s i => by
      obtain rfl := Subsingleton.elim i 0
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact zero h1 (by rw [m1, ← hz]; congr 1 <;> norm_num)
      · exact zero h3 (by rw [m2, ← hz]; congr 1 <;> norm_num))
    (zero h2 (by rw [m3, ← hz]; congr 1 <;> norm_num [four]))
    (zero h4 (by rw [m4, ← hz]; congr 1 <;> norm_num [four]))
  let N : Submodule (QuantumAffine CartanDatum.slTwo two) T :=
    { carrier := {t | ∃ c : ℂ, t = c • y}
      add_mem' := fun {s t} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [hc, hd, add_smul]⟩
      zero_mem' := ⟨0, (zero_smul ℂ y).symm⟩
      smul_mem' := fun z t ⟨c, hc⟩ => by
        obtain ⟨d, hd⟩ := hgen z
        exact ⟨c * d, by rw [hc, smul_comm, show z • y = d • y from hd, smul_smul]⟩ }
  have htop : ψ (vec 1 0 0 0) ∈ N := by
    rcases eq_bot_or_eq_top N with h | h
    · have hyN : y ∈ N := ⟨1, (one_smul ℂ y).symm⟩
      exact absurd ((Submodule.mem_bot _).1 (h ▸ hyN)) hy0
    · exact h ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := htop
  rw [hy, ← map_smul] at hc
  have := congrFun (ψ.injective hc) (0, 0)
  simp [vec] at this

/-- **A product of simples that is not simple**: `E(1) ⊗ E(4)` exists and is not simple. -/
theorem exists_isTensorProduct_not_simple :
    ∃ T, IsTensorProduct CartanDatum.slTwo two (evalTypeOne 1) (evalTypeOne four) T ∧
      ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo two) T := by
  have hq : ¬ IsOfFinOrder two := fun h => qPow_two_not_isOfFinOrder 0 (by rwa [qPow_two])
  obtain ⟨T, hT⟩ := exists_isTensorProduct slTwo_isFiniteType slTwo_isIndecomposable hq
    (evalTypeOne 1) (evalTypeOne four)
  exact ⟨T, hT, not_isSimpleModule_of_isTensorProduct hT⟩

end QuantumGroup.QuantumAffine.EvalTensor

end
