/-
The comodules of the trivial groups `SL_0` and `SL_1` are tilting comodules.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.VerlindeSL.DiagonalMatrix
import Canon.VerlindeSL.Category.TiltingComodule

/-!
# The tilting comodules of `SL_0` and `SL_1`

The comodules of `O_q(SL_n)` for `n ≤ 1` are the finite-dimensional spaces, and a space of dimension
one is a Weyl module.

* `VerlindeSL.isTiltingComodule_of_subsingleton`: every comodule of `O_q(SL_0)` and of `O_q(SL_1)`
  is a tilting comodule.
-/

open CategoryTheory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ} [Subsingleton (Fin n)]

/-- Every vector of a comodule of a trivial group has maximal weight. -/
theorem isMaximalVector_of_subsingleton (X : FDComod ℂ (OqSL ℂ q n).1) (μ : Fin n → ℤ) (v : X) :
    IsMaximalVector X μ v := by
  refine ⟨fun t _ => ?_, fun ν w _ _ h => ?_⟩
  · rw [DiagonalMatrix.act_one]
    simp [DiagonalMatrix.x_one]
  · have h0 : {α : Fin n → ℤ | ∃ i j, i ⋖ j ∧ α = Pi.single i 1 - Pi.single j 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun α ⟨i, j, hij, _⟩ => hij.ne (Subsingleton.elim i j)
    rwa [h0, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, sub_eq_zero] at h

/-- The space of dimension one is a Weyl module of a trivial group. -/
theorem isWeylComodule_trivial : IsWeylComodule (DiagonalMatrix.trivial q n ℂ) := by
  refine ⟨0, (1 : ℂ), one_ne_zero (α := ℂ), isMaximalVector_of_subsingleton _ _ _, fun X x _ => ?_⟩
  obtain ⟨f, hf⟩ := DiagonalMatrix.exists_hom (X := DiagonalMatrix.trivial q n ℂ)
    (LinearMap.toSpanSingleton ℂ X x)
  have h1 := (LinearMap.congr_fun hf (1 : ℂ)).trans (one_smul ℂ x)
  exact ⟨f, h1, fun g hg => FDComod.hom_ext (LinearMap.ext_ring (R := ℂ) (hg.trans h1.symm))⟩

/-- Every comodule of a trivial group has a Weyl filtration, by spaces of dimensions `0, 1, …`. -/
theorem hasWeylFiltration_of_subsingleton (X : FDComod ℂ (OqSL ℂ q n).1) : HasWeylFiltration X := by
  let F (k : ℕ) : FDComod ℂ (OqSL ℂ q n).1 := DiagonalMatrix.trivial q n (Fin k → ℂ)
  let e := (Module.finBasis ℂ X).equivFun
  obtain ⟨i, hi⟩ := DiagonalMatrix.exists_hom (X := F (Module.finrank ℂ X)) e.symm.toLinearMap
  obtain ⟨p, hp⟩ := DiagonalMatrix.exists_hom (Y := F (Module.finrank ℂ X)) e.toLinearMap
  refine ⟨Module.finrank ℂ X, fun k => F k, inferInstanceAs (Subsingleton (Fin 0 → ℂ)),
    ⟨⟨i, p, FDComod.hom_ext ?_, FDComod.hom_ext ?_⟩⟩, fun k => ?_⟩
  · rw [FDComod.toLinearMap_comp, hi, hp]
    exact e.comp_symm
  · rw [FDComod.toLinearMap_comp, hi, hp]
    exact e.symm_comp
  · obtain ⟨f, hf⟩ := DiagonalMatrix.exists_hom (X := F k) (Y := F (k + 1))
      (LinearMap.pi (Fin.cons 0 LinearMap.proj))
    obtain ⟨g, hg⟩ := DiagonalMatrix.exists_hom (X := F (k + 1))
      (Y := DiagonalMatrix.trivial q n ℂ) (LinearMap.proj 0)
    refine ⟨_, f, g, isWeylComodule_trivial, ?_, ?_, ?_⟩
    · rw [hf]
      exact fun v w h => funext fun j => congrFun h j.succ
    · rw [hf, hg]
      refine fun v => ⟨fun h => ⟨Fin.tail v, funext fun j => ?_⟩, ?_⟩
      · cases j using Fin.cases with
        | zero => exact h.symm
        | succ j => rfl
      · rintro ⟨w, rfl⟩
        rfl
    · rw [hg]
      exact fun c => ⟨fun _ => c, rfl⟩

/-- Every comodule of `O_q(SL_0)` and of `O_q(SL_1)` is a tilting comodule. -/
theorem isTiltingComodule_of_subsingleton (X : FDComod ℂ (OqSL ℂ q n).1) : IsTiltingComodule X := by
  obtain ⟨D⟩ := FDComod.nonempty_hasRightDual X
  exact ⟨hasWeylFiltration_of_subsingleton X, D.rightDual, ⟨D.exact⟩,
    hasWeylFiltration_of_subsingleton _⟩

end VerlindeSL
