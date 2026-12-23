import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.LayerFunctionals
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Extend
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.LayerFaithful
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.VacuumPresheaf

/-!
# Tests of the top layer exist

Let `c i` be the value of the coroot of `i` on `λ`. Take high powers of `X` and of `X - 1` whose
degrees differ by `c i`. After the lattice is extended, two weights have these degrees as values of
the coroots, up to sign, and differ by `λ`. The tensor product of the two lowest representations
carries the vacuum presheaf at `λ`: lower sequences kill its layers, closed diagrams act on it by
scalars, and the functionals on the layers see the top layer.

## Main statements

* `Canon.CategorifiedQuantumGroup.hasTopTests`: every colour and degree has a test.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon

universe u v

open SignedIndex Polynomial KLR KLR.SizeAlgebra KLR.Cyclotomic TwoKacMoody TwoKacMoody.Action
  CategorifiedQuantumGroup

open scoped Classical

variable {I : Type u} {k : Type v} [Field k] {D : CartanDatum I}

namespace CategorifiedQuantumGroup

variable {X₀ : Type*} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]

/-- Every colour and degree has a test of the top layer. -/
theorem hasTopTests [Finite I] (R : RootDatum D X₀) (P : KLRParameters D k) [P.IsCyclic]
    (lam : X₀) : HasTopTests R P lam := by
  have := Fintype.ofFinite I
  intro ν ν' d
  obtain ⟨N, hN⟩ := exists_forall_layer_eq_zero_of_functionals (P := P) ν ν' d
  let n₁ : I → ℕ := fun i => N + (-R.coroot i lam).toNat
  let n₂ : I → ℕ := fun i => N + (R.coroot i lam).toNat
  let a₁ : I → Polynomial k := fun i => Polynomial.X ^ n₁ i
  let a₂ : I → Polynomial k := fun i => (Polynomial.X - 1) ^ n₂ i
  have ha₁ : ∀ i, ∃ n, a₁ i = Polynomial.X ^ n := fun i => ⟨n₁ i, rfl⟩
  have ha₂ : ∀ i, (a₂ i).Monic ∧ (a₂ i).eval 0 ≠ 0 := fun i =>
    ⟨(monic_X_sub_C 1).pow _, by simp [a₂]⟩
  have := moduleFinite_of_X_pow (P := P) ha₁
  have := moduleFinite_of_monic (P := P) ha₂
  let f : I → ℤ := fun i => -(n₂ i : ℤ)
  let R' := R.toGeneralized.extend
  let lam₁ : X₀ × (I →₀ ℤ) × (I → ℤ) := (lam, 0, f)
  let lam₂ : X₀ × (I →₀ ℤ) × (I → ℤ) := (0, 0, f)
  have hlam₁ : ∀ i, R'.coroot i lam₁ = -((a₁ i).natDegree : ℤ) := fun i => by
    rw [R.toGeneralized.extend_coroot_apply, natDegree_X_pow]
    show R.coroot i lam + -((N + (R.coroot i lam).toNat : ℕ) : ℤ) =
      -((N + (-R.coroot i lam).toNat : ℕ) : ℤ)
    omega
  have hlam₂ : ∀ i, R'.coroot i lam₂ = -((a₂ i).natDegree : ℤ) := fun i => by
    rw [R.toGeneralized.extend_coroot_apply, natDegree_pow, ← C_1, natDegree_X_sub_C, mul_one]
    simp [lam₂, f]
  let cr := (Action.interchange (valueAction P a₁) (argumentAction R' P a₂ lam₂)).crossings P.Q
    (isIso_dotSub_lowest R' P a₁ a₂ lam₂ ha₁ ha₂)
  have hS := (lowestTensor_isRepresentation R' P a₁ a₂ lam₂ lam₁ ha₁ ha₂ hlam₁ hlam₂
    (R.toGeneralized.injective_extend_rootSum lam₁)).restrict
  have hPr : ∀ Y, weightModules R' P a₂ lam₂ Y → finiteModules P a₁ (functionals P a₁ Y) :=
    fun Y hY => by
      obtain ⟨y, hy⟩ := hY
      have := hy.finite 0
      exact finiteModules_functionals Y
  have hM : ∃ g, tensorWeight
      (fun M : (finiteModules P a₁).FullSubcategory => HasWeight R' lam₁ M.obj)
      (fun Y : (weightModules R' P a₂ lam₂).FullSubcategory => HasWeight R' lam₂ Y.obj)
      (vacuumPresheaf hPr) (lam, g, 0) := by
    refine ⟨0, ?_⟩
    rw [show ((lam, 0, 0) : X₀ × (I →₀ ℤ) × (I → ℤ)) = lam₁ - lam₂ by simp [lam₁, lam₂]]
    exact tensorWeight_vacuumPresheaf hPr
  have hY : weightModules R' P a₂ lam₂ (blockObj P a₂ ν') := ⟨_, hasWeight_blockObj R' lam₂⟩
  exact exists_isTopTest_of_action (respects_toRouquier R P) hS hM
    (layerFunctor ν ⟨blockObj P a₂ ν', hY⟩)
    (fun z hz => isZero_layerFunctor
      (pairVanishesAt_of_isLower cr (pairVanishesAt_vacuumPresheaf hPr) hz)
      fun ξ hξ => vanishesAt_blockObj hξ)
    (exists_smul_eq_vacuumPresheaf_hom hPr ⟨_, hasWeight_vacuum⟩)
    fun x hx h => hN a₁ a₂ (fun i => pow_dvd_pow _ (Nat.le_add_right _ _))
      (fun i => pow_dvd_pow _ (Nat.le_add_right _ _)) x hx
      (functionals_eq_zero_of_actionEval (sumBlocks cr) hS hPr hM hY h)

end CategorifiedQuantumGroup

end Canon

end
