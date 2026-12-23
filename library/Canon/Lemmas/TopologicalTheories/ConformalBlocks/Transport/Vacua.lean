/-
Parallel vacua along families of pointed curves with moving spaces of functions.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Finite
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Coinvariants
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionOperator

/-!
# Vacua of moving pointed curves

When the functions regular off the points move in families, with finitely many polar parts left
over, and a family of series carries these families to functions as a motion does, the vacua have
the same dimension along an analytic line of parameters, and a vacuum at one time extends to one
and only one parallel family of vacua.

## Main definitions

* `FarTopology.ConformalBlocks.HasFunctionFamilies`: spaces of functions which move in families.
* `FarTopology.ConformalBlocks.IsMotionSeries`: series which carry families to functions.

## Main results

* `FarTopology.ConformalBlocks.exists_isReduction_slRelations`.
* `FarTopology.ConformalBlocks.finrank_vacua_eq`: constant dimension.
* `FarTopology.ConformalBlocks.exists_parallel_vacua`: existence of parallel vacua.
* `FarTopology.ConformalBlocks.parallel_vacua_unique`: uniqueness of parallel vacua.
-/

noncomputable section

open Function BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear
open LieAlgebra.AffineLaurent QuantumGroup Submodule
open scoped TensorProduct ContDiff

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}
  {ι : Type*} [DecidableEq ι] {X : P → Submodule ℂ (ι → LaurentSeries ℂ)}

/-- On `J` the tuples in `X t` are the values of families of them, and every monomial is such a
family up to finitely many fixed polar parts and power series. -/
structure HasFunctionFamilies (n : WithTop ℕ∞) (J : Set P)
    (X : P → Submodule ℂ (ι → LaurentSeries ℂ)) : Prop where
  exists_eq : ∀ t ∈ J, ∀ f ∈ X t, ∃ φ ∈ functionFamilies n J X, φ t = f
  exists_polar : ∃ (r : ℕ) (E : Fin r → ι → LaurentSeries ℂ),
    (∀ a, E a ∈ InsertionData.monomialTuples ι) ∧ ∀ p : ι × ℕ,
      ∃ φ ∈ functionFamilies n J X, ∃ β : P → Fin r → ℂ, ContDiffOn ℝ n β J ∧
        ∀ t ∈ J, φ t - InsertionData.polarMonomial p - ∑ a, β t a • E a ∈
          InsertionData.powerTuples ι

/-- The series `ℓ` carry families of tuples in `X`, differentiated along `e`, to tuples in `X`, as
the expansions of a motion do. -/
structure IsMotionSeries (n : WithTop ℕ∞) (J : Set P) (e : P)
    (X : P → Submodule ℂ (ι → LaurentSeries ℂ)) (ℓ : P → ι → LaurentSeries ℂ) : Prop where
  isSeriesFamily : ∀ i, IsSeriesFamily n J fun t => ℓ t i
  derivative_mem : ∀ φ ∈ functionFamilies n J X, ∀ φ' : P → ι → LaurentSeries ℂ,
    (∀ i k, ∀ t ∈ J, HasLineDerivAt ℝ (fun s => (φ s i).coeff k) ((φ' t i).coeff k) t e) →
      ∀ t ∈ J,
        (fun i => φ' t i + ℓ t i * (HahnSeries.single (-1) 1 * LaurentSeries.eulerDerivation ℂ (φ t i))) ∈ X t

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} [Fintype ι]

/-- **A reduction of the moving coinvariants of integrable modules of `sl(N)`.** -/
theorem exists_isReduction_slRelations
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (hX : HasFunctionFamilies n J X) :
    ∃ (r : ℕ) (U : Fin r → ⨂[ℂ] i, slModule hN (lab i))
      (π : P → (⨂[ℂ] i, slModule hN (lab i)) →ₗ[ℂ] Fin r → ℂ),
      IsReduction n J (relationFamilies (fun i => slRep hN (lab i)) n J X) U π := by
  obtain ⟨n', rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hV : ∀ i, ∃ V : Submodule ℂ (slModule hN (lab i)), V.FG ∧ slHighestVector hN (lab i) ∈ V ∧
      ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x, ∀ u ∈ V,
        (slRep hN (lab i)).toLieHom (AffineLaurent.loop (slTraceForm_lieInvariant _)
          (slTraceForm_isSymm _) (c ⊗ₜ x)) u ∈ V := fun i => by
    obtain ⟨-, -, hpos, hup, hH, -⟩ := isIntegrableHighestWeight_slRep hN (lab i)
    exact exists_fg_stable_sl _ (fun f x hf => hpos f hf x) (fun a b _ h => hup a b h)
      (fun a => ⟨_, hH a⟩) (slRep_rootLoop_pow_apply_eq_zero hN _)
  choose V hfg hvV hstab using hV
  obtain ⟨r, E, hE, hfam⟩ := hX.exists_polar
  exact exists_isReduction_relationFamilies (fun i => isSmoothModule_slRep hN (lab i)) hfg hstab
    (fun i S hVS hS => eq_top_of_op_mem _ (slRep_eq_top_of_mem hN _) S
      (hVS (hvV i)) hS)
    span_single_union_mixedMatrix_eq_top (fun i x hx k u => by
      rcases hx with ⟨a, c, h, rfl⟩ | ⟨a, c, h, rfl⟩
      · exact slRep_rootLoop_pow_apply_eq_zero hN _ a c h _ u
      · exact exists_pow_mixedMatrix_apply_eq_zero (slRep hN (lab i))
          (fun A B => rfl) (slRep_rootLoop_pow_apply_eq_zero hN _) a c h _ u) hE hfam

section Curve

variable {S : MarkedSurface} {m : ℕ} [DecidableEq (PointIndex S m)] {l : S.points → Weight N K}

/-- The vacua kill the relations of the expansions of the functions regular off the points. -/
theorem vacua_eq_dualAnnihilator (c : PointedCurve S m) :
    vacua hN c l = (tupleRelations (fun i => slRep hN (pointWeight hN l i))
      c.insertion.expansions).dualAnnihilator := by
  rw [← conformalRelations_eq_tupleRelations, vacua]
  congr!

/-- The dimension of the vacua is that of the coinvariants. -/
theorem finrank_vacua_eq_quotient (c : PointedCurve S m) :
    Module.finrank ℂ (vacua hN c l) = Module.finrank ℂ (StateSpace hN l m ⧸
      tupleRelations (fun i => slRep hN (pointWeight hN l i)) c.insertion.expansions) := by
  rw [vacua_eq_dualAnnihilator,
    ← (Submodule.dualQuotEquivDualAnnihilator _).finrank_eq, Subspace.dual_finrank_eq]

/-- **The families of relations of a moving curve are stable** for the connection operators of a
motion series. -/
theorem isStableAlong_slRelations (hJ : IsOpen J) (hn : n + 1 ≤ n) {e : P}
    {Y : P → Submodule ℂ (PointIndex S m → LaurentSeries ℂ)}
    {ℓ σ : P → PointIndex S m → LaurentSeries ℂ} (hℓ : IsMotionSeries n J e Y ℓ)
    (hσ : ∀ i, IsSeriesFamily n J fun t => σ t i) :
    IsStableAlong n J e (fun t => connectionOperator hN l (ℓ t) (σ t))
      (relationFamilies (fun i => slRep hN (pointWeight hN l i)) n J Y) := by
  refine isStableAlong_relationFamilies (fun i => isSmoothModule_slRep hN _) hJ hn
    (connectionOperator_mem_finiteFamilies hℓ.isSeriesFamily hσ)
    (D := fun t i => ℓ t i * HahnSeries.single (-1) 1)
    (fun i => (hℓ.isSeriesFamily i).mul (IsSeriesFamily.const _)) (fun t f x => ?_)
    fun φ hφ φ' hd t ht => ?_
  · simp only [mul_assoc]
    exact connectionOperator_tupleAction_sub (ℓ t) (σ t) f x
  · simpa only [mul_assoc] using hℓ.derivative_mem φ hφ φ' hd t ht

/-- **The vacua have constant dimension** along an analytic line of curves. -/
theorem finrank_vacua_eq {c : ℝ → PointedCurve S m} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I)
    (hX : HasFunctionFamilies ω I fun t => (c t).insertion.expansions)
    {ℓ : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hℓ : IsMotionSeries ω I 1 (fun t => (c t).insertion.expansions) ℓ) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) :
    Module.finrank ℂ (vacua hN (c s) l) = Module.finrank ℂ (vacua hN (c t) l) := by
  obtain ⟨r, U, π, h⟩ := exists_isReduction_slRelations (hN := hN) (pointWeight hN l) hX
  simp only [finrank_vacua_eq_quotient]
  exact h.finrank_quotient_eq (isRelationFamilies_relationFamilies
    (fun i => isSmoothModule_slRep hN _) hX.exists_eq)
    (isStableAlong_slRelations hI (by simp) hℓ (σ := 0) fun _ => IsSeriesFamily.const 0) hI hIc hs ht

/-- **Parallel vacua exist** where the dimension of the vacua is constant. -/
theorem exists_parallel_vacua {c : ℝ → PointedCurve S m} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hn : n + 1 ≤ n)
    (hX : HasFunctionFamilies n I fun t => (c t).insertion.expansions)
    {ℓ σ : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hℓ : IsMotionSeries n I 1 (fun t => (c t).insertion.expansions) ℓ)
    (hσ : ∀ i, IsSeriesFamily n I fun t => σ t i)
    (hdim : ∀ s ∈ I, ∀ t ∈ I,
      Module.finrank ℂ (vacua hN (c s) l) = Module.finrank ℂ (vacua hN (c t) l))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {Φ₀ : Module.Dual ℂ (StateSpace hN l m)}
    (hΦ₀ : Φ₀ ∈ vacua hN (c t₀) l) :
    ∃ Φ : ℝ → Module.Dual ℂ (StateSpace hN l m), Φ t₀ = Φ₀ ∧ (∀ t ∈ I, Φ t ∈ vacua hN (c t) l) ∧
      ∀ t ∈ I, ∀ u, HasDerivAt (fun s => Φ s u)
        (Φ t (connectionOperator hN l (ℓ t) (σ t) u)) t := by
  obtain ⟨r, U, π, h⟩ := exists_isReduction_slRelations (hN := hN) (pointWeight hN l) hX
  simp only [vacua_eq_dualAnnihilator] at hΦ₀ ⊢
  exact h.exists_parallel (isRelationFamilies_relationFamilies
    (fun i => isSmoothModule_slRep hN _) hX.exists_eq) (isStableAlong_slRelations hI hn hℓ hσ)
    hI hIc hn (fun s hs t ht => by
      rw [← finrank_vacua_eq_quotient, ← finrank_vacua_eq_quotient]; exact hdim s hs t ht) ht₀ hΦ₀

/-- **Parallel vacua are unique**, on every interval inside the set of parameters. -/
theorem parallel_vacua_unique {c : ℝ → PointedCurve S m} {I I' : Set ℝ} (hI : IsOpen I)
    (hn : n + 1 ≤ n)
    (hX : HasFunctionFamilies n I fun t => (c t).insertion.expansions)
    {ℓ σ : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hℓ : IsMotionSeries n I 1 (fun t => (c t).insertion.expansions) ℓ)
    (hσ : ∀ i, IsSeriesFamily n I fun t => σ t i) (hI' : IsOpen I') (hI'c : IsPreconnected I')
    (hsub : I' ⊆ I) {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace hN l m)}
    (hΦ : ∀ t ∈ I', Φ t ∈ vacua hN (c t) l)
    (hΦd : ∀ t ∈ I', ∀ u, HasDerivAt (fun s => Φ s u)
      (Φ t (connectionOperator hN l (ℓ t) (σ t) u)) t)
    (hΨ : ∀ t ∈ I', Ψ t ∈ vacua hN (c t) l)
    (hΨd : ∀ t ∈ I', ∀ u, HasDerivAt (fun s => Ψ s u)
      (Ψ t (connectionOperator hN l (ℓ t) (σ t) u)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I') (h₀ : Φ t₀ = Ψ t₀) : ∀ t ∈ I', Φ t = Ψ t := by
  obtain ⟨r, U, π, h⟩ := exists_isReduction_slRelations (hN := hN) (pointWeight hN l) hX
  simp only [vacua_eq_dualAnnihilator] at hΦ hΨ
  exact h.parallel_unique (isRelationFamilies_relationFamilies
    (fun i => isSmoothModule_slRep hN _) hX.exists_eq) (isStableAlong_slRelations hI hn hℓ hσ)
    hI' hI'c hsub hΦ hΦd hΨ hΨd ht₀ h₀

end Curve

end FarTopology.ConformalBlocks

end
