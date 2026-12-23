import Canon.NumberTheory.GaloisCohomology.Selmer
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace NT.Witnesses.NumberTheory.GaloisCohomology.Selmer

open ContinuousCohomology IntermediateField

/-- The `G_ℚ`-module `μ₃(ℚ̄)`. -/
abbrev muThree : Rep.{0} ℤ Gal(AlgebraicClosure ℚ/ℚ) :=
  Rep.rootsOfUnity ℚ (AlgebraicClosure ℚ) 3

/-- The discrete topology on `μ₃(ℚ̄)`. -/
instance muThree.instTopologicalSpace : TopologicalSpace muThree := ⊥

instance muThree.instDiscreteTopology : DiscreteTopology muThree := ⟨rfl⟩

instance muThree.instIsTopologicalAddGroup : IsTopologicalAddGroup muThree where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

instance muThree.instContinuousConstSMul : ContinuousConstSMul ℤ muThree :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- `σ ↦ σ x` is locally constant on `Gal(ℚ̄/ℚ)`: its fibres are open. -/
theorem isOpen_setOf_apply_eq (x y : AlgebraicClosure ℚ) :
    IsOpen {σ : Gal(AlgebraicClosure ℚ/ℚ) | σ x = y} := by
  have : FiniteDimensional ℚ ℚ⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hU := IntermediateField.fixingSubgroup_isOpen ℚ⟮x⟯
  rw [isOpen_iff_mem_nhds]
  intro g hg
  filter_upwards [(hU.leftCoset g).mem_nhds ((mem_leftCoset_iff g).2 (by simp))] with h hh
  rw [mem_leftCoset_iff] at hh
  have hfix : (g⁻¹ * h) x = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (mem_adjoin_simple_self ℚ _)
  show h x = y
  calc h x = g ((g⁻¹ * h) x) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
    _ = y := by rw [hfix]; exact hg

/-- The element of `ℚ̄` underlying `ζ ∈ μ₃(ℚ̄)`. -/
def muThree.val (ζ : muThree) : AlgebraicClosure ℚ :=
  (Additive.toMul (α := rootsOfUnity 3 (AlgebraicClosure ℚ)) ζ).1.val

theorem muThree.val_injective : Function.Injective muThree.val := fun a b h =>
  Additive.toMul.injective (Subtype.ext (Units.ext (by exact h)))

theorem muThree.val_ρ (σ : Gal(AlgebraicClosure ℚ/ℚ)) (ζ : muThree) :
    muThree.val (muThree.ρ σ ζ) = σ (muThree.val ζ) := by
  rfl

/-- The action of `G_ℚ` on the discrete module `μ₃(ℚ̄)` is continuous. -/
theorem continuous_muThree :
    Continuous fun x : Gal(AlgebraicClosure ℚ/ℚ) × muThree => muThree.ρ x.1 x.2 := by
  rw [continuous_prod_of_discrete_right]
  intro ζ
  rw [continuous_discrete_rng]
  intro ζ'
  convert isOpen_setOf_apply_eq (muThree.val ζ) (muThree.val ζ') using 1
  ext σ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← muThree.val_ρ]
  exact muThree.val_injective.eq_iff.symm

/-- A place of `ℚ̄` above each prime `p`: an embedding `ℚ̄ → ℚ̄_p` (`IsAlgClosed.lift`). -/
def placeAt (p : ℕ) [Fact p.Prime] : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p :=
  IsAlgClosed.lift

/-- The archimedean place of `ℚ̄`: an embedding `ℚ̄ → ℂ` (`IsAlgClosed.lift`). -/
def placeInfinity : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

/-- The collection of local conditions for the `G_ℚ`-module `μ₃(ℚ̄)` relaxed at `3`:
`L_3 = H¹(G_3, μ₃)`, `L_p = H¹(G_p/I_p, μ₃^{I_p})` (the unramified condition) for every prime
`p ≠ 3`, and `L_∞ = H¹(G_∞, μ₃)`; it differs from the unramified collection only at `3`.
Its Selmer group is the classes of `H¹(G_ℚ, μ₃) = ℚ^×/ℚ^{×3}` unramified outside `3`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, p. 60
(`M = μ_n`, the module of the same page).
Catalogue: nt-def-local-conditions-selmer-group-datum. -/
def relaxedAtThree : Rat.LocalConditions muThree continuous_muThree placeAt placeInfinity where
  atPrime p _ :=
    if p = 3 then ⊤ else Rat.unramifiedCondition muThree continuous_muThree p (placeAt p)
  atInfinity := ⊤
  finite_ne_unramified := (Set.finite_singleton 3).subset fun p ⟨_, hp⟩ => by
    by_contra h
    exact hp (if_neg h)

/-- The collection `relaxedAtThree` imposes no condition at `3`. -/
theorem relaxedAtThree_atPrime_three [Fact (Nat.Prime 3)] : relaxedAtThree.atPrime 3 = ⊤ := by
  simp [relaxedAtThree]

/-- Away from `3`, `relaxedAtThree` is the unramified condition. -/
theorem relaxedAtThree_atPrime_of_ne (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) :
    relaxedAtThree.atPrime p =
      Rat.unramifiedCondition muThree continuous_muThree p (placeAt p) := by
  simp [relaxedAtThree, hp]

end NT.Witnesses.NumberTheory.GaloisCohomology.Selmer
