/-
Irreducible matrix representations with highest weight vectors are determined by their weights.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Expansion
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm

/-!
# Intertwiners of irreducible highest weight representations

An irreducible matrix representation of a semisimple Lie algebra with a highest weight vector has
only one dominant highest weight, and two of them with the same highest weight are intertwined by
a linear isomorphism.

## Main results

* `LowDimensionalTopology.Witten.highest_weight_eq`
* `LowDimensionalTopology.Witten.exists_intertwiner_of_highest`
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra LieAlgebra LieAlgebra.IsKilling

namespace LowDimensionalTopology.Witten

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base}

/-- An irreducible matrix representation with a highest weight vector of weight `μ` is the simple
module of that highest weight. -/
theorem exists_linearEquiv_of_highest {μ : Dual ℂ H} {k : ℕ}
    {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ} (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : Fin k → ℂ} (hv : v ≠ 0)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0)
    (hwt : ∀ h : H, (ρ (h : L)).mulVec v = μ h • v) :
    ∃ e : ShiftedSimpleModule H b (μ + halfSumPos H b) ≃ₗ[ℂ] (Fin k → ℂ),
      ∀ x m, e (ι ℂ x • m) = (ρ x).mulVec (e m) := by
  let φ : L →ₗ⁅ℂ⁆ Module.End ℂ (Fin k → ℂ) :=
    { Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ ρ with
      map_lie' := fun {x y} => by
        change Matrix.toLinAlgEquiv' (ρ ⁅x, y⁆) = _
        rw [hρ, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
        rfl }
  let _ : Module (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ φ).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ φ) c u) w⟩
  have hact : ∀ (x : L) (w : Fin k → ℂ), ι ℂ x • w = (ρ x).mulVec w := fun x w =>
    LinearMap.congr_fun (lift_ι_apply ℂ φ x) w
  have : Nontrivial (Fin k → ℂ) := ⟨⟨v, 0, hv⟩⟩
  have := isSimpleModule_of_forall_stable hact hirr
  obtain ⟨e⟩ := nonempty_linearEquiv_of_highest H b hv
    (fun α hα x hx => (hact x v).trans (hpos α hα x hx)) fun h => (hact _ v).trans (hwt h)
  exact ⟨e.restrictScalars ℂ, fun x m => by
    rw [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply, map_smul, hact]⟩

/-- Two irreducible matrix representations with highest weight vectors of the same weight are
intertwined by a linear isomorphism. -/
theorem exists_intertwiner_of_highest {μ : Dual ℂ H} {k k' : ℕ}
    {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ} (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : Fin k → ℂ} (hv : v ≠ 0)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0)
    (hwt : ∀ h : H, (ρ (h : L)).mulVec v = μ h • v)
    {ρ' : L →ₗ[ℂ] Matrix (Fin k') (Fin k') ℂ}
    {e : ShiftedSimpleModule H b (μ + halfSumPos H b) ≃ₗ[ℂ] (Fin k' → ℂ)}
    (he : ∀ x m, e (ι ℂ x • m) = (ρ' x).mulVec (e m)) :
    ∃ M : Matrix (Fin k) (Fin k') ℂ, (∀ x, ρ x * M = M * ρ' x) ∧ Function.Bijective M.mulVec := by
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_of_highest hρ hirr hv hpos hwt
  refine ⟨LinearMap.toMatrix' (e.symm.trans e₀).toLinearMap, fun x => ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply, Matrix.toLin'_apply]
    rw [← he₀]
    congr 1
    exact e.injective (by rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  · convert (e.symm.trans e₀).bijective using 1
    exact funext fun w => LinearMap.toMatrix'_mulVec _ w

/-- An irreducible matrix representation has at most one dominant highest weight. -/
theorem highest_weight_eq {μ μ' : Dual ℂ H} (hμ : IsDominantWeight H b μ)
    (hμ' : IsDominantWeight H b μ') {k : ℕ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v v' : Fin k → ℂ} (hv : v ≠ 0)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0)
    (hwt : ∀ h : H, (ρ (h : L)).mulVec v = μ h • v) (hv' : v' ≠ 0)
    (hpos' : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v' = 0)
    (hwt' : ∀ h : H, (ρ (h : L)).mulVec v' = μ' h • v') : μ = μ' := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_highest hρ hirr hv hpos hwt
  obtain ⟨e', he'⟩ := exists_linearEquiv_of_highest hρ hirr hv' hpos' hwt'
  let T := e.trans e'.symm
  have hι : ∀ (x : L) m, T (ι ℂ x • m) = ι ℂ x • T m := fun x m =>
    e'.injective (by
      rw [he', LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, he])
  have hlin : ∀ (u : UniversalEnvelopingAlgebra ℂ L) m, T (u • m) = u • T m := by
    intro u
    induction u using UniversalEnvelopingAlgebra.induction_left with
    | one => intro m; rw [one_smul, one_smul]
    | smul r a ha => intro m; rw [smul_assoc, smul_assoc, map_smul, ha]
    | add a c ha hc => intro m; rw [add_smul, add_smul, map_add, ha, hc]
    | ι_mul x a ha => intro m; rw [mul_smul, mul_smul, hι, ha]
  have hch : highestWeightCharacter H b μ = highestWeightCharacter H b μ' :=
    formalCharacter_eq_of_linearEquiv { T with map_smul' := hlin }
  have h := eq_of_sum_smul_highestWeightCharacter_eq (H := H) (b := b)
    (c := Finsupp.single μ 1) (c' := Finsupp.single μ' 1)
    (fun ν hν => by rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hν)])
    (fun ν hν => by rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hν)])
    (by simp [hch])
  exact Finsupp.single_left_injective one_ne_zero h

end LowDimensionalTopology.Witten

end
