/-
Summability of the inverse powers of the dimensions of the irreducible representations.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.DimensionBound
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# The dimensions of the irreducible representations of a semisimple Lie algebra

An irreducible matrix representation of a complex semisimple Lie algebra is determined up to
equivalence by the values `n α` of its highest weight at the simple coroots, and its dimension is
at least `∏ (n α + 1)`.  So the inverse squares of the dimensions of pairwise inequivalent
irreducible representations are summable.

## Main results

* `LieAlgebra.IsKilling.exists_highest_linearEquiv`: the values at the simple coroots determine
  the representation and bound its dimension.
* `LieAlgebra.IsKilling.summable_inv_pow_dim`: summability.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

/-- The sum over `f : ι → ℕ` of the products of the `(f a + 1) ^ (-s)` is finite for `2 ≤ s`. -/
theorem summable_inv_pow_prod_succ (ι : Type*) [Fintype ι] {s : ℕ} (hs : 2 ≤ s) :
    Summable fun f : ι → ℕ => (((∏ a, (f a + 1) : ℕ) : ℝ) ^ s)⁻¹ := by
  classical
  have h1 : Summable fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ :=
    (Real.summable_nat_pow_inv.2 (by omega)).comp_injective Nat.succ_injective
  refine summable_of_sum_le (c := ∏ _a : ι, ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ s)⁻¹)
    (fun f => by positivity) fun F => ?_
  have hterm : ∀ f : ι → ℕ, (((∏ a, (f a + 1) : ℕ) : ℝ) ^ s)⁻¹ =
      ∏ a, (((f a + 1 : ℕ) : ℝ) ^ s)⁻¹ := fun f => by
    rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  calc ∑ f ∈ F, (((∏ a, (f a + 1) : ℕ) : ℝ) ^ s)⁻¹
      ≤ ∑ f ∈ Fintype.piFinset fun a => F.image fun f => f a,
          ∏ a, (((f a + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
        simp_rw [hterm]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun f hf => Fintype.mem_piFinset.2 fun a => Finset.mem_image_of_mem _ hf)
          fun f _ _ => Finset.prod_nonneg fun a _ => by positivity
    _ = ∏ a, ∑ m ∈ F.image (fun f => f a), (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ :=
        (Finset.prod_univ_sum (fun a => F.image fun f => f a)
          fun _ m => (((m + 1 : ℕ) : ℝ) ^ s)⁻¹).symm
    _ ≤ _ := Finset.prod_le_prod (fun a _ => Finset.sum_nonneg fun m _ => by positivity)
        fun a _ => h1.sum_le_tsum _ fun m _ => by positivity

namespace LieAlgebra.IsKilling

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]

/-- An irreducible matrix representation on `ℂ ^ k` has natural numbers `n` at the simple roots,
the values of its highest weight at their coroots, with `∏ (n + 1) ≤ k`, and is equivalent to the
simple module of that highest weight. -/
theorem exists_highest_linearEquiv {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) {k : ℕ} (hk : 0 < k) (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤) :
    ∃ n : b.support → ℕ, ∏ α, (n α + 1) ≤ k ∧
      ∀ μ : Dual ℂ H, (∀ α : b.support, μ (coroot (α : H.root).1) = n α) →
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
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have := isSimpleModule_of_forall_stable hact hirr
  obtain ⟨g, μ₀, hg, hn, hh⟩ := exists_highest_of_finiteDimensional (V := Fin k → ℂ) b
  choose n hn' using fun α : b.support =>
    exists_nat_apply_coroot hg hn hh (RootPairing.Base.isPos_of_mem_support α.2)
  refine ⟨n, by simpa using prod_succ_le_finrank hg hn hh n hn', fun μ hμ => ?_⟩
  obtain rfl : μ = μ₀ := by
    refine b.toCoweightBasis.ext fun α => ?_
    rw [RootPairing.Base.toCoweightBasis_apply, rootSystem_coroot_apply, hμ, hn']
  obtain ⟨e⟩ := nonempty_linearEquiv_of_highest H b hg hn hh
  exact ⟨e.restrictScalars ℂ, fun x m => by
    rw [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply, map_smul, hact]⟩

/-- **Summability.** The inverse `s`-th powers, `2 ≤ s`, of the dimensions of pairwise
inequivalent irreducible representations of a complex semisimple Lie algebra are summable. -/
theorem summable_inv_pow_dim {J : Type*} (k : J → ℕ) (hk : ∀ j, 0 < k j)
    (ρ : ∀ j, L →ₗ[ℂ] Matrix (Fin (k j)) (Fin (k j)) ℂ)
    (hρ : ∀ j x y, ρ j ⁅x, y⁆ = ρ j x * ρ j y - ρ j y * ρ j x)
    (hirr : ∀ j, ∀ W : Submodule ℂ (Fin (k j) → ℂ),
      (∀ x, ∀ w ∈ W, (ρ j x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hne : ∀ i j, ∀ P : (Fin (k i) → ℂ) ≃ₗ[ℂ] (Fin (k j) → ℂ),
      (∀ x w, P ((ρ i x).mulVec w) = (ρ j x).mulVec (P w)) → i = j)
    {s : ℕ} (hs : 2 ≤ s) : Summable fun j => ((k j : ℝ) ^ s)⁻¹ := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ L
  let H : LieSubalgebra ℂ L := LieSubalgebra.engel ℂ x
  have : H.IsCartanSubalgebra := hx
  obtain ⟨b⟩ := RootPairing.nonempty_base (P := rootSystem H)
  choose n hn he using fun j => exists_highest_linearEquiv b (hk j) (ρ j) (hρ j) (hirr j)
  have hinj : Function.Injective n := fun i j hij => by
    let μ : Dual ℂ H := b.toCoweightBasis.constr ℂ fun α => (n i α : ℂ)
    have hμ : ∀ α : b.support, μ (coroot (α : H.root).1) = n i α := fun α => by
      rw [← rootSystem_coroot_apply, ← RootPairing.Base.toCoweightBasis_apply b α,
        Basis.constr_basis]
    obtain ⟨e, he₁⟩ := he i μ hμ
    obtain ⟨e', he₂⟩ := he j μ fun α => by rw [← hij]; exact hμ α
    refine hne i j (e.symm.trans e') fun x w => ?_
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      show e.symm ((ρ i x).mulVec w) = ι ℂ x • e.symm w from
        e.injective (by rw [he₁, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]),
      he₂]
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_inv_pow_prod_succ b.support hs).comp_injective hinj)
  simp only [Function.comp_apply]
  gcongr
  exact_mod_cast hn j

end LieAlgebra.IsKilling

end
