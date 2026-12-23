/-
Graded commutativity of the cup product of cocycles of two pairs.
-/
import Canon.Lemmas.RelativeCohomology.CupComm

/-!
# Graded commutativity with two supports

For cocycles `φ` and `ψ` of degrees `p` and `q` which vanish on the simplices in `S` and in `T`, the
cochain `φ ⌣ ψ - (-1) ^ (p q) • ψ ⌣ φ` is the coboundary of a cochain which vanishes on the
simplices in `S` and on those in `T`.

## Main results

* `AlgebraicTopology.cochainCupAux_sub_mem_map_inf`: graded commutativity for two subsets.
* `AlgebraicTopology.cochainCupAux_sub_mem_relativeCoboundaries_right`: one of them empty.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {S T : Set X}
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v} [AddCommGroup B] [Module R B]
  {C : Type v} [AddCommGroup C] [Module R C]

/-- **The cup product of cocycles vanishing on `S` and on `T` is commutative up to sign and the
coboundary of a cochain vanishing on both.** -/
theorem cochainCupAux_sub_mem_map_inf (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCocycles R X A S p) (hψ : ψ ∈ relativeCocycles R X B T q) :
    cochainCupAux m p q (p + q) φ ψ - (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ φ ∈
      (relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1)).map
        (singularCoboundaryTo R X C (p + q)) := by
  -- the product and its reversal
  have h1 : reversal (p + q) (cochainCupAux m p q (p + q) φ ψ) - cochainCupAux m p q (p + q) φ ψ ∈
      (relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1)).map
        (singularCoboundaryTo R X C (p + q)) := by
    have hd := cochainCup_mem_singularCocycles m hφ.2 hψ.2
    have hi := cochainCup_mem_relativeCochains_inf m hφ.1 hψ.1
    change cochainCupAux m p q (p + q) φ ψ ∈ _ at hd hi
    generalize cochainCupAux m p q (p + q) φ ψ = χ at hd hi ⊢
    generalize p + q = N at χ hd hi ⊢
    cases N with
    | zero =>
      rw [reversal_zero, sub_self]
      exact Submodule.zero_mem _
    | succ n =>
      refine ⟨reversalHomotopy n χ, ⟨reversalHomotopy_mem_relativeCochains hi.1,
        reversalHomotopy_mem_relativeCochains hi.2⟩, ?_⟩
      rw [reversal_sub_eq R, show singularCoboundary R X C (n + 1) χ = 0 from hd,
        reversalHomotopy_zero, add_zero]
      rfl
  rw [reversal_cochainCupAux] at h1
  have h2 : ∀ N, N = q + p → cochainCupAux m.flip q p N (reversal q ψ) (reversal p φ - φ) +
      cochainCupAux m.flip q p N (reversal q ψ - ψ) φ ∈
        (relativeCochains R X C S (N - 1) ⊓ relativeCochains R X C T (N - 1)).map
          (singularCoboundaryTo R X C N) := by
    rintro _ rfl
    obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_right m.flip
      (reversal_mem_relativeCocycles hψ) (reversal_sub_mem_relativeCoboundaries hφ)
    obtain ⟨θ', hθ', e'⟩ := exists_coboundaryTo_eq_cochainCup_left m.flip
      (reversal_sub_mem_relativeCoboundaries hψ) hφ
    have e₁ : singularCoboundaryTo R X C (q + p) θ =
        cochainCup m.flip q p (reversal q ψ) (reversal p φ - φ) := by
      refine Eq.trans ?_ e
      clear e hθ
      revert θ
      generalize q + p = N
      intro θ
      cases N <;> rfl
    have e₂ : singularCoboundaryTo R X C (q + p) θ' =
        cochainCup m.flip q p (reversal q ψ - ψ) φ := by
      refine Eq.trans ?_ e'
      clear e' hθ'
      revert θ'
      generalize q + p = N
      intro θ'
      cases N <;> rfl
    exact ⟨θ + θ', Submodule.add_mem _ hθ.symm hθ'.symm, by rw [map_add, e₁, e₂]; rfl⟩
  convert Submodule.sub_mem _
    (Submodule.smul_of_tower_mem _ ((-1 : ℤ) ^ (p * q)) (h2 _ (Nat.add_comm p q))) h1 using 1
  rw [map_sub, map_sub, LinearMap.sub_apply, smul_add, smul_sub, smul_sub]
  abel

/-- **The cup product of a cocycle and a relative cocycle is commutative up to sign and a relative
coboundary.** -/
theorem cochainCupAux_sub_mem_relativeCoboundaries_right (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : singularCoboundary R X A p φ = 0) (hψ : ψ ∈ relativeCocycles R X B T q) :
    cochainCupAux m p q (p + q) φ ψ - (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ φ ∈
      relativeCoboundaries R X C T (p + q) := by
  have hφ' : φ ∈ relativeCocycles R X A (∅ : Set X) p :=
    ⟨mem_relativeCochains_iff_forall.2 fun _ hσ => (hσ (Classical.arbitrary _)).elim, hφ⟩
  obtain ⟨θ, hθ, h⟩ := cochainCupAux_sub_mem_map_inf m hφ' hψ
  exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩

end AlgebraicTopology
