/-
The cup product of relative cocycles is commutative up to sign and a relative coboundary.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Graded commutativity of the cup product of relative cocycles

For cocycles `φ` and `ψ` of degrees `p` and `q` which vanish on the simplices in a subset `S`,
the cochain `φ ⌣ ψ - (-1) ^ (p q) • ψ ⌣ φ` is the coboundary of a cochain which vanishes on the
simplices in `S`.  The proof is that of the absolute statement: the homotopy between the
reversal of the vertices and the identity reindexes simplices, so keeps simplices in `S`.

## Main statements

* `AlgebraicTopology.reversalHomotopy_mem_relativeCochains`: the homotopy keeps relative cochains.
* `AlgebraicTopology.cochainCupAux_sub_mem_relativeCoboundaries`: graded commutativity.
* `AlgebraicTopology.cochainCup_sub_mem_relativeCoboundaries`: the same in one degree.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace AlgebraicTopology

open SingularSimplex

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {S : Set X}
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v} [AddCommGroup B] [Module R B]
  {C : Type v} [AddCommGroup C] [Module R C]

/-- A reindexed simplex lies in every subset containing the simplex. -/
theorem toMap_pull_mem {m n : ℕ} (f : ℕ → ℕ) {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hs : ∀ t, toMap s t ∈ S) (t : stdSimplex ℝ (Fin (m + 1))) : toMap (pull m f s) t ∈ S := by
  rw [pull, reindex, toMap_ofMap]
  exact hs _

/-- The reversal of a relative cochain is a relative cochain. -/
theorem reversal_mem_relativeCochains {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCochains R X A S n) : reversal n φ ∈ relativeCochains R X A S n := by
  rw [mem_relativeCochains_iff_forall] at hφ ⊢
  intro s hs
  rw [reversal, hφ _ fun t => toMap_pull_mem _ hs t, smul_zero]

/-- The homotopy between the reversal and the identity sends relative cochains to relative
cochains. -/
theorem reversalHomotopy_mem_relativeCochains {n : ℕ} {φ : singularCochain X A (n + 1)}
    (hφ : φ ∈ relativeCochains R X A S (n + 1)) :
    reversalHomotopy n φ ∈ relativeCochains R X A S n := by
  rw [mem_relativeCochains_iff_forall] at hφ ⊢
  intro s hs
  rw [reversalHomotopy]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hφ _ fun t => toMap_pull_mem _ hs t, smul_zero]

/-- A relative cocycle and its reversal differ by a relative coboundary. -/
theorem reversal_sub_mem_relativeCoboundaries {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCocycles R X A S n) :
    reversal n φ - φ ∈ relativeCoboundaries R X A S n := by
  cases n with
  | zero =>
    rw [reversal_zero, sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨reversalHomotopy n φ, reversalHomotopy_mem_relativeCochains hφ.1, ?_⟩
    rw [reversal_sub_eq R, show singularCoboundary R X A (n + 1) φ = 0 from hφ.2,
      reversalHomotopy_zero, add_zero]

/-- The reversal of a relative cocycle is a relative cocycle. -/
theorem reversal_mem_relativeCocycles {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCocycles R X A S n) : reversal n φ ∈ relativeCocycles R X A S n :=
  ⟨reversal_mem_relativeCochains hφ.1, reversal_mem_singularCocycles hφ.2⟩

/-- The product of a relative coboundary and a relative cocycle is a relative coboundary. -/
theorem cochainCupAux_mem_relativeCoboundaries_left (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCoboundaries R X A S p) (hψ : ψ ∈ relativeCocycles R X B S q) (N : ℕ)
    (hN : N = p + q) : cochainCupAux m p q N φ ψ ∈ relativeCoboundaries R X C S N := by
  subst hN
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left m hφ hψ
  rw [mem_relativeCoboundaries_iff]
  exact ⟨θ, hθ.1, h⟩

/-- The product of a relative cocycle and a relative coboundary is a relative coboundary. -/
theorem cochainCupAux_mem_relativeCoboundaries_right (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCocycles R X A S p) (hψ : ψ ∈ relativeCoboundaries R X B S q) (N : ℕ)
    (hN : N = p + q) : cochainCupAux m p q N φ ψ ∈ relativeCoboundaries R X C S N := by
  subst hN
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_right m hφ hψ
  rw [mem_relativeCoboundaries_iff]
  exact ⟨θ, hθ.1, h⟩

/-- **The cup product of relative cocycles is commutative up to sign and a relative
coboundary.**  The second product is taken for the pairing with its arguments swapped. -/
theorem cochainCupAux_sub_mem_relativeCoboundaries (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCocycles R X A S p) (hψ : ψ ∈ relativeCocycles R X B S q) :
    cochainCupAux m p q (p + q) φ ψ - (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ φ ∈
      relativeCoboundaries R X C S (p + q) := by
  have hχ : cochainCupAux m p q (p + q) φ ψ ∈ relativeCocycles R X C S (p + q) :=
    ⟨cochainCup_mem_relativeCochains_left m q hφ.1 ψ,
      cochainCup_mem_singularCocycles m hφ.2 hψ.2⟩
  have h1 := reversal_sub_mem_relativeCoboundaries hχ
  rw [reversal_cochainCupAux] at h1
  have h2 := Submodule.add_mem _
    (cochainCupAux_mem_relativeCoboundaries_right m.flip (reversal_mem_relativeCocycles hψ)
      (reversal_sub_mem_relativeCoboundaries hφ) (p + q) (Nat.add_comm p q))
    (cochainCupAux_mem_relativeCoboundaries_left m.flip
      (reversal_sub_mem_relativeCoboundaries hψ) hφ (p + q) (Nat.add_comm p q))
  convert Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ ((-1 : ℤ) ^ (p * q)) h2) h1
    using 1
  rw [map_sub, map_sub, LinearMap.sub_apply, smul_add, smul_sub, smul_sub]
  abel

/-- **The cup product of two relative cocycles of degree `k` is commutative up to the sign
`(-1) ^ (k k)` and a relative coboundary.** -/
theorem cochainCup_sub_mem_relativeCoboundaries (m : A →ₗ[R] B →ₗ[R] C) {k : ℕ}
    {φ : singularCochain X A k} {ψ : singularCochain X B k}
    (hφ : φ ∈ relativeCocycles R X A S k) (hψ : ψ ∈ relativeCocycles R X B S k) :
    cochainCup m k k φ ψ - (-1 : ℤ) ^ (k * k) • cochainCup m.flip k k ψ φ ∈
      relativeCoboundaries R X C S (k + k) :=
  cochainCupAux_sub_mem_relativeCoboundaries m hφ hψ

end AlgebraicTopology
