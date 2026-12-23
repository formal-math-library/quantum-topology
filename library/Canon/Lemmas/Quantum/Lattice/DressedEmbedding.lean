/-
Embeddings of the finite volumes dressed by unitaries on disjoint blocks.
-/
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Dressed embeddings

Given an index of the sites and for each value `n` a unitary `u n` of a finite volume whose sites
have index `n`, conjugation by the product of all of them makes new embeddings of the finite
volumes into the same algebra, and with them it is again a quasi-local algebra.

## Main definitions

* `Quantum.Lattice.blockProd`: the product of the first unitaries.
* `Quantum.Lattice.dressEmbed`: the new embeddings.

## Main results

* `Quantum.Lattice.isQuasiLocalAlgebra_dressEmbed`
* `Quantum.Lattice.dressEmbed_eq`
-/

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The product of the first `n` unitaries, the last one to the left. -/
def blockProd (u : ℕ → unitary A) : ℕ → unitary A
  | 0 => 1
  | n + 1 => u n * blockProd u n

variable (ι) in
/-- The embedding of `X` conjugated by the unitaries up to the largest index of a site of it. -/
noncomputable def dressEmbed (idx : V → ℕ) (u : ℕ → unitary A) (X : Finset V) :
    VolumeOp d X →⋆ₐ[ℂ] A :=
  (Unitary.conjStarAlgAut ℂ A (blockProd u (X.sup idx + 1))).toStarAlgHom.comp (ι X)

variable (hι : IsQuasiLocalAlgebra d ι) {idx : V → ℕ} {u : ℕ → unitary A} {B : ℕ → Finset V}
  (hB : ∀ n, ∀ s ∈ B n, idx s = n) (hu : ∀ n, (u n : A) ∈ localRange ι (B n))

include hι hB hu in
/-- A unitary of a higher index commutes with the observables of a volume. -/
theorem commute_blockUnitary {X : Finset V} {n : ℕ} (hn : ∀ s ∈ X, idx s ≠ n)
    (a : VolumeOp d X) : Commute (u n : A) (ι X a) := by
  obtain ⟨b, hb⟩ := hu n
  change ι _ b = _ at hb
  rw [← hb]
  exact hι.commute_apply (Finset.disjoint_left.2 fun s hs hs' => hn s hs' (hB n s hs)) b a

include hι hu in
/-- The product lies in the volume of its blocks. -/
theorem blockProd_mem (n : ℕ) :
    (blockProd u n : A) ∈ localRange ι ((Finset.range n).biUnion B) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    refine mul_mem (hι.monotone_localRange ?_ (hu n)) (hι.monotone_localRange ?_ ih)
    · exact Finset.subset_biUnion_of_mem B (by simp)
    · exact Finset.biUnion_subset_biUnion_of_subset_left B
        (Finset.range_subset_range.2 (Nat.le_succ n))

include hι hB hu in
/-- From the largest index of the volume on, the conjugation no longer changes. -/
theorem conj_blockProd_eq {X : Finset V} (a : VolumeOp d X) {m n : ℕ} (hm : m ≤ n)
    (hX : ∀ s ∈ X, idx s < m) :
    (blockProd u n : A) * ι X a * star (blockProd u n : A) =
      (blockProd u m : A) * ι X a * star (blockProd u m : A) := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hc : Commute (u n : A)
        ((blockProd u n : A) * ι X a * star (blockProd u n : A)) := by
      obtain ⟨b, hb⟩ := blockProd_mem hι hu n
      change ι _ b = _ at hb
      have hcp : Commute (u n : A) (blockProd u n : A) := by
        rw [← hb]
        refine commute_blockUnitary hι hB hu (fun s hs => ?_) b
        obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.1 hs
        rw [hB k s hs]
        exact (Finset.mem_range.1 hk).ne
      have hcs : Commute (u n : A) (star (blockProd u n : A)) := by
        rw [← hb, ← map_star]
        refine commute_blockUnitary hι hB hu (fun s hs => ?_) _
        obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.1 hs
        rw [hB k s hs]
        exact (Finset.mem_range.1 hk).ne
      exact (hcp.mul_right
        (commute_blockUnitary hι hB hu (fun s hs => ((hX s hs).trans_le hmn).ne) a)).mul_right hcs
    change (u n : A) * (blockProd u n : A) * ι X a *
      star ((u n : A) * (blockProd u n : A)) = _
    rw [star_mul, show (u n : A) * (blockProd u n : A) * ι X a *
      (star (blockProd u n : A) * star (u n : A)) = (u n : A) *
        ((blockProd u n : A) * ι X a * star (blockProd u n : A)) * star (u n : A) by
      simp only [mul_assoc], hc.eq, mul_assoc, Unitary.mul_star_self_of_mem (u n).2, mul_one, ih]

include hι hB hu in
/-- The dressed embedding conjugates by any product that reaches beyond the volume. -/
theorem dressEmbed_apply {X : Finset V} (a : VolumeOp d X) {n : ℕ} (hX : ∀ s ∈ X, idx s < n) :
    dressEmbed ι idx u X a = (blockProd u n : A) * ι X a * star (blockProd u n : A) := by
  have hlt : ∀ s ∈ X, idx s < X.sup idx + 1 := fun s hs =>
    Nat.lt_succ_of_le (Finset.le_sup hs)
  change (blockProd u (X.sup idx + 1) : A) * ι X a * star (blockProd u (X.sup idx + 1) : A) = _
  rcases le_total (X.sup idx + 1) n with h | h
  · exact (conj_blockProd_eq hι hB hu a h hlt).symm
  · exact conj_blockProd_eq hι hB hu a h hX

include hι hB hu in
/-- The dressed embeddings make a quasi-local algebra. -/
theorem isQuasiLocalAlgebra_dressEmbed : IsQuasiLocalAlgebra d (dressEmbed ι idx u) where
  injective X := (EquivLike.injective (Unitary.conjStarAlgAut ℂ A _)).comp (hι.injective X)
  apply_includeOp {X Λ} h a := by
    have hlt : ∀ s ∈ Λ, idx s < Λ.sup idx + 1 := fun s hs =>
      Nat.lt_succ_of_le (Finset.le_sup hs)
    rw [dressEmbed_apply hι hB hu _ hlt, dressEmbed_apply hι hB hu a fun s hs => hlt s (h hs),
      hι.apply_includeOp h a]
  dense := hι.dense.mono <| by
    rintro _ ⟨_, ⟨X, rfl⟩, a, rfl⟩
    set n := X.sup idx + 1 with hn
    set Y := X ∪ (Finset.range n).biUnion B with hY
    have hlt : ∀ s ∈ Y, idx s < n := fun s hs => by
      rcases Finset.mem_union.1 hs with hs | hs
      · exact Nat.lt_succ_of_le (Finset.le_sup hs)
      · obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.1 hs
        rw [hB k s hs]
        exact Finset.mem_range.1 hk
    have hW := hι.monotone_localRange (show _ ⊆ Y from Finset.subset_union_right)
      (blockProd_mem hι hu n)
    obtain ⟨b, hb⟩ : star (blockProd u n : A) * ι X a * (blockProd u n : A) ∈ localRange ι Y :=
      mul_mem (mul_mem (star_mem hW)
        (hι.monotone_localRange Finset.subset_union_left (apply_mem_localRange X a))) hW
    refine Set.mem_iUnion.2 ⟨Y, b, ?_⟩
    change ι Y b = _ at hb
    rw [dressEmbed_apply hι hB hu b hlt, hb]
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem (blockProd u n).2, one_mul]
    rw [mul_assoc, Unitary.mul_star_self_of_mem (blockProd u n).2, mul_one]

include hι hB hu in
/-- On a volume whose sites all have index `n` it is conjugation by `u n`. -/
theorem dressEmbed_eq {X : Finset V} (a : VolumeOp d X) {n : ℕ} (hX : ∀ s ∈ X, idx s = n) :
    dressEmbed ι idx u X a = (u n : A) * ι X a * star (u n : A) := by
  rw [dressEmbed_apply hι hB hu a (n := n + 1) fun s hs => (hX s hs).trans_lt n.lt_succ_self]
  obtain ⟨b, hb⟩ := blockProd_mem hι hu n
  change ι _ b = _ at hb
  have hd : Disjoint ((Finset.range n).biUnion B) X := Finset.disjoint_left.2 fun s hs hs' => by
    obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.1 hs
    exact (Finset.mem_range.1 hk).ne ((hB k s hs).symm.trans (hX s hs'))
  have hc : Commute (blockProd u n : A) (ι X a) := hb ▸ hι.commute_apply hd b a
  change (u n : A) * (blockProd u n : A) * ι X a * star ((u n : A) * (blockProd u n : A)) = _
  rw [star_mul, mul_assoc (u n : A), hc.eq]
  simp only [mul_assoc]
  rw [← mul_assoc (blockProd u n : A), Unitary.mul_star_self_of_mem (blockProd u n).2, one_mul]

end Quantum.Lattice
