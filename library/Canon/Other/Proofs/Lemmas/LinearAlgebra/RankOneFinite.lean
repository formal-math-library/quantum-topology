import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finiteness from families of rank-one pairings

If, for each index, every element of a subspace can be paired, by elements of a small space, with
one member of a large finite family and with none of the others, then that subspace is small.
When this happens along an exhaustion, with a bounded ratio of the two sizes, the space is
finite-dimensional.
-/

namespace Canon

open Module Submodule

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {X : Type*} [AddCommGroup X] [Module K X]

/-- If every `v ∈ W` placed at any one place of `B → V`, with zero elsewhere, is the image of an
element of the span `S`, then `W` is finite-dimensional, of dimension times `#B` at most that of
`S`. -/
theorem card_mul_finrank_le_of_single_mem {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (T : X →ₗ[K] B → V) (S : Submodule K X) [Module.Finite K S] (W : Submodule K V)
    (h : ∀ v ∈ W, ∀ b, Pi.single b v ∈ S.map T) :
    Module.Finite K W ∧ Fintype.card B * finrank K W ≤ finrank K S := by
  have hle : Submodule.pi Set.univ (fun _ : B => W) ≤ S.map T := by
    intro f hf
    rw [← Finset.univ_sum_single f]
    exact Submodule.sum_mem _ fun b _ => h _ (hf b trivial) b
  have e : Submodule.pi Set.univ (fun _ : B => W) ≃ₗ[K] B → W :=
    { toFun := fun f b => ⟨f.1 b, f.2 b trivial⟩
      invFun := fun f => ⟨fun b => f b, fun b _ => (f b).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite K (Submodule.pi Set.univ fun _ : B => W) :=
    Module.Finite.of_injective (inclusion hle) (inclusion_injective hle)
  have hpi : Module.Finite K (B → W) := Module.Finite.equiv e
  have hW : Module.Finite K W :=
    Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := fun _ : B => W)
      (Classical.arbitrary B)) fun v => ⟨fun _ => v, rfl⟩
  refine ⟨hW, ?_⟩
  calc Fintype.card B * finrank K W = finrank K (B → W) := by
        rw [Module.finrank_pi_fintype K]; simp
    _ = finrank K (Submodule.pi Set.univ fun _ : B => W) := e.finrank_eq.symm
    _ ≤ finrank K (S.map T) := finrank_mono hle
    _ ≤ finrank K S := finrank_map_le T S

/-- A space exhausted by subspaces whose dimensions are bounded along an unbounded set of
indices is finite-dimensional. -/
theorem finite_of_frequently_finrank_le {W : ℕ → Submodule K V} (hW : Monotone W)
    (htop : ⨆ n, W n = ⊤) (C : ℕ)
    (h : ∀ n, ∃ m ≥ n, Module.Finite K (W m) ∧ finrank K (W m) ≤ C) :
    Module.Finite K V := by
  classical
  have hfin : ∀ n, Module.Finite K (W n) ∧ finrank K (W n) ≤ C := fun n => by
    obtain ⟨m, hnm, hm, hmC⟩ := h n
    exact ⟨Module.Finite.of_injective (inclusion (hW hnm)) (inclusion_injective _),
      (finrank_mono (hW hnm)).trans hmC⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, finrank K (W n) ≤ finrank K (W n₀) := by
    have hne : (Set.range fun n => finrank K (W n)).Nonempty := Set.range_nonempty _
    have hbdd : BddAbove (Set.range fun n => finrank K (W n)) :=
      ⟨C, by rintro _ ⟨n, rfl⟩; exact (hfin n).2⟩
    obtain ⟨n₀, hn₀⟩ := Nat.sSup_mem hne hbdd
    exact ⟨n₀, fun n => (le_csSup hbdd ⟨n, rfl⟩).trans hn₀.ge⟩
  have hle : ∀ n, W n ≤ W n₀ := fun n => by
    have := (hfin (max n n₀)).1
    have h' : W n₀ = W (max n n₀) :=
      Submodule.eq_of_le_of_finrank_le (hW (le_max_right _ _)) (hn₀ _)
    exact h'.symm ▸ hW (le_max_left _ _)
  have : W n₀ = ⊤ := eq_top_iff.2 (htop ▸ iSup_le hle)
  exact ⟨this ▸ (Submodule.fg_iff_finiteDimensional _).2 (hfin n₀).1⟩

/-- A positive function of polynomial growth grows by a bounded factor, at infinitely
many places, when its argument is multiplied by `k`. -/
theorem exists_frequently_le_mul_of_polynomial_bound {D : ℕ → ℕ}
    (hpos : ∀ n, 1 ≤ D n) {c p : ℕ} (hb : ∀ n, D n ≤ c * (n + 1) ^ p) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, ∀ n, ∃ m ≥ n, D (k * m) ≤ C * D m := by
  rcases hk.lt_or_eq with hk | rfl
  swap
  · exact ⟨1, fun n => ⟨n, le_rfl, by simp⟩⟩
  refine ⟨2 * k ^ p, fun n => ?_⟩
  by_contra! h
  have hm : ∀ j, D (k ^ j * (n + 1)) ≥ (2 * k ^ p) ^ j := by
    intro j
    induction j with
    | zero => simpa using hpos _
    | succ j ih =>
      have hn : n ≤ k ^ j * (n + 1) :=
        (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
      calc (2 * k ^ p) ^ (j + 1) = 2 * k ^ p * (2 * k ^ p) ^ j := pow_succ' _ _
        _ ≤ 2 * k ^ p * D (k ^ j * (n + 1)) := Nat.mul_le_mul_left _ ih
        _ ≤ D (k * (k ^ j * (n + 1))) := (h _ hn).le
        _ = D (k ^ (j + 1) * (n + 1)) := by ring_nf
  have hbound : ∀ j, 2 ^ j ≤ c * (n + 2) ^ p := by
    intro j
    have h1 : (2 * k ^ p) ^ j ≤ c * (k ^ j * (n + 2)) ^ p := by
      refine (hm j).trans ((hb _).trans ?_)
      gcongr
      have : 1 ≤ k ^ j := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : 2 ^ j * (k ^ j) ^ p ≤ c * (n + 2) ^ p * (k ^ j) ^ p :=
      calc 2 ^ j * (k ^ j) ^ p = (2 * k ^ p) ^ j := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p]
        _ ≤ c * (k ^ j * (n + 2)) ^ p := h1
        _ = c * (n + 2) ^ p * (k ^ j) ^ p := by rw [mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos (pow_pos (by omega) _) _)
  have := hbound (c * (n + 2) ^ p)
  exact absurd this (not_le.2 Nat.lt_two_pow_self)

/-- A space exhausted by `W` is finite-dimensional if, along an unbounded set of levels, each
vector of `W m` placed at any one place of a family of size `#(B m)` is the image of an element of
a space of dimension at most a fixed multiple of `#(B m)`. -/
theorem finite_of_frequently_single_mem {W : ℕ → Submodule K V} (hW : Monotone W)
    (htop : ⨆ n, W n = ⊤) {B : ℕ → Type*} [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
    [∀ n, DecidableEq (B n)] (T : ∀ n, X →ₗ[K] B n → V) (S : ℕ → Submodule K X)
    [∀ n, Module.Finite K (S n)] (C : ℕ)
    (hsize : ∀ n, ∃ m ≥ n, finrank K (S m) ≤ C * Fintype.card (B m))
    (h : ∀ m, ∀ v ∈ W m, ∀ b, Pi.single b v ∈ (S m).map (T m)) :
    Module.Finite K V := by
  refine finite_of_frequently_finrank_le hW htop C fun n => ?_
  obtain ⟨m, hnm, hm⟩ := hsize n
  obtain ⟨hfin, hle⟩ := card_mul_finrank_le_of_single_mem (T m) (S m) (W m) (h m)
  refine ⟨m, hnm, hfin, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := B m))⟩
  exact (hle.trans hm).trans_eq (Nat.mul_comm _ _)

end Canon
