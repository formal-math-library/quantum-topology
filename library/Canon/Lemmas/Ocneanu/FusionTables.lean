/-
Finitely many multifusion categories with a given number of simple objects and bounded fusion
multiplicities.
-/
import Canon.Lemmas.Ocneanu.Finiteness
import Canon.Lemmas.Ocneanu.Transport
import Canon.Lemmas.TensorCat.FusionCoeffBound
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleUnit
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Finitely many multifusion categories with bounded fusion multiplicities

Over an algebraically closed field of characteristic zero there are, up to tensor equivalence,
only finitely many multifusion categories with `N` classes of simple objects all of whose
fusion multiplicities, and multiplicities of simple objects in the unit object, are at most
`L`.  Indeed the fusion data of such a category, read in a labelling of its simple classes by
`Fin N`, is one of finitely many tables (`TensorCat.Ocneanu.FusionTable`); two categories with
the same table differ by the constraints only, and Ocneanu rigidity leaves finitely many
constraints on a fixed tensor product.

* `TensorCat.Ocneanu.exists_bound_of_fusionTable`: finitely many categories for one table.
* `TensorCat.Ocneanu.exists_bound_of_fusionCoeff_le`: finitely many multifusion categories with
  `N` simple classes and multiplicities at most `L`.
* `TensorCat.Ocneanu.exists_bound_fusion_of_fusionCoeff_le`: finitely many fusion categories of
  rank `N` with fusion multiplicities at most `L`.
* `TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le`: finitely many fusion categories of
  rank `N` and Frobenius–Perron dimension at most `L`.
* `TensorCat.exists_bound_fusion_of_rank_of_integer_FPdimCat`: finitely many fusion categories
  of rank `N` whose Frobenius–Perron dimension is an integer, since that integer is bounded in
  terms of `N` (`TensorCat.exists_FPdimCat_le_of_rank`).
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

/-- A table of fusion data for `N` labels with entries at most `L`: the multiplicity of the
label `l` in the product of `i` and `j`, and the multiplicity of `i` in the unit. -/
abbrev FusionTable (N L : ℕ) : Type :=
  (Fin N → Fin N → Fin N → Fin (L + 1)) × (Fin N → Fin (L + 1))

section Table

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The category `C` has the fusion data `τ` in some labelling of its classes of simple objects
by `Fin N`. -/
def HasFusionTable {N L : ℕ} (τ : FusionTable N L) : Prop :=
  ∃ f : Fin N ≃ SimpleClass C,
    (∀ i j l, fusionCoeff k (f i).out (f j).out (f l).out = (τ.1 i j l : ℕ)) ∧
      ∀ i, Module.finrank k ((f i).out ⟶ 𝟙_ C) = (τ.2 i : ℕ)

/-- A category with `N` classes of simple objects and multiplicities at most `L` has a fusion
table. -/
theorem exists_hasFusionTable [Finite (SimpleClass C)] {N L : ℕ}
    (hN : Nat.card (SimpleClass C) = N)
    (hL : ∀ a b c : SimpleClass C, fusionCoeff k a.out b.out c.out ≤ L)
    (hU : ∀ a : SimpleClass C, Module.finrank k (a.out ⟶ 𝟙_ C) ≤ L) :
    ∃ τ : FusionTable N L, HasFusionTable k C τ := by
  have := Fintype.ofFinite (SimpleClass C)
  let f : Fin N ≃ SimpleClass C :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hN)).symm
  exact ⟨(fun i j l => ⟨fusionCoeff k (f i).out (f j).out (f l).out,
      Nat.lt_succ_of_le (hL _ _ _)⟩,
    fun i => ⟨Module.finrank k ((f i).out ⟶ 𝟙_ C), Nat.lt_succ_of_le (hU _)⟩),
    f, fun _ _ _ => rfl, fun _ => rfl⟩

end Table

section Bound

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- Two multifusion categories with the same fusion table differ by the constraints. -/
theorem exists_constraint_of_hasFusionTable
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsMultifusion k C]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsMultifusion k D] {N L : ℕ} {τ : FusionTable N L} (hC : HasFusionTable k C τ)
    (hD : HasFusionTable k D τ) : ∃ x : Constraint C, IsTensorEquivalent k D (Twisted x) := by
  obtain ⟨f, hf, hf'⟩ := hC
  obtain ⟨g, hg, hg'⟩ := hD
  refine exists_constraint_of_simpleClass_equiv k (f.symm.trans g) (fun a b c => ?_) fun a => ?_
  · have h1 := hg (f.symm a) (f.symm b) (f.symm c)
    have h2 := hf (f.symm a) (f.symm b) (f.symm c)
    simp only [Equiv.apply_symm_apply] at h2
    simp only [Equiv.trans_apply]
    rw [h1, ← h2]
  · have h1 := hg' (f.symm a)
    have h2 := hf' (f.symm a)
    rw [Equiv.apply_symm_apply] at h2
    rw [Equiv.trans_apply, h1, ← h2]

variable [CharZero k]

/-- **Finitely many multifusion categories with a given fusion table.** -/
theorem exists_bound_of_fusionTable {N L : ℕ} (τ : FusionTable N L) :
    ∃ n : ℕ, ∀ (D : Fin (n + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsMultifusion k (D i)],
      (∀ i, HasFusionTable k (D i) τ) → ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  classical
  by_cases h : ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear k C)
      (_ : MonoidalCategory C) (_ : IsMultifusion k C), HasFusionTable k C τ
  · obtain ⟨C, _, _, _, _, _, hC⟩ := h
    have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
    obtain ⟨s, hs⟩ := exists_finset_constraint k C
    refine ⟨s.card, fun D _ _ _ _ _ hD => ?_⟩
    have key : ∀ i, ∃ y : s, IsTensorEquivalent k (D i) (Twisted (y : Constraint C)) := by
      intro i
      obtain ⟨x, hx⟩ := exists_constraint_of_hasFusionTable k hC (hD i)
      obtain ⟨y, hy, hxy⟩ := hs x hx.isMultifusion
      exact ⟨⟨y, hy⟩, hx.trans hxy⟩
    choose g hg using key
    obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    exact ⟨i, j, hij, (hg i).trans (hgij ▸ (hg j).symm)⟩
  · refine ⟨0, fun D _ _ _ _ _ hD => ?_⟩
    exact absurd ⟨D 0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hD 0⟩ h

/-- **Finitely many multifusion categories with bounded multiplicities.**  For all `N` and `L`
there is a bound `B` such that among `B + 1` multifusion categories over `k` with `N` classes of
simple objects, fusion multiplicities at most `L` and multiplicities of the simple objects in
the unit object at most `L`, two are tensor equivalent. -/
theorem exists_bound_of_fusionCoeff_le (N L : ℕ) :
    ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsMultifusion k (D i)],
      (∀ i, Nat.card (SimpleClass (D i)) = N) →
      (∀ i (a b c : SimpleClass (D i)), fusionCoeff k a.out b.out c.out ≤ L) →
      (∀ i (a : SimpleClass (D i)), Module.finrank k (a.out ⟶ 𝟙_ (D i)) ≤ L) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  classical
  choose n hn using fun τ : FusionTable N L => exists_bound_of_fusionTable.{w, v, u} k τ
  let m : ℕ := ∑ τ, n τ
  refine ⟨Fintype.card (FusionTable N L) * m, fun D _ _ _ _ _ hN hL hU => ?_⟩
  have key : ∀ i, ∃ τ : FusionTable N L, HasFusionTable k (D i) τ := fun i =>
    haveI : Finite (SimpleClass (D i)) := SimpleClass.finite_of_isFiniteAbelian k (D i)
    exists_hasFusionTable k (D i) (hN i) (hL i) (hU i)
  choose t ht using key
  obtain ⟨τ, hτ⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card t
    (n := m) (by simp)
  set S : Finset (Fin (Fintype.card (FusionTable N L) * m + 1)) :=
    Finset.univ.filter fun i => t i = τ with hS
  have hle : n τ + 1 ≤ S.card :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ τ)) hτ)
  let e := S.orderEmbOfCardLe hle
  have he : ∀ a, t (e a) = τ := fun a =>
    (Finset.mem_filter.1 (S.orderEmbOfCardLe_mem hle a)).2
  obtain ⟨a, b, hab, h⟩ := hn τ (fun a => D (e a)) fun a => by
    have := ht (e a)
    rwa [he a] at this
  exact ⟨e a, e b, fun h' => hab (e.injective h'), h⟩

/-- **Finitely many fusion categories with bounded fusion multiplicities.**  For all `N` and
`L` there is a bound `B` such that among `B + 1` fusion categories over `k` of rank `N` with
fusion multiplicities at most `L` two are tensor equivalent. -/
theorem exists_bound_fusion_of_fusionCoeff_le (N L : ℕ) :
    ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) = N) →
      (∀ i (a b c : SimpleClass (D i)), fusionCoeff k a.out b.out c.out ≤ L) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  obtain ⟨B, hB⟩ := exists_bound_of_fusionCoeff_le.{w, v, u} k N (max L 1)
  refine ⟨B, fun D _ _ _ _ _ hN hL => ?_⟩
  refine hB D hN (fun i a b c => (hL i a b c).trans (le_max_left _ _)) fun i a => ?_
  have := IsFusion.simple_unit k (D i)
  have := IsLocallyFinite.hasKernels k (D i)
  have := IsLocallyFinite.finite_hom (k := k) a.out a.out
  exact (finrank_hom_simple_simple_le_one k a.out (𝟙_ (D i))).trans (le_max_right _ _)

/-- **Finitely many fusion categories of bounded Frobenius–Perron dimension.**  For all `N`
and `L` there is a bound `B` such that among `B + 1` fusion categories over `k` of rank `N` and
Frobenius–Perron dimension at most `L` two are tensor equivalent. -/
theorem exists_bound_fusion_of_FPdimCat_le (N : ℕ) (L : ℝ) :
    ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) = N) → (∀ i, FPdimCat k (D i) ≤ L) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  obtain ⟨B, hB⟩ := exists_bound_fusion_of_fusionCoeff_le.{w, v, u} k N ⌊L⌋₊
  exact ⟨B, fun D _ _ _ _ _ hN hL => hB D hN fun i a b c =>
    Nat.le_floor ((FrobeniusPerron.fusionCoeff_le_FPdimCat k a b c).trans (hL i))⟩

end Bound

end TensorCat.Ocneanu

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Finitely many fusion categories of given rank and integer Frobenius–Perron dimension.**
Over an algebraically closed field `k` of characteristic zero there is, for every `N`, a bound
`B` such that among `B + 1` fusion categories over `k` of rank `N` whose Frobenius–Perron
dimension is an integer two are tensor equivalent: the dimension is bounded in terms of `N`,
and the fusion categories of rank `N` with bounded dimension are finite in number. -/
theorem exists_bound_fusion_of_rank_of_integer_FPdimCat (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (N : ℕ) :
    ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) = N) → (∀ i, ∃ n : ℤ, FPdimCat k (D i) = n) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank.{w, v, u} k N
  obtain ⟨B, hB⟩ := Ocneanu.exists_bound_fusion_of_FPdimCat_le.{w, v, u} k N L
  exact ⟨B, fun D _ _ _ _ _ hr hint => hB D hr fun i => hL (D i) (hr i) (hint i)⟩

end TensorCat
