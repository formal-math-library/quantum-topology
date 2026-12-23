/-
Finitely many fusion categories of rank at most two.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Ocneanu.FusionTables
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedBound
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# Finitely many fusion categories of rank at most two

Let `C` be a fusion category over an algebraically closed field of characteristic zero whose
classes of simple objects are those of the unit `u` and of one further object `x`, and let `n`
be the multiplicity of `x` in `x ⊗ x`.  If `a(z)` and `b(z)` are the multiplicities of `u` and
`x` in the underlying object of a simple object `z` of the Drinfeld centre, the induction
identity for the forgetful functor gives `∑ a² = 2`, `∑ a b = n` and `∑ b² = n² + 2`.  Hence
`∑ (n a - b)² + a² = n² + 4`, of which the unit of the centre contributes `n² + 1`; every other
simple object contributes at least `1`, so the centre has at most four classes of simple
objects, whatever `n` is.

The centre is a braided fusion category of dimension `FPdim(C)²`, so rank-finiteness for braided
fusion categories bounds the dimension of `C`, and Ocneanu rigidity leaves finitely many
categories.  Ostrik, *Fusion categories of rank 2*, also starts from the four simple objects of
the centre, and then makes `C` itself modular and uses its Gauss sums; that part is not used.

* `TensorCat.DrinfeldCenter.rank_le_four_of_rank_eq_two`: the bound for the rank of the centre.
* `TensorCat.exists_FPdimCat_le_of_rank_center`: for each `m`, the fusion categories whose
  centre has at most `m` classes of simple objects have bounded dimension.
* `TensorCat.exists_bound_fusion_of_rank_le_two`: finitely many fusion categories of rank at
  most two up to tensor equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped BigOperators

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- Some class of simple objects occurs in the underlying object of each simple object of the
Drinfeld centre. -/
theorem DrinfeldCenter.exists_forgetMult_ne_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    [IsFusion k (DrinfeldCenter C)] [Fintype (SimpleClass C)]
    (z : SimpleClass (DrinfeldCenter C)) :
    ∃ x : SimpleClass C, CenterInduction.forgetMult k z x ≠ 0 := by
  by_contra h
  push Not at h
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f
  set A := (DrinfeldCenter.forget C).obj z.out
  have h0 : Module.finrank k (A ⟶ A) = 0 := by
    rw [finrank_hom_eq_sum_simpleClass k hsplit A A]
    exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ (h x)
  have := IsLocallyFinite.finite_hom (k := k) A A
  have : Subsingleton (A ⟶ A) := Module.finrank_zero_iff.1 h0
  exact SimpleClass.id_out_ne_zero z
    ((DrinfeldCenter.forget C).map_injective (Subsingleton.elim _ _))

/-- Over an algebraically closed field, the Drinfeld centre of a fusion category with two
classes of simple objects has at most four, when it is a fusion category. -/
theorem DrinfeldCenter.rank_le_four_of_rank_eq_two {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    [IsFusion k (DrinfeldCenter C)] (hC : rank C = 2) : rank (DrinfeldCenter C) ≤ 4 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f
  -- the two classes: the unit `e` and `x`, both self-dual
  let e := SimpleClass.unit k C
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card]; exact hC.ge) e
  have huniv : (Finset.univ : Finset (SimpleClass C)) = {e, x} :=
    (Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair (Ne.symm hx), ← Nat.card_eq_fintype_card]; exact hC.symm)).symm
  have hcases : ∀ y : SimpleClass C, y = e ∨ y = x := fun y => by
    have := Finset.mem_univ y
    rwa [huniv, Finset.mem_insert, Finset.mem_singleton] at this
  have hde : SimpleClass.dual k e = e := SimpleClass.dual_unit k
  have hdx : SimpleClass.dual k x = x := by
    rcases hcases (SimpleClass.dual k x) with h | h
    · exact absurd ((SimpleClass.dual_involutive k).injective (h.trans hde.symm)) hx
    · exact h
  have hsum : ∀ f : SimpleClass C → ℕ, ∑ y, f y = f e + f x := fun f => by
    rw [huniv, Finset.sum_pair (Ne.symm hx)]
  set N := fun a b c : SimpleClass C => fusionCoeff k a.out b.out c.out with hN
  have hl : ∀ b c, N e b c = if b = c then 1 else 0 :=
    SimpleClass.fusionCoeff_unit_left k hsplit
  have hr : ∀ b c, N b e c = if b = c then 1 else 0 :=
    SimpleClass.fusionCoeff_unit_right k hsplit
  have hxx : N x x e = 1 := by
    have := SimpleClass.fusionCoeff_dual_unit k x
    rwa [hdx] at this
  set n := N x x x
  -- the three inner products of the rows of the forgetful functor
  let m := CenterInduction.forgetMult k (C := C)
  have hM : ∀ a b, ∑ z, m z a * m z b = ∑ t, ∑ s, N (SimpleClass.dual k t) a s * N s t b :=
    CenterInduction.sum_forgetMult_mul_forgetMult' k
  have hee : ∑ z, m z e * m z e = 2 := by
    rw [hM]; simp [hsum, hde, hdx, hl, hr, hx, Ne.symm hx, hxx]
  have hex : ∑ z, m z e * m z x = n := by
    rw [hM]; simp [hsum, hde, hdx, hl, hr, hx, Ne.symm hx, n]
  have hx2 : ∑ z, m z x * m z x = n * n + 2 := by
    rw [hM]; simp [hsum, hde, hdx, hl, hr, hxx, Ne.symm hx, n]; ring
  -- the combination `(n a - b)² + a²`
  let g : SimpleClass (DrinfeldCenter C) → ℤ := fun z =>
    ((n : ℤ) * m z e - m z x) ^ 2 + (m z e : ℤ) ^ 2
  have hg : ∑ z, g z = (n : ℤ) ^ 2 + 4 := by
    have h1 : (∑ z, (m z e : ℤ) * m z e) = 2 := by exact_mod_cast hee
    have h2 : (∑ z, (m z e : ℤ) * m z x) = n := by exact_mod_cast hex
    have h3 : (∑ z, (m z x : ℤ) * m z x) = (n : ℤ) * n + 2 := by exact_mod_cast hx2
    have hrw : ∀ z, g z = ((n : ℤ) ^ 2 + 1) * ((m z e : ℤ) * m z e)
        - 2 * n * ((m z e : ℤ) * m z x) + (m z x : ℤ) * m z x := fun z => by
      simp only [g]; ring
    rw [Finset.sum_congr rfl fun z _ => hrw z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, h3]
    ring
  let z₀ := SimpleClass.unit k (DrinfeldCenter C)
  have hz0 : g z₀ = (n : ℤ) ^ 2 + 1 := by
    simp only [g, m, z₀, CenterInduction.forgetMult_unit k]
    rw [if_pos rfl, if_neg hx]
    push_cast; ring
  have hpos : ∀ z, 1 ≤ g z := fun z => by
    obtain ⟨y, hy⟩ := DrinfeldCenter.exists_forgetMult_ne_zero k z
    by_cases ha : m z e = 0
    · have hb : 0 < m z x := by
        rcases hcases y with rfl | rfl
        · exact absurd ha hy
        · exact Nat.pos_of_ne_zero hy
      simp only [g, ha]
      push_cast
      nlinarith [(Int.ofNat_lt.2 hb : ((0 : ℕ) : ℤ) < m z x)]
    · have : (1 : ℤ) ≤ m z e := by exact_mod_cast Nat.pos_of_ne_zero ha
      simp only [g]
      nlinarith [sq_nonneg ((n : ℤ) * m z e - m z x)]
  have hle := Finset.sum_le_sum (s := Finset.univ.erase z₀) fun z _ => hpos z
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ,
    Finset.sum_erase_eq_sub (Finset.mem_univ z₀), hg, hz0, nsmul_eq_mul, mul_one] at hle
  rw [rank, Nat.card_eq_fintype_card]
  omega

variable [CharZero k]

/-- The fusion categories whose Drinfeld centre has at most `m` classes of simple objects have
bounded Frobenius–Perron dimension: the centre is braided, and its dimension is the square. -/
theorem exists_FPdimCat_le_of_rank_center (m : ℕ) :
    ∃ L : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C],
      rank (DrinfeldCenter C) ≤ m → FPdimCat k C ≤ L := by
  choose Lb hLb using fun r : ℕ => exists_FPdimCat_le_of_rank_braided.{w, v, max u v} k r
  refine ⟨1 + ∑ r ∈ Finset.range (m + 1), |Lb r|, fun C _ _ _ _ _ _ _ hC => ?_⟩
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have h := hLb _ (DrinfeldCenter C) rfl
  rw [DrinfeldCenter.FPdimCat_eq_sq k] at h
  have hone := Finset.single_le_sum (f := fun r => |Lb r|) (fun r _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hC))
  have habs := le_abs_self (Lb (rank (DrinfeldCenter C)))
  nlinarith [sq_nonneg (FPdimCat k C - 1)]

/-- The Frobenius–Perron dimensions of the fusion categories with at most two classes of
simple objects are bounded. -/
theorem exists_FPdimCat_le_of_rank_le_two :
    ∃ L : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [IsFusion k C], rank C ≤ 2 → FPdimCat k C ≤ L := by
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank_center.{w, v, u} k 4
  refine ⟨max 1 L, fun C _ _ _ _ _ hC => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rcases hC.lt_or_eq with h | h
  · have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k _
    have hsub : Subsingleton (SimpleClass C) :=
      Finite.card_le_one_iff_subsingleton.1 (Nat.lt_succ_iff.1 h)
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [FPdimCat, finsum_eq_single _ (SimpleClass.unit k C) fun a ha =>
      absurd (Subsingleton.elim a _) ha, FrobeniusPerron.FPdim_unit_out k, one_pow]
  · have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    exact (hL C (DrinfeldCenter.rank_le_four_of_rank_eq_two k h)).trans (le_max_right _ _)

/-- For a bound on the number of classes and on the dimension there are finitely many fusion
categories up to tensor equivalence. -/
theorem Ocneanu.exists_bound_fusion_of_rank_le_of_FPdimCat_le (r : ℕ) (L : ℝ) :
    ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) ≤ r) → (∀ i, FPdimCat k (D i) ≤ L) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  choose B hB using fun N : ℕ => exists_bound_fusion_of_FPdimCat_le.{w, v, u} k N L
  refine ⟨(r + 1) * ∑ N ∈ Finset.range (r + 1), B N, fun D _ _ _ _ _ hr hL => ?_⟩
  obtain ⟨N, hN, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.univ) (t := Finset.range (r + 1)) (f := fun i => rank (D i))
    (n := ∑ N ∈ Finset.range (r + 1), B N)
    (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hr i)))
    (by rw [Finset.card_range, Finset.card_univ, Fintype.card_fin]; exact Nat.lt_succ_self _)
  have hle : B N + 1 ≤ (Finset.univ.filter fun i => rank (D i) = N).card :=
    (Nat.succ_le_succ (Finset.single_le_sum (fun N _ => Nat.zero_le (B N)) hN)).trans hy
  let f := (Finset.univ.filter fun i => rank (D i) = N).orderEmbOfCardLe hle
  obtain ⟨i, j, hij, he⟩ := hB N (fun i => D (f i))
    (fun i => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ hle i)).2) fun i => hL (f i)
  exact ⟨f i, f j, fun h => hij (f.injective h), he⟩

/-- **Finitely many fusion categories of rank at most two.**  Over an algebraically closed field
of characteristic zero there is a bound `B` such that among `B + 1` fusion categories with at
most two classes of simple objects two are tensor equivalent. -/
theorem exists_bound_fusion_of_rank_le_two :
    ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) ≤ 2) → ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank_le_two.{w, v, u} k
  obtain ⟨B, hB⟩ := Ocneanu.exists_bound_fusion_of_rank_le_of_FPdimCat_le.{w, v, u} k 2 L
  exact ⟨B, fun D _ _ _ _ _ hD => hB D hD fun i => hL (D i) (hD i)⟩

end TensorCat
