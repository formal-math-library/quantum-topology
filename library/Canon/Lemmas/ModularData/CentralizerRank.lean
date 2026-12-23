import Canon.Lemmas.ModularData.ClassEquation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The rank of modular data and a pair of centralizing sets of labels

Let `M`, `dualJ`, `oneJ`, `S`, `dJ` be modular data over the complex numbers on a finite set `J`
of labels, with an associative fusion rule `M`, and let `δ` be a positive function that is
multiplicative for the fusion rule (the Frobenius–Perron dimension).  Let `A` and `B` be sets of
labels closed under the fusion rule, `K` their intersection and `K'` the set of the labels that
occur in a product of a label of `A` and a label of `B`.  If `K'` is closed under the fusion rule
and the pair `(K, K')` satisfies the conclusion of Müger's Lemma 2.13, then

`|J| ≤ |A| |B| (∑ u ∈ K, δ u ^ 2) ^ 2`

(`card_le_card_mul_card_mul_sq`).  In a modular category, with `A` and `B` the classes of the
simple objects of a fusion subcategory and of its centralizer, this bounds the rank of the
category by the ranks of the two subcategories and the Frobenius–Perron dimension of their
intersection.

The proof counts the labels `z` through the restrictions to `K'` of the characters
`x ↦ S z x / dJ z` of the fusion rule:

* distinct restrictions are orthogonal, hence linearly independent, so there are at most `|K'|`
  of them (`card_image_restrict_div_le`);
* if two labels `z`, `z'` have the same restriction, then `z'` occurs in the product of `z` and a
  label of `K`, by the Verlinde formula and Lemma 2.13 (`exists_ne_zero_of_forall_div_eq`); there
  are at most `∑ u ∈ K, δ u ^ 2` such labels `z'` (`card_filter_exists_ne_zero_le`);
* `K'` has at most `|A| |B| ∑ u ∈ K, δ u ^ 2` labels (`card_le_card_mul_card_mul_sum_sq`).

The last two counts rest on the identity `∑ z, M x y z ^ 2 = ∑ w, M y y* w * M x x* w`
(`sum_sq_eq_sum_mul_dual`) and on the bound `M y y* w ≤ δ w` (`natCast_dual_le`).
-/

namespace ModularData

open Finset
open scoped ComplexConjugate

section Fusion

variable {J : Type*} [Fintype J] {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {δ : J → ℝ}

/-- The sum of the squares of the multiplicities in the product of `x` and `y` is the number of
the common constituents, with multiplicities, of the products of `y` and of `x` with their
duals. -/
theorem sum_sq_eq_sum_mul_dual
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hassoc : ∀ x y z t, ∑ w, M x y w * M w z t = ∑ w, M y z w * M x w t) (x y : J) :
    ∑ z, M x y z ^ 2 = ∑ w, M y (dualJ y) w * M x (dualJ x) w :=
  calc ∑ z, M x y z ^ 2 = ∑ z, M x y z * M z (dualJ y) x :=
        sum_congr rfl fun z _ => by rw [sq, ← hfrobJ x y z]
    _ = ∑ w, M y (dualJ y) w * M x w x := hassoc x y (dualJ y) x
    _ = ∑ w, M y (dualJ y) w * M x (dualJ x) w :=
        sum_congr rfl fun w _ => by rw [hcommJ x w x, hfrobJ w x x]

/-- The multiplicity of a label `w` in the product of a label and its dual is at most the
dimension of `w`. -/
theorem natCast_dual_le
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (M x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x) (y w : J) :
    (M y (dualJ y) w : ℝ) ≤ δ w := by
  rw [← hfrobJ w y y]
  have h : (M w y y : ℝ) * δ y ≤ δ w * δ y := by
    rw [hδ w y]
    exact single_le_sum (f := fun t => (M w y t : ℝ) * δ t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hδpos t).le) (mem_univ y)
  exact le_of_mul_le_mul_right h (hδpos y)

/-- The sum of the squares of the multiplicities in the product of `x` and `y` is at most the
square of the dimension of `x`. -/
theorem sum_sq_le_sq
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hassoc : ∀ x y z t, ∑ w, M x y w * M w z t = ∑ w, M y z w * M x w t)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (M x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hδdual : ∀ x, δ (dualJ x) = δ x) (x y : J) :
    ∑ z, (M x y z : ℝ) ^ 2 ≤ δ x ^ 2 :=
  calc ∑ z, (M x y z : ℝ) ^ 2 = ∑ w, (M y (dualJ y) w : ℝ) * M x (dualJ x) w := by
        exact_mod_cast sum_sq_eq_sum_mul_dual hfrobJ hcommJ hassoc x y
    _ ≤ ∑ w, δ w * M x (dualJ x) w := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_right (natCast_dual_le hfrobJ hδ hδpos y w) (Nat.cast_nonneg _)
    _ = δ x * δ (dualJ x) := by
        rw [hδ]
        exact sum_congr rfl fun w _ => mul_comm _ _
    _ = δ x ^ 2 := by rw [hδdual, sq]

omit [Fintype J] in
/-- The number of the labels of a finite set that occur in the product of `x` and `y` is at most
the sum of the squares of their multiplicities. -/
theorem card_filter_ne_zero_le_sum_sq (s : Finset J) (x y : J)
    [DecidablePred fun z => M x y z ≠ 0] :
    ((s.filter fun z => M x y z ≠ 0).card : ℝ) ≤ ∑ z ∈ s, (M x y z : ℝ) ^ 2 := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  split_ifs with hz
  · have h1 : (1 : ℝ) ≤ M x y z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    simpa using one_le_pow₀ (n := 2) h1
  · simp

variable [DecidableEq J]

/-- The labels that occur in the product of `z` and a label of `K` are at most
`∑ u ∈ K, δ u ^ 2`. -/
theorem card_filter_exists_ne_zero_le
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hassoc : ∀ x y z t, ∑ w, M x y w * M w z t = ∑ w, M y z w * M x w t)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (M x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hδdual : ∀ x, δ (dualJ x) = δ x) (K : Finset J) (z : J) :
    ((univ.filter fun z' => ∃ u ∈ K, M u z z' ≠ 0).card : ℝ) ≤ ∑ u ∈ K, δ u ^ 2 := by
  have hsub : (univ.filter fun z' => ∃ u ∈ K, M u z z' ≠ 0) ⊆
      K.biUnion fun u => univ.filter fun z' => M u z z' ≠ 0 := fun z' hz' => by
    obtain ⟨u, hu, hne⟩ := (mem_filter.mp hz').2
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  calc ((univ.filter fun z' => ∃ u ∈ K, M u z z' ≠ 0).card : ℝ)
      ≤ ((K.biUnion fun u => univ.filter fun z' => M u z z' ≠ 0).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ u ∈ K, ((univ.filter fun z' => M u z z' ≠ 0).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ u ∈ K, δ u ^ 2 := sum_le_sum fun u _ =>
        (card_filter_ne_zero_le_sum_sq univ u z).trans
          (sum_sq_le_sq hfrobJ hcommJ hassoc hδ hδpos hδdual u z)

/-- Let `A` and `B` be sets of labels closed under the fusion rule and `K` their intersection.
The labels that occur in a product of a label of `A` and a label of `B` are at most
`|A| |B| ∑ u ∈ K, δ u ^ 2`. -/
theorem card_le_card_mul_card_mul_sum_sq
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hassoc : ∀ x y z t, ∑ w, M x y w * M w z t = ∑ w, M y z w * M x w t)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (M x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    {A B K K' : Finset J}
    (hA : IsFusionClosed M dualJ oneJ (· ∈ A)) (hB : IsFusionClosed M dualJ oneJ (· ∈ B))
    (hKAB : ∀ z, z ∈ K ↔ z ∈ A ∧ z ∈ B)
    (hK'AB : ∀ z, z ∈ K' → ∃ a ∈ A, ∃ b ∈ B, M a b z ≠ 0) :
    (K'.card : ℝ) ≤ A.card * B.card * ∑ u ∈ K, δ u ^ 2 := by
  have hsub : K' ⊆ (A ×ˢ B).biUnion fun p => univ.filter fun z => M p.1 p.2 z ≠ 0 := fun z hz => by
    obtain ⟨a, ha, b, hb, hne⟩ := hK'AB z hz
    exact mem_biUnion.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  have hab : ∀ a ∈ A, ∀ b ∈ B, ∑ z, (M a b z : ℝ) ^ 2 ≤ ∑ u ∈ K, δ u ^ 2 := fun a ha b hb =>
    calc ∑ z, (M a b z : ℝ) ^ 2 = ∑ w, (M b (dualJ b) w : ℝ) * M a (dualJ a) w := by
          exact_mod_cast sum_sq_eq_sum_mul_dual hfrobJ hcommJ hassoc a b
      _ = ∑ w ∈ K, (M b (dualJ b) w : ℝ) * M a (dualJ a) w := by
          refine (sum_subset (subset_univ K) fun w _ hw => ?_).symm
          by_contra hne
          have h1 : M b (dualJ b) w ≠ 0 := fun h0 => hne (by rw [h0, Nat.cast_zero, zero_mul])
          have h2 : M a (dualJ a) w ≠ 0 := fun h0 => hne (by rw [h0, Nat.cast_zero, mul_zero])
          exact hw ((hKAB w).2 ⟨hA.mul_mem _ _ _ ha (hA.dual_mem a ha) h2,
            hB.mul_mem _ _ _ hb (hB.dual_mem b hb) h1⟩)
      _ ≤ ∑ w ∈ K, δ w * δ w := sum_le_sum fun w _ =>
          mul_le_mul (natCast_dual_le hfrobJ hδ hδpos b w) (natCast_dual_le hfrobJ hδ hδpos a w)
            (Nat.cast_nonneg _) (hδpos w).le
      _ = ∑ u ∈ K, δ u ^ 2 := sum_congr rfl fun w _ => (sq _).symm
  calc (K'.card : ℝ)
      ≤ (((A ×ˢ B).biUnion fun p => univ.filter fun z => M p.1 p.2 z ≠ 0).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ A ×ˢ B, ((univ.filter fun z => M p.1 p.2 z ≠ 0).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ A ×ˢ B, ∑ u ∈ K, δ u ^ 2 := sum_le_sum fun p hp =>
        (card_filter_ne_zero_le_sum_sq univ p.1 p.2).trans
          (hab p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    _ = A.card * B.card * ∑ u ∈ K, δ u ^ 2 := by
        rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]

end Fusion

section Modular

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J ℂ} {dJ : J → ℂ}

/-- Let the pair `(K, K')` of sets of labels of modular data satisfy the conclusion of Müger's
Lemma 2.13.  If the characters `x ↦ S z x / dJ z` and `x ↦ S z' x / dJ z'` agree on `K'`, then
`z'` occurs in the product of `z` and a label of `K`. -/
theorem exists_ne_zero_of_forall_div_eq (hdet : IsUnit S.det) (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1)
    {K K' : Finset J} (h1K : oneJ ∈ K) (h1K' : oneJ ∈ K')
    (hK : ∀ z, ∑ u ∈ K, dJ u * S z u = if z ∈ K' then dJ z * ∑ u ∈ K, dJ u ^ 2 else 0)
    {z z' : J} (h : ∀ x ∈ K', S z x / dJ z = S z' x / dJ z') :
    ∃ u ∈ K, M u z z' ≠ 0 := by
  by_contra hne
  have hzero : ∀ u ∈ K, M u z z' = 0 := fun u hu => by
    by_contra h0
    exact hne ⟨u, hu, h0⟩
  -- the sum of the squares of the dimensions of the labels of `K` is not zero
  have hF : ∑ u ∈ K, dJ u ^ 2 ≠ 0 := by
    have hre : ∀ x, dJ x = ((dJ x).re : ℂ) := fun x => (Complex.conj_eq_iff_re.mp
      (conj_dim hdualJ hfrobJ hcommJ hS hsymm hone hdJdual hdJ1 x)).symm
    have hpos : 0 < ∑ u ∈ K, (dJ u).re ^ 2 :=
      sum_pos' (fun u _ => sq_nonneg _) ⟨oneJ, h1K, by rw [hdJ1]; norm_num⟩
    have heq : ∑ u ∈ K, dJ u ^ 2 = ((∑ u ∈ K, (dJ u).re ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun u _ => by rw [Complex.ofReal_pow, ← hre u]
    rw [heq]
    exact_mod_cast hpos.ne'
  -- the Verlinde formula, weighted by the dimensions and summed over `K`
  have hV : ∑ x ∈ K', S x z * S x (dualJ z') = 0 := by
    have h1 : ∑ u ∈ K, dJ u * ∑ x, S x u * S x z * S x (dualJ z') / dJ x = 0 :=
      sum_eq_zero fun u hu => by
        rw [verlinde hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone hSdual hdJ hdJdual hdJ1 u z z',
          hzero u hu, Nat.cast_zero, mul_zero, mul_zero]
    have h2 : ∑ u ∈ K, dJ u * ∑ x, S x u * S x z * S x (dualJ z') / dJ x =
        (∑ u ∈ K, dJ u ^ 2) * ∑ x ∈ K', S x z * S x (dualJ z') :=
      calc ∑ u ∈ K, dJ u * ∑ x, S x u * S x z * S x (dualJ z') / dJ x
          = ∑ x, (∑ u ∈ K, dJ u * S x u) * (S x z * S x (dualJ z') / dJ x) := by
            simp_rw [mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by ring
        _ = ∑ x, if x ∈ K' then (∑ u ∈ K, dJ u ^ 2) * (S x z * S x (dualJ z')) else 0 :=
            sum_congr rfl fun x _ => by
              rw [hK x]
              split_ifs
              · have hx := hdJ x
                field_simp
              · rw [zero_mul]
        _ = (∑ u ∈ K, dJ u ^ 2) * ∑ x ∈ K', S x z * S x (dualJ z') := by
            rw [sum_ite_mem, univ_inter, mul_sum]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left hF
  -- on `K'` the summand is a multiple of the square of an absolute value
  have hterm : ∀ x ∈ K', S x z * S x (dualJ z') =
      dJ z / dJ z' * ((Complex.normSq (S z' x) : ℝ) : ℂ) := fun x hx => by
    have h1 : S x z = dJ z / dJ z' * S z' x := by
      have hz := hdJ z
      have hz' := hdJ z'
      have h2 := h x hx
      rw [hsymm x z]
      field_simp at h2 ⊢
      linear_combination h2
    have h2 : S x (dualJ z') = conj (S z' x) := by
      rw [conj_S_apply hdualJ hfrobJ hcommJ hS hsymm hone hdJ hdJdual hdJ1 z' x, hsymm x,
        ← hSdual z' (dualJ x), hdualJ x]
    rw [h1, h2, mul_assoc, Complex.mul_conj]
  rw [sum_congr rfl hterm, ← mul_sum, ← Complex.ofReal_sum] at hV
  have hsum : ∑ x ∈ K', Complex.normSq (S z' x) = 0 := by
    have h3 := (mul_eq_zero.mp hV).resolve_left (div_ne_zero (hdJ z) (hdJ z'))
    exact_mod_cast h3
  have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _).mp hsum oneJ h1K'
  rw [hone, Complex.normSq_eq_zero] at h4
  exact hdJ z' h4

/-- The characters `x ↦ S z x / dJ z` of modular data have at most `|K'|` distinct restrictions
to a set `K'` of labels closed under the fusion rule: distinct restrictions are orthogonal, hence
linearly independent. -/
theorem card_image_restrict_div_le
    (hdualJ : Function.Involutive dualJ)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : ℂ) * S x w)
    (hone : ∀ x, S x oneJ = dJ x) (hdJ : ∀ x, dJ x ≠ 0)
    {K' : Finset J} [DecidableEq (K' → ℂ)] (hK' : IsFusionClosed M dualJ oneJ (· ∈ K')) :
    (univ.image fun (z : J) (x : K') => S z x / dJ z).card ≤ K'.card := by
  have hχ : ∀ z x y, S z x / dJ z * (S z y / dJ z) = ∑ w, (M x y w : ℂ) * (S z w / dJ z) :=
    fun z => div_mul_div_eq_sum hS hdJ z
  have hχ1 : ∀ z, S z oneJ / dJ z = 1 := fun z => by rw [hone, div_self (hdJ z)]
  have hχ0 : ∀ z, (fun x => S z x / dJ z) ≠ 0 := fun z h =>
    one_ne_zero ((hχ1 z).symm.trans (congrFun h oneJ))
  have hconj : ∀ z x, S z (dualJ x) / dJ z = conj (S z x / dJ z) := fun z x =>
    (conj_apply_eq_apply_dual hdualJ hfrobJ hcommJ (hχ z) (hχ0 z) x).symm
  have hli : LinearIndependent ℂ
      (fun ρ : (univ.image fun (z : J) (x : K') => S z x / dJ z) => (ρ : K' → ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    obtain ⟨zi, -, hzi⟩ := mem_image.mp i.2
    -- the restriction `i` is orthogonal to the other restrictions
    have hpair : ∀ j ∈ s, j ≠ i →
        ∑ x : K', (j : K' → ℂ) x * (S zi (dualJ x) / dJ zi) = 0 := by
      intro j _ hji
      obtain ⟨zj, -, hzj⟩ := mem_image.mp j.2
      have hne : ¬ ∀ x, x ∈ K' → S zj x / dJ zj = S zi x / dJ zi := fun hall =>
        hji (Subtype.ext (by rw [← hzj, ← hzi]; exact funext fun x => hall x x.2))
      have h0 := sum_filter_mul_dual_eq_zero_of_ne hdualJ hfrobJ hcommJ hK' (hχ zj) (hχ zi) hne
      rw [filter_mem_eq_inter, univ_inter] at h0
      rw [← hzj]
      exact (sum_coe_sort K' fun x => S zj x / dJ zj * (S zi (dualJ x) / dJ zi)).trans h0
    -- and not to itself
    have hself : ∑ x : K', (i : K' → ℂ) x * (S zi (dualJ x) / dJ zi) ≠ 0 := by
      have h1 : ∑ x : K', (i : K' → ℂ) x * (S zi (dualJ x) / dJ zi) =
          ((∑ x : K', Complex.normSq (S zi x / dJ zi) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, ← hzi]
        exact sum_congr rfl fun x _ => by rw [hconj, Complex.mul_conj]
      have hpos : 0 < ∑ x : K', Complex.normSq (S zi x / dJ zi) :=
        sum_pos' (fun x _ => Complex.normSq_nonneg _)
          ⟨⟨oneJ, hK'.one_mem⟩, mem_univ _, by rw [hχ1]; simp⟩
      rw [h1]
      exact_mod_cast hpos.ne'
    have key : g i * ∑ x : K', (i : K' → ℂ) x * (S zi (dualJ x) / dJ zi) = 0 := by
      have h1 : ∑ x : K', (∑ j ∈ s, g j • (j : K' → ℂ)) x * (S zi (dualJ x) / dJ zi) = 0 := by
        rw [hg]
        simp
      rw [← h1]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
      rw [sum_comm, sum_eq_single_of_mem i hi fun j hj hji => by
        simp_rw [mul_assoc]
        rw [← mul_sum, hpair j hj hji, mul_zero]]
      simp_rw [mul_assoc]
      rw [mul_sum]
    exact (mul_eq_zero.mp key).resolve_right hself
  refine hli.finset_card_le_finrank.trans_eq ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end Modular

/-- **The rank of modular data and a pair of centralizing sets of labels.**  Let `M`, `dualJ`,
`oneJ`, `S`, `dJ` be modular data on a finite set `J` of labels over `ℂ`, with an associative
fusion rule, and `δ` a function with values at least `1` that is multiplicative for the fusion
rule (the Frobenius–Perron dimension).  Let `A` and `B` be sets of labels closed under the fusion
rule, `K` their intersection and `K'` the set of the labels that occur in a product of a label of
`A` and a label of `B`; suppose `K'` is closed under the fusion rule and the pair `(K, K')`
satisfies the conclusion of Müger's Lemma 2.13.  Then `J` has at most
`|A| |B| (∑ u ∈ K, δ u ^ 2) ^ 2` labels. -/
theorem card_le_card_mul_card_mul_sq {J : Type*} [Fintype J] [DecidableEq J]
    {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J ℂ} {dJ : J → ℂ} {δ : J → ℝ}
    (hdet : IsUnit S.det) (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hassoc : ∀ x y z t, ∑ w, M x y w * M w z t = ∑ w, M y z w * M x w t)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (M x y z : ℝ) * δ z) (hδ1 : ∀ x, 1 ≤ δ x)
    (hδdual : ∀ x, δ (dualJ x) = δ x)
    {A B K K' : Finset J}
    (hA : IsFusionClosed M dualJ oneJ (· ∈ A)) (hB : IsFusionClosed M dualJ oneJ (· ∈ B))
    (hK' : IsFusionClosed M dualJ oneJ (· ∈ K'))
    (hKAB : ∀ z, z ∈ K ↔ z ∈ A ∧ z ∈ B)
    (hK'AB : ∀ z, z ∈ K' ↔ ∃ a ∈ A, ∃ b ∈ B, M a b z ≠ 0)
    (hK : ∀ z, ∑ u ∈ K, dJ u * S z u = if z ∈ K' then dJ z * ∑ u ∈ K, dJ u ^ 2 else 0) :
    (Fintype.card J : ℝ) ≤ A.card * B.card * (∑ u ∈ K, δ u ^ 2) ^ 2 := by
  classical
  have hδpos : ∀ x, 0 < δ x := fun x => zero_lt_one.trans_le (hδ1 x)
  have h1K : oneJ ∈ K := (hKAB oneJ).2 ⟨hA.one_mem, hB.one_mem⟩
  have hF0 : 0 ≤ ∑ u ∈ K, δ u ^ 2 := sum_nonneg fun u _ => sq_nonneg _
  -- the restrictions to `K'` of the characters of the fusion rule
  let r : J → K' → ℂ := fun z x => S z x / dJ z
  -- the labels with a given restriction are at most `∑ u ∈ K, δ u ^ 2`
  have hfib : ∀ ρ ∈ univ.image r, ((univ.filter fun z => r z = ρ).card : ℝ) ≤
      ∑ u ∈ K, δ u ^ 2 := by
    intro ρ hρ
    obtain ⟨z₀, -, rfl⟩ := mem_image.mp hρ
    refine le_trans ?_ (card_filter_exists_ne_zero_le hfrobJ hcommJ hassoc hδ hδpos hδdual K z₀)
    have hsub : (univ.filter fun z => r z = r z₀) ⊆
        univ.filter fun z' => ∃ u ∈ K, M u z₀ z' ≠ 0 := fun z hz => by
      rw [mem_filter] at hz ⊢
      exact ⟨mem_univ _, exists_ne_zero_of_forall_div_eq hdet hdualJ hM1 hfrobJ hcommJ hS hsymm
        hone hSdual hdJ hdJdual hdJ1 h1K hK'.one_mem hK
        fun x hx => (congrFun hz.2 ⟨x, hx⟩).symm⟩
    exact_mod_cast card_le_card hsub
  calc (Fintype.card J : ℝ) = ((univ : Finset J).card : ℝ) := by rw [card_univ]
    _ = ∑ ρ ∈ univ.image r, ((univ.filter fun z => r z = ρ).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_image r univ
    _ ≤ ∑ ρ ∈ univ.image r, ∑ u ∈ K, δ u ^ 2 := sum_le_sum hfib
    _ = (univ.image r).card * ∑ u ∈ K, δ u ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K'.card * ∑ u ∈ K, δ u ^ 2 :=
        mul_le_mul_of_nonneg_right (by
          exact_mod_cast card_image_restrict_div_le hdualJ hfrobJ hcommJ hS hone hdJ hK') hF0
    _ ≤ A.card * B.card * (∑ u ∈ K, δ u ^ 2) * ∑ u ∈ K, δ u ^ 2 :=
        mul_le_mul_of_nonneg_right (card_le_card_mul_card_mul_sum_sq hfrobJ hcommJ hassoc hδ
          hδpos hA hB hKAB fun z hz => (hK'AB z).1 hz) hF0
    _ = A.card * B.card * (∑ u ∈ K, δ u ^ 2) ^ 2 := by ring

end ModularData
