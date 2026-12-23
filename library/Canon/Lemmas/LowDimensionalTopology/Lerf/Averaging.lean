/-
Averaging over shifts: level sets with few exits.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Interval.Finset.Nat

/-!
# Level sets of fibre counts

A finite set `R` of points of a `K`-set `X` is counted over the fibres of an equivariant map
`p : X → Y`.  For a finite set `S` of steps, the exits of all positive level sets of this count
number at most the exits of `R`.  Hence among the first `b` level sets one has at most a `b`-th
part of them.

For a subgroup with an element `t` of infinite order modulo finitely generated subgroups `B n`,
whose finite sets `R n` have exit at most linear in `n` and contain the translates of a set `G`
by many powers of `t`, this gives sets of bounded exit that swallow every finite part of `G`.

## Main results

* `LowDimensionalTopology.exists_levelSet_exits_le`
* `LowDimensionalTopology.exists_finite_bounded_exits`
* `LowDimensionalTopology.card_le_of_crossing`
-/

namespace LowDimensionalTopology

open Finset

variable {K X Y : Type*} [Group K] [MulAction K X] [MulAction K Y]

/-- The steps from `S` that lead out of `Ω`. -/
def exits (S : Finset K) (Ω : Set Y) : Set (K × Y) :=
  {e | e.1 ∈ S ∧ e.2 ∈ Ω ∧ e.1 • e.2 ∉ Ω}

/-- A finite set has finitely many exits. -/
theorem finite_exits (S : Finset K) {Ω : Set Y} (hΩ : Ω.Finite) : (exits S Ω).Finite :=
  (S.finite_toSet.prod hΩ).subset fun _ he => ⟨he.1, he.2.1⟩

/-- Over a point `y`, a step loses at most as many points of `R` as leave `R` along it. -/
theorem card_filter_le_card_filter_smul_add [DecidableEq X] [DecidableEq Y] {p : X → Y}
    (hp : ∀ (k : K) x, p (k • x) = k • p x) (R : Finset X) (s : K) (y : Y) :
    #{x ∈ R | p x = y} ≤ #{x ∈ R | p x = s • y} + #{x ∈ R | p x = y ∧ s • x ∉ R} := by
  have hle : #{x ∈ R | p x = y ∧ s • x ∈ R} ≤ #{x ∈ R | p x = s • y} := by
    refine card_le_card_of_injOn (fun x => s • x) ?_ fun a _ b _ h => MulAction.injective s h
    intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.2.2, by rw [hp, hx.2.1]⟩
  have hsplit := card_filter_add_card_filter_not (s := {x ∈ R | p x = y}) (fun x => s • x ∈ R)
  simp only [filter_filter] at hsplit
  omega

/-- Among the first `b` level sets of the fibre count of a finite set `R`, one has at most the
`b`-th part of the exits of `R`. -/
theorem exists_levelSet_exits_le [DecidableEq Y] {p : X → Y}
    (hp : ∀ (k : K) x, p (k • x) = k • p x) (S : Finset K) (R : Finset X) {b : ℕ} (hb : 0 < b) :
    ∃ j ∈ Finset.Icc 1 b,
      b * (exits S {y | j ≤ #{x ∈ R | p x = y}}).ncard ≤ (exits S (R : Set X)).ncard := by
  classical
  set f : Y → ℕ := fun y => #{x ∈ R | p x = y} with hf
  set lost : K × Y → Finset X := fun e => {x ∈ R | p x = e.2 ∧ e.1 • x ∉ R} with hlost
  set E : ℕ → Finset (K × Y) := fun j =>
    {e ∈ S ×ˢ R.image p | j ≤ f e.2 ∧ f (e.1 • e.2) < j} with hE
  have hEeq : ∀ j, 1 ≤ j → exits S {y | j ≤ f y} = E j := by
    intro j hj
    ext ⟨s, y⟩
    simp only [exits, Set.mem_ofPred_eq, hE, coe_filter, mem_product, not_le]
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2.1, h.2.2⟩, fun h => ⟨h.1.1, h.2.1, h.2.2⟩⟩
    obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le hj h.2.1)
    rw [mem_filter] at hx
    exact mem_image.2 ⟨x, hx.1, hx.2⟩
  have hper : ∀ e : K × Y,
      #{j ∈ Finset.Icc 1 b | j ≤ f e.2 ∧ f (e.1 • e.2) < j} ≤ #(lost e) := by
    intro e
    refine le_trans (card_le_card (t := Finset.Ioc (f (e.1 • e.2)) (f e.2)) fun j hj => ?_) ?_
    · simp only [mem_filter] at hj
      exact Finset.mem_Ioc.2 ⟨hj.2.2, hj.2.1⟩
    · have := card_filter_le_card_filter_smul_add hp R e.1 e.2
      simp only [Nat.card_Ioc, hf, hlost]
      omega
  have hexR : exits S (R : Set X) = ↑({e ∈ S ×ˢ R | e.1 • e.2 ∉ R} : Finset (K × X)) := by
    ext ⟨s, x⟩
    simp [exits, and_assoc]
  have hsum : ∑ e ∈ S ×ˢ R.image p, #(lost e) = (exits S (R : Set X)).ncard := by
    rw [hexR, Set.ncard_coe_finset, card_eq_sum_card_fiberwise
      (f := fun e : K × X => (e.1, p e.2)) (t := S ×ˢ R.image p)]
    · refine sum_congr rfl fun e he => ?_
      refine card_bij (fun x _ => (e.1, x)) ?_ ?_ ?_
      · intro x hx
        simp only [hlost, mem_filter] at hx
        simp [hx, (mem_product.1 he).1]
      · intro a _ a' _ h
        exact (Prod.ext_iff.1 h).2
      · intro x hx
        simp only [mem_filter, mem_product] at hx
        obtain ⟨⟨⟨-, hxR⟩, hout⟩, heq⟩ := hx
        obtain ⟨h1, h2⟩ : x.1 = e.1 ∧ p x.2 = e.2 := Prod.ext_iff.1 heq
        rw [h1] at hout
        exact ⟨x.2, by simp [hlost, hxR, hout, h2], Prod.ext h1.symm rfl⟩
    · intro e he
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at he
      exact mem_product.2 ⟨he.1.1, mem_image_of_mem p he.1.2⟩
  have htot : ∑ j ∈ Finset.Icc 1 b, #(E j) ≤ (exits S (R : Set X)).ncard := by
    calc ∑ j ∈ Finset.Icc 1 b, #(E j)
        = ∑ e ∈ S ×ˢ R.image p, #{j ∈ Finset.Icc 1 b | j ≤ f e.2 ∧ f (e.1 • e.2) < j} :=
          by simp only [hE, card_filter]; exact sum_comm
      _ ≤ _ := (sum_le_sum fun e _ => hper e).trans hsum.le
  obtain ⟨j, hj, hmin⟩ := (Finset.Icc 1 b : Finset ℕ).exists_min_image (fun j => #(E j))
    (Finset.nonempty_Icc.2 hb)
  refine ⟨j, hj, ?_⟩
  rw [hEeq j (Finset.mem_Icc.1 hj).1, Set.ncard_coe_finset]
  calc b * #(E j) = ∑ _i ∈ Finset.Icc 1 b, #(E j) := by simp
    _ ≤ ∑ i ∈ Finset.Icc 1 b, #(E i) := sum_le_sum hmin
    _ ≤ _ := htot

/-- **Averaging over shifts.** Let `t` lie in `H` and let the subgroups `B n ≤ H` lie in the
kernel of a homomorphism that does not kill any nontrivial power of `t`.  Suppose finite sets `R n`
of cosets of `B n` have at most `κ * (n + 1)` exits, project into `G'`, and contain, for every
element `g` of `G`, the cosets of `g * t ^ -(m + j)` for all `j` with `j + 2 * m ≤ n`, for some
`m`.  Then every finite part of `G` lies in a finite subset of `G'` with at most `4 * κ` exits. -/
theorem exists_finite_bounded_exits {H : Subgroup K} {Q : Type*} [Group Q] (φ : K →* Q) {t : K}
    (ht : t ∈ H) (hinj : Function.Injective fun j : ℕ => φ t ^ j) (B : ℕ → Subgroup K)
    (hB : ∀ n, B n ≤ H ⊓ φ.ker) (S : Finset K) (R : ∀ n, Finset (K ⧸ B n)) {κ : ℕ}
    (hκ : ∀ n, (exits S (R n : Set (K ⧸ B n))).ncard ≤ κ * (n + 1)) {G : Set K}
    (hG : ∀ g ∈ G, ∃ m, ∀ n j, j + 2 * m ≤ n →
      ((g * (t ^ (m + j))⁻¹ : K) : K ⧸ B n) ∈ R n) {G' : Set (K ⧸ H)}
    (hG' : ∀ n, ∀ x ∈ R n,
      Subgroup.quotientMapOfLE ((hB n).trans inf_le_left) x ∈ G')
    {F : Finset K} (hF : ↑F ⊆ G) :
    ∃ Ω : Set (K ⧸ H), Ω.Finite ∧ (∀ g ∈ F, (g : K ⧸ H) ∈ Ω) ∧ Ω ⊆ G' ∧
      (exits S Ω).ncard ≤ 4 * κ := by
  classical
  choose m hm using fun g : F => hG g.1 (hF g.2)
  obtain ⟨M, hM⟩ : ∃ M, ∀ g : F, m g ≤ M := ⟨univ.sup m, fun g => le_sup (mem_univ g)⟩
  set N := M + 1
  set n := 3 * N
  set p := Subgroup.quotientMapOfLE ((hB n).trans inf_le_left) with hpdef
  have hp : ∀ (k : K) x, p (k • x) = k • p x := by
    intro k x
    induction x using QuotientGroup.induction_on with
    | H a => rfl
  obtain ⟨j, hj, hexit⟩ := exists_levelSet_exits_le hp S (R n) (b := N) (Nat.succ_pos _)
  rw [Finset.mem_Icc] at hj
  refine ⟨{y | j ≤ #{x ∈ R n | p x = y}}, ?_, fun g hg => ?_, fun y hy => ?_, ?_⟩
  · refine ((R n).image p).finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le hj.1 hy)
    rw [mem_filter] at hx
    exact mem_coe.2 (mem_image.2 ⟨x, hx.1, hx.2⟩)
  · refine le_trans hj.2 (le_trans (card_range N).ge ?_)
    refine card_le_card_of_injOn
      (fun i => ((g * (t ^ (m ⟨g, hg⟩ + i))⁻¹ : K) : K ⧸ B n)) ?_ ?_
    · intro i hi
      simp only [coe_range, Set.mem_Iio] at hi
      have hmM := hM ⟨g, hg⟩
      refine mem_filter.2 ⟨hm ⟨g, hg⟩ n i (by omega), ?_⟩
      change ((g * (t ^ (m ⟨g, hg⟩ + i))⁻¹ : K) : K ⧸ H) = g
      exact QuotientGroup.eq.2 (by simpa using H.pow_mem ht _)
    · intro a _ a' _ h
      have hker := ((hB n) (QuotientGroup.eq.1 h)).2
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, SetLike.mem_coe,
        Subgroup.mem_toSubmonoid, MonoidHom.mem_ker, map_mul, map_inv, map_pow,
        mul_inv_eq_one] at hker
      have : m ⟨g, hg⟩ + a = m ⟨g, hg⟩ + a' := hinj hker
      omega
  · obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le hj.1 hy)
    rw [mem_filter] at hx
    exact hx.2 ▸ hG' n x hx.1
  · refine Nat.le_of_mul_le_mul_left (hexit.trans ((hκ n).trans ?_)) (Nat.succ_pos M)
    rw [mul_left_comm (M + 1), mul_comm _ κ, mul_comm 4, mul_assoc]
    exact Nat.mul_le_mul_left κ (by omega)

/-- Disjoint infinite step-connected sets that all meet `G` are no more than the number of exits
that finite parts of `G` can be swallowed with. -/
theorem card_le_of_crossing (S : Finset K) {G : Set Y} {A : ℕ}
    (h : ∀ F : Finset Y, ↑F ⊆ G → ∃ Ω : Set Y, Ω.Finite ∧ ↑F ⊆ Ω ∧ (exits S Ω).ncard ≤ A)
    {ι : Type*} [Fintype ι] (Z : ι → Set Y) (hdisj : Pairwise fun i j => Disjoint (Z i) (Z j))
    (hmeet : ∀ i, (Z i ∩ G).Nonempty) (hinf : ∀ i, (Z i).Infinite)
    (hconn : ∀ i, ∀ P : Set Y, (P ∩ Z i).Nonempty → ¬ Z i ⊆ P →
      ∃ s ∈ S, ∃ y ∈ P ∩ Z i, s • y ∈ Z i ∧ s • y ∉ P) :
    Fintype.card ι ≤ A := by
  classical
  choose a ha using hmeet
  obtain ⟨Ω, hfin, hFΩ, hA⟩ := h (univ.image a) (by simpa [Set.range_subset_iff] using
    fun i => (ha i).2)
  choose s hs y hy _ hout using fun i => hconn i Ω
    ⟨a i, hFΩ (mem_coe.2 (mem_image_of_mem a (mem_univ i))), (ha i).1⟩
    fun hsub => hinf i (hfin.subset hsub)
  have hsub : Set.range (fun i => (s i, y i)) ⊆ exits S Ω := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hs i, (hy i).1, hout i⟩
  have hinj : Function.Injective fun i => (s i, y i) := by
    intro i j hij
    by_contra hne
    have hyij : y i = y j := (Prod.ext_iff.1 hij).2
    exact Set.disjoint_left.1 (hdisj hne) (hy i).2 (hyij ▸ (hy j).2)
  calc Fintype.card ι = (Set.range fun i => (s i, y i)).ncard := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
    _ ≤ _ := (Set.ncard_le_ncard hsub (finite_exits S hfin)).trans hA

end LowDimensionalTopology
