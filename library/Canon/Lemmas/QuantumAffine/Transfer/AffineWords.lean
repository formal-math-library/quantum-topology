/-
Words in the generators of the nodes of the affine diagram inside the Borel algebra.
-/
import Canon.Lemmas.QuantumAffine.NodeZeroPairs
import Canon.Lemmas.QuantumAffine.Transfer.Bigrading

/-!
# Affine words in the Borel algebra

The Borel algebra is spanned by the monomials in the generators of the nodes of the affine diagram
times the monomials in the `k_i`.  A monomial has the weight `∑ ρ(o)` and the degree equal to the
number of its letters `0`, with `ρ(0) = -θ`, and these two determine the letters with their
multiplicities.

## Main statements

* `QuantumAffine.Loop.mem_span_words`: the spanning of a piece of the Borel algebra.
* `QuantumAffine.Loop.coe_eq_of_weight_eq`: weight and degree determine the letters.
-/

open Module

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The finite part of the simple root of a node of the affine diagram. -/
noncomputable def nodeRoot : Option I → I → ℤ
  | none => -C.highestRoot
  | some i => Pi.single i 1

/-- The degree of the generator of a node. -/
def nodeDegree : Option I → ℤ
  | none => 1
  | some _ => 0

/-- The monomial of a lattice element in the `k_i`, in the Borel algebra. -/
noncomputable def kBorel (μ : I → ℤ) : borel C q :=
  ⟨kmono C q μ, toLoop_kMonomial_mem_borel C q _⟩

variable {C q}

/-- The value of `kBorel`. -/
@[simp]
theorem coe_kBorel (μ : I → ℤ) : (kBorel C q μ : QuantumLoop C q) = kmono C q μ := rfl

/-- The monomial of zero. -/
@[simp]
theorem kBorel_zero : kBorel C q 0 = 1 :=
  Subtype.ext (by simp)

/-- The monomials multiply. -/
theorem kBorel_add (μ ν : I → ℤ) : kBorel C q (μ + ν) = kBorel C q μ * kBorel C q ν :=
  Subtype.ext (by simp [kmono_add])

/-- The monomial of an element of the lattice is a unit. -/
theorem kBorel_mul_neg (μ : I → ℤ) : kBorel C q μ * kBorel C q (-μ) = 1 := by
  rw [← kBorel_add, add_neg_cancel, kBorel_zero]

/-- The generators `k_i^s` are monomials. -/
theorem kBorel_single (s : ℤˣ) (i : I) :
    kBorel C q ((s : ℤ) • Pi.single i 1) = Borel.k C q s i := by
  refine Subtype.ext ?_
  rw [coe_kBorel, ← Pi.single_smul, smul_eq_mul, mul_one, kmono_single]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Units.val_one, zpow_one]
    rfl
  · rw [Units.val_neg, Units.val_one, zpow_neg_one]
    rfl

variable {e₀ : borel C q} {f₀ : QuantumLoop C q} (hpair : IsNodeZeroPair C q e₀ f₀)

include hpair in
/-- The generators of the nodes are homogeneous. -/
theorem nodeE_mem_piece (o : Option I) :
    (nodeE C q e₀ o : QuantumLoop C q) ∈ piece C q (nodeRoot C o) (nodeDegree o) := by
  cases o with
  | none =>
    obtain ⟨l, j, hpath, ⟨c, hc⟩, -, -⟩ := hpair
    exact hc ▸ Submodule.smul_mem _ _ (eZero_mem_piece hpath)
  | some i =>
    simpa [nodeE, nodeRoot, nodeDegree, Borel.e, xgen] using xgen_mem_piece (C := C) (q := q) 1 i 0

include hpair in
/-- A monomial in the generators of the nodes is homogeneous. -/
theorem prod_nodeE_mem_piece (w : List (Option I)) :
    ((w.map (nodeE C q e₀)).prod : QuantumLoop C q) ∈
      piece C q (w.map (nodeRoot C)).sum (w.map nodeDegree).sum := by
  rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
  exact prod_mem_piece _ _ _ (nodeE_mem_piece hpair) w

include hpair in
/-- A monomial in the `k_i` past the generator of a node. -/
theorem kBorel_mul_nodeE (μ : I → ℤ) (o : Option I) :
    kBorel C q μ * nodeE C q e₀ o =
      ((q ^ C.form μ (C.toWeight (nodeRoot C o)) : ℂˣ) : ℂ) • (nodeE C q e₀ o * kBorel C q μ) :=
  Subtype.ext <| by simpa using kmono_mul_of_mem μ (nodeE_mem_piece hpair o)

/-- The weight of a word, by the multiplicities of its letters. -/
theorem sum_nodeRoot_apply (w : List (Option I)) (i : I) :
    (w.map (nodeRoot C)).sum i = w.count (some i) - w.count none * C.highestRoot i := by
  induction w with
  | nil => simp
  | cons o w ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons, List.count_cons]
    cases o with
    | none => simp [nodeRoot]; ring
    | some l =>
      rcases eq_or_ne l i with rfl | hl
      · simp [nodeRoot]; ring
      · simp [nodeRoot, hl, hl.symm]

omit [Fintype I] in
/-- The degree of a word is the number of its letters `0`. -/
theorem sum_nodeDegree (w : List (Option I)) : (w.map nodeDegree).sum = w.count none := by
  induction w with
  | nil => simp
  | cons o w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    cases o <;> simp [nodeDegree, add_comm]

/-- **Weight and degree determine the letters with their multiplicities.** -/
theorem coe_eq_of_weight_eq {w w' : List (Option I)}
    (h : (w.map (nodeRoot C)).sum = (w'.map (nodeRoot C)).sum)
    (h' : (w.map nodeDegree).sum = (w'.map nodeDegree).sum) :
    (w : Multiset (Option I)) = w' := by
  rw [sum_nodeDegree, sum_nodeDegree, Nat.cast_inj] at h'
  refine Multiset.coe_eq_coe.2 (List.perm_iff_count.2 fun o => ?_)
  cases o with
  | none => exact h'
  | some i =>
    have := congrFun h i
    rw [sum_nodeRoot_apply, sum_nodeRoot_apply, h', sub_left_inj] at this
    exact_mod_cast this

variable (C q e₀) in
/-- The span of the monomials in the generators of the nodes times monomials in the `k_i`. -/
def wordSpan : Submodule ℂ (QuantumLoop C q) :=
  Submodule.span ℂ (Set.range fun p : List (Option I) × (I → ℤ) =>
    ((p.1.map (nodeE C q e₀)).prod : QuantumLoop C q) * kmono C q p.2)

include hpair in
/-- **The Borel algebra is spanned by the monomials.** -/
theorem borel_le_wordSpan (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    Subalgebra.toSubmodule (borel C q) ≤ wordSpan C q e₀ := by
  intro b hb
  suffices key : ∀ t ∈ wordSpan C q e₀, b * t ∈ wordSpan C q e₀ by
    rw [← mul_one b]
    exact key 1 (Submodule.subset_span ⟨([], 0), by simp⟩)
  rw [Subalgebra.mem_toSubmodule, borel] at hb
  have hgen : ∀ x : QuantumLoop C q,
      (∀ p : List (Option I) × (I → ℤ),
        x * (((p.1.map (nodeE C q e₀)).prod : QuantumLoop C q) * kmono C q p.2) ∈
          wordSpan C q e₀) →
      ∀ t ∈ wordSpan C q e₀, x * t ∈ wordSpan C q e₀ := fun x hx t ht => by
    refine (Submodule.span_le.2 ?_ : wordSpan C q e₀ ≤
      (wordSpan C q e₀).comap (LinearMap.mulLeft ℂ x)) ht
    rintro _ ⟨p, rfl⟩
    exact hx p
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    refine hgen b fun p => ?_
    rcases hb with ⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hpath, rfl⟩
    · rw [show toLoop C q (k C q s i) = kmono C q ((s : ℤ) • Pi.single i 1) from
        congrArg Subtype.val (kBorel_single s i).symm, ← mul_assoc,
        kmono_mul_of_mem _ (prod_nodeE_mem_piece hpair p.1), smul_mul_assoc, mul_assoc,
        ← Units.val_mul, ← kmono_add]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(p.1, (s : ℤ) • Pi.single i 1 + p.2), rfl⟩)
    · exact Submodule.subset_span ⟨(some i :: p.1, p.2), by simp [nodeE, Borel.e, mul_assoc]⟩
    · obtain ⟨l', j', hpath', ⟨c, hc⟩, -, -⟩ := hpair
      obtain ⟨d, hd⟩ := eZero_proportional hC hq hpath' hpath
      rw [hd, show toLoop C q (eZero C q l' j') = ((c⁻¹ : ℂˣ) : ℂ) • (e₀ : QuantumLoop C q) by
        rw [hc, smul_smul, Units.inv_mul, one_smul]]
      simp only [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(none :: p.1, p.2), by simp [nodeE, mul_assoc]⟩))
  | algebraMap c => intro t ht; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ ht
  | add a b _ _ iha ihb => intro t ht; rw [add_mul]; exact add_mem (iha t ht) (ihb t ht)
  | mul a b _ _ iha ihb => intro t ht; rw [mul_assoc]; exact iha _ (ihb t ht)

include hpair in
/-- **A homogeneous element of the Borel algebra is a combination of monomials of its weight and
degree.** -/
theorem mem_span_words (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {μ : I → ℤ} {n : ℤ}
    {b : QuantumLoop C q} (hb : b ∈ borel C q) (hp : b ∈ piece C q μ n) :
    b ∈ Submodule.span ℂ ((fun p : List (Option I) × (I → ℤ) =>
        ((p.1.map (nodeE C q e₀)).prod : QuantumLoop C q) * kmono C q p.2) ''
      {p | (p.1.map (nodeRoot C)).sum = μ ∧ (p.1.map nodeDegree).sum = n}) := by
  have h := mem_span_piece hC hq
    (fun p : List (Option I) × (I → ℤ) => ((p.1.map (nodeRoot C)).sum, (p.1.map nodeDegree).sum))
    _ (fun p => by
      simpa using mul_mem_piece (prod_nodeE_mem_piece hpair p.1) (kmono_mem_piece p.2))
    hp (borel_le_wordSpan hpair hC hq hb)
  simpa only [Prod.mk.injEq] using h

include hpair in
/-- A nonzero piece of the Borel algebra is of nonnegative degree and of weight at least `-nθ`. -/
theorem piece_nonneg_of_ne_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {μ : I → ℤ} {n : ℤ}
    {b : QuantumLoop C q} (hb : b ∈ borel C q) (hp : b ∈ piece C q μ n) (h0 : b ≠ 0) :
    0 ≤ n ∧ 0 ≤ μ + n • C.highestRoot := by
  have h := mem_span_words hpair hC hq hb hp
  by_contra hneg
  refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ h))
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  refine absurd ⟨?_, fun i => ?_⟩ hneg
  · rw [← h2, sum_nodeDegree]
    positivity
  · rw [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1, sum_nodeRoot_apply, ← h2,
      sum_nodeDegree, sub_add_cancel]
    positivity

end QuantumGroup.QuantumAffine.Loop
