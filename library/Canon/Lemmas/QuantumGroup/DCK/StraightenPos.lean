/-
The product of two PBW monomials of the positive part, modulo smaller monomials.
-/
import Canon.Lemmas.QuantumGroup.DCK.PosBasis
import Canon.Lemmas.QuantumGroup.MonomialSpan
import Canon.Lemmas.QuantumGroup.PBW.MonomialForm
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Order.PiLex

/-!
# Products of PBW monomials of the positive part

Let `u` be a reduced word with roots `γ_r`.  For exponents `a` and `b` the product `E^a E^b` is
`q ^ wordTwist u a b • E^(a + b)` modulo monomials `E^c` of the same degree with `c` smaller than
`a + b` in the lexicographic order in which the first position is the most significant.

## Main definitions

* `CartanDatum.wordWeight`: the degree `∑ a_r γ_r` of an exponent.
* `CartanDatum.wordTwist`: the exponent `-∑_{r < s} a_s b_r (γ_r, γ_s)`.

## Main results

* `Uq.monoInc_mul_sub_mem`: the straightening of `E^a E^b`.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The degree `∑ r, a r • γ_r` of an exponent of the monomials of a word. -/
def wordWeight (u : List I) : (Fin u.length → ℕ) →+ (I →₀ ℤ) where
  toFun a := ∑ r, a r • C.wordRoot u r
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

/-- The degree of an exponent, unfolded. -/
theorem wordWeight_apply (u : List I) (a : Fin u.length → ℕ) :
    C.wordWeight u a = ∑ r, a r • C.wordRoot u r := rfl

/-- The degree of an exponent of `i :: u`. -/
theorem wordWeight_cons (i : I) (u : List I) (a : Fin (u.length + 1) → ℕ) :
    C.wordWeight (i :: u) a =
      a 0 • Finsupp.single i 1 +
        C.rootLatticeReflection i (C.wordWeight u fun r => a r.succ) := by
  have h0 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = Finsupp.single i 1 :=
    C.wordRoot_zero i u
  rw [wordWeight_apply]
  show (∑ r : Fin (u.length + 1), a r • C.wordRoot (i :: u) r) = _
  rw [Fin.sum_univ_succ, wordWeight_apply, map_sum]
  refine congr_arg₂ (· + ·) (by rw [h0]) (Finset.sum_congr rfl fun r _ => ?_)
  rw [wordRoot_cons_succ, map_nsmul]

/-- The exponent `-∑_{r < s} a_s b_r (γ_r, γ_s)` of the scalar in `E^a E^b`. -/
def wordTwist (u : List I) (a b : Fin u.length → ℕ) : ℤ :=
  -∑ r, ∑ s, if r < s then (a s : ℤ) * b r * C.latticeForm (C.wordRoot u r) (C.wordRoot u s) else 0

/-- The twist of `i :: u`, in terms of that of `u`. -/
theorem wordTwist_cons (i : I) (u : List I) (a b : Fin (u.length + 1) → ℕ) :
    C.wordTwist (i :: u) a b =
      (b 0 : ℤ) * C.latticeForm (Finsupp.single i 1) (C.wordWeight u fun r => a r.succ) +
        C.wordTwist u (fun r => a r.succ) fun r => b r.succ := by
  have h0 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = Finsupp.single i 1 :=
    C.wordRoot_zero i u
  have hs : C.rootLatticeReflection i (Finsupp.single i 1) = -Finsupp.single i 1 := by
    rw [rootLatticeReflection_apply, simpleCoroot_single, C.cartan_diag, ← Finsupp.single_sub,
      ← Finsupp.single_neg]
    norm_num
  have hneg : ∀ ν, C.latticeForm (Finsupp.single i 1) (C.rootLatticeReflection i ν) =
      -C.latticeForm (Finsupp.single i 1) ν := by
    intro ν
    have h := C.latticeForm_rootLatticeReflection i (Finsupp.single i 1) ν
    rw [hs, map_neg, AddMonoidHom.neg_apply] at h
    rw [← h, neg_neg]
  simp only [wordTwist]
  show (-∑ r : Fin (u.length + 1), ∑ s : Fin (u.length + 1), if r < s then
    (a s : ℤ) * b r * C.latticeForm (C.wordRoot (i :: u) r) (C.wordRoot (i :: u) s) else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.succ_pos, ↓reduceIte, lt_self_iff_false,
    Fin.succ_lt_succ_iff, Fin.not_lt_zero, zero_add, h0, wordRoot_cons_succ, hneg,
    latticeForm_rootLatticeReflection, wordWeight_apply, map_sum, map_nsmul]
  rw [neg_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun s _ => ?_) rfl
  rw [nsmul_eq_mul]
  ring

end CartanDatum

namespace Uq

open OrderedMonomial

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The pairing of the datum as the invariant form. -/
theorem latticeForm_single_left_eq_pairing (i : I) (μ : I →₀ ℤ) :
    C.latticeForm (Finsupp.single i 1) μ = (RootDatum.rootLattice C).pairing i μ := by
  rw [C.latticeForm_single_left, one_mul, rootLattice_pairing_eq]

/-- The exponent in `K_μ x = q ^ e • x K_μ` is the invariant form. -/
theorem sum_mul_pairing_eq_latticeForm (ν μ : I →₀ ℤ) :
    (ν.sum fun j n => n * (RootDatum.rootLattice C).pairing j μ) = C.latticeForm ν μ := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), hf, hg,
      map_add, AddMonoidHom.add_apply]
  | single j n =>
    rw [Finsupp.sum_single_index (zero_mul _), C.latticeForm_single_left, rootLattice_pairing_eq]

variable [DecidableEq I]

/-- A homogeneous element in the span of homogeneous elements is in the span of those of its
degree. -/
theorem mem_span_image_of_mem_gradedPart {M : Type*} (f : M → Uq k q (RootDatum.rootLattice C))
    (d : M → I →₀ ℤ) (hf : ∀ m, f m ∈ gradedPart k q (RootDatum.rootLattice C) (d m))
    (s : Set M) {ν : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ Submodule.span k (f '' s))
    (hν : x ∈ gradedPart k q (RootDatum.rootLattice C) ν) :
    x ∈ Submodule.span k (f '' {m | m ∈ s ∧ d m = ν}) := by
  have key : ∀ y ∈ Submodule.span k (f '' s),
      degreeProj k q (RootDatum.rootLattice C) ν y ∈
        Submodule.span k (f '' {m | m ∈ s ∧ d m = ν}) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      rw [degreeProj_of_mem k q _ (hf m)]
      split_ifs with h
      · exact Submodule.subset_span ⟨m, ⟨hm, h⟩, rfl⟩
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy
  have h := key x hx
  rwa [degreeProj_of_mem k q _ hν, if_pos rfl] at h

/-- A homogeneous element of `U⁺` is a combination of the products of the `E_i` of its
degree. -/
theorem mem_monomialSpan_E_of_mem_posPart {ν : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ posPart k q (RootDatum.rootLattice C))
    (hν : x ∈ gradedPart k q (RootDatum.rootLattice C) ν) :
    x ∈ monomialSpan k q C (E k q (RootDatum.rootLattice C)) ν := by
  have hall : x ∈ Submodule.span k
      ((fun l : List I => (l.map (E k q (RootDatum.rootLattice C))).prod) '' Set.univ) := by
    clear hν
    rw [Set.image_univ]
    rw [← Subalgebra.mem_toSubmodule, ← posSub_eq_posPart] at hx
    obtain ⟨c, rfl⟩ := hx
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single l a =>
      rw [Words.eval_single]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨l, rfl⟩)
  refine Submodule.span_mono ?_ (mem_span_image_of_mem_gradedPart _
    (fun l : List I => (l.map (RootDatum.rootLattice C).root).sum)
    (fun l => prod_E_mem_gradedPart q (RootDatum.rootLattice C) l) _ hall hν)
  rintro _ ⟨l, ⟨-, hl⟩, rfl⟩
  exact ⟨l, hl, rfl⟩

variable [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The monomial of an exponent is homogeneous of the degree of the exponent. -/
theorem monoInc_mem_gradedPart (u : List I) (a : Fin u.length → ℕ) :
    monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a ∈
      gradedPart k q (RootDatum.rootLattice C) (C.wordWeight u a) := by
  rw [CartanDatum.wordWeight_apply]
  exact monoInc_mem_graded C (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq)
    (gradedPart k q (RootDatum.rootLattice C)) (E_mem_gradedPart k q (RootDatum.rootLattice C))
    (fun i μ x hx => braid_mem_gradedPart hC hq i hx) u a

/-- The monomials of a reduced word lie in `U⁺`. -/
theorem monoInc_mem_posPart {u : List I} (hu : C.IsReducedWord u) (a : Fin u.length → ℕ) :
    monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a ∈
      posPart k q (RootDatum.rootLattice C) :=
  (pbw_reducedWord hC hq hu).2.le_posPart (Submodule.subset_span ⟨a, rfl⟩)

/-- Moving `E_i ^ m` to the left of `T_i b`, modulo lower powers of `E_i`. -/
theorem map_mul_E_pow_sub_mem {i : I} {B : Subalgebra k (Uq k q (RootDatum.rootLattice C))}
    (hB : IsDerStable q C B) (hBL : ∀ b ∈ B, b ∈ kerL q (RootDatum.rootLattice C) i)
    {b : Uq k q (RootDatum.rootLattice C)} (hb : b ∈ B) {ν : I →₀ ℤ}
    (hν : b ∈ gradedPart k q (RootDatum.rootLattice C) ν) (m : ℕ) :
    braidHomFamily hC hq i b * E k q (RootDatum.rootLattice C) i ^ m -
      ((q ^ ((m : ℤ) * C.latticeForm (Finsupp.single i 1) ν) : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) i ^ m * braidHomFamily hC hq i b) ∈
      Submodule.span k {z | ∃ j, j < m ∧ ∃ c ∈ B,
        z = E k q (RootDatum.rootLattice C) i ^ j * braidHomFamily hC hq i c} := by
  have hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 :=
    fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx
  set p : ℤ := C.latticeForm (Finsupp.single i 1) ν with hp
  set x := E k q (RootDatum.rootLattice C) i with hx
  set T := braid k q hC hq i with hT
  -- one step, with the scalar
  obtain ⟨b', hb', e1⟩ : ∃ b' ∈ B, T b * x = ((q ^ p : kˣ) : k) • (x * T b) + T b' := by
    have hc : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) b =
        ((q ^ p : kˣ) : k) • b := by
      rw [hp, latticeForm_single_left_eq_pairing]
      exact conjK_root_eq_smul i hν
    have hb1 : ((q ^ p : kˣ) : k) • b ∈ B := B.smul_mem hb _
    have h2 := E_mul_map_eq (isBraidOp_braid hC hq i) hq hrad hBL hb1
    rw [show conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)
      (((q ^ p : kˣ) : k) • b) = b by rw [← hc, conjK_neg_conjK], map_smul, mul_smul_comm] at h2
    exact ⟨_, neg_mem (B.smul_mem (hB.conjK_mem _ (hB.derRU_mem i _ hb1)) _), by
      rw [h2, map_neg, add_neg_cancel_right]⟩
  show T b * x ^ m - ((q ^ ((m : ℤ) * p) : kˣ) : k) • (x ^ m * T b) ∈
    Submodule.span k {z | ∃ j, j < m ∧ ∃ c ∈ B, z = x ^ j * T c}
  induction m with
  | zero => simp
  | succ m ih =>
    set W : ℕ → Submodule k (Uq k q (RootDatum.rootLattice C)) := fun n =>
      Submodule.span k {z | ∃ j, j < n ∧ ∃ c ∈ B, z = x ^ j * T c}
    have hW : ∀ z ∈ W m, z * x ∈ W (m + 1) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, hj, c, hc, rfl⟩ := hz
        obtain ⟨c₁, hc₁, c₂, hc₂, e⟩ :=
          exists_map_mul_E (isBraidOp_braid hC hq i) hq hrad hB hBL hc
        rw [mul_assoc, e, mul_add, ← mul_assoc, ← pow_succ]
        exact add_mem (Submodule.subset_span ⟨j + 1, by omega, c₁, hc₁, rfl⟩)
          (Submodule.subset_span ⟨j, by omega, c₂, hc₂, rfl⟩)
      | zero => rw [zero_mul]; exact zero_mem _
      | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
      | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy
    have hsc : ((q ^ (((m + 1 : ℕ) : ℤ) * p) : kˣ) : k) =
        ((q ^ ((m : ℤ) * p) : kˣ) : k) * ((q ^ p : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      push_cast
      ring_nf
    have e : T b * x ^ (m + 1) - ((q ^ (((m + 1 : ℕ) : ℤ) * p) : kˣ) : k) • (x ^ (m + 1) * T b) =
        (T b * x ^ m - ((q ^ ((m : ℤ) * p) : kˣ) : k) • (x ^ m * T b)) * x +
          ((q ^ ((m : ℤ) * p) : kˣ) : k) • (x ^ m * T b') := by
      rw [hsc, pow_succ, ← mul_assoc, sub_mul, smul_mul_assoc, mul_assoc (x ^ m) (T b) x, e1,
        mul_add, mul_smul_comm, smul_add, smul_smul]
      simp only [mul_assoc]
      abel
    rw [e]
    exact add_mem (hW _ ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, by omega, b', hb', rfl⟩))

/-- A product of monomials of `i :: u` with a smaller first exponent is a combination of
monomials smaller in the lexicographic order. -/
theorem E_pow_mul_map_mem_span {i : I} {u : List I} {m : ℕ}
    {c : Uq k q (RootDatum.rootLattice C)}
    (hc : c ∈ Submodule.span k (Set.range
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u)))
    {d : Fin (u.length + 1) → ℕ} (hm : m < d 0) :
    E k q (RootDatum.rootLattice C) i ^ m * braidHomFamily hC hq i c ∈ Submodule.span k
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) (i :: u) ''
        {e | toLex e < toLex d}) := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, rfl⟩ := hy
    refine Submodule.subset_span ⟨Fin.cons m e, ?_, ?_⟩
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using hm⟩
    · rw [monoInc_cons]
      simp
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, mul_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ a hy

/-- A product of monomials of `i :: u` with the same first exponent and a smaller rest is a
combination of monomials smaller in the lexicographic order. -/
theorem E_pow_mul_map_mem_span_of_tail {i : I} {u : List I}
    {c : Uq k q (RootDatum.rootLattice C)} {d : Fin (u.length + 1) → ℕ}
    (hc : c ∈ Submodule.span k
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u ''
        {e | toLex e < toLex fun r => d r.succ})) :
    E k q (RootDatum.rootLattice C) i ^ d 0 * braidHomFamily hC hq i c ∈ Submodule.span k
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) (i :: u) ''
        {e | toLex e < toLex d}) := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, ⟨r, hr1, hr2⟩, rfl⟩ := hy
    refine Submodule.subset_span ⟨Fin.cons (d 0) e, ⟨r.succ, fun j hj => ?_, by simpa using hr2⟩,
      ?_⟩
    · cases j using Fin.cases with
      | zero => simp
      | succ j => simpa using hr1 j (Fin.succ_lt_succ_iff.mp hj)
    · rw [monoInc_cons]
      simp
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, mul_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ a hy

/-- The straightening of `E^a E^b` in the monomials of a reduced word. -/
theorem monoInc_mul_sub_mem_span_lex : ∀ {u : List I}, C.IsReducedWord u →
    ∀ a b : Fin u.length → ℕ,
      monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a *
          monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u b -
        ((q ^ C.wordTwist u a b : kˣ) : k) •
          monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u (a + b) ∈
      Submodule.span k (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u ''
        {c | toLex c < toLex (a + b)}) := by
  intro u
  induction u with
  | nil =>
    intro _ a b
    simp [monoInc, CartanDatum.wordTwist]
  | cons i u ih =>
    intro hu a b
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu
    obtain ⟨-, B, hB, hBe⟩ := pbw_reducedWord hC hq hu'
    have hBmem : ∀ y, y ∈ B ↔ y ∈ Submodule.span k (Set.range
        (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u)) := fun y => by
      rw [← hBe]; rfl
    have hBL : ∀ y ∈ B, y ∈ kerL q (RootDatum.rootLattice C) i := fun y hy =>
      span_monoInc_le_kerL hC hq hu ((hBmem y).mp hy)
    set a' : Fin u.length → ℕ := fun r => a r.succ with ha'
    set b' : Fin u.length → ℕ := fun r => b r.succ with hb'
    set M := monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u with hM
    set x := E k q (RootDatum.rootLattice C) i with hx
    set T := braidHomFamily hC hq i with hT
    have hMB : ∀ e, M e ∈ B := fun e => (hBmem _).mpr (Submodule.subset_span ⟨e, rfl⟩)
    set S := Submodule.span k
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) (i :: u) ''
        {c | toLex c < toLex (a + b)}) with hS
    set p : ℤ := (b 0 : ℤ) * C.latticeForm (Finsupp.single i 1) (C.wordWeight u a') with hp
    have h1 : x ^ a 0 * (T (M a') * x ^ b 0 -
        ((q ^ p : kˣ) : k) • (x ^ b 0 * T (M a'))) * T (M b') ∈ S := by
      have hstep := map_mul_E_pow_sub_mem hC hq hB hBL (hMB a')
        (monoInc_mem_gradedPart hC hq u a') (b 0)
      refine Submodule.span_induction (p := fun z _ => x ^ a 0 * z * T (M b') ∈ S) ?_ ?_ ?_ ?_
        hstep
      · rintro _ ⟨j, hj, c, hc, rfl⟩
        rw [← mul_assoc, ← pow_add, mul_assoc, ← map_mul]
        exact E_pow_mul_map_mem_span hC hq ((hBmem _).mp (mul_mem hc (hMB b')))
          (by show a 0 + j < a 0 + b 0; omega)
      · rw [mul_zero, zero_mul]; exact zero_mem _
      · intro y z _ _ hy hz; rw [mul_add, add_mul]; exact add_mem hy hz
      · intro c y _ hy; rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hy
    have h2 : x ^ (a + b) 0 * T (M a' * M b' -
        ((q ^ C.wordTwist u a' b' : kˣ) : k) • M (a' + b')) ∈ S :=
      E_pow_mul_map_mem_span_of_tail hC hq (d := a + b) (ih hu' a' b')
    have key : monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) (i :: u) a *
          monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) (i :: u) b -
        ((q ^ C.wordTwist (i :: u) a b : kˣ) : k) •
          monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) (i :: u) (a + b) =
      x ^ a 0 * (T (M a') * x ^ b 0 - ((q ^ p : kˣ) : k) • (x ^ b 0 * T (M a'))) * T (M b') +
        ((q ^ p : kˣ) : k) • (x ^ (a + b) 0 * T (M a' * M b' -
          ((q ^ C.wordTwist u a' b' : kˣ) : k) • M (a' + b'))) := by
      have hab : (fun r : Fin u.length => (a + b) r.succ) = a' + b' := rfl
      rw [monoInc_cons, monoInc_cons, monoInc_cons, C.wordTwist_cons, zpow_add, Units.val_mul,
        map_sub, map_smul, map_mul, show (a + b) 0 = a 0 + b 0 from rfl, ← hx, ← hT, ← hM, hab,
        ← hp]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, pow_add,
        mul_assoc]
      abel
    rw [key]
    exact add_mem h1 (Submodule.smul_mem _ _ h2)

/-- **The straightening of `E^a E^b`**: `q ^ wordTwist u a b • E^(a + b)` modulo monomials of
the same degree that are lexicographically smaller. -/
theorem monoInc_mul_sub_mem {u : List I} (hu : C.IsReducedWord u) (a b : Fin u.length → ℕ) :
    monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a *
        monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u b -
      ((q ^ C.wordTwist u a b : kˣ) : k) •
        monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u (a + b) ∈
    Submodule.span k (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u ''
      {c | toLex c < toLex (a + b) ∧ C.wordWeight u c = C.wordWeight u a + C.wordWeight u b}) := by
  refine mem_span_image_of_mem_gradedPart _ (C.wordWeight u) (monoInc_mem_gradedPart hC hq u) _
    (monoInc_mul_sub_mem_span_lex hC hq hu a b) ?_
  refine Submodule.sub_mem _ (SetLike.mul_mem_graded (monoInc_mem_gradedPart hC hq u a)
    (monoInc_mem_gradedPart hC hq u b)) (Submodule.smul_mem _ _ ?_)
  rw [← map_add]
  exact monoInc_mem_gradedPart hC hq u (a + b)

end Uq

end QuantumGroup
