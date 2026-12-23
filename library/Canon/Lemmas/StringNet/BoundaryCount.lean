import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.StringNet.LoopAlgebra
import Canon.Lemmas.StringNet.Mirror
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.StringNet.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Counting the labellings of a boundary

Let `C` be a spherical fusion category over an algebraically closed field, with classes of simple
objects `a` of dimensions `d a` and `D = ∑ a, d a ^ 2`. For a word of `n` strands with fixed signs
and labels `q`, let `N q` be the dimension of the space of morphisms from the unit object to the
product of the signed labels. The sum of `N q * ∏ j, d (q j)` over all labels is `D ^ (n - 1)`,
and over the labels with a given value `i` at a given strand it is `d i ^ 2 * D ^ (n - 2)`. Hence
the distribution that takes the value `(∏ j, d (q j)) / D ^ (n - 1)` with multiplicity `N q` has
the Shannon entropy `n * (log D - ∑ i, d i ^ 2 / D * log (d i)) - log D`.

## Main results

* `StringNet.finrank_hom_tensor_eq_sum_simpleClass`: the second factor of a product may be
  decomposed into simple objects.
* `StringNet.sum_finrank_unit_hom_mul_prod`: the sum over all labels.
* `StringNet.sum_finrank_unit_hom_mul_prod_of_eq`: the sum over the labels with a fixed strand.
* `StringNet.sum_mul_negMulLog_of_marginals`: the entropy of a product distribution with these
  marginals.
* `StringNet.sum_finrank_unit_hom_mul_negMulLog`: the entropy of the boundary labellings.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat Autonomous

section Count

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusion k C]

/-- In a fusion category over an algebraically closed field, `dim Hom(A, X ⊗ W)` is the sum over
the classes `c` of simple objects of `dim Hom(A, X ⊗ c)` times `dim Hom(c, W)`. -/
theorem finrank_hom_tensor_eq_sum_simpleClass [Fintype (SimpleClass C)] (A X W : C) :
    Module.finrank k (A ⟶ X ⊗ W) = ∑ c : SimpleClass C,
      Module.finrank k (A ⟶ X ⊗ c.out) * Module.finrank k (c.out ⟶ W) := by
  have h : ∀ Z : C, Module.finrank k (A ⟶ X ⊗ Z) = Module.finrank k ((Xᘁ : C) ⊗ A ⟶ Z) :=
    fun Z => (tensorLeftHomLinearEquiv (k := k) A X (Xᘁ : C) Z).finrank_eq.symm
  rw [h, finrank_hom_eq_sum_simpleClass k (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C))]
  exact Finset.sum_congr rfl fun c _ => by rw [h]

variable [PivotalCategoryB C] [IsSpherical C] [Fintype (SimpleClass C)]

/-- The regular element is invariant under signs: the sum over the classes `a` of the dimension of
`a` times `dim Hom(b, a ⊗ Y)`, with `a` signed, is the product of the dimensions of `Y` and
`b`. -/
theorem sum_scalarDim_mul_finrank_signed_tensor (s : Bool) (b : SimpleClass C) (Y : C) :
    ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out *
        (Module.finrank k (b.out ⟶ signed s a.out ⊗ Y) : k) =
      PivotalCategoryB.scalarDim k Y * PivotalCategoryB.scalarDim k b.out := by
  cases s with
  | true => exact sum_scalarDim_mul_finrank_tensor_right k b Y
  | false =>
    rw [← sum_scalarDim_mul_finrank_tensor_right k b Y]
    refine Fintype.sum_equiv (SimpleClass.dual_involutive k).toPerm _ _ fun a => ?_
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
    have e : (a.outᘁ : C) ≅ (SimpleClass.dual k a).out := rightDualIso inferInstance p
    congr 1
    · have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
      exact (PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit a.out).symm.trans
        (PivotalCategoryB.scalarDim_eq_of_iso k e)
    · exact congrArg Nat.cast
        (Linear.homCongr k (Iso.refl b.out) (e ⊗ᵢ Iso.refl Y)).finrank_eq

/-- The product of the signed labels of a word of strands. -/
private noncomputable abbrev word {n : ℕ} (s : Fin n → Bool) (q : Fin n → SimpleClass C) : C :=
  listObj (fun j => signed (s j) (q j).out) (List.finRange n)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] [Fintype (SimpleClass C)] in
private theorem word_cons {n : ℕ} (s : Fin (n + 1) → Bool) (a : SimpleClass C)
    (q : Fin n → SimpleClass C) :
    (word s (Fin.cons a q)) = signed (s 0) a.out ⊗ (word (fun j => s j.succ) q) := by
  dsimp only [word]
  rw [List.finRange_succ, listObj, listObj_map]
  simp only [Fin.cons_zero, Fin.cons_succ]

omit [PivotalCategoryB C] [IsSpherical C] in
private theorem finrank_cons {n : ℕ} (s : Fin (n + 1) → Bool) (b a : SimpleClass C)
    (q : Fin n → SimpleClass C) :
    (Module.finrank k (b.out ⟶ word s (Fin.consEquiv (fun _ => SimpleClass C) (a, q))) : k) = ∑ c : SimpleClass C,
      (Module.finrank k (b.out ⟶ signed (s 0) a.out ⊗ c.out) : k) *
        (Module.finrank k (c.out ⟶ word (fun j => s j.succ) q) : k) := by
  rw [show Fin.consEquiv (fun _ => SimpleClass C) (a, q) = Fin.cons a q from rfl, word_cons,
    finrank_hom_tensor_eq_sum_simpleClass k, Nat.cast_sum]
  simp only [Nat.cast_mul]

omit [IsSpherical C] in
private theorem sum_scalarDim_mul_finrank (X : C) :
    ∑ c : SimpleClass C,
      PivotalCategoryB.scalarDim k c.out * (Module.finrank k (c.out ⟶ X) : k) =
      PivotalCategoryB.scalarDim k X := by
  simp only [mul_comm (PivotalCategoryB.scalarDim k _), ← scalarDim_eq_sum_finrank_mul k X]

private theorem sum_finrank_hom_succ {n : ℕ} (s : Fin (n + 1) → Bool) (b : SimpleClass C) :
    ∑ q : Fin (n + 1) → SimpleClass C, (Module.finrank k (b.out ⟶ word s q) : k) *
        ∏ j, PivotalCategoryB.scalarDim k (q j).out =
      PivotalCategoryB.scalarDim k b.out * ∑ c : SimpleClass C,
        PivotalCategoryB.scalarDim k c.out * ∑ q : Fin n → SimpleClass C,
          (Module.finrank k (c.out ⟶ word (fun j => s j.succ) q) : k) *
            ∏ j, PivotalCategoryB.scalarDim k (q j).out := by
  rw [← (Fin.consEquiv fun _ => SimpleClass C).sum_comp, Fintype.sum_prod_type]
  simp only [finrank_cons k, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, mul_comm (PivotalCategoryB.scalarDim k b.out),
    ← sum_scalarDim_mul_finrank_signed_tensor k (s 0) b c.out, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem sum_scalarDim_mul_sum_finrank_hom {n : ℕ} (s : Fin n → Bool) :
    ∑ c : SimpleClass C, PivotalCategoryB.scalarDim k c.out *
        ∑ q : Fin n → SimpleClass C, (Module.finrank k (c.out ⟶ word s q) : k) *
          ∏ j, PivotalCategoryB.scalarDim k (q j).out =
      (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2) ^ n := by
  induction n with
  | zero =>
    simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, pow_zero]
    rw [sum_scalarDim_mul_finrank k]
    exact PivotalCategoryB.scalarDim_unit k IsFusion.unit_end
  | succ n ih =>
    simp only [sum_finrank_hom_succ k, ← mul_assoc, ← pow_two]
    rw [← Finset.sum_mul, ih, pow_succ']

/-- The labels of `n + 1` signed strands, with the dimension of the space of morphisms to their
product from a simple object `b` and the product of their dimensions, sum to `d b * D ^ n`. -/
theorem sum_finrank_hom_mul_prod {n : ℕ} (s : Fin (n + 1) → Bool) (b : SimpleClass C) :
    ∑ q : Fin (n + 1) → SimpleClass C,
      (Module.finrank k (b.out ⟶ listObj (fun j => signed (s j) (q j).out) (List.finRange _)) : k) *
        ∏ j, PivotalCategoryB.scalarDim k (q j).out =
      PivotalCategoryB.scalarDim k b.out *
        (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2) ^ n := by
  rw [sum_finrank_hom_succ k, sum_scalarDim_mul_sum_finrank_hom k]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [Fintype (SimpleClass C)] in
include k in
private theorem exists_iso_unit :
    ∃ u : SimpleClass C, Nonempty (u.out ≅ 𝟙_ C) :=
  have := IsFusion.simple_unit k C
  ⟨SimpleClass.mk (𝟙_ C), SimpleClass.nonempty_out_mk_iso (𝟙_ C)⟩

/-- The labels of `n + 1` signed strands, with the dimension of the space of morphisms from the
unit object to their product and the product of their dimensions, sum to `D ^ n`. -/
theorem sum_finrank_unit_hom_mul_prod {n : ℕ} (s : Fin (n + 1) → Bool) :
    ∑ q : Fin (n + 1) → SimpleClass C,
      (Module.finrank k (𝟙_ C ⟶ listObj (fun j => signed (s j) (q j).out) (List.finRange _)) : k) *
        ∏ j, PivotalCategoryB.scalarDim k (q j).out =
      (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2) ^ n := by
  obtain ⟨u, ⟨e⟩⟩ := exists_iso_unit k (C := C)
  simp only [← (Linear.homCongr k e (Iso.refl _)).finrank_eq]
  rw [sum_finrank_hom_mul_prod k, PivotalCategoryB.scalarDim_eq_of_iso k e,
    PivotalCategoryB.scalarDim_unit k IsFusion.unit_end, one_mul]

variable [DecidableEq (SimpleClass C)]

omit [IsSpherical C] in
private theorem sum_finrank_hom_fix_zero {n : ℕ} (s : Fin (n + 1) → Bool)
    (b i : SimpleClass C) :
    (∑ q : Fin (n + 1) → SimpleClass C, if q 0 = i then
        (Module.finrank k (b.out ⟶ word s q) : k) *
          ∏ j, PivotalCategoryB.scalarDim k (q j).out else 0) =
      PivotalCategoryB.scalarDim k i.out * ∑ c : SimpleClass C,
        (Module.finrank k (b.out ⟶ signed (s 0) i.out ⊗ c.out) : k) *
          ∑ q : Fin n → SimpleClass C,
            (Module.finrank k (c.out ⟶ word (fun j => s j.succ) q) : k) *
              ∏ j, PivotalCategoryB.scalarDim k (q j).out := by
  rw [← (Fin.consEquiv fun _ => SimpleClass C).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single i]
  · simp only [finrank_cons k, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, if_true, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => by ring
  · intro a ha
    simp [ha]

private theorem sum_finrank_hom_fix_succ {n : ℕ} (s : Fin (n + 1) → Bool) (j₀ : Fin n)
    (b i : SimpleClass C) :
    (∑ q : Fin (n + 1) → SimpleClass C, if q j₀.succ = i then
        (Module.finrank k (b.out ⟶ word s q) : k) *
          ∏ j, PivotalCategoryB.scalarDim k (q j).out else 0) =
      PivotalCategoryB.scalarDim k b.out * ∑ c : SimpleClass C,
        PivotalCategoryB.scalarDim k c.out * ∑ q : Fin n → SimpleClass C, if q j₀ = i then
          (Module.finrank k (c.out ⟶ word (fun j => s j.succ) q) : k) *
            ∏ j, PivotalCategoryB.scalarDim k (q j).out else 0 := by
  rw [← (Fin.consEquiv fun _ => SimpleClass C).sum_comp, Fintype.sum_prod_type]
  simp only [finrank_cons k, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (γ := SimpleClass C), Finset.sum_comm (γ := SimpleClass C)]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, mul_comm (PivotalCategoryB.scalarDim k b.out),
      ← sum_scalarDim_mul_finrank_signed_tensor k (s 0) b c.out, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp

omit [IsAlgClosed k] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
private theorem scalarDim_signed (s : Bool) (X : C) :
    PivotalCategoryB.scalarDim k (signed s X) = PivotalCategoryB.scalarDim k X := by
  cases s
  · exact PivotalCategoryB.scalarDim_rightDual_of_isSpherical k IsFusion.unit_end X
  · rfl

private theorem sum_scalarDim_mul_sum_fix_zero {n : ℕ} (s : Fin (n + 1) → Bool)
    (i : SimpleClass C) :
    (∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out *
      ∑ q : Fin (n + 1) → SimpleClass C, if q 0 = i then
        (Module.finrank k (b.out ⟶ word s q) : k) *
          ∏ j, PivotalCategoryB.scalarDim k (q j).out else 0) =
      PivotalCategoryB.scalarDim k i.out ^ 2 *
        (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2) ^ n := by
  have hd : ∀ c : SimpleClass C, ∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out *
      (Module.finrank k (b.out ⟶ signed (s 0) i.out ⊗ c.out) : k) =
      PivotalCategoryB.scalarDim k i.out * PivotalCategoryB.scalarDim k c.out := fun c => by
    rw [sum_scalarDim_mul_finrank k, PivotalCategoryB.scalarDim_tensor k IsFusion.unit_end,
      scalarDim_signed k]
  rw [← sum_scalarDim_mul_sum_finrank_hom k (fun j : Fin n => s j.succ)]
  simp only [sum_finrank_hom_fix_zero k]
  calc _ = PivotalCategoryB.scalarDim k i.out * ∑ c : SimpleClass C,
        (∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out *
          (Module.finrank k (b.out ⟶ signed (s 0) i.out ⊗ c.out) : k)) *
        ∑ q : Fin n → SimpleClass C,
          (Module.finrank k (c.out ⟶ word (fun j => s j.succ) q) : k) *
            ∏ j, PivotalCategoryB.scalarDim k (q j).out := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
        simp only [hd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => by ring

private theorem sum_scalarDim_mul_sum_fix {n : ℕ} (s : Fin (n + 1) → Bool) (j₀ : Fin (n + 1))
    (i : SimpleClass C) :
    (∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out *
      ∑ q : Fin (n + 1) → SimpleClass C, if q j₀ = i then
        (Module.finrank k (b.out ⟶ word s q) : k) *
          ∏ j, PivotalCategoryB.scalarDim k (q j).out else 0) =
      PivotalCategoryB.scalarDim k i.out ^ 2 *
        (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2) ^ n := by
  induction n with
  | zero =>
    rw [Fin.fin_one_eq_zero j₀]
    exact sum_scalarDim_mul_sum_fix_zero k s i
  | succ n ih =>
    refine Fin.cases (sum_scalarDim_mul_sum_fix_zero k s i) (fun j => ?_) j₀
    simp only [sum_finrank_hom_fix_succ k, ← mul_assoc, ← pow_two]
    rw [← Finset.sum_mul, ih, pow_succ']
    ring

/-- For at least two signed strands, the labels with a given value `i` on a given strand, with the
dimension of the space of morphisms from the unit object to their product and the product of their
dimensions, sum to `d i ^ 2 * D ^ n` for `n + 2` strands. -/
theorem sum_finrank_unit_hom_mul_prod_of_eq {n : ℕ} (s : Fin (n + 2) → Bool) (j₀ : Fin (n + 2))
    (i : SimpleClass C) :
    (∑ q : Fin (n + 2) → SimpleClass C, if q j₀ = i then
      (Module.finrank k (𝟙_ C ⟶ listObj (fun j => signed (s j) (q j).out) (List.finRange _)) : k) *
        ∏ j, PivotalCategoryB.scalarDim k (q j).out else 0) =
      PivotalCategoryB.scalarDim k i.out ^ 2 *
        (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2) ^ n := by
  obtain ⟨u, ⟨e⟩⟩ := exists_iso_unit k (C := C)
  have hu : PivotalCategoryB.scalarDim k u.out = 1 :=
    (PivotalCategoryB.scalarDim_eq_of_iso k e).trans
      (PivotalCategoryB.scalarDim_unit k IsFusion.unit_end)
  simp only [← (Linear.homCongr k e (Iso.refl _)).finrank_eq]
  refine Fin.cases ?_ (fun j => ?_) j₀
  · have hd : ∑ c : SimpleClass C, PivotalCategoryB.scalarDim k c.out *
        (Module.finrank k (u.out ⟶ signed (s 0) i.out ⊗ c.out) : k) =
        PivotalCategoryB.scalarDim k i.out := by
      rw [sum_scalarDim_mul_finrank_tensor_left k, hu, mul_one, scalarDim_signed k]
    simp only [sum_finrank_hom_fix_zero k, sum_finrank_hom_mul_prod k]
    rw [pow_two, mul_assoc]
    congr 1
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  · rw [sum_finrank_hom_fix_succ k, hu, one_mul, sum_scalarDim_mul_sum_fix k]

end Count

section Entropy

open Real in
/-- The entropy of the distribution with the value `(∏ j, d (q j)) / D ^ (n - 1)` taken `N q` times,
for `n` factors, when every marginal of `N q * ∏ j, d (q j)` is `d i ^ 2 * D ^ (n - 2)`. -/
theorem sum_mul_negMulLog_of_marginals {I K : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (d : I → ℝ) (hd : ∀ i, 0 < d i) (N : (K → I) → ℕ)
    (hK : 2 ≤ Fintype.card K)
    (hmarg : ∀ j i, (∑ q : K → I, if q j = i then (N q : ℝ) * ∏ j, d (q j) else 0) =
      d i ^ 2 * (∑ a, d a ^ 2) ^ (Fintype.card K - 2)) :
    ∑ q : K → I, (N q : ℝ) *
        negMulLog ((∏ j, d (q j)) / (∑ a, d a ^ 2) ^ (Fintype.card K - 1)) =
      Fintype.card K * (log (∑ a, d a ^ 2) -
          ∑ i, d i ^ 2 / (∑ a, d a ^ 2) * log (d i)) -
        log (∑ a, d a ^ 2) := by
  set D := ∑ a, d a ^ 2 with hD
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hK
  have hDpos : 0 < D := Finset.sum_pos (fun a _ => pow_pos (hd a) 2) Finset.univ_nonempty
  simp only [hn, Nat.add_sub_cancel] at hmarg ⊢
  rw [show n + 2 - 1 = n + 1 from rfl]
  have hsum : ∀ (j : K) (f : I → ℝ), ∑ q : K → I, (N q : ℝ) * (∏ j, d (q j)) * f (q j) =
      ∑ i, d i ^ 2 * D ^ n * f i := fun j f => by
    simp_rw [← hmarg j, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  obtain ⟨j₀⟩ : Nonempty K := Fintype.card_pos_iff.1 (by omega)
  have htot : ∑ q : K → I, (N q : ℝ) * ∏ j, d (q j) = D ^ (n + 1) := by
    rw [← Finset.sum_congr rfl fun q _ => mul_one _, hsum j₀ fun _ => 1]
    simp only [mul_one, ← Finset.sum_mul]
    exact (pow_succ' D n).symm
  have hterm : ∀ q : K → I, (N q : ℝ) * negMulLog ((∏ j, d (q j)) / D ^ (n + 1)) =
      (N q : ℝ) * (∏ j, d (q j)) / D ^ (n + 1) * ((n + 1 : ℕ) * log D) -
        (∑ j, (N q : ℝ) * (∏ j, d (q j)) * log (d (q j))) / D ^ (n + 1) := fun q => by
    rw [negMulLog, log_div (Finset.prod_ne_zero_iff.2 fun j _ => (hd _).ne')
      (pow_ne_zero _ hDpos.ne'), log_pow, log_prod fun j _ => (hd _).ne', ← Finset.mul_sum]
    ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  rw [htot, Finset.sum_comm, Finset.sum_congr rfl fun j _ => hsum j fun i => log (d i),
    Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, div_self (pow_ne_zero _ hDpos.ne'),
    one_mul]
  have hterm' : (∑ i, d i ^ 2 * D ^ n * log (d i)) / D ^ (n + 1) =
      ∑ i, d i ^ 2 / D * log (d i) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ D n]
    field_simp
  rw [mul_div_assoc, hterm']
  push_cast
  ring

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusion ℂ C]
  [PivotalCategoryB C] [IsSpherical C] [Fintype (SimpleClass C)]

open Real in
/-- **Entropy of the boundary labellings.** In a spherical fusion category over `ℂ` with positive
dimensions `r a`, the distribution with the value `(∏ j, r (q j)) / D ^ (n - 1)` taken as many
times as there are independent morphisms from the unit object to the product of the signed labels
`q` of `n ≥ 2` strands has the entropy `n * (log D - ∑ i, r i ^ 2 / D * log (r i)) - log D`. -/
theorem sum_finrank_unit_hom_mul_negMulLog (r : SimpleClass C → ℝ) (hr : ∀ a, 0 < r a)
    (hdim : ∀ a : SimpleClass C, PivotalCategoryB.scalarDim ℂ a.out = (r a : ℂ)) {n : ℕ}
    (hn : 2 ≤ n) (s : Fin n → Bool) :
    ∑ q : Fin n → SimpleClass C,
        (Module.finrank ℂ
          (𝟙_ C ⟶ listObj (fun j => signed (s j) (q j).out) (List.finRange n)) : ℝ) *
          negMulLog ((∏ j, r (q j)) / (∑ a, r a ^ 2) ^ (n - 1)) =
      n * (log (∑ a, r a ^ 2) - ∑ i, r i ^ 2 / (∑ a, r a ^ 2) * log (r i)) -
        log (∑ a, r a ^ 2) := by
  classical
  have := IsFusion.simple_unit ℂ C
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.mk (𝟙_ C)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := sum_mul_negMulLog_of_marginals r hr
    (fun q : Fin (m + 2) → SimpleClass C => Module.finrank ℂ
      (𝟙_ C ⟶ listObj (fun j => signed (s j) (q j).out) (List.finRange (m + 2))))
    (by simp) fun j i => Complex.ofReal_injective (by
      rw [Complex.ofReal_sum]
      simpa [hdim, apply_ite Complex.ofReal] using
        sum_finrank_unit_hom_mul_prod_of_eq ℂ s j i)
  simpa only [Fintype.card_fin] using h

end Entropy

end StringNet
