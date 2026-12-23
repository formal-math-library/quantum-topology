import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Closure.CrossingSumMoves
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The abelianisation of the pure braid group

The signed crossings between two labels of a labelled braid are counted. On pure braids with
strands as labels this is additive, counts twice for the band elements of a pair, and separates
the pure braids modulo commutators: the abelianisation is free on the pairs of strands.

## Main definitions

* `Canon.BraidGroup.crossingCount`: the signed number of crossings of two labels.

## Main results

* `Canon.BraidGroup.inv_mul_mem_commutator`: pure braids with equal counts agree modulo
  commutators.
* `Canon.BraidGroup.exists_crossingCount_eq`: all even counts occur.
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord

variable {n : ℕ} {κ : Type*}

open scoped Classical in
/-- The value `1` at the two labels `z`, `0` at other ones. -/
def pairIndicator (z : Sym2 κ) (x y : κ) : ℤ :=
  if s(x, y) = z then 1 else 0

theorem pairIndicator_comm (z : Sym2 κ) (x y : κ) :
    pairIndicator z x y = pairIndicator z y x := by
  rw [pairIndicator, pairIndicator, Sym2.eq_swap]

/-- The signed number of crossings of a strand labelled by one entry of `z` with one labelled by
the other, the labels read at the top. -/
def crossingCount (β : BraidGroup n) (f : Fin n → κ) (z : Sym2 κ) : ℤ :=
  crossingLabelSum (pairIndicator z) (ofWord_surjective β).choose f

/-- The count may be taken on any word. -/
theorem crossingCount_ofWord (w : BraidWord n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (ofWord w) f z = crossingLabelSum (pairIndicator z) w f :=
  crossingLabelSum_eq_of_ofWord_eq (pairIndicator_comm z)
    (ofWord_surjective (ofWord w)).choose_spec f

/-- The lower factor sees the labels carried through the upper one. -/
theorem crossingCount_mul (β γ : BraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (β * γ) f z = crossingCount β f z + crossingCount γ (f ∘ toPerm β) z := by
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨v, rfl⟩ := ofWord_surjective γ
  rw [← ofWord_append, crossingCount_ofWord, crossingCount_ofWord, crossingCount_ofWord,
    crossingLabelSum_append]

/-- Conjugation, with the labels carried along, keeps the count of a consistently labelled
braid. -/
theorem crossingCount_conj (β g : BraidGroup n) {f : Fin n → κ}
    (hf : ∀ p, f (toPerm β p) = f p) (z : Sym2 κ) :
    crossingCount (g⁻¹ * β * g) (f ∘ toPerm g) z = crossingCount β f z := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  obtain ⟨v, hv, h⟩ := exists_crossingLabelSum_conj (pairIndicator_comm z) w g f hf
  rw [← hv, crossingCount_ofWord, crossingCount_ofWord, h]

/-- A one-to-one change of the labels carries the count along. -/
theorem crossingCount_comp {ι : Type*} (β : BraidGroup n) (f : Fin n → ι) {e : ι → κ}
    (he : Function.Injective e) (z : Sym2 ι) :
    crossingCount β (e ∘ f) (z.map e) = crossingCount β f z := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [crossingCount_ofWord, crossingCount_ofWord, crossingLabelSum_eq_sum, crossingLabelSum_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine congrArg _ ?_
  have hiff : ∀ x y, s((e ∘ f) x, (e ∘ f) y) = z.map e ↔ s(f x, f y) = z := fun x y => by
    rw [Function.comp_apply, Function.comp_apply, ← Sym2.map_mk, (Sym2.map.injective he).eq_iff]
  simp only [pairIndicator]
  classical
  exact if_congr (hiff _ _) rfl rfl

/-- A label that does not occur crosses nothing. -/
theorem crossingCount_eq_zero_of_forall_ne (β : BraidGroup n) (f : Fin n → κ) {z : Sym2 κ} {a : κ}
    (ha : a ∈ z) (h : ∀ p, f p ≠ a) : crossingCount β f z = 0 := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [crossingCount_ofWord, crossingLabelSum_eq_sum]
  refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (if_neg fun e => ?_)
  rw [← e, Sym2.mem_iff] at ha
  rcases ha with ha | ha <;> exact h _ ha.symm

/-- A stabilisation keeps the counts of different labels. -/
theorem crossingCount_stabilization (β : BraidGroup (n + 1)) (o : Bool) {f : Fin (n + 1) → κ}
    (hf : ∀ p, f (toPerm β p) = f p) {z : Sym2 κ} (hz : ¬z.IsDiag) :
    crossingCount (stabilization n.succ_pos β o) (Fin.snoc f (f (Fin.last n))) z =
      crossingCount β f z := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  obtain ⟨v, hv, h⟩ := exists_crossingLabelSum_stab (pairIndicator_comm z)
    (β := 1) (α := ofWord w) w (mul_one _).symm o f (Fin.snoc f (f (Fin.last n)))
    (fun p => Fin.snoc_castSucc _ _ p) (by rw [Fin.snoc_last, hf])
  rw [map_one, mul_one] at hv
  rw [show stabilization n.succ_pos (ofWord w) o = ofWord v from hv.symm, crossingCount_ofWord,
    crossingCount_ofWord, h]
  rw [show pairIndicator z (f (toPerm (ofWord w) (Fin.last n)))
      (f (toPerm (ofWord w) (Fin.last n))) = 0 from
    if_neg fun e => hz (by rw [← e]; exact Sym2.diag_isDiag _), smul_zero, add_zero]

/-- The counts of pure braids, additive in the braid. -/
def pureCrossingCount (f : Fin n → κ) (z : Sym2 κ) :
    pureBraidGroup n →* Multiplicative ℤ where
  toFun q := .ofAdd (crossingCount (q : BraidGroup n) f z)
  map_one' := by
    rw [OneMemClass.coe_one, ← ofWord_nil, crossingCount_ofWord, crossingLabelSum, ofAdd_zero]
  map_mul' p q := by
    rw [Subgroup.coe_mul, crossingCount_mul, show toPerm (p : BraidGroup n) = 1 from p.2,
      Equiv.Perm.coe_one, Function.comp_id, ofAdd_add]

/-- The count is additive on pure braids. -/
theorem crossingCount_coe_mul (p q : pureBraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount ((p * q : pureBraidGroup n) : BraidGroup n) f z =
      crossingCount (p : BraidGroup n) f z + crossingCount (q : BraidGroup n) f z :=
  congrArg Multiplicative.toAdd (map_mul (pureCrossingCount f z) p q)

/-- The count of an inverse pure braid is the opposite one. -/
theorem crossingCount_coe_inv (p : pureBraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount ((p⁻¹ : pureBraidGroup n) : BraidGroup n) f z =
      -crossingCount (p : BraidGroup n) f z :=
  congrArg Multiplicative.toAdd (map_inv (pureCrossingCount f z) p)

/-- Commutators of pure braids have count zero. -/
theorem crossingCount_eq_zero_of_mem_commutator {c : BraidGroup n}
    (hc : c ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount c f z = 0 := by
  rw [← Subgroup.map_subtype_commutator] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  exact congrArg Multiplicative.toAdd
    (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker (pureCrossingCount f z) hq))

/-- A band element turns its two strands twice, whatever their labels. -/
theorem crossingCount_band_labels {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g)
    (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (g : BraidGroup n) f z = 2 * pairIndicator z (f a) (f b) := by
  obtain ⟨u, i, rfl, hp⟩ := h
  set w : BraidWord n := [(i, true), (i, true)]
  have hw : ofWord w = σ i ^ 2 := by simp [w, pow_two]
  have hf : ∀ p, (f ∘ toPerm u) (toPerm (ofWord w) p) = (f ∘ toPerm u) p := fun p => by
    rw [hw, toPerm_sq, Equiv.Perm.one_apply]
  have key := crossingCount_conj (ofWord w) u⁻¹ (f := f ∘ toPerm u) hf z
  rw [inv_inv, show (f ∘ ⇑(toPerm u)) ∘ ⇑(toPerm u⁻¹) = f from funext fun p => by simp, hw] at key
  refine key.trans ?_
  rw [← hw, crossingCount_ofWord]
  have hswap : f ∘ toPerm u ∘ toPerm (ofWord [(i, true)]) =
      f ∘ toPerm u ∘ Equiv.swap (left i) (right i) := by
    rw [toPerm_ofWord_singleton]
  rw [show w = [(i, true)] ++ [(i, true)] from rfl, crossingLabelSum_append, Function.comp_assoc,
    hswap]
  simp only [crossingLabelSum, if_true, one_smul, add_zero, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [pairIndicator_comm z (f (toPerm u (right i))), pairIndicator, ← Sym2.map_mk, hp, Sym2.map_mk,
    ← pairIndicator, two_mul]

/-- A band element turns its two strands twice. -/
theorem crossingCount_band {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g)
    (z : Sym2 (Fin n)) :
    crossingCount (g : BraidGroup n) id z = if s(a, b) = z then 2 else 0 := by
  rw [crossingCount_band_labels h, pairIndicator]
  simp only [id_eq]
  split_ifs <;> rfl

/-- Conjugation by any braid carries a band element to one of the image pair. -/
theorem _root_.Canon.IsBand.conj_of_eq {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g)
    (c : BraidGroup n)
    (g' : pureBraidGroup n) (hg' : (g' : BraidGroup n) = c * g * c⁻¹) :
    IsBand (toPerm c a) (toPerm c b) g' := by
  obtain ⟨u, i, rfl, hp⟩ := h
  refine ⟨c * u, i, Subtype.ext ?_, ?_⟩
  · rw [hg']
    simp [bandElement, mul_assoc]
  · simpa using congrArg (Sym2.map (toPerm c)) hp

/-- Conjugation by any braid carries the pairs along. -/
theorem crossingCount_conj_pure (c : BraidGroup n) (q q' : pureBraidGroup n)
    (hq' : (q' : BraidGroup n) = c * q * c⁻¹) (z : Sym2 (Fin n)) :
    crossingCount (q' : BraidGroup n) id z =
      crossingCount (q : BraidGroup n) id (z.map (toPerm c).symm) := by
  have h := crossingCount_conj (q : BraidGroup n) c⁻¹ (f := toPerm c)
    (fun p => by rw [show toPerm (q : BraidGroup n) = 1 from q.2, Equiv.Perm.one_apply]) z
  rw [inv_inv, ← hq', show (⇑(toPerm c) ∘ ⇑(toPerm c⁻¹)) = id from funext fun p => by simp] at h
  rw [h, ← crossingCount_comp (q : BraidGroup n) id (toPerm c).injective
    (z.map (toPerm c).symm), Sym2.map_map]
  simp

/-- The classes of chosen band elements. -/
def bandClass (a b : Fin n) : Additive (Abelianization (pureBraidGroup n)) :=
  if h : a ≠ b then .ofMul (Abelianization.of (exists_isBand h).choose) else 0

theorem bandClass_eq {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g) :
    bandClass a b = .ofMul (Abelianization.of g) := by
  rw [bandClass, dif_pos h.ne]
  obtain ⟨p, hp⟩ := (exists_isBand h.ne).choose_spec.exists_conj h
  refine congrArg Additive.ofMul ?_
  rw [congrArg Abelianization.of hp, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]

/-- The class modulo commutators of a pure braid, rebuilt from half of its counts. -/
theorem ofMul_of_eq_sum (q : pureBraidGroup n) :
    ∃ N : Sym2 (Fin n) → ℤ,
      (∀ z, crossingCount (q : BraidGroup n) id z = 2 * N z) ∧
      Additive.ofMul (Abelianization.of q) =
        ∑ a, ∑ b, if a < b then N s(a, b) • bandClass a b else 0 := by
  classical
  induction (closure_bands n ▸ Subgroup.mem_top q : q ∈ Subgroup.closure _)
    using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, b, h⟩ := hg
    wlog hab : a < b generalizing a b
    · exact this b a h.symm ((not_lt.1 hab).lt_of_ne h.ne.symm)
    refine ⟨fun z => if s(a, b) = z then 1 else 0, fun z => ?_, ?_⟩
    · rw [crossingCount_band h]
      split_ifs <;> simp_all
    · rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun d _ => ?_) (by simp),
        Finset.sum_eq_single b (fun d _ hd => ?_) (by simp), if_pos hab]
      · simp [bandClass_eq h]
      · split_ifs with h1
        · simp only
          rw [if_neg fun e => ?_, zero_smul]
          rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
          · exact hd rfl
          · exact hab.not_gt h1
        · rfl
      · split_ifs with h1
        · simp only
          rw [if_neg fun e => ?_, zero_smul]
          rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
          · exact hc rfl
          · exact hab.not_gt h1
        · rfl
  | one =>
    refine ⟨0, fun z => ?_, ?_⟩
    · rw [Pi.zero_apply, mul_zero]
      exact congrArg Multiplicative.toAdd (map_one (pureCrossingCount id z))
    · rw [map_one, ofMul_one]
      simp
  | mul p q _ _ hp hq =>
    obtain ⟨N, hN, hp⟩ := hp
    obtain ⟨M, hM, hq⟩ := hq
    refine ⟨N + M, fun z => ?_, ?_⟩
    · rw [crossingCount_coe_mul, hN, hM, Pi.add_apply, mul_add]
    · rw [map_mul, ofMul_mul, hp, hq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [Pi.add_apply, add_smul]
      · rw [add_zero]
  | inv p _ hp =>
    obtain ⟨N, hN, hp⟩ := hp
    refine ⟨-N, fun z => ?_, ?_⟩
    · rw [crossingCount_coe_inv, hN, Pi.neg_apply, mul_neg]
    · rw [map_inv, ofMul_inv, hp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [Pi.neg_apply, neg_smul]
      · rw [neg_zero]

/-- Pure braids with the same counts agree modulo commutators. -/
theorem inv_mul_mem_commutator {p q : pureBraidGroup n}
    (h : ∀ z : Sym2 (Fin n), ¬z.IsDiag →
      crossingCount (p : BraidGroup n) id z = crossingCount (q : BraidGroup n) id z) :
    ((p⁻¹ * q : pureBraidGroup n) : BraidGroup n) ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ := by
  obtain ⟨N, hN, hp⟩ := ofMul_of_eq_sum p
  obtain ⟨M, hM, hq⟩ := ofMul_of_eq_sum q
  have e : Abelianization.of p = Abelianization.of q := by
    refine Additive.ofMul.injective (hp.trans (Eq.trans ?_ hq.symm))
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · have := h s(a, b) (by simpa using hab.ne)
      rw [hN, hM] at this
      rw [show N s(a, b) = M s(a, b) by omega]
    · rfl
  rw [← Subgroup.map_subtype_commutator]
  refine ⟨p⁻¹ * q, ?_, rfl⟩
  exact (QuotientGroup.eq (s := _root_.commutator _)).1 e

/-- A pure braid with any even counts. -/
theorem exists_crossingCount_eq (N : Sym2 (Fin n) → ℤ) :
    ∃ q : pureBraidGroup n, ∀ z, ¬z.IsDiag →
      crossingCount (q : BraidGroup n) id z = 2 * N z := by
  classical
  suffices ∀ s : Finset (Sym2 (Fin n)), ∃ q : pureBraidGroup n, ∀ z, ¬z.IsDiag →
      crossingCount (q : BraidGroup n) id z = if z ∈ s then 2 * N z else 0 by
    obtain ⟨q, hq⟩ := this Finset.univ
    exact ⟨q, fun z hz => by rw [hq z hz, if_pos (Finset.mem_univ _)]⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, fun z _ => congrArg Multiplicative.toAdd (map_one (pureCrossingCount id z))⟩
  | insert y s hy ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hd : y.IsDiag
    · refine ⟨q, fun z hz => ?_⟩
      have hne : z ≠ y := fun e => hz (e ▸ hd)
      rw [hq z hz]
      simp [hne]
    induction y using Sym2.ind with
    | _ a b =>
      obtain ⟨g, hg⟩ := exists_isBand (show a ≠ b by simpa using hd)
      refine ⟨q * g ^ N s(a, b), fun z hz => ?_⟩
      have hpow : crossingCount ((g ^ N s(a, b) : pureBraidGroup n) : BraidGroup n) id z =
          N s(a, b) * crossingCount (g : BraidGroup n) id z :=
        (congrArg Multiplicative.toAdd (map_zpow (pureCrossingCount id z) g _)).trans (by
          rw [toAdd_zpow, smul_eq_mul]; rfl)
      rw [crossingCount_coe_mul, hq z hz, hpow, crossingCount_band hg]
      by_cases e : z = s(a, b)
      · subst e
        rw [if_neg hy, if_pos rfl, if_pos (Finset.mem_insert_self _ _)]
        ring
      · rw [if_neg fun e' : s(a, b) = z => e e'.symm]
        simp [e]

end Canon.BraidGroup

end
