import Canon.Lemmas.MainEquivalence.Reduced.SimpleMove
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Existence

/-!
# Splitting off a Levi subgroup in large degree

A bundle on a curve is given by points of a Borel subgroup over the field of functions, one for each
place. Let `l` be a dominant coweight. If the degrees are large on the roots on which `l` is
positive, then one point over the field of functions moves all these points to the centraliser of
`l`: the principal parts in the root subgroups are those of functions, one root after the other.

## Main results

* `HopfAlgebra.CellDatum.BorelForm.exists_forall_conj_mem`: unipotent points at the places are
  those of one point over the field of functions.
* `HopfAlgebra.CellDatum.BorelForm.exists_joined_of_dominant`: the points of the centraliser.
-/

noncomputable section

universe u

open AlgebraicSet CurveField
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H : Type u} {ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base} {R : Type u}
  [CommRing R] [Algebra k R]

variable (b) in
/-- A set of positive roots is *upper* if it contains the roots that are sums of a member and of
positive roots. -/
structure IsUpper (S : Set ι) : Prop where
  isPos : ∀ i ∈ S, b.IsPos i
  mem : ∀ i ∈ S, ∀ j, b.IsPos j → ∀ l, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    D.P.root l = m • D.P.root j + n • D.P.root i → l ∈ S

/-- The roots on which a dominant coweight is positive. -/
theorem isUpper_of_dominant {l : X →+ ℤ} (hl : ∀ i, b.IsPos i → 0 ≤ l (D.P.root i)) :
    IsUpper b {i | 0 < l (D.P.root i)} where
  isPos i hi := by
    by_contra h
    have h1 := hl (D.P.reflectionPerm i i) ((RootPairing.Base.IsPos.neg_iff_not b i).2 h)
    rw [D.P.root_reflectionPerm, D.P.reflection_apply_self, map_neg] at h1
    exact (neg_nonneg.1 h1).not_gt hi
  mem i hi j hj s m n hm hn h := by
    have h1 := hl j hj
    have h2 : (0 : ℤ) < l (D.P.root i) := hi
    have h3 : (0 : ℤ) < n := by omega
    rw [Set.mem_ofPred_eq, h, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    positivity

section Group

variable [Infinite k] [Finite ι] [D.P.IsReduced] {S : Set ι}

/-- Commutators of root points of positive roots. -/
private theorem commutator_mem {i j : ι} (hi : b.IsPos i) (hj : b.IsPos j)
    (h : ∀ l, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → D.P.root l = m • D.P.root j + n • D.P.root i → l ∈ S)
    (p q : R) : D.x j p * D.x i q * (D.x j p)⁻¹ * (D.x i q)⁻¹ ∈ D.rootSubgroup S := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have hopp : i ≠ D.opp j := fun e => by
    have h1 := hr i hi
    rw [e, D.root'_opp_apply] at h1
    have := hr j hj
    omega
  refine (Subgroup.closure_le _).2 ?_ (D.exists_commutator D.exists_addMonoidHom_ne_zero hopp p q)
  rintro _ ⟨l, m, n, c, hm, hn, hl, rfl⟩
  exact D.x_mem_rootSubgroup (h l m n hm hn hl) _

/-- Positive unipotent points normalise the subgroup of an upper set. -/
theorem IsUpper.conj_mem (hS : IsUpper b S) {u g : Points k H R}
    (hu : u ∈ D.rootSubgroup {i | b.IsPos i}) (hg : g ∈ D.rootSubgroup S) :
    u * g * u⁻¹ ∈ D.rootSubgroup S := by
  have h (j) (hj : b.IsPos j) (r : R) {g : Points k H R} (hg : g ∈ D.rootSubgroup S) :
      D.x j r * g * (D.x j r)⁻¹ ∈ D.rootSubgroup S := by
    refine (Subgroup.closure_le ((D.rootSubgroup S).comap (MulAut.conj (D.x j r)).toMonoidHom)).2
      ?_ hg
    rintro _ ⟨i, hi, q, rfl⟩
    have := mul_mem (commutator_mem (hS.isPos i hi) hj (hS.mem i hi j hj) r q)
      (D.x_mem_rootSubgroup hi q)
    simpa using this
  have hle : (D.rootSubgroup {i | b.IsPos i} : Subgroup (Points k H R)) ≤
      Subgroup.normalizer ((D.rootSubgroup S : Subgroup (Points k H R)) : Set (Points k H R)) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨j, hj, r, rfl⟩
    refine Subgroup.mem_normalizer_iff.2 fun g => ⟨h j hj r, fun hg => ?_⟩
    have := h j hj (-r) hg
    rw [← D.x_inv] at this
    simpa [mul_assoc] using this
  exact (Subgroup.mem_normalizer_iff.1 (hle hu) g).1 hg

/-- Positive unipotent points commute with a root point up to the subgroup of an upper set that
contains the later roots. -/
theorem IsUpper.conj_x_mul_mem (hS : IsUpper b S) {i : ι} (hi : b.IsPos i)
    (h : ∀ j, b.IsPos j → ∀ l, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      D.P.root l = m • D.P.root j + n • D.P.root i → l ∈ S) (q : R) {u : Points k H R}
    (hu : u ∈ D.rootSubgroup {i | b.IsPos i}) :
    u * D.x i q * u⁻¹ * (D.x i q)⁻¹ ∈ D.rootSubgroup S := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨j, hj, r, rfl⟩ := hu
    exact commutator_mem hi hj (h j hj) r q
  | one => simp
  | mul u v hu _ h1 h2 =>
    have := mul_mem (hS.conj_mem hu h2) h1
    simpa [mul_assoc] using this
  | inv u hu h1 =>
    have := hS.conj_mem (inv_mem hu) (inv_mem h1)
    simpa [mul_assoc] using this

/-- The first root splits off. -/
theorem IsUpper.exists_eq_x_mul (hS : IsUpper b S) {i : ι} (hi : b.IsPos i)
    {g : Points k H R} (hg : g ∈ D.rootSubgroup (insert i S)) :
    ∃ q, ∃ g' ∈ D.rootSubgroup S, g = D.x i q * g' := by
  have hx (q : R) : D.x i q ∈ D.rootSubgroup {i | b.IsPos i} := D.x_mem_rootSubgroup hi q
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, rfl | hj, r, rfl⟩ := hg
    · exact ⟨r, 1, one_mem _, (mul_one _).symm⟩
    · exact ⟨0, _, D.x_mem_rootSubgroup hj r, by rw [D.x_zero, one_mul]⟩
  | one => exact ⟨0, 1, one_mem _, by rw [D.x_zero, one_mul]⟩
  | mul g h _ _ hg hh =>
    obtain ⟨q, g, hg, rfl⟩ := hg
    obtain ⟨r, h, hh, rfl⟩ := hh
    refine ⟨q + r, _, mul_mem (hS.conj_mem (hx (-r)) hg) hh, ?_⟩
    rw [D.x_add, ← D.x_inv]
    group
  | inv g _ hg =>
    obtain ⟨q, g, hg, rfl⟩ := hg
    refine ⟨-q, _, hS.conj_mem (hx q) (inv_mem hg), ?_⟩
    rw [← D.x_inv]
    group

/-- Positive unipotent points split along a dominant coweight. -/
theorem exists_eq_mul_of_dominant {l : X →+ ℤ} (hl : ∀ i, b.IsPos i → 0 ≤ l (D.P.root i))
    {u : Points k H R} (hu : u ∈ D.rootSubgroup {i | b.IsPos i}) :
    ∃ n ∈ D.rootSubgroup {i | 0 < l (D.P.root i)},
      ∃ m ∈ D.rootSubgroup {i | b.IsPos i ∧ l (D.P.root i) = 0}, u = n * m := by
  have hle : (D.rootSubgroup {i | b.IsPos i ∧ l (D.P.root i) = 0} : Subgroup (Points k H R)) ≤
      D.rootSubgroup {i | b.IsPos i} := D.rootSubgroup_mono fun _ h => h.1
  have hS := isUpper_of_dominant hl
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, hi, r, rfl⟩ := hu
    rcases (hl i hi).eq_or_lt with h | h
    · exact ⟨1, one_mem _, _, D.x_mem_rootSubgroup (.intro hi h.symm) r, (one_mul _).symm⟩
    · exact ⟨_, D.x_mem_rootSubgroup h r, 1, one_mem _, (mul_one _).symm⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, (mul_one _).symm⟩
  | mul u v _ _ hu hv =>
    obtain ⟨n, hn, m, hm, rfl⟩ := hu
    obtain ⟨n', hn', m', hm', rfl⟩ := hv
    exact ⟨_, mul_mem hn (hS.conj_mem (hle hm) hn'), _, mul_mem hm hm', by group⟩
  | inv u _ hu =>
    obtain ⟨n, hn, m, hm, rfl⟩ := hu
    exact ⟨_, hS.conj_mem (inv_mem (hle hm)) (inv_mem hn), _, inv_mem hm, by group⟩

end Group

namespace BorelForm

variable {F : Type u} [Field F] [Algebra k F] (β : D.BorelForm F b)

/-- The values of characters are not zero. -/
theorem torus_apply_ne_zero (x : Place k F) (χ : X) : β.torus x (ofAdd χ) ≠ 0 :=
  ((β.torus x).toHomUnits (ofAdd χ)).ne_zero

variable [IsAlgClosed k] [CharZero k] [IsCurveField k F]

/-- **Principal parts** in the line of a character of large degree are those of a function. -/
theorem exists_forall_inv_mul_sub_mem {χ : X} (hχ : 2 * (genus k F : ℤ) - 2 < β.degree χ)
    {a : Place k F → F} {a₀ : F} (ha : {x | a x ≠ a₀}.Finite) :
    ∃ f, ∀ x, (β.torus x (ofAdd χ))⁻¹ * (f - a x) ∈ x.ring := by
  have hfin : (Function.support fun x ↦ -ord x (β.torus x (ofAdd χ))).Finite :=
    β.finite_torus.subset fun x hx h ↦ hx (by simp [h])
  let E : Place k F →₀ ℤ := Finsupp.ofSupportFinite _ hfin
  have hE (x) : -E x = ord x (β.torus x (ofAdd χ)) := neg_neg _
  have hdeg : CurveField.degree E = β.degree χ := by
    refine Eq.trans ?_ (finsum_neg_distrib _)
    exact (finsum_eq_sum_of_support_subset _ fun x hx => Finsupp.mem_support_iff.2 hx).symm
  obtain ⟨f, hf⟩ := SatakeTheory.CoarseFunctor.Lambda.exists_forall_sub_mem (hdeg ▸ hχ) (a := a) <|
    ((ha.union β.finite_torus).union (finite_setOf_ord_ne_zero a₀)).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      refine hx (.inr ?_)
      rw [hE, h.1.1, h.1.2, h.2, MonoidHom.one_apply, ord_one]
  refine ⟨f, fun x => ?_⟩
  rw [← neg_sub, mul_neg, neg_mem_iff]
  rcases eq_or_ne (a x - f) 0 with h0 | h0
  · rw [h0, mul_zero]
    exact zero_mem _
  · have h0' := β.torus_apply_ne_zero x χ
    rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero h0') h0), ord_mul x (inv_ne_zero h0') h0, ord_inv]
    have := (hf x).resolve_left h0
    rw [hE] at this
    omega

variable [Finite ι] [D.P.IsReduced]

/-- **Unipotent points at the places** are those of one point over the field of functions, if the
degrees are large. -/
theorem exists_forall_conj_mem {S : Finset ι} (hS : IsUpper b (S : Set ι))
    (hdeg : ∀ i ∈ S, 2 * (genus k F : ℤ) - 2 < β.degree (D.P.root i))
    {n : Place k F → Points k H F} (hn : ∀ x, n x ∈ D.rootSubgroup (S : Set ι))
    {p₀ : Points k H F} (hp₀ : p₀ ∈ D.rootSubgroup (S : Set ι)) (hfin : {x | n x ≠ p₀}.Finite) :
    ∃ p ∈ D.rootSubgroup (S : Set ι), ∀ x,
      (β.point x)⁻¹ * ((n x)⁻¹ * p) * β.point x ∈ integralPoints k H x := by
  classical
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  induction hN : S.card generalizing S n p₀ with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hN
    have h1 (x) : n x = 1 := by simpa [rootSubgroup] using hn x
    exact ⟨1, one_mem _, fun x => by simp [h1]⟩
  | succ N ih =>
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => D.P.root' j r)
      (Finset.card_pos.1 (by omega))
    have hl : ∀ s ∈ S, ∀ j, b.IsPos j → ∀ l, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        D.P.root l = m • D.P.root j + n • D.P.root s → l ∈ ((S.erase i : Finset ι) : Set ι) := by
      intro s hs j hj l m n hm hn h
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, hS.mem s hs j hj l m n hm hn h⟩)
      rintro rfl
      have h1 : D.P.root' l r = (m : ℤ) * D.P.root' j r + (n : ℤ) * D.P.root' s r := by
        simp [RootPairing.root', h]
      nlinarith [hmin s hs, hr j hj, hr s (hS.isPos s hs)]
    have hS' : IsUpper b ((S.erase i : Finset ι) : Set ι) :=
      ⟨fun j hj => hS.isPos j (Finset.mem_of_mem_erase hj), fun s hs =>
        hl s (Finset.mem_of_mem_erase hs)⟩
    have hi' := hS.isPos i hi
    have hins : insert i ((S.erase i : Finset ι) : Set ι) = S := by
      rw [← Finset.coe_insert, Finset.insert_erase hi]
    have hle : (D.rootSubgroup ((S.erase i : Finset ι) : Set ι) : Subgroup (Points k H F)) ≤
        D.rootSubgroup (S : Set ι) := D.rootSubgroup_mono (hins ▸ Set.subset_insert _ _)
    choose a g hg hag using fun g : D.rootSubgroup (R := F) (S : Set ι) =>
      hS'.exists_eq_x_mul hi' (g := g) (by rw [hins]; exact g.2)
    have ha : {x | a ⟨n x, hn x⟩ ≠ a ⟨p₀, hp₀⟩}.Finite := hfin.subset fun x hx h => hx (by simp [h])
    obtain ⟨f, hf⟩ := β.exists_forall_inv_mul_sub_mem (hdeg i hi) ha
    have hx (q : F) : D.x i q ∈ D.rootSubgroup {i | b.IsPos i} := D.x_mem_rootSubgroup hi' q
    let q x := D.x i (f - a ⟨n x, hn x⟩)
    let w x := β.unipotent x * q x * (β.unipotent x)⁻¹ * (q x)⁻¹
    have hw x : w x ∈ D.rootSubgroup ((S.erase i : Finset ι) : Set ι) :=
      hS'.conj_x_mul_mem hi' (hl i hi) _ (β.unipotent_mem x)
    obtain ⟨p, hp, h⟩ := ih hS' (fun j hj => hdeg j (Finset.mem_of_mem_erase hj))
      (n := fun x => (q x)⁻¹ * (g ⟨n x, hn x⟩ * w x) * q x)
      (p₀ := (D.x i (f - a ⟨p₀, hp₀⟩))⁻¹ * g ⟨p₀, hp₀⟩ * D.x i (f - a ⟨p₀, hp₀⟩))
      (fun x => by
        simpa using hS'.conj_mem (inv_mem (hx _)) (mul_mem (hg ⟨n x, hn x⟩) (hw x)))
      (by simpa using hS'.conj_mem (inv_mem (hx _)) (hg ⟨p₀, hp₀⟩))
      ((hfin.union β.finite_unipotent).subset fun x h => by
        by_contra h'
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h'
        exact h (by simp [q, w, h'.1, h'.2]))
      (by rw [Finset.card_erase_of_mem hi]; omega)
    refine ⟨D.x i f * p, mul_mem (D.x_mem_rootSubgroup hi f) (hle hp), fun x => ?_⟩
    have hq : D.x i ((β.torus x (ofAdd (D.P.root i)))⁻¹ * (f - a ⟨n x, hn x⟩)) =
        (D.tor (β.torus x))⁻¹ * q x * D.tor (β.torus x) := by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_inv_eq_iff_eq_mul, D.tor_x,
        mul_inv_cancel_left₀ (β.torus_apply_ne_zero x _)]
    have hn' : (n x)⁻¹ * (D.x i f * p) = (g ⟨n x, hn x⟩)⁻¹ * (q x * p) := by
      have h1 : n x * (g ⟨n x, hn x⟩)⁻¹ = D.x i (a ⟨n x, hn x⟩) :=
        mul_inv_eq_of_eq_mul (hag ⟨n x, hn x⟩)
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, ← mul_assoc, ← D.x_add, add_sub_cancel]
    convert mul_mem (D.x_mem_integralPoints i (hf x)) (h x) using 1
    simp only [hn', hq, w, point]
    group

/-- **Splitting.** If the degrees are large on the roots on which a dominant coweight is positive,
then a point over the field of functions moves the points at the places to the roots on which it
vanishes. -/
theorem exists_joined_of_dominant {l : X →+ ℤ} (hl : ∀ i, b.IsPos i → 0 ≤ l (D.P.root i))
    (hdeg : ∀ i, 0 < l (D.P.root i) → 2 * (genus k F : ℤ) - 2 < β.degree (D.P.root i)) :
    ∃ β' : D.BorelForm F b, β'.Joined β ∧ β'.torus = β.torus ∧
      ∀ x, β'.unipotent x ∈ D.rootSubgroup {i | b.IsPos i ∧ l (D.P.root i) = 0} := by
  have h (x) : ∃ n ∈ D.rootSubgroup {i | 0 < l (D.P.root i)},
      ∃ m ∈ D.rootSubgroup {i | b.IsPos i ∧ l (D.P.root i) = 0},
        β.unipotent x = n * m ∧ (β.unipotent x = 1 → n = 1 ∧ m = 1) := by
    by_cases h : β.unipotent x = 1
    · exact ⟨1, one_mem _, 1, one_mem _, by simpa using h, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨n, hn, m, hm, h'⟩ := exists_eq_mul_of_dominant hl (β.unipotent_mem x)
      exact ⟨n, hn, m, hm, h', fun h'' => absurd h'' h⟩
  choose n hn m hm hnm h1 using h
  let β' : D.BorelForm F b :=
    { unipotent := m
      torus := β.torus
      unipotent_mem x := D.rootSubgroup_mono (fun _ h => h.1) (hm x)
      finite_unipotent := β.finite_unipotent.subset fun x hx h => hx (h1 x h).2
      finite_torus := β.finite_torus }
  have hS : ((Set.toFinite {i | 0 < l (D.P.root i)}).toFinset : Set ι) =
    {i | 0 < l (D.P.root i)} := Set.Finite.coe_toFinset _
  obtain ⟨p, -, h⟩ := β'.exists_forall_conj_mem (hS ▸ isUpper_of_dominant hl)
    (fun i hi => hdeg i (by simpa using hi)) (fun x => hS.symm ▸ hn x) (one_mem _)
    (β.finite_unipotent.subset fun x hx h => hx (h1 x h).1)
  refine ⟨β', ⟨p, fun x => ?_⟩, rfl, hm⟩
  convert h x using 1
  simp only [point, hnm, β']
  group

end BorelForm

end HopfAlgebra.CellDatum
