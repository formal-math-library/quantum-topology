import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order

/-!
# Central members of a shape from classes of components

Suppose every standard element `s` has a class `cls s` in `Γ →₀ ℕ`, a multiset of kinds of
components, from which `s` is recovered additively. Suppose the classes that occur can be enlarged
by one component of each of finitely many central kinds `P j`, multiplied and shrunk, and let `d j`
be the element of the class `P j`. Then the `d j` add to every standard element, they are
independent modulo `N`, and, when the monoid is saturated, a standard element congruent to
`∑ r j • d j` modulo `N` with `r j < N` is `∑ r j • d j + N • w` for some `w` of the monoid.

## Main results

* `Canon.StandardFaces.ClassMap.add_mem`
* `Canon.StandardFaces.ClassMap.residue_unique`
* `Canon.StandardFaces.ClassMap.exists_remainder`
-/

noncomputable section

open Finset Finsupp

namespace Canon.StandardFaces

variable {ι : Type*} {Γ : Type*}

/-- Classes of standard elements with central kinds `P` of components. -/
structure ClassMap (S : Shape ι) (Γ : Type*) {p : ℕ} (d : Fin p → S.L) where
  /-- The class of a standard element. -/
  cls : S.L → Γ →₀ ℕ
  /-- The element of a class. -/
  elt : (Γ →₀ ℕ) →+ (ι → ℕ)
  elt_cls : ∀ s, elt (cls s) = s
  /-- The central kinds. -/
  P : Fin p → Γ
  P_injective : Function.Injective P
  cls_central : ∀ j, cls (d j) = single (P j) 1
  exists_add : ∀ s j, ∃ q, cls q = cls s + single (P j) 1
  exists_nsmul : ∀ s (n : ℕ), ∃ q, cls q = n • cls s
  exists_le : ∀ s, ∀ f ≤ cls s, ∃ q, cls q = f

namespace ClassMap

variable {S : Shape ι} {p : ℕ} {d : Fin p → S.L} (M : ClassMap S Γ d)
include M

/-- Any numbers of central components may be added to a class. -/
lemma exists_add_sum (s : S.L) (r : Fin p → ℕ) (T : Finset (Fin p)) :
    ∃ q, M.cls q = M.cls s + ∑ j ∈ T, single (M.P j) (r j) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨s, by simp⟩
  | insert j T hj ih =>
    suffices ∀ n, ∃ q, M.cls q = M.cls s + ∑ i ∈ T, single (M.P i) (r i) + single (M.P j) n by
      obtain ⟨q, hq⟩ := this (r j)
      exact ⟨q, by rw [hq, sum_insert hj]; abel⟩
    intro n
    induction n with
    | zero => simpa using ih
    | succ n ihn =>
      obtain ⟨q, hq⟩ := ihn
      obtain ⟨q', hq'⟩ := M.exists_add q j
      exact ⟨q', by rw [hq', hq, add_assoc _ _ (single _ 1), ← single_add]⟩

/-- A standard element plus central members is standard, of the added class. -/
lemma exists_eq_add_sum (s : S.L) (r : Fin p → ℕ) :
    ∃ q : S.L, (q : ι → ℕ) = ∑ j, r j • (d j : ι → ℕ) + s ∧
      M.cls q = M.cls s + ∑ j, single (M.P j) (r j) := by
  obtain ⟨q, hq⟩ := M.exists_add_sum s r univ
  refine ⟨q, ?_, hq⟩
  rw [← M.elt_cls q, hq, map_add, M.elt_cls, map_sum, add_comm]
  refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) rfl
  rw [← smul_single_one, map_nsmul, ← M.cls_central, M.elt_cls]

/-- The central members add to every standard element. -/
theorem add_mem (s : ι → ℕ) (hs : s ∈ S.L) (j : Fin p) : s + d j ∈ S.L := by
  obtain ⟨q, hq⟩ := M.exists_add ⟨s, hs⟩ j
  have h : (q : ι → ℕ) = s + d j := by
    rw [← M.elt_cls q, hq, map_add, M.elt_cls, ← M.cls_central, M.elt_cls]
  exact h ▸ q.2

/-- The class of a multiple. -/
lemma cls_nsmul (s : S.L) (n : ℕ) :
    M.cls ⟨n • (s : ι → ℕ), S.nsmul_std n s s.2⟩ = n • M.cls s := by
  obtain ⟨q, hq⟩ := M.exists_nsmul s n
  have h : q = ⟨n • (s : ι → ℕ), S.nsmul_std n s s.2⟩ := Subtype.ext <| by
    change (q : ι → ℕ) = n • (s : ι → ℕ)
    rw [← M.elt_cls q, hq, map_nsmul, M.elt_cls]
  exact h ▸ hq

/-- Counts at a central kind. -/
lemma sum_single_apply (r : Fin p → ℕ) (i : Fin p) :
    (∑ j, single (M.P j) (r j) : Γ →₀ ℕ) (M.P i) = r i := by
  rw [Finsupp.finsetSum_apply, sum_eq_single i
    (fun j _ hj => single_eq_of_ne (M.P_injective.ne hj.symm)) (by simp), single_eq_same]

/-- The central members are independent modulo `N` over the standard elements. -/
theorem residue_unique {N : ℕ} (r r' : Fin p → Fin N) {a b : ι → ℕ} (ha : a ∈ S.L) (hb : b ∈ S.L)
    (h : ∑ j, (r j : ℕ) • (d j : ι → ℕ) + N • a = ∑ j, (r' j : ℕ) • (d j : ι → ℕ) + N • b) :
    r = r' := by
  obtain ⟨x, hx, hxc⟩ := M.exists_eq_add_sum ⟨N • a, S.nsmul_std N a ha⟩ fun j => (r j : ℕ)
  obtain ⟨y, hy, hyc⟩ := M.exists_eq_add_sum ⟨N • b, S.nsmul_std N b hb⟩ fun j => (r' j : ℕ)
  have hxy : x = y := Subtype.ext (by rw [hx, hy, h])
  rw [M.cls_nsmul ⟨a, ha⟩] at hxc
  rw [← hxy, M.cls_nsmul ⟨b, hb⟩, hxc] at hyc
  funext i
  have := DFunLike.congr_fun hyc (M.P i)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, M.sum_single_apply] at this
  refine Fin.ext ?_
  have e := congrArg (· % N) this
  simpa [Nat.add_mod, Nat.mod_eq_of_lt (r i).2, Nat.mod_eq_of_lt (r' i).2] using e

/-- **Remainders.** In a saturated monoid a standard element congruent to a product of powers of
the central members is one times an `N`-th power. -/
theorem exists_remainder {N : ℕ} [NeZero N]
    (hsat : ∀ x v : ι → ℕ, v ∈ S.monoid → v + x ∈ S.monoid → N • x ∈ S.monoid → x ∈ S.monoid)
    {s : ι → ℕ} (hs : s ∈ S.L) (r : Fin p → Fin N) {u v : ι → ℕ} (hu : u ∈ S.monoid)
    (hv : v ∈ S.monoid) (h : s + N • v = ∑ j, (r j : ℕ) • (d j : ι → ℕ) + N • u) :
    ∃ w ∈ S.monoid, s = ∑ j, (r j : ℕ) • (d j : ι → ℕ) + N • w := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  set D : ι → ℕ := ∑ j, (d j : ι → ℕ) with hD
  have hDm : D ∈ S.monoid := sum_mem fun j _ => S.subset_closure (d j).2
  obtain ⟨c, hc, hcc⟩ := M.exists_eq_add_sum ⟨s, hs⟩ fun j => N - (r j : ℕ)
  have hpair : ∑ j, (r j : ℕ) • (d j : ι → ℕ) + ∑ j, (N - (r j : ℕ)) • (d j : ι → ℕ) = N • D := by
    rw [hD, Finset.smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← add_smul, Nat.add_sub_cancel' (r j).2.le]
  -- the standard element `c = s + ∑ (N - r j) • d j` is a multiple of `N`
  have hcv : N • v + (c : ι → ℕ) = N • (u + D) := by
    rw [hc, smul_add, ← hpair, add_comm _ s, ← add_assoc, add_comm (N • v) s, h]
    abel
  set y : ι → ℕ := u + D - v
  have hvy : v + y = u + D := funext fun i => by
    have := congr_fun hcv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have : v i ≤ u i + D i :=
      Nat.le_of_mul_le_mul_left (this ▸ Nat.le_add_right _ _) hNpos
    simp only [y, Pi.add_apply, Pi.sub_apply]
    omega
  have hNy : N • y = c := add_left_cancel (a := N • v) (by rw [hcv, ← smul_add, hvy])
  have hyL : y ∈ S.L := by
    have hym : y ∈ S.monoid :=
      hsat y v hv (hvy ▸ AddSubmonoid.add_mem _ hu hDm) (hNy ▸ S.subset_closure c.2)
    refine S.left_mem hym (nsmul_mem hym (N - 1)) ?_
    rw [← succ_nsmul', Nat.sub_add_cancel hNpos, hNy]
    exact c.2
  -- the class of `s` contains at least `r j` components of the kind `P j`
  have hcls : M.cls c = N • M.cls ⟨y, hyL⟩ := by
    rw [← M.cls_nsmul]
    exact congrArg M.cls (Subtype.ext hNy.symm)
  have hle : ∀ i, (r i : ℕ) ≤ M.cls ⟨s, hs⟩ (M.P i) := fun i => by
    have := DFunLike.congr_fun (hcls.symm.trans hcc) (M.P i)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, M.sum_single_apply] at this
    have hr := (r i).2
    by_contra hlt
    rcases Nat.eq_zero_or_pos (M.cls ⟨y, hyL⟩ (M.P i)) with h0 | h0
    · rw [h0, mul_zero] at this
      omega
    · have := Nat.le_mul_of_pos_right N h0
      omega
  have hle' : (∑ j, single (M.P j) (r j : ℕ)) ≤ M.cls ⟨s, hs⟩ := fun x => by
    by_cases hx : ∃ i, M.P i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [M.sum_single_apply]
      exact hle i
    · rw [Finsupp.finsetSum_apply,
        sum_eq_zero fun j _ => single_eq_of_ne fun e => hx ⟨j, e.symm⟩]
      exact Nat.zero_le _
  obtain ⟨q, hq⟩ := M.exists_le ⟨s, hs⟩ _ (tsub_le_self (a := M.cls ⟨s, hs⟩)
    (b := ∑ j, single (M.P j) (r j : ℕ)))
  have hsq : s = ∑ j, (r j : ℕ) • (d j : ι → ℕ) + q := by
    rw [← M.elt_cls q, hq]
    conv_lhs => rw [show s = M.elt (M.cls ⟨s, hs⟩) from (M.elt_cls ⟨s, hs⟩).symm,
      ← add_tsub_cancel_of_le hle', map_add, map_sum]
    refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) rfl
    rw [← smul_single_one, map_nsmul, ← M.cls_central, M.elt_cls]
  -- remove one of each central kind from the `N`-th root
  have hqy : (q : ι → ℕ) + N • D = N • y := by
    rw [hNy, hc, ← hpair]
    change _ = _ + s
    rw [hsq]
    abel
  have hDy : D + (y - D) = y := funext fun i => by
    have := congr_fun hqy i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have : D i ≤ y i := Nat.le_of_mul_le_mul_left (this ▸ Nat.le_add_left _ _) hNpos
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have hw : N • (y - D) = q := add_left_cancel (a := N • D) (by
    rw [← smul_add, hDy, ← hqy, add_comm])
  refine ⟨y - D, hsat _ D hDm (hDy.symm ▸ S.subset_closure hyL) (hw ▸ S.subset_closure q.2), ?_⟩
  rw [hw]
  exact hsq

end ClassMap

end Canon.StandardFaces

end
