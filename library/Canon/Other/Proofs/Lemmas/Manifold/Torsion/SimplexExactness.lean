import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagBlocks
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

/-!
# Exactness below a simplex

The faces of a simplex form an acyclic augmented complex: a cone from one vertex. So the
incidences of a finite simplicial complex, read downwards, are exact above each simplex, the top
cycle being the augmentation, and the flags ending at a simplex have the homology of the simplex
relative to its boundary.

## Main results

* `Canon.exists_faceCone`: the cone on the subsets of a finite set.
* `Canon.isExactAbove_subfaces`: the exactness for the faces of a simplicial complex.
-/

noncomputable section

open Finset

namespace Canon

variable {V : Type*} [DecidableEq V]

/-- Let incidences of subsets of `S` be units on the facets and square to zero. On the subsets of
one size the cone from `v` inverts the boundary of every cycle. -/
theorem exists_faceCone {S : Finset V} {v : V} (hv : v ∈ S) {D : Finset V → Finset V → ℤ}
    (hunit : ∀ A, ∀ x ∈ S, A ⊆ S → x ∉ A → D A (insert x A) * D A (insert x A) = 1)
    (hsquare : ∀ A, ∀ x ∈ S, ∀ y ∈ S, A ⊆ S → x ∉ A → y ∉ A → x ≠ y →
      D A (insert x A) * D (insert x A) (insert y (insert x A)) +
        D A (insert y A) * D (insert y A) (insert y (insert x A)) = 0)
    (c : Finset V → ℤ) (k : ℕ)
    (hcyc : ∀ A, A ⊆ S → A.card = k → ∑ x ∈ S \ A, c (insert x A) * D A (insert x A) = 0) :
    ∃ e : Finset V → ℤ, ∀ R, R ⊆ S → R.card = k + 1 →
      c R = ∑ x ∈ S \ R, e (insert x R) * D R (insert x R) := by
  refine ⟨fun Q => if v ∈ Q then c (Q.erase v) * D (Q.erase v) Q else 0, fun R hR hcard => ?_⟩
  by_cases hvR : v ∈ R
  · set A := R.erase v with hA
    have hins : insert v A = R := Finset.insert_erase hvR
    have hvA : v ∉ A := Finset.notMem_erase v R
    have hAS : A ⊆ S := (Finset.erase_subset _ _).trans hR
    have h0 := hcyc A hAS (by rw [hA, Finset.card_erase_of_mem hvR, hcard, Nat.add_sub_cancel])
    have hset : S \ A = insert v (S \ R) := by
      ext x
      simp only [hA, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · intro h
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨h.1, fun hx => h.2 ⟨hxv, hx⟩⟩
      · rintro (rfl | h)
        exacts [⟨hv, fun h => h.1 rfl⟩, ⟨h.1, fun h' => h.2 h'.2⟩]
    rw [hset, Finset.sum_insert (by simp [hvR]), hins] at h0
    have hu : D A R * D A R = 1 := hins ▸ hunit A v hv hAS hvA
    have hterm : ∀ x ∈ S \ R, (if v ∈ insert x R then
          c ((insert x R).erase v) * D ((insert x R).erase v) (insert x R) else 0) *
        D R (insert x R) = -(D A R * (c (insert x A) * D A (insert x A))) := by
      intro x hx
      obtain ⟨hxS, hxR⟩ := Finset.mem_sdiff.1 hx
      have hxv : x ≠ v := fun e => hxR (e ▸ hvR)
      have hxA : x ∉ A := fun h => hxR (Finset.mem_of_mem_erase h)
      have he : (insert x R).erase v = insert x A := by
        rw [Finset.erase_insert_of_ne hxv]
      have hs := hsquare A v hv x hxS hAS hvA hxA hxv.symm
      rw [hins] at hs
      have hu1 := hunit (insert x A) v hv (Finset.insert_subset hxS hAS)
        (by simp [hxv.symm, hvA])
      rw [Finset.insert_comm, hins] at hu1
      rw [if_pos (Finset.mem_insert_of_mem hvR), he]
      linear_combination c (insert x A) * D (insert x A) (insert x R) * D A R * hs -
        D A R * c (insert x A) * D A (insert x A) * hu1 -
        c (insert x A) * D (insert x A) (insert x R) * D R (insert x R) * hu
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    linear_combination D A R * h0 - c R * hu
  · rw [Finset.sum_eq_single v]
    · dsimp only
      rw [if_pos (Finset.mem_insert_self v R), Finset.erase_insert hvR, mul_assoc,
        hunit R v hv hR hvR, mul_one]
    · intro x _ hxv
      dsimp only
      rw [if_neg (by simp [hxv.symm, hvR]), zero_mul]
    · exact fun h => absurd (Finset.mem_sdiff.2 ⟨hv, hvR⟩) h

variable {σ : Type*} [Fintype σ] {face : σ → Finset V} {deg : σ → ℕ} {d : σ → σ → ℤ} {m : ℕ}

/-- The sum over the faces of `S` one vertex larger than `A`. -/
theorem sum_filter_facet {S A : Finset V} (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = deg s + 1)
    (hdown : ∀ T, T ⊆ S → T.Nonempty → ∃ q, face q = T) (hA : A ⊆ S) (g : Finset V → ℤ) :
    ∑ q with A ⊆ face q ∧ face q ⊆ S ∧ deg q = A.card, g (face q) =
      ∑ x ∈ S \ A, g (insert x A) := by
  classical
  rw [← Finset.sum_image (g := face) (fun a _ b _ h => hinj h),
    ← Finset.sum_image (g := fun x => insert x A) (s := S \ A) ?_]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      obtain ⟨x, hx, hxA⟩ := Finset.exists_of_ssubset (h1.ssubset_of_ne fun e => by
        have := congrArg Finset.card e
        rw [hcard] at this
        omega)
      refine ⟨x, ⟨h2 hx, hxA⟩, Finset.eq_of_subset_of_card_le (Finset.insert_subset hx h1) ?_⟩
      rw [Finset.card_insert_of_notMem hxA, hcard]
      omega
    · rintro ⟨x, ⟨hxS, hxA⟩, rfl⟩
      obtain ⟨q, hq⟩ := hdown (insert x A) (Finset.insert_subset hxS hA)
        (Finset.insert_nonempty _ _)
      refine ⟨q, ⟨hq ▸ Finset.subset_insert _ _, hq ▸ Finset.insert_subset hxS hA, ?_⟩, hq⟩
      have := hcard q
      rw [hq, Finset.card_insert_of_notMem hxA] at this
      omega
  · intro x hx y hy h
    have hxA := (Finset.mem_sdiff.1 hx).2
    dsimp only at h
    have : x ∈ insert y A := h ▸ Finset.mem_insert_self x A
    exact (Finset.mem_insert.1 this).resolve_right hxA

/-- **Exactness below the simplices.** Read downwards, the incidences of a simplicial complex are
exact above each simplex. -/
theorem isExactAbove_subfaces (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = deg s + 1)
    (hdown : ∀ s T, T ⊆ face s → T.Nonempty → ∃ q, face q = T) (hm : ∀ s, deg s ≤ m)
    (hfacet : ∀ r s, d r s ≠ 0 → face r ⊆ face s ∧ deg s = deg r + 1)
    (hunit : ∀ r s, face r ⊆ face s → deg s = deg r + 1 → d r s * d r s = 1)
    (hmul : ∀ r s, ∑ t, d r t * d t s = 0)
    (haug : ∀ s, ∑ r, d r s * (if deg r = 0 then 1 else 0) = 0) :
    IsExactAbove (fun r s => face s ⊂ face r) (fun s => m - deg s) m (fun r s => d s r)
      (fun s => if deg s = 0 then 1 else 0) := by
  classical
  have hlt : ∀ {r s}, face r ⊂ face s → deg r < deg s := fun {r s} h => by
    have := Finset.card_lt_card h
    rw [hcard, hcard] at this
    omega
  have hlt' : ∀ {r s}, d r s ≠ 0 → face r ⊂ face s := fun {r s} h =>
    (hfacet r s h).1.ssubset_of_ne fun e => by
      have := (hfacet r s h).2
      have := congrArg Finset.card e
      rw [hcard, hcard] at this
      omega
  refine
    { trans := fun h h' => h'.trans h
      deg_lt := fun {r s} h => by have := hlt h; have := hm r; omega
      deg_le := fun s => Nat.sub_le _ _
      lt_of_incidence := fun h => hlt' h
      deg_of_incidence := fun {r s} h => by have := (hfacet s r h).2; have := hm r; omega
      incidence_mul := fun r s => by simpa [mul_comm] using hmul s r
      incidence_cycle := fun r => haug r
      deg_of_top := fun {s} h => by
        have : deg s = 0 := of_not_not fun e => h (if_neg e)
        omega
      isUnit_top := fun {s} h => by
        rw [if_pos (by have := hm s; omega)]
        exact isUnit_one
      exists_incidence := fun {s} h => ?_
      exact := fun s j c hc hcyc hco => ?_ }
  · obtain ⟨x, hx⟩ : (face s).Nonempty := Finset.card_pos.1 (by rw [hcard]; omega)
    obtain ⟨t, ht⟩ := hdown s ((face s).erase x) (Finset.erase_subset _ _) (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hcard]; omega)
    refine ⟨t, fun e => ?_⟩
    have htd : deg t + 1 = deg s := by
      have := hcard t
      rw [ht, Finset.card_erase_of_mem hx, hcard] at this
      omega
    simpa [e] using hunit t s (ht ▸ Finset.erase_subset _ _) htd.symm
  obtain ⟨v, hv⟩ : (face s).Nonempty := Finset.card_pos.1 (by rw [hcard]; omega)
  by_cases hex : ∃ r, c r ≠ 0
  swap
  · push Not at hex
    exact ⟨0, fun q hq => absurd rfl hq, fun r => by simp [hex r]⟩
  obtain ⟨r₀, hr₀⟩ := hex
  -- the faces of the simplex, the empty one with augmentation
  let D : Finset V → Finset V → ℤ := fun A B =>
    if A = ∅ then 1 else ∑ r with face r = A, ∑ q with face q = B, d r q
  let C : Finset V → ℤ := fun A => ∑ r with face r = A, c r
  have hsingle : ∀ (f : σ → ℤ) q, ∑ r with face r = face q, f r = f q := fun f q =>
    Finset.sum_eq_single_of_mem q (by simp) fun r hr hne =>
      absurd (hinj (Finset.mem_filter.1 hr).2) hne
  have hDface : ∀ r q, D (face r) (face q) = d r q := fun r q => by
    have h : face r ≠ ∅ := fun e => by simpa [e] using hcard r
    simp only [D, if_neg h, hsingle]
  have hdown' := hdown s
  have hD : ∀ A, ∀ x ∈ face s, A ⊆ face s → x ∉ A →
      (A = ∅ ∧ D A (insert x A) = 1) ∨ ∃ r q, face r = A ∧ face q = insert x A ∧
        deg q = deg r + 1 ∧ D A (insert x A) = d r q := by
    intro A x hx hA hxA
    by_cases hA0 : A = ∅
    · exact Or.inl ⟨hA0, if_pos hA0⟩
    · obtain ⟨r, hr⟩ := hdown' A hA (Finset.nonempty_iff_ne_empty.2 hA0)
      obtain ⟨q, hq⟩ := hdown' _ (Finset.insert_subset hx hA) (Finset.insert_nonempty x A)
      refine Or.inr ⟨r, q, hr, hq, ?_, hq ▸ hr ▸ hDface r q⟩
      have := hcard q
      rw [hq, Finset.card_insert_of_notMem hxA, ← hr, hcard] at this
      omega
  have hj : j ≤ m ∧ j ≠ 0 := by
    have h := hc r₀ hr₀
    have := hlt h.1
    have := hm s
    omega
  obtain ⟨e, he⟩ := exists_faceCone (S := face s) hv (D := D)
    (fun A x hx hA hxA => by
      rcases hD A x hx hA hxA with ⟨-, h⟩ | ⟨r, q, hr, hq, hdeg, h⟩
      · rw [h, mul_one]
      · rw [h]
        exact hunit r q (hr ▸ hq ▸ Finset.subset_insert x A) hdeg)
    (fun A x hx y hy hA hxA hyA hxy => by
      obtain ⟨a, ha⟩ := hdown' (insert x A) (Finset.insert_subset hx hA)
        (Finset.insert_nonempty _ _)
      obtain ⟨b, hb⟩ := hdown' (insert y A) (Finset.insert_subset hy hA)
        (Finset.insert_nonempty _ _)
      obtain ⟨q, hq⟩ := hdown' (insert y (insert x A))
        (Finset.insert_subset hy (Finset.insert_subset hx hA)) (Finset.insert_nonempty _ _)
      have hab : a ≠ b := fun e => by
        rw [e, hb] at ha
        exact hxy ((Finset.mem_insert.1 (ha ▸ Finset.mem_insert_self x A)).resolve_right hxA)
      have hqc := hcard q
      have hac := hcard a
      have hbc := hcard b
      rw [hq, Finset.card_insert_of_notMem (by simp [hxy.symm, hyA]),
        Finset.card_insert_of_notMem hxA] at hqc
      rw [ha, Finset.card_insert_of_notMem hxA] at hac
      rw [hb, Finset.card_insert_of_notMem hyA] at hbc
      -- only the two middle faces meet both ends
      have hmid : ∀ t, d t q ≠ 0 → A ⊆ face t → t = a ∨ t = b := fun t h2 h1 => by
        obtain ⟨h3, h4⟩ := hfacet t q h2
        have hlast : ∀ z ∈ face t, z ∉ A → z = x ∨ z = y := fun z hz hzA => by
          rcases Finset.mem_insert.1 (hq ▸ h3 hz) with rfl | hz'
          · exact Or.inr rfl
          · exact Or.inl ((Finset.mem_insert.1 hz').resolve_right hzA)
        obtain ⟨z, hz, hzA⟩ := Finset.exists_of_ssubset (h1.ssubset_of_ne fun e => by
          have := congrArg Finset.card e
          rw [hcard] at this
          omega)
        have hzt : insert z A = face t := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hz h1) (by rw [Finset.card_insert_of_notMem hzA, hcard]; omega)
        rcases hlast z hz hzA with rfl | rfl
        · exact Or.inl (hinj (hzt.symm.trans ha.symm))
        · exact Or.inr (hinj (hzt.symm.trans hb.symm))
      rw [← hq, ← ha, ← hb, hDface, hDface]
      rcases Finset.eq_empty_or_nonempty A with rfl | hne
      · simp only [D, if_true, one_mul]
        refine (Finset.sum_pair (f := fun t => d t q) hab).symm.trans ?_
        rw [← haug q]
        refine (Finset.sum_congr rfl fun t ht => ?_).trans
          (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => of_not_not fun h => ht ?_)
        · rw [if_pos, mul_one]
          rcases Finset.mem_insert.1 ht with rfl | ht
          · simp at hac; omega
          · rw [Finset.mem_singleton] at ht; subst ht; simp at hbc; omega
        · simpa using hmid t (left_ne_zero_of_mul h) (Finset.empty_subset _)
      · obtain ⟨r, hr⟩ := hdown' A hA hne
        rw [← hr, hDface, hDface, ← hmul r q]
        refine (Finset.sum_pair (f := fun t => d r t * d t q) hab).symm.trans ?_
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => of_not_not fun h => ht ?_
        simpa using hmid t (right_ne_zero_of_mul h) (hr ▸ (hfacet r t (left_ne_zero_of_mul h)).1))
    C (m - j) (fun A hA hcardA => by
      rw [← sum_filter_facet hinj hcard hdown' hA fun B => C B * D A B]
      rcases Finset.eq_empty_or_nonempty A with rfl | hne
      · rw [Finset.sum_congr rfl fun q _ => show C (face q) * D ∅ (face q) = c q by
          rw [show D ∅ (face q) = 1 from if_pos rfl, mul_one,
            show C (face q) = c q from hsingle c q]]
        refine Eq.trans ?_ hco
        refine Eq.trans (Finset.sum_congr rfl fun q hq => ?_)
            (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => of_not_not fun h => hq ?_)
        · rw [if_pos ((Finset.mem_filter.1 hq).2.2.2.trans Finset.card_empty), mul_one]
        · have h1 := hc q (left_ne_zero_of_mul h)
          have h2 : deg q = 0 := of_not_not fun e => right_ne_zero_of_mul h (if_neg e)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.empty_subset _, h1.1.1, by simpa⟩
      · obtain ⟨t, ht⟩ := hdown' A hA hne
        rw [Finset.sum_congr rfl fun q _ => show C (face q) * D A (face q) = c q * d t q by
          rw [← ht, hDface, show C (face q) = c q from hsingle c q]]
        refine Eq.trans ?_ (hcyc t)
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => of_not_not fun h => hq ?_
        have h1 := (hc q (left_ne_zero_of_mul h)).1
        have h2 := hfacet t q (right_ne_zero_of_mul h)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ht ▸ h2.1, h1.1, ?_⟩
        have := hcard t
        rw [ht] at this
        omega)
  refine ⟨fun q => if face q ⊆ face s ∧ deg q = m - j + 1 then e (face q) else 0,
    fun q hq => ?_, fun r => ?_⟩
  · obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 hq).1
    refine ⟨?_, by omega⟩
    rcases eq_or_ne q s with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (h1.ssubset_of_ne fun e => hne (hinj e))
  by_cases hr : face r ⊆ face s ∧ deg r = m - j
  · have hrc : (face r).card = m - j + 1 := by rw [hcard, hr.2]
    have h := he (face r) hr.1 hrc
    rw [← sum_filter_facet hinj hcard hdown' hr.1 fun B => e B * D (face r) B] at h
    rw [← show C (face r) = c r from hsingle c r, h]
    refine (Finset.sum_congr rfl fun q hq => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => of_not_not fun h => hq ?_)
    · obtain ⟨-, -, h2, h3⟩ := Finset.mem_filter.1 hq
      dsimp only
      rw [if_pos ⟨h2, by omega⟩, hDface]
    · obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 (left_ne_zero_of_mul h)).1
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hfacet r q (right_ne_zero_of_mul h)).1, h1, by omega⟩
  · rw [of_not_not fun h => hr ⟨(hc r h).1.1, by have := (hc r h).2; have := hm r; omega⟩]
    refine (Finset.sum_eq_zero fun q _ => of_not_not fun h => hr ?_).symm
    obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 (left_ne_zero_of_mul h)).1
    obtain ⟨h3, h4⟩ := hfacet r q (right_ne_zero_of_mul h)
    exact ⟨h3.trans h1, by omega⟩

end Canon
