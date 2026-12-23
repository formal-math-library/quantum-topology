/-
The ends and the common points of finite families of pieces.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Set.Card

/-!
# Ends and meetings of finite families

* `Surface.FlatCover.endPoint`: the two ends of each piece, and what they say on `ends`.
* `Surface.FlatCover.sum_multiplicity_comm`: the common passages of two families, counted along
  either family.
-/

open Set

namespace Surface.FlatCover

variable {X ι κ : Type*} {g : ι → ℝ → X} {a : ι → ℝ} {k : κ → ℝ → X} {b : κ → ℝ} {x : X}

/-- The beginning and the end of each piece. -/
def endPoint (g : ι → ℝ → X) (a : ι → ℝ) : ι ⊕ ι → X :=
  Sum.elim (fun i => g i 0) fun i => g i (a i)

/-- The ends at a point are counted by the pieces beginning and the pieces ending there. -/
theorem ends_eq_ncard_add [Finite ι] (ha : ∀ i, 0 ≤ a i) :
    ends g a x = {i | g i 0 = x}.ncard + {i | g i (a i) = x}.ncard := by
  refine congrArg₂ (· + ·) (Set.ncard_congr (fun p _ => p.1) ?_ ?_ fun i hi => ?_)
    (Set.ncard_congr (fun p _ => p.1) ?_ ?_ fun i hi => ?_)
  · exact fun p hp => by simpa [← hp.2] using hp.1.2
  · rintro ⟨i, t⟩ ⟨j, s⟩ hp hq (rfl : i = j)
    simp [show t = 0 from hp.2, show s = 0 from hq.2]
  · exact ⟨(i, 0), ⟨⟨⟨le_rfl, ha i⟩, hi⟩, rfl⟩, rfl⟩
  · exact fun p hp => by simpa [← hp.2] using hp.1.2
  · rintro ⟨i, t⟩ ⟨j, s⟩ hp hq (rfl : i = j)
    simp [show t = a i from hp.2, show s = a i from hq.2]
  · exact ⟨(i, a i), ⟨⟨⟨ha i, le_rfl⟩, hi⟩, rfl⟩, rfl⟩

/-- The number of ends at a point is the number of its indices. -/
theorem ends_eq_ncard_endPoint [Finite ι] (ha : ∀ i, 0 ≤ a i) :
    ends g a x = {z | endPoint g a z = x}.ncard := by
  have h : {z | endPoint g a z = x} =
      Sum.inl '' {i | g i 0 = x} ∪ Sum.inr '' {i | g i (a i) = x} := by
    ext (i | i) <;> simp [endPoint]
  rw [h, ncard_union_eq, ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective, ends_eq_ncard_add ha]
  exact Set.disjoint_left.2 fun z ⟨i, _, hi⟩ ⟨j, _, hj⟩ => Sum.inl_ne_inr (hi.trans hj.symm)

/-- No piece ends at a point exactly when it is none of the end points. -/
theorem ends_eq_zero_iff [Finite ι] (ha : ∀ i, 0 ≤ a i) :
    ends g a x = 0 ↔ ∀ z, endPoint g a z ≠ x := by
  simp [ends_eq_ncard_endPoint ha, Set.ncard_eq_zero (toFinite _), eq_empty_iff_forall_notMem]

/-- Along a chain an even number of pieces end at every point but the first and the last. -/
theorem even_ends_of_path {n : ℕ} {g : Fin n → ℝ → X} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {v : Fin (n + 1) → X} (hv : ∀ i, g i 0 = v i.castSucc ∧ g i (a i) = v i.succ)
    (h0 : v 0 ≠ x) (hl : v (Fin.last n) ≠ x) : Even (ends g a x) := by
  have h1 : Fin.castSucc '' {i | g i 0 = x} = {j | v j = x} := by
    refine Subset.antisymm (image_subset_iff.2 fun i hi => (hv i).1.symm.trans hi) fun j hj => ?_
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last n from fun h => hl (h ▸ hj))
    exact ⟨i, (hv i).1.trans hj, rfl⟩
  have h2 : Fin.succ '' {i | g i (a i) = x} = {j | v j = x} := by
    refine Subset.antisymm (image_subset_iff.2 fun i hi => (hv i).2.symm.trans hi) fun j hj => ?_
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 from fun h => h0 (h ▸ hj))
    exact ⟨i, (hv i).2.trans hj, rfl⟩
  rw [ends_eq_ncard_add ha, ← ncard_image_of_injective _ (Fin.castSucc_injective n),
    ← ncard_image_of_injective {i | g i (a i) = x} (Fin.succ_injective n), h1, h2]
  exact ⟨_, rfl⟩

/-- Around a cycle every sign of the points occurs an even number of times at the ends. -/
theorem prod_ends_eq_one [Fintype ι] (ha : ∀ i, 0 ≤ a i) (hev : ∀ x, Even (ends g a x))
    (c : X → ℤˣ) : ∏ i, c (g i 0) * c (g i (a i)) = 1 := by
  classical
  calc ∏ i, c (g i 0) * c (g i (a i)) = ∏ z, c (endPoint g a z) := by
        rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
        rfl
    _ = 1 := by
        rw [Finset.prod_comp]
        refine Finset.prod_eq_one fun y _ => ?_
        have h := hev y
        rw [ends_eq_ncard_endPoint ha, ← Finset.coe_filter_univ, ncard_coe_finset] at h
        rcases Int.units_eq_one_or (c y) with hc | hc <;> simp [hc, h.neg_one_pow]

/-- A piece with finitely many passages through each point meets a finite set finitely often. -/
theorem finite_meetings (hfin : ∀ y, (passages g a y).Finite) (i : ι) {P : Set X}
    (hP : P.Finite) : {r ∈ Icc 0 (a i) | g i r ∈ P}.Finite := by
  refine (hP.biUnion fun y _ =>
    (hfin y).preimage (Prod.mk_right_injective i).injOn).subset fun r hr => ?_
  exact mem_biUnion hr.2 (show (i, r) ∈ passages g a (g i r) from ⟨hr.1, rfl⟩)

/-- The pairs of a passage of one family and a passage of another through one point, counted
along the first. -/
theorem sum_multiplicity_eq_ncard [Fintype ι] (R : ι → Finset ℝ)
    (hR : ∀ i r, r ∈ R i ↔ r ∈ Icc 0 (a i) ∧ g i r ∈ pieceSet k b)
    (hk : ∀ y, (passages k b y).Finite) :
    ∑ i, ∑ r ∈ R i, multiplicity k b (g i r) =
      {q : (ι × ℝ) × (κ × ℝ) | q.1.2 ∈ Icc 0 (a q.1.1) ∧
        q.2 ∈ passages k b (g q.1.1 q.1.2)}.ncard := by
  classical
  set F := (Finset.univ.sigma fun i => R i).sigma fun z => (hk (g z.1 z.2)).toFinset
  have hF : F.card = ∑ i, ∑ r ∈ R i, multiplicity k b (g i r) := by
    simp only [F, Finset.card_sigma, Finset.sum_sigma, multiplicity,
      Set.ncard_eq_toFinset_card _ (hk _)]
  set φ : (Σ _ : (Σ _ : ι, ℝ), κ × ℝ) → (ι × ℝ) × (κ × ℝ) := fun z => ((z.1.1, z.1.2), z.2)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨i, r⟩, w⟩ ⟨⟨j, t⟩, w'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  rw [← hF, ← Finset.card_image_of_injective F hφ, ← ncard_coe_finset]
  congr 1
  ext ⟨⟨i, r⟩, w⟩
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, F, Finset.mem_sigma, Finset.mem_univ,
    true_and, Set.Finite.mem_toFinset, hR, mem_ofPred_eq, φ]
  refine ⟨?_, fun h => ⟨⟨⟨i, r⟩, w⟩, ⟨⟨h.1, ?_⟩, h.2⟩, rfl⟩⟩
  · rintro ⟨⟨⟨j, t⟩, w'⟩, ⟨⟨ht, -⟩, hw⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    exact ⟨ht, hw⟩
  · exact mem_iUnion.2 ⟨w.1, w.2, h.2.1, h.2.2⟩

/-- **Double counting.** The common passages of two families are counted along either. -/
theorem sum_multiplicity_comm [Fintype ι] [Fintype κ] (R : ι → Finset ℝ) (S : κ → Finset ℝ)
    (hR : ∀ i r, r ∈ R i ↔ r ∈ Icc 0 (a i) ∧ g i r ∈ pieceSet k b)
    (hS : ∀ l r, r ∈ S l ↔ r ∈ Icc 0 (b l) ∧ k l r ∈ pieceSet g a)
    (hg : ∀ y, (passages g a y).Finite) (hk : ∀ y, (passages k b y).Finite) :
    ∑ i, ∑ r ∈ R i, multiplicity k b (g i r) = ∑ l, ∑ r ∈ S l, multiplicity g a (k l r) := by
  rw [sum_multiplicity_eq_ncard R hR hk, sum_multiplicity_eq_ncard S hS hg,
    ← ncard_image_of_injective _ Prod.swap_injective]
  congr 1
  ext ⟨⟨l, t⟩, ⟨i, r⟩⟩
  simp only [image_swap_eq_preimage_swap, mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq,
    passages]
  exact ⟨fun ⟨hr, ht, he⟩ => ⟨ht, hr, he.symm⟩, fun ⟨ht, hr, he⟩ => ⟨hr, ht, he.symm⟩⟩

/-- A sign which changes along the steps of a chain changes in all by their product. -/
theorem apply_last_eq_prod_mul {n : ℕ} (φ : Fin (n + 1) → ℤˣ) (ε : Fin n → ℤˣ)
    (h : ∀ i, φ i.succ = ε i * φ i.castSucc) : φ (Fin.last n) = (∏ i, ε i) * φ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i => φ i.castSucc) (fun i => ε i.castSucc) fun i => by
      rw [Fin.castSucc_succ, h]
    simp only [Fin.castSucc_zero] at h1
    rw [← Fin.succ_last, h, h1, Fin.prod_univ_castSucc, ← mul_assoc, mul_comm (ε _)]

end Surface.FlatCover
