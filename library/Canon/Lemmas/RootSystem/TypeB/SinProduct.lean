/-
Weyl's product of sines in type `B_n`.
-/
import Canon.Lemmas.RootSystem.TypeB.Roots
import Canon.Lemmas.RootSystem.SinWeylProduct
import Mathlib.Order.Interval.Finset.Fin

/-!
# Weyl's product of sines in type `B_n`

The positive roots of `so(2n + 1)` are `ε_a` and `ε_a ± ε_b`, `a < b`, so Weyl's product of sines
at a weight `y` is the product of the sines at `L_a` and at `L_a ± L_b`, with `L` twice the
coordinates of `y` in the basis `ε`.

* `CartanDatum.FiniteTypes.positiveRoots_typeB`: the positive roots.
* `CartanDatum.FiniteTypes.sinWeylProduct_typeB`: the formula.
-/

namespace QuantumGroup

namespace CartanDatum

namespace FiniteTypes

open Finset

variable {n : ℕ}

/-- The index set of the positive roots of type `B_n`. -/
def posRootIndex (n : ℕ) : Finset (Fin n ⊕ (Σ _ : Fin n, Fin n) × Bool) :=
  Finset.univ.disjSum ((Finset.univ.sigma fun a => Finset.Ioi a) ×ˢ Finset.univ)

/-- Different indices give different positive roots. -/
theorem injOn_posRootVec :
    Set.InjOn (fun p => epsRoot (posRootVec (n := n) p)) ↑(posRootIndex n) := by
  intro p hp q hq h
  have hv : posRootVec p = posRootVec q := by
    have := congrArg (epsCoord (n := n)) h
    simpa only [epsCoord_epsRoot] using this
  have hsum := congrArg (fun v : Fin n → ℤ => ∑ c, v c ^ 2) hv
  have h1 : ∀ a : Fin n, ∑ c, posRootVec (.inl a) c ^ 2 = 1 := fun a => by
    simp [posRootVec, Pi.single_apply]
  rcases p with a | ⟨⟨a, b⟩, s⟩ <;> rcases q with a' | ⟨⟨a', b'⟩, s'⟩ <;>
    simp only [posRootIndex, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.mem_product, Finset.mem_sigma, Finset.mem_Ioi, Finset.mem_univ, true_and,
      and_true] at hp hq hsum
  · have := congrFun hv a
    simp only [posRootVec, Pi.single_eq_same, Pi.single_apply] at this
    split_ifs at this with h2
    · rw [h2]
    · omega
  · rw [h1, sum_sq_posRootVec hq] at hsum
    omega
  · rw [h1, sum_sq_posRootVec hp] at hsum
    omega
  · have hsupp : ∀ (x y c : Fin n) (t : Bool), c ≠ x → c ≠ y →
        posRootVec (.inr (⟨x, y⟩, t)) c = 0 := fun x y c t h1 h2 => by
      simp [posRootVec, h1, h2]
    have hfst : ∀ (x y : Fin n) (t : Bool), x < y → posRootVec (.inr (⟨x, y⟩, t)) x = 1 :=
      fun x y t h1 => by simp [posRootVec, h1.ne]
    have hsnd : ∀ (x y : Fin n) (t : Bool), x < y →
        posRootVec (.inr (⟨x, y⟩, t)) y = if t then 1 else -1 :=
      fun x y t h1 => by simp [posRootVec, h1.ne']
    have hne : ∀ t : Bool, (if t then (1 : ℤ) else -1) ≠ 0 := fun t => by cases t <;> simp
    have ha : a = a' ∨ a = b' := by
      by_contra! hc
      have := congrFun hv a
      rw [hfst a b s hp, hsupp a' b' a s' hc.1 hc.2] at this
      omega
    have hb : b = a' ∨ b = b' := by
      by_contra! hc
      have := congrFun hv b
      rw [hsnd a b s hp, hsupp a' b' b s' hc.1 hc.2] at this
      exact hne s this
    rw [Fin.lt_def] at hp hq
    simp only [Fin.ext_iff] at ha hb
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    have := congrFun hv b
    rw [hsnd a b s (Fin.lt_def.2 hp), hsnd a b s' (Fin.lt_def.2 hp)] at this
    cases s <;> cases s' <;> simp_all

/-- The positive roots of type `B_n` are `ε_a` and `ε_a ± ε_b` for `a < b`. -/
theorem positiveRoots_typeB :
    (typeB n).positiveRoots =
      (fun p => epsRoot (posRootVec (n := n) p)) '' ↑(posRootIndex n) := by
  ext β
  constructor
  · rintro ⟨hβ, hpos⟩
    rw [← epsRoot_epsCoord β] at hpos ⊢
    rcases exists_posRootVec_of_sum_sq ((mem_roots_typeB_iff β).1 hβ) with
      ⟨a, h | h⟩ | ⟨a, b, hab, s, h | h⟩
    · exact ⟨.inl a, by simp [posRootIndex], by rw [h]; rfl⟩
    · have := hpos a
      rw [h, epsRoot_neg, Pi.neg_apply, epsRoot_single, if_pos le_rfl] at this
      simp at this
    · exact ⟨.inr (⟨a, b⟩, s), by simp [posRootIndex, hab], by rw [h]⟩
    · have := hpos a
      rw [h, epsRoot_neg, Pi.neg_apply] at this
      simp only [posRootVec, epsRoot_add, Pi.add_apply, epsRoot_single, if_pos le_rfl,
        if_neg (not_le.2 hab)] at this
      simp at this
  · rintro ⟨p, hp, rfl⟩
    rcases p with a | ⟨⟨a, b⟩, s⟩ <;>
      simp only [posRootIndex, Finset.mem_coe, Finset.inr_mem_disjSum, Finset.mem_product,
        Finset.mem_sigma, Finset.mem_Ioi, Finset.mem_univ, true_and, and_true] at hp
    · refine ⟨epsRoot_single_mem_roots a, fun i => ?_⟩
      simp only [posRootVec, Pi.zero_apply, epsRoot_single]
      split_ifs <;> omega
    · refine ⟨epsRoot_posRootVec_mem_roots hp s, fun i => ?_⟩
      simp only [posRootVec, Pi.zero_apply, epsRoot_add, Pi.add_apply, epsRoot_single]
      rw [Fin.lt_def] at hp
      cases s <;> simp only [Bool.false_eq_true, if_false, if_true, Fin.le_def] <;>
        split_ifs <;> omega

/-- **Weyl's product of sines in type `B_n`**:
`∏_{a<b} sin (π (L_a - L_b)/ℓ) sin (π (L_a + L_b)/ℓ) · ∏_a sin (π L_a/ℓ)`. -/
theorem sinWeylProduct_typeB (ℓ : ℕ) (y : Fin n → ℤ) :
    (typeB n).sinWeylProduct ℓ y =
      (∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
          Real.sin (Real.pi * ((weightCoord y a - weightCoord y b : ℤ) : ℝ) / ℓ) *
            Real.sin (Real.pi * ((weightCoord y a + weightCoord y b : ℤ) : ℝ) / ℓ)) *
        ∏ a : Fin n, Real.sin (Real.pi * (weightCoord y a : ℝ) / ℓ) := by
  rw [sinWeylProduct, positiveRoots_typeB, finprod_mem_image injOn_posRootVec,
    finprod_mem_coe_finset, posRootIndex, Finset.prod_disjSum, Finset.prod_product,
    Finset.prod_sigma, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b hb => ?_
    have hne : a ≠ b := (Finset.mem_Ioi.1 hb).ne
    have hform : ∀ s : Bool, (typeB n).form (epsRoot (posRootVec (.inr (⟨a, b⟩, s)))) y =
        weightCoord y a + (if s then 1 else -1) * weightCoord y b := by
      intro s
      rw [form_typeB, epsCoord_epsRoot, Fintype.sum_eq_add a b hne fun c hc => by
        simp [posRootVec, hc.1, hc.2]]
      simp [posRootVec, hne, hne.symm]
    rw [Fintype.prod_bool, hform, hform, mul_comm]
    simp [sub_eq_add_neg]
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [form_typeB, epsCoord_epsRoot,
      Fintype.sum_eq_single a fun c hc => by simp [posRootVec, hc]]
    simp [posRootVec]

end FiniteTypes

end CartanDatum

end QuantumGroup
