/-
Leading exponents of root vectors built from sums of monomials along paths in a quantum torus.
-/
import Canon.Lemmas.QuantumGroup.TypeAStraightening.RootVectors
import Canon.Lemmas.QuantumTorus.LeadingTerm
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# Root vectors of path sums

Suppose that the Chevalley generator number `k` acts as a sum of monomials `w k r`, for `r` in
`[-(k+1), k+1)`, that the monomials of distant generators commute, and that those of neighbours
q-commute with a power `±1` given by a relation between the indices.  Then the root vector of an
interval is a sum over the chains in this relation, and its leading exponent is the sum of the
exponents of the top chain.
-/

namespace QuantumGroup.TypeAStraightening

/-- An algebra homomorphism maps root vectors to root vectors. -/
theorem map_rootVec {k : Type*} [Field k] {A B : Type*} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (g : A →ₐ[k] B) (q : k) (E : ℕ → A) (i d : ℕ) :
    g (rootVec q E i d) = rootVec q (fun l => g (E l)) i d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rootVec, qComm, map_sub, map_mul, map_smul, ih]

/-- The index range of the monomials of the generator number `l`. -/
def pathRange (l : ℕ) : Finset ℤ :=
  Finset.Ico (-(l + 1 : ℤ)) (l + 1)

/-- The part of the root vector of `[i, i + d]` that ends with the monomial of index `r`. -/
def chainPart {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] (q : k)
    (R : ℕ → ℤ → ℤ → Prop) [∀ l t r, Decidable (R l t r)] (w : ℕ → ℤ → A) (i : ℕ) :
    ℕ → ℤ → A
  | 0, r => w i r
  | d + 1, r => (1 - q ^ 2) •
      ((∑ t ∈ (pathRange (i + d)).filter (fun t => R (i + d) t r), chainPart q R w i d t) *
        w (i + d + 1) r)

section Algebra

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {q : k}
  {R : ℕ → ℤ → ℤ → Prop} [∀ l t r, Decidable (R l t r)] {w : ℕ → ℤ → A} {n : ℕ}

/-- A part of a root vector commutes with the monomials of a distant generator. -/
theorem commute_chainPart
    (hfar : ∀ l l', l + 1 < l' → l' < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange l',
      Commute (w l t) (w l' r))
    (i d : ℕ) {l' : ℕ} (hl' : i + d + 1 < l') (hn : l' < n) {t : ℤ} (ht : t ∈ pathRange (i + d))
    {r : ℤ} (hr : r ∈ pathRange l') : Commute (chainPart q R w i d t) (w l' r) := by
  induction d generalizing t with
  | zero => exact hfar i l' (by omega) hn t ht r hr
  | succ d ih =>
    refine (Commute.mul_left (Commute.sum_left _ _ _ fun s hs => ?_) ?_).smul_left _
    · exact ih (by omega) (Finset.mem_filter.1 hs).1
    · exact hfar (i + d + 1) l' (by omega) hn t ht r hr

/-- A monomial of the next generator moves past a part of a root vector with the scalar that it
has for the last monomial of the part. -/
theorem mul_chainPart
    (hfar : ∀ l l', l + 1 < l' → l' < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange l',
      Commute (w l t) (w l' r))
    (hnear : ∀ l, l + 1 < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange (l + 1),
      w (l + 1) r * w l t = (if R l t r then q else q⁻¹) • (w l t * w (l + 1) r))
    (i d : ℕ) (hn : i + d + 1 < n) {t : ℤ} (ht : t ∈ pathRange (i + d)) {r : ℤ}
    (hr : r ∈ pathRange (i + d + 1)) :
    w (i + d + 1) r * chainPart q R w i d t =
      (if R (i + d) t r then q else q⁻¹) • (chainPart q R w i d t * w (i + d + 1) r) := by
  cases d with
  | zero => exact hnear i hn t ht r hr
  | succ d =>
    rw [chainPart, mul_smul_comm, smul_mul_assoc, ← mul_assoc (w _ r),
      ← (Commute.sum_left _ _ _ fun s hs =>
        commute_chainPart hfar i d (by omega) hn (Finset.mem_filter.1 hs).1 hr).eq,
      mul_assoc, mul_assoc, ← add_assoc i d 1, hnear (i + d + 1) hn t ht r hr, mul_smul_comm,
      smul_comm]

/-- The root vector of path sums is the sum of its parts. -/
theorem rootVec_pathSum (hq : q ≠ 0)
    (hfar : ∀ l l', l + 1 < l' → l' < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange l',
      Commute (w l t) (w l' r))
    (hnear : ∀ l, l + 1 < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange (l + 1),
      w (l + 1) r * w l t = (if R l t r then q else q⁻¹) • (w l t * w (l + 1) r))
    {E : ℕ → A} (hE : ∀ l < n, E l = ∑ r ∈ pathRange l, w l r) (i d : ℕ) (hn : i + d < n) :
    rootVec q E i d = ∑ r ∈ pathRange (i + d), chainPart q R w i d r := by
  induction d with
  | zero => exact hE i hn
  | succ d ih =>
    show qComm q (rootVec q E i d) (E (i + d + 1)) = _
    rw [ih (by omega), hE (i + d + 1) (by omega), qComm, Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_comm, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [chainPart, Finset.sum_mul, Finset.sum_filter, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [mul_chainPart hfar hnear i d (by omega) ht hr, smul_smul]
    by_cases h : R (i + d) t r
    · rw [if_pos h, if_pos h, sub_smul, one_smul, sq]
    · rw [if_neg h, if_neg h, mul_inv_cancel₀ hq, one_smul, sub_self, smul_zero]

end Algebra

section Torus

open Skein Skein.QuantumTorus

variable {k : Type*} [Field k] {q : k} {t₀ : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {φ : Λ →+ ℤ} {R : ℕ → ℤ → ℤ → Prop} [∀ l t r, Decidable (R l t r)]
  {w : ℕ → ℤ → QuantumTorus k t₀ ω} {P : ℕ → ℤ → Λ} {n : ℕ}

/-- The top exponent of the root vector of `[i, i + d]`. -/
def topExponent (P : ℕ → ℤ → Λ) (i : ℕ) : ℕ → Λ
  | 0 => P i i
  | d + 1 => topExponent P i d + P (i + d + 1) i

/-- The parts of a root vector beyond its top index vanish, the part at the top index has the
top exponent as leading exponent, and the others have smaller weight. -/
theorem chainPart_leading (hq2 : q ^ 2 ≠ 1) (hR : ∀ l t r, R l t r → r ≤ t)
    (hRtop : ∀ (l i : ℕ), i ≤ l → l + 1 < n → R l i i)
    (hw : ∀ l < n, ∀ r ∈ pathRange l, ∃ c : k, c ≠ 0 ∧ w l r = c • e t₀ ω (P l r))
    (hφ : ∀ l < n, ∀ r ∈ pathRange l, ∀ r' ∈ pathRange l, r < r' → φ (P l r) < φ (P l r'))
    (i d : ℕ) (hn : i + d < n) {r : ℤ} (hr : r ∈ pathRange (i + d)) :
    ((i : ℤ) < r → chainPart q R w i d r = 0) ∧
      (r = i → HasTopTerm φ (chainPart q R w i d r) (topExponent P i d)) ∧
      (r < i → chainPart q R w i d r ∈ weightBelow t₀ ω φ (φ (topExponent P i d))) := by
  induction d generalizing r with
  | zero =>
    obtain ⟨c, hc, hwr⟩ := hw i hn r hr
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [pathRange, Finset.mem_Ico] at hr
      omega
    · subst h
      exact ⟨c, hc, by simp [chainPart, hwr, topExponent]⟩
    · simp only [chainPart, hwr, topExponent]
      exact Submodule.smul_mem _ c (e_mem_weightBelow (hφ i hn r hr i
        (by simp [pathRange]; omega) h))
  | succ d ih =>
    obtain ⟨c, hc, hwr⟩ := hw (i + d + 1) hn r hr
    have hmem : (i : ℤ) ∈ pathRange (i + d) := by simp [pathRange]; omega
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [chainPart, Finset.sum_eq_zero, zero_mul, smul_zero]
      intro t ht
      rw [Finset.mem_filter] at ht
      exact (ih (by omega) ht.1).1 (lt_of_lt_of_le h (hR _ _ _ ht.2))
    · subst h
      have htop : (i : ℤ) ∈ (pathRange (i + d)).filter (fun t => R (i + d) t i) :=
        Finset.mem_filter.2 ⟨hmem, hRtop _ _ (by omega) (by omega)⟩
      rw [chainPart, Finset.sum_eq_single_of_mem _ htop]
      · obtain ⟨c', hc', hl⟩ := ((ih (by omega) hmem).2.1 rfl).mul
          (hwr ▸ hasTopTerm_smul_e hc (P (i + d + 1) i))
        refine ⟨(1 - q ^ 2) * c', mul_ne_zero (sub_ne_zero.2 hq2.symm) hc', ?_⟩
        rw [mul_smul, ← smul_sub]
        exact Submodule.smul_mem _ _ hl
      · intro t ht hti
        rw [Finset.mem_filter] at ht
        exact (ih (by omega) ht.1).1 (lt_of_le_of_ne (hR _ _ _ ht.2) (Ne.symm hti))
    · rw [chainPart, hwr, mul_smul_comm, smul_smul, topExponent, map_add]
      refine Submodule.smul_mem _ _ ?_
      have hlt : φ (P (i + d + 1) r) < φ (P (i + d + 1) i) :=
        hφ _ hn r hr i (by simp [pathRange]; omega) h
      refine weightBelow_mono (d := φ (topExponent P i d) + 1 + φ (P (i + d + 1) r)) (by omega)
        (mul_e_mem_weightBelow (Submodule.sum_mem _ fun t ht => ?_))
      rw [Finset.mem_filter] at ht
      obtain ⟨h0, h1, h2⟩ := ih (by omega) ht.1
      rcases lt_trichotomy t i with hti | hti | hti
      · exact weightBelow_mono (by omega) (h2 hti)
      · obtain ⟨c', -, hl⟩ := h1 hti
        have := add_mem (weightBelow_mono (d' := φ (topExponent P i d) + 1) (by omega) hl)
          (Submodule.smul_mem _ c' (e_mem_weightBelow (q := t₀) (ω := ω)
            (lt_add_one (φ (topExponent P i d)))))
        rwa [sub_add_cancel] at this
      · rw [h0 hti]
        exact zero_mem _

/-- The root vector of path sums has the top exponent as leading exponent. -/
theorem hasTopTerm_rootVec (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hR : ∀ l t r, R l t r → r ≤ t)
    (hRtop : ∀ (l i : ℕ), i ≤ l → l + 1 < n → R l i i)
    (hw : ∀ l < n, ∀ r ∈ pathRange l, ∃ c : k, c ≠ 0 ∧ w l r = c • e t₀ ω (P l r))
    (hφ : ∀ l < n, ∀ r ∈ pathRange l, ∀ r' ∈ pathRange l, r < r' → φ (P l r) < φ (P l r'))
    (hfar : ∀ l l', l + 1 < l' → l' < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange l',
      Commute (w l t) (w l' r))
    (hnear : ∀ l, l + 1 < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange (l + 1),
      w (l + 1) r * w l t = (if R l t r then q else q⁻¹) • (w l t * w (l + 1) r))
    {E : ℕ → QuantumTorus k t₀ ω} (hE : ∀ l < n, E l = ∑ r ∈ pathRange l, w l r) (i d : ℕ)
    (hn : i + d < n) : HasTopTerm φ (rootVec q E i d) (topExponent P i d) := by
  have hmem : (i : ℤ) ∈ pathRange (i + d) := by simp [pathRange]; omega
  rw [rootVec_pathSum hq hfar hnear hE i d hn, ← Finset.add_sum_erase _ _ hmem]
  refine ((chainPart_leading hq2 hR hRtop hw hφ i d hn hmem).2.1 rfl).add_below
    (Submodule.sum_mem _ fun r hr => ?_)
  rw [Finset.mem_erase] at hr
  obtain ⟨h0, -, h2⟩ := chainPart_leading hq2 hR hRtop hw hφ i d hn hr.2
  rcases lt_or_gt_of_ne hr.1 with h | h
  · exact h2 h
  · rw [h0 h]
    exact zero_mem _

end Torus

end QuantumGroup.TypeAStraightening
