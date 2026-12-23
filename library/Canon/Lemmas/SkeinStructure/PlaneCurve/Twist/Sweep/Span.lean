/-
The chains spanned by the multiples of finitely many vectors with positions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Chains
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient

/-!
# Chains spanned by frames

Vectors `β p` with positions `r p` span the chain whose member at `u` is spanned by the products
`x ^ q β p` with `q D + r p ≥ u`.  When there are `n` vectors with positions in `[0, D)` and the
member at `D` contains the kernel of `x`, they are independent in every graded piece.

## Main definitions

* `SkeinStructure.PlaneCurve.chainSpan`: the chain of a frame.

## Main results

* `SkeinStructure.PlaneCurve.chainSpan_congr`: a deeper perturbation gives the same chain.
* `SkeinStructure.PlaneCurve.eq_chainSpan_of_periodic`: a periodic chain is that of its frame.
* `SkeinStructure.PlaneCurve.eq_zero_of_sum_smul_mem_chainSpan`: independence.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {L n D : ℕ} {C : Type*}

/-- The chain spanned by the vectors `β p` at the positions `r p`: its member at `u` is spanned by
the products `x ^ q β p` of position at least `u`. -/
def chainSpan (L n D : ℕ) (β : C → Fin L × Fin n → ℂ) (r : C → ℤ) (u : ℤ) :
    Submodule ℂ (Fin L × Fin n → ℂ) :=
  Submodule.span ℂ {v | ∃ (q : ℕ) (p : C), u ≤ q * D + r p ∧ (mulX L n ^ q) (β p) = v}

variable {β : C → Fin L × Fin n → ℂ} {r : C → ℤ}

/-- A product of position at least `u` lies in the member at `u`. -/
theorem pow_mem_chainSpan {u : ℤ} (q : ℕ) (p : C) (h : u ≤ q * D + r p) :
    (mulX L n ^ q) (β p) ∈ chainSpan L n D β r u :=
  Submodule.subset_span ⟨q, p, h, rfl⟩

/-- A vector of position at least `u` lies in the member at `u`. -/
theorem mem_chainSpan {u : ℤ} (p : C) (h : u ≤ r p) : β p ∈ chainSpan L n D β r u := by
  simpa using pow_mem_chainSpan (L := L) (n := n) (D := D) (β := β) 0 p (by simpa using h)

/-- A subspace contains a member when it contains its generators. -/
theorem chainSpan_le_iff {u : ℤ} {W : Submodule ℂ (Fin L × Fin n → ℂ)} :
    chainSpan L n D β r u ≤ W ↔
      ∀ (q : ℕ) (p : C), u ≤ q * D + r p → (mulX L n ^ q) (β p) ∈ W :=
  ⟨fun h q p hq => h (pow_mem_chainSpan q p hq),
    fun h => Submodule.span_le.2 fun _ ⟨q, p, hq, hv⟩ => hv ▸ h q p hq⟩

/-- The chain decreases. -/
theorem chainSpan_anti {u v : ℤ} (h : u ≤ v) :
    chainSpan L n D β r v ≤ chainSpan L n D β r u :=
  chainSpan_le_iff.2 fun q p hq => pow_mem_chainSpan q p (h.trans hq)

/-- A power of `x` moves the members by periods. -/
theorem map_pow_chainSpan_le (k : ℕ) (u : ℤ) :
    (chainSpan L n D β r u).map (mulX L n ^ k) ≤ chainSpan L n D β r (u + k * D) := by
  refine Submodule.map_le_iff_le_comap.2 (chainSpan_le_iff.2 fun q p hq => ?_)
  rw [Submodule.mem_comap, ← Module.End.mul_apply, ← pow_add]
  exact pow_mem_chainSpan _ p (by push_cast; linarith)

/-- Above every position, the members are the products of those a period below with `x`. -/
theorem chainSpan_add_mul {u : ℤ} (h : ∀ p, r p < u + D) (k : ℕ) :
    chainSpan L n D β r (u + k * D) = (chainSpan L n D β r u).map (mulX L n ^ k) := by
  refine le_antisymm (chainSpan_le_iff.2 fun q p hq => ?_) (map_pow_chainSpan_le k u)
  have hkq : k ≤ q := by
    by_contra hlt
    have h1 : ((q : ℤ) + 1) * D ≤ k * D := by
      exact_mod_cast Nat.mul_le_mul_right D (Nat.succ_le_of_lt (not_le.1 hlt))
    linarith [h p]
  refine ⟨(mulX L n ^ (q - k)) (β p), pow_mem_chainSpan _ p ?_, ?_⟩
  · rw [Nat.cast_sub hkq]
    linarith
  · rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hkq]

/-- The member at the next period. -/
theorem chainSpan_add_period {u : ℤ} (h : ∀ p, r p < u + D) :
    chainSpan L n D β r (u + D) = (chainSpan L n D β r u).map (mulX L n) := by
  simpa using chainSpan_add_mul (L := L) (n := n) (β := β) h 1

/-- High members vanish. -/
theorem chainSpan_eq_bot [Finite C] (hD : 0 < D) (u : ℤ) :
    ∃ k : ℕ, chainSpan L n D β r (u + k) = ⊥ := by
  obtain ⟨M, hM⟩ := (Set.finite_range r).bddAbove
  refine ⟨((L : ℤ) * D + M - u + 1).toNat, le_bot_iff.1 (chainSpan_le_iff.2 fun q p hq => ?_)⟩
  have hLq : L ≤ q := by
    by_contra hlt
    have h1 : ((q : ℤ) + 1) * D ≤ L * D := by
      exact_mod_cast Nat.mul_le_mul_right D (Nat.succ_le_of_lt (not_le.1 hlt))
    have := hM ⟨p, rfl⟩
    have := Int.self_le_toNat ((L : ℤ) * D + M - u + 1)
    linarith
  simp [mulX_pow_eq_zero hLq]

/-- **Deeper perturbations.** A frame which differs from another by vectors of higher position
spans the same chain. -/
theorem chainSpan_congr [Finite C] (hD : 0 < D) {β' : C → Fin L × Fin n → ℂ}
    (h : ∀ p, β' p - β p ∈ chainSpan L n D β r (r p + 1)) (u : ℤ) :
    chainSpan L n D β' r u = chainSpan L n D β r u := by
  have hpow : ∀ (q : ℕ) p, (mulX L n ^ q) (β' p) - (mulX L n ^ q) (β p) ∈
      chainSpan L n D β r (q * D + r p + 1) := fun q p => by
    rw [← map_sub, show (q : ℤ) * D + r p + 1 = r p + 1 + q * D by ring]
    exact map_pow_chainSpan_le q _ (Submodule.mem_map_of_mem (h p))
  have hle : ∀ v, chainSpan L n D β' r v ≤ chainSpan L n D β r v := fun v =>
    chainSpan_le_iff.2 fun q p hq => by
      simpa using add_mem (pow_mem_chainSpan (β := β) q p hq)
        (chainSpan_anti (by linarith) (hpow q p))
  have hstep : ∀ v, chainSpan L n D β r v ≤
      chainSpan L n D β' r v ⊔ chainSpan L n D β r (v + 1) := fun v =>
    chainSpan_le_iff.2 fun q p hq => by
      simpa using sub_mem (Submodule.mem_sup_left (pow_mem_chainSpan (β := β') q p hq))
        (Submodule.mem_sup_right (T := chainSpan L n D β r (v + 1))
          (S := chainSpan L n D β' r v) (chainSpan_anti (by linarith) (hpow q p)))
  have hiter : ∀ k : ℕ, chainSpan L n D β r u ≤
      chainSpan L n D β' r u ⊔ chainSpan L n D β r (u + k) := by
    intro k
    induction k with
    | zero => exact le_sup_of_le_right (by simp)
    | succ k ih =>
      refine ih.trans (sup_le le_sup_left ((hstep _).trans (sup_le_sup
        (chainSpan_anti (by simp)) (le_of_eq ?_))))
      push_cast
      ring_nf
  obtain ⟨k, hk⟩ := chainSpan_eq_bot (L := L) (n := n) (β := β) (r := r) hD u
  exact le_antisymm (hle u) ((hiter k).trans (by simp [hk]))

/-- A periodic chain whose member at each position below the period is spanned by the frame there
and the next member is the chain of the frame. -/
theorem eq_chainSpan_of_periodic [Finite C] {E : ℕ → Submodule ℂ (Fin L × Fin n → ℂ)}
    {s : C → ℕ} (hs : ∀ p, s p < D) (hper : E D = (E 0).map (mulX L n))
    (hstep : ∀ u < D, E u = Submodule.span ℂ (β '' {p | s p = u}) ⊔ E (u + 1)) :
    ∀ u ≤ D, E u = chainSpan L n D β (fun p => (s p : ℤ)) u := by
  set r : C → ℤ := fun p => (s p : ℤ)
  have hlt : ∀ {u : ℕ} (p : C), r p < (u : ℤ) + D := fun p => by
    have := hs p
    simp only [r]
    omega
  -- a step of the frame
  have hspan : ∀ u < D, chainSpan L n D β r u =
      Submodule.span ℂ (β '' {p | s p = u}) ⊔ chainSpan L n D β r (u + 1 : ℕ) := by
    intro u hu
    refine le_antisymm (chainSpan_le_iff.2 fun q p hq => ?_) (sup_le (Submodule.span_le.2 ?_)
      (chainSpan_anti (by omega)))
    · rcases q with _ | q
      · simp only [r, Nat.cast_zero, zero_mul, zero_add, Nat.cast_le] at hq
        rcases hq.eq_or_lt with h | h
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨p, h.symm, by simp⟩)
        · exact Submodule.mem_sup_right (pow_mem_chainSpan 0 p (by simp only [r]; omega))
      · refine Submodule.mem_sup_right (pow_mem_chainSpan _ p ?_)
        have : (D : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * D := le_mul_of_one_le_left (by omega) (by omega)
        simp only [r]
        omega
    · rintro _ ⟨p, rfl, rfl⟩
      exact mem_chainSpan p le_rfl
  have hS0 : chainSpan L n D β r (D : ℕ) = (chainSpan L n D β r (0 : ℕ)).map (mulX L n) := by
    rw [← chainSpan_add_period fun p => hlt p]
    simp
  have hEanti : ∀ j ≤ D, ∀ i ≤ j, E j ≤ E i := by
    intro j hj i hi
    induction hi with
    | refl => exact le_rfl
    | step h ih => exact (le_sup_right.trans_eq (hstep _ (by omega)).symm).trans (ih (by omega))
  have hfrom : ∀ k ≤ D, E (D - k) ≤ chainSpan L n D β r (0 : ℕ) ⊔ E D ∧
      chainSpan L n D β r (D - k : ℕ) ≤ E 0 ⊔ chainSpan L n D β r (D : ℕ) := by
    intro k hk
    induction k with
    | zero => exact ⟨by simp, by simp⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hk1 : D - (k + 1) + 1 = D - k := by omega
      refine ⟨?_, ?_⟩
      · rw [hstep _ (by omega), hk1]
        refine sup_le (le_sup_of_le_left (Submodule.span_le.2 ?_)) h1
        rintro _ ⟨p, -, rfl⟩
        exact mem_chainSpan p (by simp only [r]; omega)
      · rw [hspan _ (by omega), hk1]
        refine sup_le (le_sup_of_le_left ?_) h2
        exact (le_sup_left.trans_eq (hstep _ (by omega)).symm).trans
          (hEanti _ (by omega) 0 (Nat.zero_le _))
  have iter : ∀ {A B : Submodule ℂ (Fin L × Fin n → ℂ)}, A ≤ B ⊔ A.map (mulX L n) →
      B.map (mulX L n) ≤ B → A ≤ B := by
    intro A B hA hB
    have hk : ∀ k, A ≤ B ⊔ A.map (mulX L n ^ k) := by
      intro k
      induction k with
      | zero => exact le_sup_of_le_right (by rw [pow_zero, Module.End.one_eq_id, Submodule.map_id])
      | succ k ih =>
        refine hA.trans (sup_le le_sup_left ((Submodule.map_mono ih).trans ?_))
        rw [Submodule.map_sup, ← Submodule.map_comp, pow_succ', Module.End.mul_eq_comp]
        exact sup_le_sup_right hB _
    simpa [mulX_pow_eq_zero (le_refl L)] using hk L
  have h0 : E 0 = chainSpan L n D β r (0 : ℕ) := by
    obtain ⟨h1, h2⟩ := hfrom D le_rfl
    simp only [Nat.sub_self] at h1 h2
    rw [hper] at h1
    rw [hS0] at h2
    refine le_antisymm (iter h1 ?_) (iter h2 ?_)
    · rw [← hS0]
      exact chainSpan_anti (by omega)
    · rw [← hper]
      exact hEanti D le_rfl 0 (Nat.zero_le _)
  intro u hu
  induction hk : D - u generalizing u with
  | zero =>
    obtain rfl : u = D := by omega
    rw [hper, h0, ← hS0]
  | succ k ih => rw [hstep u (by omega), hspan u (by omega), ih (u + 1) (by omega) (by omega)]

/-- The kernel of `x` has dimension `n`. -/
theorem finrank_ker_mulX (l n : ℕ) : finrank ℂ (LinearMap.ker (mulX (l + 1) n)) = n := by
  let i : (Fin n → ℂ) →ₗ[ℂ] Fin (l + 1) × Fin n → ℂ :=
    LinearMap.pi fun p => if p.1 = Fin.last l then LinearMap.proj p.2 else 0
  have hi : Function.Injective i := fun u w h => funext fun k => by
    simpa [i] using congrFun h (Fin.last l, k)
  have hrange : LinearMap.range i = LinearMap.ker (mulX (l + 1) n) := by
    rw [ker_mulX_eq_range_pow]
    ext v
    have key : ∀ w, (mulX (l + 1) n ^ l) w = i fun k => w (0, k) := fun w => funext fun p => by
      rw [mulX_pow_apply]
      by_cases h : p.1 = Fin.last l
      · simp [i, h]
      · have := Fin.val_lt_last h
        rw [if_neg (by omega)]
        simp [i, h]
    exact ⟨fun ⟨u, hu⟩ => ⟨fun p => u p.2, by rw [key]; exact hu⟩,
      fun ⟨w, hw⟩ => ⟨_, (key w).symm.trans hw⟩⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hi, Module.finrank_fin_fun]

/-- A vector killed by `x ^ q` is a multiple of `x ^ k` when `k + q ≤ L`. -/
theorem ker_mulX_pow_le_range {k q : ℕ} (h : k + q ≤ L) :
    LinearMap.ker (mulX L n ^ q) ≤ LinearMap.range (mulX L n ^ k) := by
  intro v hv
  refine ⟨fun i => if h' : (i.1 : ℕ) + k < L then v (⟨i.1 + k, h'⟩, i.2) else 0, ?_⟩
  funext i
  rw [mulX_pow_apply]
  split
  · rename_i hki
    rw [dif_pos (by simp only; omega)]
    congr 2
    exact Fin.ext (by simp only; omega)
  · rename_i hki
    have hq := congrFun (LinearMap.mem_ker.1 hv) (⟨i.1 + q, by omega⟩, i.2)
    rw [mulX_pow_apply, if_pos (by simp)] at hq
    simpa using hq.symm

variable [Fintype C]

/-- The member at zero is spanned by the frame and the member at the period. -/
theorem chainSpan_zero_eq_sup (hr : ∀ p, 0 ≤ r p) :
    chainSpan L n D β r 0 = LinearMap.range (Fintype.linearCombination ℂ β) ⊔
      chainSpan L n D β r D := by
  refine le_antisymm (chainSpan_le_iff.2 fun q p _ => ?_) (sup_le ?_ (chainSpan_anti (by omega)))
  · rcases q with _ | q
    · rw [Fintype.range_linearCombination]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨p, by simp⟩)
    · refine Submodule.mem_sup_right (pow_mem_chainSpan _ p ?_)
      have := hr p
      have : (D : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * D := le_mul_of_one_le_left (by omega) (by omega)
      omega
  · rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact mem_chainSpan p (hr p)

/-- **Independence.** When `n` vectors with positions in `[0, D)` have the kernel of `x` in the
member at `D`, they are independent modulo it. -/
theorem eq_zero_of_sum_smul_mem_chainSpan (hL : 0 < L) (hC : Fintype.card C = n)
    (hr : ∀ p, 0 ≤ r p ∧ r p < D)
    (hker : LinearMap.ker (mulX L n) ≤ chainSpan L n D β r D) {a : C → ℂ}
    (ha : ∑ p, a p • β p ∈ chainSpan L n D β r D) : a = 0 := by
  obtain ⟨L, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  set S0 := chainSpan (L + 1) n D β r 0
  set SD := chainSpan (L + 1) n D β r D
  have hdim : finrank ℂ S0 = finrank ℂ SD + n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ((mulX (L + 1) n).domRestrict S0)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← chainSpan_add_period fun p => by simpa using (hr p).2, zero_add,
      (Submodule.comapSubtypeEquivOfLe
        (hker.trans (chainSpan_anti (by omega : (0 : ℤ) ≤ D)))).finrank_eq,
      finrank_ker_mulX] at h1
    exact h1.symm
  let φ := SD.mkQ ∘ₗ Fintype.linearCombination ℂ β
  have hφr : finrank ℂ (LinearMap.range φ) = n := by
    have h1 : LinearMap.range φ = S0.map SD.mkQ := by
      rw [LinearMap.range_comp]
      refine le_antisymm (Submodule.map_mono ?_) ?_
      · exact le_sup_left.trans_eq (chainSpan_zero_eq_sup fun p => (hr p).1).symm
      · rw [show S0 = _ from chainSpan_zero_eq_sup fun p => (hr p).1, Submodule.map_sup]
        exact sup_le le_rfl (by simp [SD])
    have h2 := LinearMap.finrank_range_add_finrank_ker (SD.mkQ.domRestrict S0)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe
        (chainSpan_anti (by omega : (0 : ℤ) ≤ D) : SD ≤ S0)).finrank_eq, ← h1] at h2
    simp only [SD, S0] at hdim h2 ⊢
    omega
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφr, Module.finrank_fintype_fun_eq_card, hC] at h3
  have hmem : a ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Fintype.linearCombination_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ha
  rwa [Submodule.finrank_eq_zero.1 (by omega : finrank ℂ (LinearMap.ker φ) = 0),
    Submodule.mem_bot] at hmem

/-- Independence in one graded piece, some periods up. -/
theorem eq_zero_of_pow_sum_smul_mem_chainSpan (hL : 0 < L) (hC : Fintype.card C = n)
    (hr : ∀ p, 0 ≤ r p ∧ r p < D)
    (hker : LinearMap.ker (mulX L n) ≤ chainSpan L n D β r D) {q : ℕ}
    (hkerq : LinearMap.ker (mulX L n ^ q) ≤ chainSpan L n D β r D) {u : ℤ} (hu : u < D)
    {a : C → ℂ} (ha : ∀ p, a p ≠ 0 → r p ≤ u)
    (hmem : (mulX L n ^ q) (∑ p, a p • β p) ∈ chainSpan L n D β r (u + q * D + 1)) : a = 0 := by
  classical
  by_contra hne
  obtain ⟨p0, hp0⟩ := Function.ne_iff.1 hne
  have hu0 : 0 ≤ u := (hr p0).1.trans (ha p0 hp0)
  have hmem' : ∑ p, a p • β p ∈ chainSpan L n D β r (u + 1) := by
    rw [show u + (q : ℤ) * D + 1 = u + 1 + q * D by ring,
      chainSpan_add_mul fun p => by linarith [(hr p).2]] at hmem
    obtain ⟨w, hw, hwx⟩ := hmem
    simpa using add_mem hw (chainSpan_anti (by omega) (hkerq (show (∑ p, a p • β p) - w ∈
      LinearMap.ker (mulX L n ^ q) by rw [LinearMap.mem_ker, map_sub, hwx, sub_self])))
  have hle : chainSpan L n D β r (u + 1) ≤
      Submodule.span ℂ (β '' {p | u < r p}) ⊔ chainSpan L n D β r D :=
    chainSpan_le_iff.2 fun q p hqp => by
      rcases q with _ | q
      · exact Submodule.mem_sup_left (Submodule.subset_span
          ⟨p, by simp at hqp; simp; omega, by simp⟩)
      · refine Submodule.mem_sup_right (pow_mem_chainSpan _ p ?_)
        have := (hr p).1
        have : (D : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * D := le_mul_of_one_le_left (by omega) (by omega)
        omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle hmem')
  obtain ⟨b, hb, hby⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hy
  have hby' : ∑ p, b p • β p = y := by
    rw [← hby, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    simp
  have h0 : (fun p => a p - b p) = 0 := by
    refine eq_zero_of_sum_smul_mem_chainSpan hL hC hr hker ?_
    simp only [sub_smul, Finset.sum_sub_distrib, hby']
    rwa [← hyz, add_sub_cancel_left]
  have hbp : b p0 = 0 := by
    by_contra hne'
    exact absurd (ha p0 hp0) (not_le.2 ((Finsupp.mem_supported ℂ b).1 hb
      (Finsupp.mem_support_iff.2 hne')))
  exact hp0 (by simpa [hbp] using congrFun h0 p0)

end SkeinStructure.PlaneCurve

end
