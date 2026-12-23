import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualBlockSigns

/-!
# The homology of the flags at a face

Let the faces of a finite set be ordered, with incidence numbers `d` that square to zero and a top
cycle `o`. If above every face each cycle of incidences of one degree comes from the degree below,
then the flags starting at a face have, for the boundary that keeps this face, the homology of its
dual block: every cycle is a multiple of the dual block plus a boundary.

## Main definitions

* `Canon.IsExactAbove`: the hypotheses on the incidences.

## Main results

* `Canon.flagBoundary_one_flagBoundary_one`: the boundary of sequences squares to zero.
* `Canon.IsExactAbove.eq_smul_dualBlock_add`: the cycles of the flags at a face.
-/

noncomputable section

open Finsupp

namespace Canon

variable {σ : Type*}

/-- The sum of the coefficients of a chain. -/
abbrev coeffSum (k : ℕ) : ((Fin (k + 1) → σ) →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun _ => (1 : ℤ)

/-- Each step of the sequence goes up. -/
def IsFlagFor (lt : σ → σ → Prop) {k : ℕ} (f : Fin (k + 1) → σ) : Prop :=
  ∀ j : Fin k, lt (f j.castSucc) (f j.succ)

/-- A chain of flags above a face `s`. -/
def IsAbove (lt : σ → σ → Prop) (s : σ) {k : ℕ} (x : (Fin (k + 1) → σ) →₀ ℤ) : Prop :=
  ∀ f, x f ≠ 0 → lt s (f 0) ∧ IsFlagFor lt f

theorem coeffSum_flagBoundary_one (x : (Fin 2 → σ) →₀ ℤ) :
    coeffSum 0 (flagBoundary (fun _ _ => (1 : ℤ)) 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single f c => simp [flagBoundary_single, coeffSum, Finsupp.linearCombination_single]

/-- The boundary of a sequence put behind a face. -/
theorem flagBoundary_one_consChain_zero (s : σ) (x : (Fin 1 → σ) →₀ ℤ) :
    flagBoundary (fun _ _ => (1 : ℤ)) 0 (consChain s 0 x) =
      x - Finsupp.single ![s] (coeffSum 0 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Finsupp.single_add]; abel
  | single g c =>
    have h : (Fin.cons s (Fin.tail g) : Fin 1 → σ) = ![s] :=
      funext fun i => by simp [Fin.fin_one_eq_zero i]
    simp [consChain, lmapDomain_apply, mapDomain_single, flagBoundary_single, coeffSum,
      Finsupp.linearCombination_single, h, sub_eq_add_neg]

theorem flagBoundary_one_consChain (s : σ) {k : ℕ} (x : (Fin (k + 2) → σ) →₀ ℤ) :
    flagBoundary (fun _ _ => (1 : ℤ)) (k + 1) (consChain s (k + 1) x) =
      x - consChain s k (flagBoundary (fun _ _ => (1 : ℤ)) k x) := by
  rw [flagBoundary_consChain]
  congr 1
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c => simp [Finsupp.linearCombination_single]

theorem flagBoundary_zero_consChain (s : σ) {k : ℕ} (x : (Fin (k + 2) → σ) →₀ ℤ) :
    flagBoundary (fun _ _ => (0 : ℤ)) (k + 1) (consChain s (k + 1) x) =
      -consChain s k (flagBoundary (fun _ _ => (1 : ℤ)) k x) := by
  rw [flagBoundary_consChain, sub_eq_neg_self]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single g c => simp [Finsupp.linearCombination_single]

theorem flagBoundary_zero_consChain_zero (s : σ) (x : (Fin 1 → σ) →₀ ℤ) :
    flagBoundary (fun _ _ => (0 : ℤ)) 0 (consChain s 0 x) =
      -Finsupp.single ![s] (coeffSum 0 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Finsupp.single_add]; abel
  | single g c =>
    have h : (Fin.cons s (Fin.tail g) : Fin 1 → σ) = ![s] :=
      funext fun i => by simp [Fin.fin_one_eq_zero i]
    simp [consChain, lmapDomain_apply, mapDomain_single, flagBoundary_single, coeffSum,
      Finsupp.linearCombination_single, h]

/-- The boundary of sequences squares to zero. -/
theorem flagBoundary_one_flagBoundary_one (k : ℕ) (x : (Fin (k + 3) → σ) →₀ ℤ) :
    flagBoundary (fun _ _ => (1 : ℤ)) k (flagBoundary (fun _ _ => (1 : ℤ)) (k + 1) x) = 0 := by
  induction k with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | single f c =>
      have e : Finsupp.single f c = consChain (f 0) 1 (Finsupp.single (Fin.tail f) c) := by
        rw [consChain, lmapDomain_apply, mapDomain_single, Fin.cons_self_tail]
      rw [e, flagBoundary_one_consChain, map_sub, sub_eq_zero, flagBoundary_one_consChain_zero,
        coeffSum_flagBoundary_one, Finsupp.single_zero, sub_zero]
  | succ k ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | single f c =>
      have e : Finsupp.single f c = consChain (f 0) (k + 2) (Finsupp.single (Fin.tail f) c) := by
        rw [consChain, lmapDomain_apply, mapDomain_single, Fin.cons_self_tail]
      rw [e, flagBoundary_one_consChain, map_sub, flagBoundary_one_consChain, ih, map_zero,
        sub_zero, sub_self]

/-- The boundary is the face without the first one and the boundary that keeps it. -/
theorem flagBoundary_one_eq (k : ℕ) (y : (Fin (k + 2) → σ) →₀ ℤ) :
    flagBoundary (fun _ _ => (1 : ℤ)) k y =
      y.mapDomain Fin.tail + flagBoundary (fun _ _ => (0 : ℤ)) k y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mapDomain_add]; abel
  | single f c => simp [flagBoundary_single, mapDomain_single]

theorem exists_of_mapDomain_tail_ne_zero {k : ℕ} {y : (Fin (k + 2) → σ) →₀ ℤ}
    {g : Fin (k + 1) → σ} (h : y.mapDomain Fin.tail g ≠ 0) :
    ∃ f, y f ≠ 0 ∧ Fin.tail f = g := by
  classical
  obtain ⟨f, hf, e⟩ := Finset.mem_image.1 (mapDomain_support (Finsupp.mem_support_iff.2 h))
  exact ⟨f, Finsupp.mem_support_iff.1 hf, e⟩

theorem exists_of_flagBoundary_zero_ne_zero {k : ℕ} {y : (Fin (k + 2) → σ) →₀ ℤ}
    {g : Fin (k + 1) → σ} (h : flagBoundary (fun _ _ => (0 : ℤ)) k y g ≠ 0) :
    ∃ f, y f ≠ 0 ∧ ∃ j : Fin (k + 1), f ∘ j.succ.succAbove = g := by
  classical
  rw [flagBoundary, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h
  obtain ⟨f, hf, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨f, Finsupp.mem_support_iff.1 hf, ?_⟩
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_zero, zero_add,
    Finsupp.finsetSum_apply] at hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  rw [Finsupp.single_apply, ite_ne_right_iff] at hj
  exact ⟨j, hj.1⟩

theorem cons_mapDomain_tail {s : σ} {k : ℕ} {y : (Fin (k + 2) → σ) →₀ ℤ}
    (hy : ∀ f, y f ≠ 0 → f 0 = s) : consChain s k (y.mapDomain Fin.tail) = y := by
  rw [consChain, lmapDomain_apply, ← mapDomain_comp]
  conv_rhs => rw [← mapDomain_id (v := y)]
  refine Finsupp.mapDomain_congr fun f hf => ?_
  rw [Function.comp_apply, id, ← hy f (Finsupp.mem_support_iff.1 hf), Fin.cons_self_tail]

theorem isAbove_mapDomain_tail {lt : σ → σ → Prop} {s : σ} {k : ℕ} {y : (Fin (k + 2) → σ) →₀ ℤ}
    (hy : ∀ f, y f ≠ 0 → f 0 = s ∧ IsFlagFor lt f) : IsAbove lt s (y.mapDomain Fin.tail) := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := exists_of_mapDomain_tail_ne_zero hg
  exact ⟨(hy f hf).1 ▸ (hy f hf).2 0, fun i => (hy f hf).2 i.succ⟩

variable [Fintype σ]

/-- Incidences between ordered faces that are exact above each face. -/
structure IsExactAbove (lt : σ → σ → Prop) (deg : σ → ℕ) (m : ℕ) (d : σ → σ → ℤ) (o : σ → ℤ) :
    Prop where
  /-- The order is transitive. -/
  trans : ∀ {r s t}, lt r s → lt s t → lt r t
  /-- The degree increases along the order. -/
  deg_lt : ∀ {r s}, lt r s → deg r < deg s
  /-- The degrees are at most `m`. -/
  deg_le : ∀ s, deg s ≤ m
  /-- Incident faces are comparable. -/
  lt_of_incidence : ∀ {r s}, d r s ≠ 0 → lt r s
  /-- Incident faces have consecutive degrees. -/
  deg_of_incidence : ∀ {r s}, d r s ≠ 0 → deg s = deg r + 1
  /-- The incidence numbers square to zero. -/
  incidence_mul : ∀ r s, ∑ t, d r t * d t s = 0
  /-- The coefficients `o` form a cycle. -/
  incidence_cycle : ∀ r, ∑ t, d r t * o t = 0
  /-- The cycle lives in the top degree. -/
  deg_of_top : ∀ {s}, o s ≠ 0 → deg s = m
  /-- Its coefficients are units. -/
  isUnit_top : ∀ {s}, deg s = m → IsUnit (o s)
  /-- Below the top degree every face is incident to a higher one. -/
  exists_incidence : ∀ {s}, deg s < m → ∃ t, d s t ≠ 0
  /-- Above a face the cycles of one degree come from the degree below. -/
  exact : ∀ (s : σ) (j : ℕ) (c : σ → ℤ), (∀ r, c r ≠ 0 → lt s r ∧ deg r = j) →
    (∀ t, ∑ r, c r * d r t = 0) → ∑ r, c r * o r = 0 →
      ∃ e : σ → ℤ, (∀ q, e q ≠ 0 → (q = s ∨ lt s q) ∧ deg q + 1 = j) ∧
        ∀ r, c r = ∑ q, e q * d q r

namespace IsExactAbove

variable {lt : σ → σ → Prop} {deg : σ → ℕ} {m : ℕ} {d : σ → σ → ℤ} {o : σ → ℤ}
  (hE : IsExactAbove lt deg m d o)
include hE

theorem lt_of_isFlagFor {k : ℕ} {f : Fin (k + 1) → σ} (hf : IsFlagFor lt f) {i j : Fin (k + 1)}
    (hij : i < j) : lt (f i) (f j) := by
  induction j using Fin.induction with
  | zero => exact absurd hij (by simp)
  | succ j ih =>
    rcases (Fin.le_castSucc_iff.2 hij).lt_or_eq with h | h
    · exact hE.trans (ih h) (hf j)
    · exact h ▸ hf j

theorem deg_add_le {k : ℕ} {f : Fin (k + 1) → σ} (hf : IsFlagFor lt f) :
    deg (f 0) + k ≤ m := by
  have h : ∀ j : Fin (k + 1), deg (f 0) + j ≤ deg (f j) := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have := hE.deg_lt (hf j)
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega
  have := h (Fin.last k)
  have := hE.deg_le (f (Fin.last k))
  simp only [Fin.val_last] at *
  omega

theorem isFlagFor_comp_succAbove {k : ℕ} {f : Fin (k + 2) → σ} (hf : IsFlagFor lt f)
    (j : Fin (k + 2)) : IsFlagFor lt (f ∘ j.succAbove) := fun _ =>
  hE.lt_of_isFlagFor hf (Fin.strictMono_succAbove j Fin.castSucc_lt_succ)

theorem isFlagFor_of_dualBlock {k : ℕ} {s : σ} {f : Fin (k + 1) → σ}
    (h : dualBlock d o k s f ≠ 0) : f 0 = s ∧ IsFlagFor lt f ∧ deg s + k = m := by
  classical
  rw [dualBlock_apply, ite_ne_right_iff] at h
  have hd : ∀ j : Fin k, d (f j.castSucc) (f j.succ) ≠ 0 := fun j hj =>
    h.2 (by rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul])
  refine ⟨h.1, fun j => hE.lt_of_incidence (hd j), ?_⟩
  have hdeg : ∀ j : Fin (k + 1), deg (f j) = deg (f 0) + j := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [hE.deg_of_incidence (hd j), ih]
      simp [Nat.add_assoc]
  have hl := hdeg (Fin.last k)
  rw [hE.deg_of_top (right_ne_zero_of_mul h.2), h.1, Fin.val_last] at hl
  exact hl.symm

/-- In its degree the dual block of a face is not zero. -/
theorem exists_dualBlock_ne_zero {k : ℕ} {s : σ} (h : deg s + k = m) :
    ∃ f, dualBlock d o k s f ≠ 0 := by
  classical
  induction k generalizing s with
  | zero =>
    exact ⟨![s], by simpa [dualBlock] using (hE.isUnit_top (by omega)).ne_zero⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := hE.exists_incidence (s := s) (by omega)
    obtain ⟨f, hf⟩ := ih (s := t) (by have := hE.deg_of_incidence ht; omega)
    refine ⟨Fin.cons s f, ?_⟩
    rw [dualBlock_apply, if_pos (Fin.cons_zero _ _), Fin.prod_univ_succ]
    rw [dualBlock_apply] at hf
    split_ifs at hf with h0
    · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
        ← Fin.succ_castSucc, Fin.cons_succ, ← Fin.succ_last, h0]
      rw [mul_assoc]
      exact mul_ne_zero ht hf
    · exact absurd rfl hf

theorem isAbove_flagBoundary_one {s : σ} {k : ℕ} {w : (Fin (k + 2) → σ) →₀ ℤ}
    (hw : IsAbove lt s w) : IsAbove lt s (flagBoundary (fun _ _ => (1 : ℤ)) k w) := by
  intro g hg
  rw [flagBoundary_one_eq, Finsupp.add_apply] at hg
  rcases (by omega : w.mapDomain Fin.tail g ≠ 0 ∨
      flagBoundary (fun _ _ => (0 : ℤ)) k w g ≠ 0) with h | h
  · obtain ⟨f, hf, rfl⟩ := exists_of_mapDomain_tail_ne_zero h
    exact ⟨hE.trans (hw f hf).1 ((hw f hf).2 0), fun i => (hw f hf).2 i.succ⟩
  · obtain ⟨f, hf, j, rfl⟩ := exists_of_flagBoundary_zero_ne_zero h
    exact ⟨by simpa [Fin.succ_succAbove_zero] using (hw f hf).1,
      hE.isFlagFor_comp_succAbove (hw f hf).2 _⟩

/-- Above a face, a cycle is a combination of dual blocks and a boundary when this holds in the
flags at each face above. -/
theorem eq_sum_dualBlock_add {k : ℕ} {s : σ}
    (cyc : ((Fin (k + 1) → σ) →₀ ℤ) → Prop)
    (hcyc : ∀ x w, cyc x → cyc (x - flagBoundary (fun _ _ => (1 : ℤ)) k w))
    (hblock : ∀ r (x : (Fin (k + 1) → σ) →₀ ℤ), lt s r → cyc x →
      (∀ f, x f ≠ 0 → deg r ≤ deg (f 0) ∧ IsFlagFor lt f) → ∃ (a : ℤ)
        (w : (Fin (k + 2) → σ) →₀ ℤ), (a ≠ 0 → deg r + k = m) ∧
          (∀ f, w f ≠ 0 → f 0 = r ∧ IsFlagFor lt f) ∧
          ∀ g, g 0 = r → x g =
            a * dualBlock d o k r g + flagBoundary (fun _ _ => (0 : ℤ)) k w g)
    (x : (Fin (k + 1) → σ) →₀ ℤ) (hx : IsAbove lt s x) (h : cyc x) :
    ∃ (c : σ → ℤ) (w : (Fin (k + 2) → σ) →₀ ℤ), (∀ r, c r ≠ 0 → lt s r ∧ deg r + k = m) ∧
      IsAbove lt s w ∧
        x = flagBoundary (fun _ _ => (1 : ℤ)) k w + ∑ r, c r • dualBlock d o k r := by
  classical
  suffices ∀ e n, n + e = m + 1 → ∀ x, IsAbove lt s x → cyc x →
      (∀ f, x f ≠ 0 → n ≤ deg (f 0)) →
      ∃ (c : σ → ℤ) (w : (Fin (k + 2) → σ) →₀ ℤ), (∀ r, c r ≠ 0 → lt s r ∧ deg r + k = m) ∧
        IsAbove lt s w ∧
          x = flagBoundary (fun _ _ => (1 : ℤ)) k w + ∑ r, c r • dualBlock d o k r from
    this (m + 1) 0 (by omega) x hx h fun f _ => Nat.zero_le _
  intro e
  induction e with
  | zero =>
    intro n hn x _ _ hlow
    refine ⟨0, 0, fun r hr => absurd rfl hr, fun f hf => absurd rfl hf, ?_⟩
    simp only [map_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    refine Finsupp.ext fun f => of_not_not fun hf => ?_
    have := hlow f hf
    have := hE.deg_le (f 0)
    omega
  | succ e ih =>
    intro n hn x hx h hlow
    let R := Finset.univ.filter fun r => lt s r ∧ deg r = n
    have hR : ∀ r ∈ R, lt s r ∧ deg r = n := fun r hr => (Finset.mem_filter.1 hr).2
    choose! a w ha hw heq using fun r (hr : r ∈ R) => hblock r x (hR r hr).1 h fun f hf =>
      ⟨(hR r hr).2.trans_le (hlow f hf), (hx f hf).2⟩
    let W := ∑ r ∈ R, w r
    have hW : ∀ f, W f ≠ 0 → f 0 ∈ R ∧ IsFlagFor lt f := fun f hf => by
      rw [Finsupp.finsetSum_apply] at hf
      obtain ⟨r, hr, hrf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
      exact ⟨(hw r hr f hrf).1 ▸ hr, (hw r hr f hrf).2⟩
    have hWabove : IsAbove lt s W := fun f hf => ⟨(hR _ (hW f hf).1).1, (hW f hf).2⟩
    set x' := x - flagBoundary (fun _ _ => (1 : ℤ)) k W with hx'
    have hlow' : ∀ g, (x' - ∑ r ∈ R, a r • dualBlock d o k r) g ≠ 0 → n + 1 ≤ deg (g 0) := by
      intro g hg
      by_contra hlt
      have htail : W.mapDomain Fin.tail g = 0 := of_not_not fun e => by
        obtain ⟨f, hf, rfl⟩ := exists_of_mapDomain_tail_ne_zero e
        have h1 := hE.deg_lt ((hW f hf).2 0)
        have h2 := (hR _ (hW f hf).1).2
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h1
        simp only [Fin.tail, Fin.succ_zero_eq_one] at hlt
        omega
      have hloc : ∀ r ∈ R, g 0 ≠ r → flagBoundary (fun _ _ => (0 : ℤ)) k (w r) g = 0 :=
        fun r hr hne => of_not_not fun e => by
          obtain ⟨f, hf, j, rfl⟩ := exists_of_flagBoundary_zero_ne_zero e
          exact hne (by simpa [Fin.succ_succAbove_zero] using (hw r hr f hf).1)
      have hdb : ∀ r ∈ R, g 0 ≠ r → dualBlock d o k r g = 0 := fun r _ hne =>
        of_not_not fun e => hne (hE.isFlagFor_of_dualBlock e).1
      refine hg ?_
      rw [hx', flagBoundary_one_eq]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, htail, zero_add, W, map_sum,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hg0 : g 0 ∈ R
      · rw [Finset.sum_eq_single_of_mem _ hg0 fun r hr hne => hloc r hr (Ne.symm hne),
          Finset.sum_eq_single_of_mem _ hg0 fun r hr hne => by
            rw [hdb r hr (Ne.symm hne), mul_zero], heq _ hg0 g rfl]
        ring
      · rw [Finset.sum_eq_zero fun r hr => hloc r hr fun e => hg0 (e ▸ hr),
          Finset.sum_eq_zero fun r hr => by rw [hdb r hr fun e => hg0 (e ▸ hr), mul_zero]]
        simp only [sub_zero]
        refine of_not_not fun hne => hg0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx g hne).1, ?_⟩)
        have := hlow g hne
        omega
    by_cases htop : n + k = m
    · refine ⟨fun r => if r ∈ R then a r else 0, W, fun r hr => ?_, hWabove, ?_⟩
      · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hr
        exact ⟨(hR r hr.1).1, by rw [(hR r hr.1).2, htop]⟩
      · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
        refine eq_add_of_sub_eq' (sub_eq_zero.1 (Finsupp.ext fun g => of_not_not fun hg => ?_))
        have h1 := hlow' g hg
        have h2 : IsFlagFor lt g := by
          rw [Finsupp.sub_apply, Finsupp.zero_apply] at hg
          obtain hne | hne : x' g ≠ 0 ∨ (∑ r ∈ R, a r • dualBlock d o k r) g ≠ 0 := by
            by_contra hc
            push Not at hc
            exact hg (by rw [hc.1, hc.2, sub_zero])
          · rw [hx', Finsupp.sub_apply] at hne
            rcases (by omega : x g ≠ 0 ∨ flagBoundary (fun _ _ => (1 : ℤ)) k W g ≠ 0) with q | q
            exacts [(hx g q).2, (hE.isAbove_flagBoundary_one hWabove g q).2]
          · rw [Finsupp.finsetSum_apply] at hne
            obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            exact (hE.isFlagFor_of_dualBlock (right_ne_zero_of_mul hr)).2.1
        have := hE.deg_add_le h2
        omega
    · have ha0 : ∀ r ∈ R, a r = 0 := fun r hr =>
        of_not_not fun e => htop ((hR r hr).2 ▸ ha r hr e)
      obtain ⟨c, w', hc, hw', hsum⟩ := ih (n + 1) (by omega) x'
        (fun g hg => by
          rw [hx', Finsupp.sub_apply] at hg
          rcases (by omega : x g ≠ 0 ∨ flagBoundary (fun _ _ => (1 : ℤ)) k W g ≠ 0) with q | q
          exacts [hx g q, hE.isAbove_flagBoundary_one hWabove g q])
        (hcyc x W h) (fun g hg => hlow' g (by
          rwa [Finset.sum_eq_zero fun r hr => by rw [ha0 r hr, zero_smul], sub_zero]))
      refine ⟨c, W + w', hc, fun f hf => ?_, ?_⟩
      · rw [Finsupp.add_apply] at hf
        rcases (by omega : W f ≠ 0 ∨ w' f ≠ 0) with q | q
        exacts [hWabove f q, hw' f q]
      · rw [map_add, add_assoc, ← hsum, hx']
        abel

/-- A chain at a face whose tail is a boundary and dual blocks of a cycle of incidences. -/
theorem eq_smul_dualBlock_add_of_tail {k : ℕ} {s : σ} {y : (Fin (k + 2) → σ) →₀ ℤ}
    (hy : ∀ f, y f ≠ 0 → f 0 = s) {c : σ → ℤ} {w : (Fin (k + 2) → σ) →₀ ℤ}
    (hc : ∀ r, c r ≠ 0 → lt s r ∧ deg r + k = m) (hcd : ∀ t, ∑ r, c r * d r t = 0)
    (hco : ∑ r, c r * o r = 0) (hw : IsAbove lt s w)
    (e : y.mapDomain Fin.tail =
      flagBoundary (fun _ _ => (1 : ℤ)) k w + ∑ r, c r • dualBlock d o k r) :
    ∃ (a : ℤ) (z : (Fin (k + 3) → σ) →₀ ℤ), (a ≠ 0 → deg s + (k + 1) = m) ∧
      (∀ f, z f ≠ 0 → f 0 = s ∧ IsFlagFor lt f) ∧
      y = a • dualBlock d o (k + 1) s + flagBoundary (fun _ _ => (0 : ℤ)) (k + 1) z := by
  classical
  obtain ⟨g, hg, hcg⟩ := hE.exact s (m - k) c
    (fun r hr => ⟨(hc r hr).1, by have := (hc r hr).2; omega⟩) hcd hco
  let W := w + ∑ q ∈ Finset.univ.filter (· ≠ s), g q • dualBlock d o (k + 1) q
  have hW : IsAbove lt s W := fun f hf => by
    rw [Finsupp.add_apply] at hf
    rcases (by omega : w f ≠ 0 ∨
        (∑ q ∈ Finset.univ.filter (· ≠ s), g q • dualBlock d o (k + 1) q) f ≠ 0) with h | h
    · exact hw f h
    · rw [Finsupp.finsetSum_apply] at h
      obtain ⟨q, hq, hqf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Finsupp.smul_apply, smul_eq_mul] at hqf
      have h' := hE.isFlagFor_of_dualBlock (right_ne_zero_of_mul hqf)
      exact ⟨h'.1 ▸ (hg q (left_ne_zero_of_mul hqf)).1.resolve_left (Finset.mem_filter.1 hq).2,
        h'.2.1⟩
  refine ⟨g s, -consChain s (k + 1) W, fun h => by
    have := (hg s h).2
    omega, fun f hf => ?_, ?_⟩
  · rw [Finsupp.neg_apply, neg_ne_zero] at hf
    rw [consChain, lmapDomain_apply] at hf
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1
      (mapDomain_support (Finsupp.mem_support_iff.2 hf))
    have h' := hW g' (Finsupp.mem_support_iff.1 hg')
    refine ⟨Fin.cons_zero _ _, fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using h'.1
    · simpa [← Fin.succ_castSucc] using h'.2 i
  · have hb : ∀ q, flagBoundary (fun _ _ => (1 : ℤ)) k (dualBlock d o (k + 1) q) =
        ∑ r, d q r • dualBlock d o k r := fun q => by
      simpa using flagBoundary_dualBlock d o hE.incidence_mul hE.incidence_cycle
        (fun _ _ => (1 : ℤ)) k q
    have hsum : ∑ r, c r • dualBlock d o k r =
        ∑ q, g q • ∑ r, d q r • dualBlock d o k r := by
      simp only [Finset.smul_sum, smul_smul, hcg, Finset.sum_smul]
      exact Finset.sum_comm
    have hsplit : ∑ q, g q • ∑ r, d q r • dualBlock d o k r = g s • ∑ r, d s r • dualBlock d o k r +
        ∑ q ∈ Finset.univ.filter (· ≠ s), g q • ∑ r, d q r • dualBlock d o k r := by
      rw [Finset.filter_ne']
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ s)).symm
    rw [map_neg, flagBoundary_zero_consChain, neg_neg, ← cons_mapDomain_tail hy, e, hsum, hsplit]
    rw [show dualBlock d o (k + 1) s = ∑ u, d s u • consChain s k (dualBlock d o k u) from rfl]
    simp only [W, map_add, map_sum, map_smul, hb]
    abel

/-- **The homology of the flags at a face.** A chain of the flags at `s` which is a cycle for the
boundary that keeps `s` is a multiple of its dual block plus such a boundary. -/
theorem eq_smul_dualBlock_add (k : ℕ) (s : σ) (y : (Fin (k + 1) → σ) →₀ ℤ)
    (hy : ∀ f, y f ≠ 0 → f 0 = s ∧ IsFlagFor lt f)
    (hcyc : ∀ (n : ℕ) (h : k = n + 1), flagBoundary (fun _ _ => (0 : ℤ)) n
      (y.mapDomain fun f => f ∘ Fin.cast (by rw [h])) = 0) :
    ∃ (a : ℤ) (w : (Fin (k + 2) → σ) →₀ ℤ), (a ≠ 0 → deg s + k = m) ∧
      (∀ f, w f ≠ 0 → f 0 = s ∧ IsFlagFor lt f) ∧
      y = a • dualBlock d o k s + flagBoundary (fun _ _ => (0 : ℤ)) k w := by
  classical
  induction k generalizing s with
  | zero =>
    have hys : y = Finsupp.single ![s] (y ![s]) := Finsupp.ext fun f => by
      rcases eq_or_ne (y f) 0 with h | h
      · rw [Finsupp.single_apply]; split_ifs with hf
        · rw [hf]
        · exact h
      · obtain rfl : f = ![s] := funext fun i => by
          rw [Fin.fin_one_eq_zero i]; simpa using (hy f h).1
        rw [Finsupp.single_eq_same]
    rcases (hE.deg_le s).lt_or_eq with h | h
    · obtain ⟨t, ht⟩ := hE.exists_incidence h
      refine ⟨0, Finsupp.single ![s, t] (-y ![s]), fun h => absurd rfl h, fun f hf => ?_, ?_⟩
      · rw [Finsupp.single_apply, ite_ne_right_iff] at hf
        obtain ⟨rfl, -⟩ := hf
        exact ⟨rfl, fun j => by simpa [Fin.fin_one_eq_zero j] using hE.lt_of_incidence ht⟩
      · conv_lhs => rw [hys]
        have h' : (![s, t] ∘ (1 : Fin 2).succAbove : Fin 1 → σ) = ![s] :=
          funext fun i => by simp [Fin.fin_one_eq_zero i]
        simp [flagBoundary_single, h']
    · obtain ⟨u, hu⟩ := (hE.isUnit_top h)
      refine ⟨y ![s] * (u⁻¹ : ℤˣ), 0, fun _ => by omega, fun f hf => absurd rfl hf, ?_⟩
      conv_lhs => rw [hys]
      rw [map_zero, add_zero, dualBlock, Finsupp.smul_single, ← hu, smul_eq_mul, mul_assoc,
        Units.inv_mul, mul_one]
  | succ k ih =>
    have hy0 : ∀ f, y f ≠ 0 → f 0 = s := fun f hf => (hy f hf).1
    have hx := isAbove_mapDomain_tail hy
    have hy' : flagBoundary (fun _ _ => (0 : ℤ)) k y = 0 :=
      (congrArg _ mapDomain_id).symm.trans (hcyc k rfl)
    rw [← cons_mapDomain_tail hy0] at hy'
    have hfilter : ∀ (r : σ) (x : (Fin (k + 1) → σ) →₀ ℤ),
        (∀ n (h : k = n + 1), flagBoundary (fun _ _ => (1 : ℤ)) n
          (x.mapDomain fun f => f ∘ Fin.cast (by rw [h])) = 0) →
        (∀ f, x f ≠ 0 → deg r ≤ deg (f 0) ∧ IsFlagFor lt f) → ∃ (a : ℤ)
          (w : (Fin (k + 2) → σ) →₀ ℤ), (a ≠ 0 → deg r + k = m) ∧
          (∀ f, w f ≠ 0 → f 0 = r ∧ IsFlagFor lt f) ∧
          ∀ g, g 0 = r → x g =
            a * dualBlock d o k r g + flagBoundary (fun _ _ => (0 : ℤ)) k w g := by
      intro r x hx1 hx2
      obtain ⟨a, w, ha, hw, h⟩ := ih r (x.filter fun f => f 0 = r) (fun f hf => by
          rw [Finsupp.filter_apply] at hf
          split_ifs at hf with h0
          · exact ⟨h0, (hx2 f hf).2⟩
          · exact absurd rfl hf) (fun n hn => by
          subst hn
          have hid : (fun f : Fin (n + 2) → σ => f ∘ Fin.cast rfl) = id := rfl
          have h1 := hx1 n rfl
          rw [hid, mapDomain_id] at h1 ⊢
          refine Finsupp.ext fun g => ?_
          by_cases hg : g 0 = r
          · have h2 : x.mapDomain Fin.tail g = 0 := of_not_not fun e => by
              obtain ⟨f, hf, rfl⟩ := exists_of_mapDomain_tail_ne_zero e
              have h3 := hE.deg_lt ((hx2 f hf).2 0)
              have h4 := (hx2 f hf).1
              rw [Fin.castSucc_zero] at h3
              simp only [Fin.tail] at hg
              rw [← hg] at h4
              omega
            have h5 := congrArg (fun z => z g) h1
            simp only [flagBoundary_one_eq, Finsupp.add_apply, h2, zero_add,
              Finsupp.zero_apply] at h5
            rw [← Finsupp.filter_add_filter_not (p := fun f => f 0 = r) x, map_add,
              Finsupp.add_apply] at h5
            suffices h6 : flagBoundary (fun _ _ => (0 : ℤ)) n
                (x.filter fun f => ¬f 0 = r) g = 0 by rwa [h6, add_zero] at h5
            refine of_not_not fun e => ?_
            obtain ⟨f, hf, j, rfl⟩ := exists_of_flagBoundary_zero_ne_zero e
            rw [Finsupp.filter_apply] at hf
            split_ifs at hf with h0
            · exact absurd rfl hf
            · exact h0 (by simpa [Fin.succ_succAbove_zero] using hg)
          · refine of_not_not fun e => hg ?_
            obtain ⟨f, hf, j, rfl⟩ := exists_of_flagBoundary_zero_ne_zero e
            rw [Finsupp.filter_apply] at hf
            split_ifs at hf with h0
            · simpa [Fin.succ_succAbove_zero] using h0
            · exact absurd rfl hf)
      refine ⟨a, w, ha, hw, fun g hg => ?_⟩
      have := congrArg (fun z => z g) h
      simp only [Finsupp.filter_apply, hg, if_true, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul] at this
      exact this
    cases k with
    | zero =>
      rw [flagBoundary_zero_consChain_zero, neg_eq_zero, Finsupp.single_eq_zero] at hy'
      obtain ⟨c, w, hc, hw, e⟩ := hE.eq_sum_dualBlock_add (fun x => coeffSum 0 x = 0)
        (fun x w hx => by rw [map_sub, hx, coeffSum_flagBoundary_one, sub_zero])
        (fun r x _ _ h2 => hfilter r x (fun n hn => by omega) h2) _ hx hy'
      refine hE.eq_smul_dualBlock_add_of_tail hy0 hc (fun t => Finset.sum_eq_zero fun r _ => ?_) ?_
        hw e
      · refine of_not_not fun h => ?_
        have h1 := hE.deg_of_incidence (right_ne_zero_of_mul h)
        have h2 := (hc r (left_ne_zero_of_mul h)).2
        have h3 := hE.deg_le t
        omega
      · rw [e, map_add, coeffSum_flagBoundary_one, zero_add, map_sum] at hy'
        simpa [dualBlock, coeffSum, Finsupp.linearCombination_single] using hy'
    | succ j =>
      rw [flagBoundary_zero_consChain, neg_eq_zero] at hy'
      have hinj : Function.Injective fun g : Fin (j + 1) → σ => (Fin.cons s g : Fin (j + 2) → σ) :=
        fun g g' h => by simpa using congrArg Fin.tail h
      have hx0 := Finsupp.mapDomain_injective hinj (hy'.trans (mapDomain_zero).symm)
      obtain ⟨c, w, hc, hw, e⟩ := hE.eq_sum_dualBlock_add
        (fun x => flagBoundary (fun _ _ => (1 : ℤ)) j x = 0)
        (fun x w hx => by rw [map_sub, hx, flagBoundary_one_flagBoundary_one, sub_zero])
        (fun r x _ h1 h2 => hfilter r x (fun n hn => by
          obtain rfl : n = j := by omega
          exact (congrArg _ mapDomain_id).trans h1) h2) _ hx hx0
      refine hE.eq_smul_dualBlock_add_of_tail hy0 hc (fun t => ?_)
        (Finset.sum_eq_zero fun r _ => ?_) hw e
      · by_cases ht : deg t + j = m
        · obtain ⟨f, hf⟩ := hE.exists_dualBlock_ne_zero ht
          have hf0 := (hE.isFlagFor_of_dualBlock hf).1
          rw [e, map_add, flagBoundary_one_flagBoundary_one, zero_add, map_sum] at hx0
          have hb : ∀ q, flagBoundary (fun _ _ => (1 : ℤ)) j (dualBlock d o (j + 1) q) =
              ∑ r, d q r • dualBlock d o j r := fun q => by
            simpa using flagBoundary_dualBlock d o hE.incidence_mul hE.incidence_cycle
              (fun _ _ => (1 : ℤ)) j q
          have hd0 : ∀ q, q ≠ t → dualBlock d o j q f = 0 := fun q hq =>
            of_not_not fun h => hq ((hE.isFlagFor_of_dualBlock h).1.symm.trans hf0)
          have h := congrArg (fun z => z f) hx0
          simp only [map_smul, hb, Finset.smul_sum, smul_smul, Finsupp.finsetSum_apply,
            Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h
          rw [Finset.sum_congr rfl fun r _ => Finset.sum_eq_single_of_mem t (Finset.mem_univ t)
            fun q _ hq => by rw [hd0 q hq, mul_zero], ← Finset.sum_mul] at h
          exact (mul_eq_zero.1 h).resolve_right hf
        · refine Finset.sum_eq_zero fun r _ => of_not_not fun h => ht ?_
          have h1 := hE.deg_of_incidence (right_ne_zero_of_mul h)
          have h2 := (hc r (left_ne_zero_of_mul h)).2
          omega
      · refine of_not_not fun h => ?_
        have h1 := hE.deg_of_top (right_ne_zero_of_mul h)
        have h2 := (hc r (left_ne_zero_of_mul h)).2
        omega

end IsExactAbove

end Canon
