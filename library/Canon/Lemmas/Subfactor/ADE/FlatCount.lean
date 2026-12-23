import Canon.Lemmas.Subfactor.ADE.FlatField
import Canon.Lemmas.Subfactor.ADE.ProfileSpan
import Canon.Lemmas.Subfactor.Connection.Count
import Mathlib.Data.List.ChainOfFn
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The dimension of the flat fields into a power of `α ᾱ`

A flat function on walks gives a flat field from the identity connection to the power of `α ᾱ`
(`Subfactor.StringGraph.EpsilonData.funField_mem_flat`). At a vertex `o` with a height that is
injective below `k`, the flat fields of inserted cups, and one flat field of opposite signs on
each pair of closed walks at `o` with the same heights, have independent values at `o`. So the
flat fields into the `j`-th power, `j ≤ k`, form a space of dimension the number of closed walks
of length `2 j` at `o` (`Subfactor.StringGraph.EpsilonData.finrank_flat_power`).
-/

open Finset

namespace Subfactor

namespace StringGraph

/-- The adjacency matrix. -/
def adjMatrix (K : StringGraph) : Matrix K.V K.V ℕ :=
  Matrix.of fun a b => if K.adj a b then 1 else 0

/-- A list of a tuple is a chain exactly when the successive entries are related. -/
theorem isChain_ofFn {V : Type} {R : V → V → Prop} {n : ℕ} (f : Fin (n + 1) → V) :
    List.IsChain R (List.ofFn f) ↔ ∀ i : Fin n, R (f i.castSucc) (f i.succ) := by
  rw [List.isChain_ofFn]
  exact ⟨fun h i => h i (by omega), fun h i hi => h ⟨i, by omega⟩⟩

namespace EpsilonData

variable {K : StringGraph} (d : EpsilonData K)

/-- The number of vertical edges of the power is the number of walks. -/
theorem count_power : ∀ (k : ℕ) (a b : K.V),
    (d.power k).count a b = (K.adjMatrix ^ (2 * k)) a b
  | 0, a, b => by
    rw [show (d.power 0).count a b = if a = b then 1 else 0 from
        Connection.count_ofAut (Equiv.refl K.V) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
          (fun _ => rfl) a b,
      Nat.mul_zero, pow_zero, Matrix.one_apply]
  | k + 1, a, b => by
    have h1 : ∀ u v : K.V, d.conn.count u v = K.adjMatrix u v := by
      intro u v
      rw [adjMatrix, Matrix.of_apply, Connection.count]
      split_ifs with h
      · rw [Fintype.card_eq_one_iff]
        exact ⟨⟨⟨(u, v), h⟩, rfl, rfl⟩,
          fun e => Subtype.ext (Subtype.ext (Prod.ext e.2.1 e.2.2))⟩
      · rw [Fintype.card_eq_zero_iff]
        exact ⟨fun e => h (by
          have he := e.1.2
          rwa [show e.1.1.1 = u from e.2.1, show e.1.1.2 = v from e.2.2] at he)⟩
    show ((d.power k).comp (d.conn.comp d.conn.dual)).count a b = _
    rw [Connection.count_comp, show 2 * (k + 1) = 2 * k + (1 + 1) by ring, pow_add, pow_add, pow_one,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [count_power k, Connection.count_comp, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Connection.count_dual, h1, h1]
    simp only [adjMatrix, Matrix.of_apply]
    congr 1
    exact if_congr ⟨K.adj_symm, K.adj_symm⟩ rfl rfl

/-- The sum over the lower tuples is the transfer. -/
theorem sum_eq_transfer : ∀ (m : ℕ) (P : Fin (m + 1) → K.V) (c : K.V) (F : List K.V → ℂ),
    (∑ q : Fin (m + 1) → K.V, if q 0 = c ∧ ∀ i : Fin m, K.adj (q i.castSucc) (q i.succ) then
        (∏ i : Fin m, K.cell d.ε (P i.castSucc) (P i.succ) (q i.castSucc) (q i.succ)) *
          F (List.ofFn q) else 0) =
      K.transfer d.ε (P 0) (List.ofFn fun i : Fin m => P i.succ) c F
  | 0, P, c, F => by
    rw [Finset.sum_eq_single fun _ => c]
    · simp [transfer]
    · intro q _ hq
      exact if_neg fun h => hq (funext fun i => by rw [Fin.fin_one_eq_zero i, h.1])
    · simp
  | m + 1, P, c, F => by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => K.V), Fintype.sum_prod_type,
      Finset.sum_eq_single c]
    · rw [List.ofFn_succ, transfer]
      rw [← Finset.sum_fiberwise Finset.univ fun q : Fin (m + 1) → K.V => q 0]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← show (fun i : Fin (m + 1) => P i.succ) 0 = P (0 : Fin (m + 1)).succ from rfl,
        ← sum_eq_transfer m (fun i => P i.succ) x fun l => F (c :: l), Finset.mul_sum,
        Finset.sum_filter]
      by_cases hx : K.adj c x
      · rw [if_pos hx]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : q 0 = x
        · subst hq
          simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.prod_univ_succ,
            Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, true_and,
            List.ofFn_succ, if_true, mul_ite, mul_zero]
          simp only [hx, true_and, mul_assoc]
        · simp [hq]
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : q 0 = x
        · subst hq
          simp [Fin.forall_fin_succ, hx]
        · simp [hq]
    · intro x _ hx
      exact Finset.sum_eq_zero fun q _ => if_neg fun h => hx (by simpa using h.1)
    · simp

/-- The field of a function on walks. -/
noncomputable def funField (k : ℕ) (F : List K.V → ℂ) :
    Matrix (d.power k).E (Connection.one K).E ℂ :=
  Matrix.of fun p v =>
    if d.vertices k p 0 = v ∧ d.vertices k p (Fin.last (2 * k)) = v then
      F (List.ofFn (d.vertices k p)) else 0

/-- The field of a flat function is flat. -/
theorem funField_mem_flat {k : ℕ} {F : List K.V → ℂ} (hF : K.IsFlatFun d.ε (2 * k) F)
    (hc : IsClosedFun F) : d.funField k F ∈ Connection.Flat (Connection.one K) (d.power k) := by
  refine ⟨fun p (v : K.V) h => if_neg fun hh => h ⟨?_, ?_⟩, ?_⟩
  · exact (d.vertices_zero k p).symm.trans hh.1
  · exact (d.vertices_last k p).symm.trans hh.2
  refine Matrix.ext fun p (v : K.V) => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change ∑ e : K.V, d.funField k F p e * (if K.adj e v then (1 : ℂ) else 0) =
    ∑ q, (d.power k).W p q * d.funField k F q v
  have hclosed : ∀ f : Fin (2 * k + 1) → K.V, f (Fin.last (2 * k)) ≠ f 0 →
      F (List.ofFn f) = 0 := by
    intro f hf
    rw [List.ofFn_succ]
    refine hc _ _ fun h => hf ?_
    have := List.getLast_ofFn (f := f) (by simp)
    simp only [List.ofFn_succ] at this
    rw [this] at h
    exact h
  simp only [funField, Matrix.of_apply, power_W]
  set P := d.vertices k p with hP
  have hsum := d.sum_vertices k fun Q => (if K.adj (P 0) (Q 0) then (1 : ℂ) else 0) *
    (∏ i : Fin (2 * k), K.cell d.ε (P i.castSucc) (P i.succ) (Q i.castSucc) (Q i.succ)) *
    (if Q 0 = v ∧ Q (Fin.last (2 * k)) = v then F (List.ofFn Q) else 0)
  rw [hsum, Finset.sum_eq_single (P 0) (fun e _ he => by rw [if_neg fun h => he h.1.symm, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases h0 : K.adj (P 0) v
  · rw [if_pos h0, mul_one]
    have hS := hF (P 0) v (List.ofFn fun i : Fin (2 * k) => P i.succ) (List.length_ofFn ..)
      (by rw [← List.ofFn_succ]; exact (isChain_ofFn P).mpr (d.adj_vertices k p)) h0
    rw [← List.ofFn_succ, ← d.sum_eq_transfer (2 * k) P v F] at hS
    refine Eq.trans ?_ (hS.symm.trans (Finset.sum_congr rfl fun q _ => ?_))
    · by_cases hl : P (Fin.last (2 * k)) = P 0
      · rw [if_pos ⟨rfl, hl⟩]
      · rw [if_neg fun h => hl h.2, hclosed P hl]
    · by_cases hv : q 0 = v
      · by_cases hw : ∀ i : Fin (2 * k), K.adj (q i.castSucc) (q i.succ)
        · rw [if_pos ⟨hv, hw⟩, if_pos hw, hv, if_pos h0, one_mul]
          by_cases hl : q (Fin.last (2 * k)) = v
          · rw [if_pos ⟨rfl, hl⟩]
          · rw [if_neg fun h => hl h.2, hclosed q (by rwa [hv]), mul_zero]
        · rw [if_neg fun h => hw h.2, if_neg hw]
      · rw [if_neg fun h => hv h.1]
        simp [hv]
  · rw [if_neg h0, mul_zero]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    split_ifs with h1 h2 h3
    · exact absurd (h3.1 ▸ h2) h0
    all_goals simp

/-- A submodule of functions that has, for each point, a function that is not zero there and
otherwise only at points of smaller weight, is everything. -/
theorem eq_top_of_triangular {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (ι → ℂ)} (wt : ι → ℕ)
    (h : ∀ p, ∃ f ∈ S, f p ≠ 0 ∧ ∀ q, f q ≠ 0 → q = p ∨ wt q < wt p) : S = ⊤ := by
  have key : ∀ n p, wt p = n → (Pi.single p 1 : ι → ℂ) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      obtain ⟨f, hf, hfp, hfq⟩ := h p
      have hrest : f - f p • (Pi.single p 1 : ι → ℂ) ∈ S := by
        rw [pi_eq_sum_univ (f - f p • (Pi.single p 1 : ι → ℂ))]
        refine Submodule.sum_mem _ fun q _ => ?_
        by_cases hq : (f - f p • (Pi.single p 1 : ι → ℂ)) q = 0
        · simp only [hq, zero_smul, Submodule.zero_mem]
        · refine Submodule.smul_mem _ _ ?_
          have hqp : q ≠ p := fun e => hq (by simp [e])
          have hlt : wt q < n := by
            rcases hfq q (by simpa [hqp] using hq) with e | e
            · exact absurd e hqp
            · omega
          convert ih (wt q) hlt q rfl using 2
          simp [Pi.single_apply, eq_comm]
      have := Submodule.smul_mem S (f p)⁻¹ (Submodule.sub_mem S hf hrest)
      simpa [smul_smul, inv_mul_cancel₀ hfp] using this
  rw [eq_top_iff]
  intro f _
  rw [pi_eq_sum_univ f]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  convert key _ q rfl using 2
  simp [Pi.single_apply, eq_comm]

/-- The height along a walk changes by at most one at each step. -/
theorem ht_sub_le {o : K.V} {k n : ℕ} (D : HeightData K o k) {P : Fin (n + 1) → K.V}
    (hP : ∀ i : Fin n, K.adj (P i.castSucc) (P i.succ)) (a : Fin (n + 1)) :
    ∀ t (h : a.val + t < n + 1), D.ht (P ⟨a.val + t, h⟩) ≤ D.ht (P a) + t ∧
      D.ht (P a) ≤ D.ht (P ⟨a.val + t, h⟩) + t
  | 0, _ => by simp
  | t + 1, h => by
    obtain ⟨h1, h2⟩ := ht_sub_le D hP a t (by omega)
    have hs : D.ht (P ⟨a.val + (t + 1), h⟩) = D.ht (P ⟨a.val + t, by omega⟩) + 1 ∨
        D.ht (P ⟨a.val + t, by omega⟩) = D.ht (P ⟨a.val + (t + 1), h⟩) + 1 :=
      D.step (hP ⟨a.val + t, by omega⟩)
    omega

/-- Comparable lists that differ have different sums. -/
theorem sum_lt_sum_of_forall₂ : ∀ {l l' : List ℕ}, List.Forall₂ (· ≤ ·) l l' → l ≠ l' →
    l.sum < l'.sum
  | [], _, .nil, h => absurd rfl h
  | a :: l, b :: l', .cons hab hl, h => by
    rcases eq_or_ne l l' with rfl | hne
    · have : a ≠ b := fun e => h (by rw [e])
      simp only [List.sum_cons]
      omega
    · have := sum_lt_sum_of_forall₂ hl hne
      simp only [List.sum_cons]
      omega

/-- The closed walks at `o` as edges of the power. -/
abbrev EdgeAt (k : ℕ) (o : K.V) : Type := {p : (d.power k).E // (d.power k).s p = o ∧ (d.power k).t p = o}

/-- The heights along the walk of an edge. -/
noncomputable def profile {o : K.V} {k : ℕ} (D : HeightData K o k) (j : ℕ) (p : d.EdgeAt j o) : List ℕ :=
  (List.ofFn (d.vertices j p.1)).map D.ht

/-- **The dimension of the flat fields.** With a height injective below `k`, and for each pair of
closed walks of length `2 j` at `o` with equal heights a flat field of opposite signs on them, the
flat fields into the `j`-th power form a space of dimension the number of closed walks of length
`2 j` at `o`, for `j ≤ k`. -/
theorem finrank_flat_power (hK : K.IsConnected) {o : K.V} {k : ℕ} (D : HeightData K o k) {j : ℕ}
    (hj : j ≤ k)
    (hpair : ∀ p q : d.EdgeAt j o, p ≠ q → d.profile D j p = d.profile D j q →
      (∀ x, d.profile D j x = d.profile D j p → x = p ∨ x = q) ∧
      ∃ c ∈ Connection.Flat (Connection.one K) (d.power j), ∃ (r r' : ℝ) (s : ℂ),
        0 < r ∧ 0 < r' ∧ s ≠ 0 ∧ c p.1 o = (r : ℂ) * s ∧ c q.1 o = -((r' : ℂ) * s)) :
    Module.finrank ℂ (Connection.Flat (Connection.one K) (d.power j)) =
      (K.adjMatrix ^ (2 * j)) o o := by
  refine le_antisymm ?_ ?_
  · refine (Connection.finrank_flat_le_sum_count hK _ _ o).trans_eq ?_
    rw [Finset.sum_eq_single o]
    · rw [show (Connection.one K).count o o = 1 from
        (Connection.count_ofAut _ _ _ _ o o).trans (if_pos rfl), mul_one, d.count_power]
    · intro b _ hb
      rw [show (Connection.one K).count o b = 0 from
        (Connection.count_ofAut _ _ _ _ o b).trans (if_neg (Ne.symm hb)), mul_zero]
    · simp
  rw [← d.count_power, Connection.count]
  let ev : Connection.Flat (Connection.one K) (d.power j) →ₗ[ℂ] (d.EdgeAt j o → ℂ) :=
    { toFun := fun c p => (c : Matrix _ _ ℂ) p.1 o
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices h : LinearMap.range ev = ⊤ by
    have := LinearMap.finrank_range_le ev
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at this
    exact this
  have hends : ∀ p : d.EdgeAt j o, d.vertices j p.1 0 = o ∧
      d.vertices j p.1 (Fin.last (2 * j)) = o := fun p =>
    ⟨(d.vertices_zero j p.1).trans p.2.1, (d.vertices_last j p.1).trans p.2.2⟩
  have hwalk : ∀ p : d.EdgeAt j o, IsWalkAt K o (2 * j) (List.ofFn (d.vertices j p.1)) := by
    intro p
    refine ⟨List.length_ofFn .., (isChain_ofFn _).mpr (d.adj_vertices j p.1), ?_, ?_⟩
    · rw [List.ofFn_succ, List.head?_cons, (hends p).1]
    · rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn, Option.some_inj]
      exact (hends p).2
  refine eq_top_of_triangular (fun p => (d.profile D j p).sum) fun p => ?_
  obtain ⟨F, hF, hFc, hFv⟩ := d.exists_isFlatFun_profile D j hj _ (hwalk p)
  have hval : ∀ q : d.EdgeAt j o, ev ⟨_, d.funField_mem_flat hF hFc⟩ q =
      F (List.ofFn (d.vertices j q.1)) := fun q => if_pos (hends q)
  have hlower : ∀ q, ev ⟨_, d.funField_mem_flat hF hFc⟩ q ≠ 0 →
      d.profile D j q = d.profile D j p ∨ (d.profile D j q).sum < (d.profile D j p).sum := by
    intro q hq
    have h := (hFv _ (hwalk q)).1 (hval q ▸ hq)
    by_cases he : d.profile D j q = d.profile D j p
    · exact Or.inl he
    refine Or.inr (sum_lt_sum_of_forall₂ ?_ he)
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr h)
  obtain ⟨rp, hrp, hFp⟩ := (hFv _ (hwalk p)).2 rfl
  by_cases hu : ∀ q, d.profile D j q = d.profile D j p → q = p
  · refine ⟨_, LinearMap.mem_range_self ev ⟨_, d.funField_mem_flat hF hFc⟩, ?_, fun q hq => ?_⟩
    · rw [hval, hFp]
      exact Complex.ofReal_ne_zero.mpr hrp.ne'
    · exact (hlower q hq).imp (hu q) id
  · push Not at hu
    obtain ⟨q, hqp, hne⟩ := hu
    obtain ⟨hpq, c, hc, r, r', s, hr, hr', hs, hcp, hcq⟩ := hpair p q (Ne.symm hne) hqp.symm
    obtain ⟨rq, hrq, hFq⟩ := (hFv _ (hwalk q)).2 hqp
    -- the common heights of the two walks are the largest possible ones
    have htop : ∀ (x : d.EdgeAt j o) (i : Fin (2 * j + 1)),
        D.ht (d.vertices j x.1 i) ≤ D.ht (d.vertices j p.1 i) := by
      intro x i
      have h0 : D.ht o = 0 := (D.eq_zero_iff o).mpr rfl
      have hup : ∀ (y : d.EdgeAt j o) (i : Fin (2 * j + 1)),
          D.ht (d.vertices j y.1 i) ≤ i.val ∧ D.ht (d.vertices j y.1 i) ≤ 2 * j - i.val := by
        intro y i
        have h1 := (ht_sub_le D (d.adj_vertices j y.1) 0 i.val
          (by rw [Fin.val_zero]; omega)).1
        have h2 := (ht_sub_le D (d.adj_vertices j y.1) i (2 * j - i.val) (by omega)).2
        simp only [show (⟨(0 : Fin (2 * j + 1)).val + i.val, by rw [Fin.val_zero]; omega⟩ : Fin (2 * j + 1)) = i from
          Fin.ext (Nat.zero_add _), (hends y).1, h0] at h1
        simp only [show (⟨i.val + (2 * j - i.val), by omega⟩ : Fin (2 * j + 1)) = Fin.last (2 * j)
          from Fin.ext (by simp; omega), (hends y).2, h0] at h2
        omega
      have hfun : (fun i => D.ht (d.vertices j q.1 i)) = fun i => D.ht (d.vertices j p.1 i) :=
        List.ofFn_injective (by simpa [profile, List.map_ofFn, Function.comp_def] using hqp)
      obtain ⟨m, hm⟩ : ∃ m, d.vertices j q.1 m ≠ d.vertices j p.1 m := by
        by_contra hcon
        push Not at hcon
        exact hne (Subtype.ext (d.vertices_injective j (funext hcon)))
      have hmk : k ≤ D.ht (d.vertices j p.1 m) := by
        by_contra hlt
        exact hm (D.inj (congrFun hfun m) (by rw [congrFun hfun m]; omega))
      have := hup p m
      have := hup x i
      rcases le_total i.val m.val with hle | hle
      · have := (ht_sub_le D (d.adj_vertices j p.1) i (m.val - i.val) (by omega)).1
        simp only [show (⟨i.val + (m.val - i.val), by omega⟩ : Fin (2 * j + 1)) = m from
          Fin.ext (by simp; omega)] at this
        omega
      · have := (ht_sub_le D (d.adj_vertices j p.1) m (i.val - m.val) (by omega)).2
        simp only [show (⟨m.val + (i.val - m.val), by omega⟩ : Fin (2 * j + 1)) = i from
          Fin.ext (by simp; omega)] at this
        omega
    refine ⟨_, LinearMap.mem_range_self ev
      ((c q.1 o) • ⟨_, d.funField_mem_flat hF hFc⟩ - (rq : ℂ) • ⟨c, hc⟩), ?_, fun x hx => ?_⟩
    · rw [map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hval, hFp]
      change c q.1 o • (rp : ℂ) - (rq : ℂ) • c p.1 o ≠ 0
      rw [hcp, hcq, smul_eq_mul, smul_eq_mul,
        show -((r' : ℂ) * s) * (rp : ℂ) - (rq : ℂ) * ((r : ℂ) * s) =
          -(((r' * rp + rq * r : ℝ) : ℂ) * s) by push_cast; ring]
      exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hs)
    · rw [map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hval] at hx
      change c q.1 o • F _ - (rq : ℂ) • c x.1 o ≠ 0 at hx
      by_cases he : d.profile D j x = d.profile D j p
      · refine Or.inl ((hpq x he).resolve_right fun hxq => hx ?_)
        rw [hxq, hFq, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      · refine Or.inr (sum_lt_sum_of_forall₂ ?_ he)
        simp only [profile, List.map_ofFn]
        exact List.forall₂_iff_get.mpr ⟨by simp, fun i h _ => by
          rw [List.get_ofFn, List.get_ofFn]
          exact htop x _⟩

end EpsilonData

end StringGraph

end Subfactor
