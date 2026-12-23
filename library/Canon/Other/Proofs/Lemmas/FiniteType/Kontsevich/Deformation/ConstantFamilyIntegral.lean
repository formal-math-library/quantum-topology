import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.CutTransport
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.LayerBound
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ValueMotion

/-!
# The integral along a family with constant critical parameters and values

With the levels near the critical values cut out, the transport of a member is a product of
transports across slabs, so its derivative in the member is a sum over the critical levels of the
jumps of the rates there. These read off as small, so the integral is the same along the family.

## Main results

* `Canon.Kontsevich.IsConstantFamily.hasDerivAt_cutTransport`: the derivative of the cut transport.
* `Canon.Kontsevich.IsConstantFamily.hasIntegral`: the integral is constant.
-/

noncomputable section

open Set Function Filter Topology MeasureTheory Canon.NilpotentODE
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {M : Mesh n} {G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The transport from one level to another with the levels within `δ` of `S` left out, for the
member `u`. -/
def Mesh.cutTransport (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (S : Finset ℝ) (δ a t u : ℝ) : (M.pairMap (M.GoesUp (G 0)) m).Operator :=
  picardSum (m + 1) (M.cutForm (M.GoesUp (G 0)) m (G u) S δ) a t

/-- The jump of the rates in the member across the middle one of three levels. -/
def Mesh.jump (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (lo v hi δ u : ℝ) : (M.pairMap (M.GoesUp (G 0)) m).Operator :=
  M.spanForm G m lo v (u, v - δ) - M.spanForm G m v hi (u, v + δ)

namespace IsConstantFamily

variable (h : IsConstantFamily M G)

include h

omit h in
/-- The values are listed increasingly strictly inside a finite range of levels. -/
lemma exists_levels : ∃ (v : ℕ → ℝ) (K : ℕ), StrictMono v ∧
    ∀ q : M.Arc, ∃ k, 0 < k ∧ k < K ∧ M.value (G 0) q = v k := by
  classical
  set V := Finset.univ.image fun q : M.Arc => M.value (G 0) q
  obtain ⟨L, hL⟩ := (insert 0 V).bddBelow
  obtain ⟨R, hR⟩ := (insert 0 V).bddAbove
  set e := V.orderEmbOfFin rfl
  refine ⟨fun k => if k = 0 then L - 1 else if hk : k - 1 < V.card then e ⟨k - 1, hk⟩ else R + k,
    V.card + 1, strictMono_nat_of_lt_succ fun k => ?_, fun q => ?_⟩
  · have hmem : ∀ i, e i ∈ insert 0 V := fun i =>
      Finset.mem_insert_of_mem (V.orderEmbOfFin_mem rfl i)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [if_pos, zero_add, one_ne_zero, if_neg, not_false_eq_true, Nat.sub_self]
      split_ifs with h0
      · linarith [hL (hmem ⟨0, h0⟩)]
      · push_cast
        linarith [hL (Finset.mem_insert_self 0 V), hR (Finset.mem_insert_self 0 V)]
    · simp only [if_neg hk.ne', if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      split_ifs with h1 h2 h2
      · exact e.strictMono (Fin.lt_def.2 (by simp; omega))
      · linarith [hR (hmem ⟨k - 1, h1⟩), (k + 1 : ℕ).cast_nonneg (α := ℝ),
          (show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 1 k)]
      · omega
      · push_cast; linarith
  · obtain ⟨i, hi⟩ : M.value (G 0) q ∈ range e := by
      rw [V.range_orderEmbOfFin rfl]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
    refine ⟨i + 1, Nat.succ_pos _, Nat.succ_lt_succ i.isLt, ?_⟩
    simp [← hi]

section Levels

variable {v : ℕ → ℝ} {K : ℕ} (hv : StrictMono v)
  (hval : ∀ q : M.Arc, ∃ k, 0 < k ∧ k < K ∧ M.value (G 0) q = v k)

include hv hval

omit h in
/-- Between two neighbouring levels there is no value. -/
lemma value_notMem_Ioo (k : ℕ) (q : M.Arc) : M.value (G 0) q ∉ Ioo (v k) (v (k + 1)) := by
  obtain ⟨j, -, -, hj⟩ := hval q
  rw [hj]
  rintro ⟨h1, h2⟩
  have := hv.lt_iff_lt.1 h1
  have := hv.lt_iff_lt.1 h2
  omega

omit h in
/-- The values lie strictly between the first and the last level. -/
lemma value_mem_Ioo (q : M.Arc) : M.value (G 0) q ∈ Ioo (v 0) (v K) := by
  obtain ⟨j, h1, h2, hj⟩ := hval q
  exact hj ▸ ⟨hv h1, hv h2⟩

omit h hv in
/-- The values are among the levels. -/
lemma value_mem_image (q : M.Arc) :
    M.value (G 0) q ∈ (Finset.range (K + 1)).image v := by
  obtain ⟨j, -, h2, hj⟩ := hval q
  exact hj ▸ Finset.mem_image_of_mem v (Finset.mem_range.2 (by omega))

set_option maxSynthPendingDepth 3 in
/-- No arc reaches across a slab outside the values. -/
lemma spanForm_eq_zero {k : ℕ} (hk : k = 0 ∨ K ≤ k) (m : ℕ) (x : ℝ × ℝ) :
    M.spanForm G m (v k) (v (k + 1)) x = 0 := by
  classical
  have hno : ∀ a, ¬M.Spans (G 0) (v k) (v (k + 1)) a := fun a ⟨h1, h2⟩ => by
    rw [h.bottom_eq_min] at h1
    rw [h.top_eq_max] at h2
    obtain ⟨a1, a2⟩ := value_mem_Ioo hv hval a
    obtain ⟨b1, b2⟩ := value_mem_Ioo hv hval (M.next a)
    rcases hk with rfl | hk
    · exact not_lt.2 h1 (lt_min a1 b1)
    · have := hv.monotone (hk.trans k.le_succ)
      exact not_lt.2 h2 ((max_lt a2 b2).trans_le this)
  simp [Mesh.spanForm, Mesh.spanRate, hno]

omit hv in
/-- The cut form is integrable on every interval. -/
lemma intervalIntegrable_cutForm {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (u a b : ℝ) :
    IntervalIntegrable
      (M.cutForm (M.GoesUp (G 0)) m (G u) ((Finset.range (K + 1)).image v) δ) volume a b :=
  ((h.mesh u).integrable_cutForm (fun q => h.value_eq u q ▸ value_mem_image hval q) hδ _
    m).intervalIntegrable

set_option maxSynthPendingDepth 3 in
/-- The cut form vanishes where each level is near one of the levels left out or lies outside the
values. -/
lemma cutForm_eq_zero {δ t u : ℝ}
    (ht : (∃ j ≤ K, |t - v j| < δ) ∨ t ≤ v 0 ∨ v K ≤ t) (m : ℕ) :
    M.cutForm (M.GoesUp (G 0)) m (G u) ((Finset.range (K + 1)).image v) δ t = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [show M.cutRate (G u) ((Finset.range (K + 1)).image v) δ p t = 0 from ?_, zero_smul]
  rcases ht with ⟨j, hj, hlt⟩ | ht
  · refine indicator_of_notMem ?_ _
    exact fun hc => not_lt.2 (hc _
      (Finset.mem_image_of_mem v (Finset.mem_range.2 (by omega)))) hlt
  · have : t ∉ M.pairLevels (G u) p := fun hm => by
      obtain ⟨⟨q, hq⟩, q', hq'⟩ := (h.mesh u).exists_value_lt_of_mem hm
      rw [h.value_eq] at hq hq'
      rcases ht with ht | ht
      · linarith [(value_mem_Ioo hv hval q).1]
      · linarith [(value_mem_Ioo hv hval q').2]
    simp [Mesh.cutRate, Mesh.pairRate, indicator_of_notMem this]

/-- On a slab the rates of a pair are continuous. -/
lemma continuousOn_pairRate_slab (k : ℕ) (u : ℝ) (p : M.Pair) :
    ContinuousOn (M.pairRate (G u) p) (Ioo (v k) (v (k + 1))) := by
  have hiff : ∀ t ∈ Ioo (v k) (v (k + 1)), t ∈ M.pairLevels (G u) p ↔
      M.Spans (G 0) (v k) (v (k + 1)) p.1.1 ∧ M.Spans (G 0) (v k) (v (k + 1)) p.1.2 := by
    intro t ht
    rw [Mesh.Spans, Mesh.Spans, ← h.mem_Ioo_bottom_top_iff ht (value_notMem_Ioo hv hval k),
      ← h.mem_Ioo_bottom_top_iff ht (value_notMem_Ioo hv hval k)]
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff, h.bottom_eq u, h.top_eq u]
    tauto
  by_cases hs : M.Spans (G 0) (v k) (v (k + 1)) p.1.1 ∧ M.Spans (G 0) (v k) (v (k + 1)) p.1.2
  · exact ((h.mesh u).continuousOn_pairRate p).mono fun t ht => (hiff t ht).2 hs
  · exact continuousOn_const.congr fun t ht =>
      indicator_of_notMem (mt (hiff t ht).1 hs) _

set_option maxSynthPendingDepth 3 in
/-- Across a slab the cut transports from below it are carried by one operator, differentiable in
the member. -/
lemma exists_step {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < K) (hgap : 2 * δ < v (k + 1) - v k)
    (m : ℕ) :
    ∃ W : ℝ → (M.pairMap (M.GoesUp (G 0)) m).Operator, ∀ u ∈ Ioo (-1 : ℝ) 2,
      HasDerivAt W (M.spanForm G m (v k) (v (k + 1)) (u, v (k + 1) - δ) * W u -
        W u * M.spanForm G m (v k) (v (k + 1)) (u, v k + δ)) u ∧
      ∀ a ≤ v k + δ,
        M.cutTransport G m ((Finset.range (K + 1)).image v) δ a (v (k + 1) + δ) u =
          W u * M.cutTransport G m ((Finset.range (K + 1)).image v) δ a (v k + δ) u := by
  obtain ⟨W, hW⟩ := h.exists_transport (value_notMem_Ioo hv hval k)
    (p := v k + δ) (q := v (k + 1) - δ) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ m
  refine ⟨W, fun u hu => ⟨(hW u hu).1, fun a ha => ?_⟩⟩
  have hI := (M.pairMap (M.GoesUp (G 0)) m).letters_pow_eq_bot
  have hint := h.intervalIntegrable_cutForm hval hδ m u
  rw [Mesh.cutTransport, picardSum_eq_of_eqOn_zero (p := v (k + 1) - δ) (by linarith) (by linarith)
    (hint _ _) fun t ht => h.cutForm_eq_zero hv hval (.inl ⟨k + 1, hk, by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩) m]
  refine picardSum_eq_transport_mul hI (hint _ _) (Mesh.cutForm_mem _ _ _ _) ha (by linarith)
    (c := v k) (d := v (k + 1)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (Ω := fun t => ∑ r, M.pairRate (G u) r t • (M.pairMap (M.GoesUp (G 0)) m).op r)
    (continuousOn_finsetSum _ fun r _ =>
      (h.continuousOn_pairRate_slab hv hval k u r).smul continuousOn_const)
    (fun t _ => Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (BoundedWordMap.op_mem_letters _ r))
    (fun t ht => Finset.sum_congr rfl fun r _ => ?_) (hW u hu).2
  rw [Mesh.cutRate, indicator_of_mem ?_]
  intro x hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  rcases le_or_gt j k with hj | hj
  · exact le_trans (by linarith [ht.1, hv.monotone hj]) (le_abs_self _)
  · exact le_trans (by linarith [ht.2, hv.monotone (Nat.succ_le_of_lt hj)]) (neg_le_abs _)

set_option maxSynthPendingDepth 3 in
/-- The derivative in the member of the cut transport from below all values is the sum over the
levels of the jumps of the rates, each between the transports below and above it. -/
theorem hasDerivAt_cutTransport {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : ∀ k < K, 2 * δ < v (k + 1) - v k) (m : ℕ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (fun u => M.cutTransport G m ((Finset.range (K + 1)).image v) δ (v 0 - 1)
        (v K + 1) u)
      (∑ j ∈ Finset.range K,
        M.cutTransport G m ((Finset.range (K + 1)).image v) δ (v (j + 1) + δ) (v K + δ) u *
          M.jump G m (v j) (v (j + 1)) (v (j + 2)) δ u *
          M.cutTransport G m ((Finset.range (K + 1)).image v) δ (v 0 - 1) (v (j + 1) + δ) u) u := by
  set S := (Finset.range (K + 1)).image v
  set P := M.cutTransport G m S δ
  have hint := fun u => h.intervalIntegrable_cutForm hval hδ m u
  have hone : ∀ a u, P a a u = 1 := fun a u => picardSum_self m _ a
  have hbase : ∀ u, P (v 0 - 1) (v 0 + δ) u = 1 := fun u => by
    refine (picardSum_eq_of_eqOn_zero le_rfl (by linarith) (hint u _ _) fun t ht => ?_).trans
      (picardSum_self m _ _)
    refine h.cutForm_eq_zero hv hval ?_ m
    rcases le_or_gt t (v 0) with ht0 | ht0
    · exact .inr (.inl ht0)
    · exact .inl ⟨0, K.zero_le, by rw [abs_lt]; constructor <;> linarith [ht.2]⟩
  have htop : ∀ u, P (v 0 - 1) (v K + 1) u = P (v 0 - 1) (v K + δ) u := fun u => by
    refine picardSum_eq_of_eqOn_zero (by linarith [hv.monotone K.zero_le]) (by linarith)
      (hint u _ _) fun t ht => ?_
    exact h.cutForm_eq_zero hv hval (.inr (.inr (by linarith [ht.1]))) m
  suffices key : ∀ k ≤ K, ∀ u ∈ Ioo (-1 : ℝ) 2, HasDerivAt (P (v 0 - 1) (v k + δ))
      (M.spanForm G m (v k) (v (k + 1)) (u, v k + δ) * P (v 0 - 1) (v k + δ) u +
        ∑ j ∈ Finset.range k, P (v (j + 1) + δ) (v k + δ) u *
          M.jump G m (v j) (v (j + 1)) (v (j + 2)) δ u * P (v 0 - 1) (v (j + 1) + δ) u) u by
    have := key K le_rfl u hu
    rw [h.spanForm_eq_zero hv hval (.inr le_rfl), zero_mul, zero_add] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall htop)
  intro k
  induction k with
  | zero =>
    intro _ u _
    rw [h.spanForm_eq_zero hv hval (.inl rfl), zero_mul, Finset.range_zero, Finset.sum_empty,
      add_zero]
    exact (hasDerivAt_const u 1).congr_of_eventuallyEq (Eventually.of_forall hbase)
  | succ k ih =>
    intro hk u hu
    obtain ⟨W, hW⟩ := h.exists_step hv hval hδ hk (hgap k hk) m
    have hle : ∀ j ≤ k, v j + δ ≤ v k + δ := fun j hj => by linarith [hv.monotone hj]
    have hlow : v 0 - 1 ≤ v k + δ := by linarith [hle 0 k.zero_le]
    have hd := (hW u hu).1.mul (ih (by omega) u hu)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
      exact (hW y hy).2 _ hlow
    · have hstep : P (v 0 - 1) (v (k + 1) + δ) u = W u * P (v 0 - 1) (v k + δ) u :=
        (hW u hu).2 _ hlow
      have hsum : W u * ∑ j ∈ Finset.range k, P (v (j + 1) + δ) (v k + δ) u *
            M.jump G m (v j) (v (j + 1)) (v (j + 2)) δ u * P (v 0 - 1) (v (j + 1) + δ) u =
          ∑ j ∈ Finset.range k, P (v (j + 1) + δ) (v (k + 1) + δ) u *
            M.jump G m (v j) (v (j + 1)) (v (j + 2)) δ u * P (v 0 - 1) (v (j + 1) + δ) u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [show P (v (j + 1) + δ) (v (k + 1) + δ) u = W u * P (v (j + 1) + δ) (v k + δ) u from
          (hW u hu).2 _ (hle _ (Finset.mem_range.1 hj))]
        simp only [mul_assoc]
      rw [Finset.sum_range_succ, hone, one_mul, ← hsum, hstep, Mesh.jump]
      simp only [sub_mul, mul_add, mul_assoc]
      abel

omit h hv hval in
set_option maxSynthPendingDepth 3 in
/-- Cut rates of the pairs at an arc vanish at levels outside it. -/
lemma cutForm_mem_avoiding {c : M.Arc} {δ t u : ℝ} (m : ℕ)
    (hout : ∀ b, b = c ∨ b = M.next c →
      t ∉ Ioo (M.bottom (G u) b) (M.top (G u) b) ∨ ∃ j ≤ K, |t - v j| < δ) :
    M.cutForm (M.GoesUp (G 0)) m (G u) ((Finset.range (K + 1)).image v) δ t ∈
      Mesh.avoiding (M.GoesUp (G 0)) m c := by
  refine Subalgebra.sum_mem _ fun p _ => ?_
  by_cases hp : p.1.1 ≠ c ∧ p.1.1 ≠ M.next c ∧ p.1.2 ≠ c ∧ p.1.2 ≠ M.next c
  · refine Subalgebra.smul_mem _ ?_ _
    exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
  have hz : M.cutRate (G u) ((Finset.range (K + 1)).image v) δ p t = 0 := by
    by_contra hne
    have hmem : ∀ j ≤ K, δ ≤ |t - v j| := fun j hj => by
      by_contra hlt
      refine hne (indicator_of_notMem ?_ _)
      exact fun hc => hlt (hc _ (Finset.mem_image_of_mem v (Finset.mem_range.2 (by omega))))
    have hpl : t ∈ M.pairLevels (G u) p := by
      by_contra hlt
      exact hne (by simp [Mesh.cutRate, Mesh.pairRate, indicator_of_notMem hlt])
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at hpl
    refine hp ⟨?_, ?_, ?_, ?_⟩ <;> intro e
    all_goals
      rcases hout _ (by first | exact .inl e | exact .inr e) with ho | ⟨j, hj, hlt⟩
      · first | exact ho ⟨hpl.1.1, hpl.2.1⟩ | exact ho ⟨hpl.1.2, hpl.2.2⟩
      · exact not_lt.2 (hmem j hj) hlt
  rw [hz, zero_smul]
  exact Subalgebra.zero_mem _

omit hv in
set_option maxSynthPendingDepth 3 in
/-- The transports above and below a level avoid the critical points there. -/
lemma cutTransport_mem_avoiding {δ : ℝ} (hδ : 0 < δ) {j : ℕ} (hj : j ≤ K) {a b u : ℝ}
    (hab : a ≤ b) {c : M.Arc} (hc : M.value (G 0) (M.next c) = v j) :
    (M.GoesUp (G 0) c → v j + δ ≤ a →
        M.cutTransport G m ((Finset.range (K + 1)).image v) δ a b u ∈
          Mesh.avoiding (M.GoesUp (G 0)) m c) ∧
      (¬M.GoesUp (G 0) c → b ≤ v j + δ →
        M.cutTransport G m ((Finset.range (K + 1)).image v) δ a b u ∈
          Mesh.avoiding (M.GoesUp (G 0)) m c) := by
  have hint := h.intervalIntegrable_cutForm hval hδ m u a b
  have hM := h.mesh 0
  have hne := hM.value_ne_value_next c
  have hne' := hM.value_ne_value_next (M.next c)
  have h2 := hM.goesUp_next_iff c
  rw [hM.goesUp_iff, hM.goesUp_iff, hc] at h2
  rw [hc] at hne hne'
  refine ⟨fun hup ha => ?_, fun hup hb => ?_⟩ <;>
    refine picardSum_mem _ hab hint fun t ht => cutForm_mem_avoiding m ?_ <;>
    rintro e (rfl | rfl) <;> rw [h.bottom_eq, h.top_eq, h.bottom_eq_min, h.top_eq_max, hc]
  all_goals rw [hM.goesUp_iff, hc] at hup
  · exact .inl fun hI => by
      have := hI.2; rw [max_eq_right hup.le] at this; linarith [ht.1]
  · exact .inl fun hI => by
      have := hI.2; rw [max_eq_left (not_lt.1 fun h' => (h2.1 h') hup)] at this; linarith [ht.1]
  · by_cases hIt : v j < t
    · exact .inr ⟨j, hj, by rw [abs_lt]; constructor <;> linarith [ht.2]⟩
    · exact .inl fun hI => hIt (by
        have := hI.1; rwa [min_eq_right (not_lt.1 hup)] at this)
  · by_cases hIt : v j < t
    · exact .inr ⟨j, hj, by rw [abs_lt]; constructor <;> linarith [ht.2]⟩
    · exact .inl fun hI => hIt (by
        have := hI.1; rwa [min_eq_left (h2.2 hup).le] at this)

set_option maxSynthPendingDepth 3 in
/-- Between the two ends of the family the read-off cut transports differ by a positive power of the
width. -/
theorem exists_sub_bound (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    ∃ C, ∀ᶠ δ in 𝓝[>] 0,
      ‖φ ((M.pairMap (M.GoesUp (G 0)) m).readOff
          (M.cutTransport G m ((Finset.range (K + 1)).image v) δ (v 0 - 1) (v K + 1) 1)) -
        φ ((M.pairMap (M.GoesUp (G 0)) m).readOff
          (M.cutTransport G m ((Finset.range (K + 1)).image v) δ (v 0 - 1) (v K + 1) 0))‖ ≤
        C * δ ^ (1 / 10 : ℝ) := by
  set S := (Finset.range (K + 1)).image v
  set σ := M.pairMap (M.GoesUp (G 0)) m
  set Ψ : σ.Operator →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (φ ∘ₗ σ.readOff)
  have hlayer := fun j : ℕ => h.exists_layer_bound φ (hv (Nat.lt_add_one j))
    (hv (Nat.lt_add_one (j + 1))) (value_notMem_Ioo hv hval j) (value_notMem_Ioo hv hval (j + 1))
  choose C δ₀ hC hδ₀ hbd using hlayer
  obtain ⟨B, hB⟩ := exists_norm_picardSum_cutForm_le h.isC2Family
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun x _ => h.mesh x)
    (fun x _ q => h.value_eq x q ▸ value_mem_image hval q) (M.GoesUp (G 0)) m 1 (v 0 - 1) (v K + 1)
  simp only [one_smul] at hB
  refine ⟨(∑ j ∈ Finset.range K, C j) * B ^ 2, ?_⟩
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 ∧ ∀ j ∈ Finset.range K,
      2 * δ < v (j + 1) - v j ∧ δ < δ₀ j := by
    refine (eventually_lt_nhds one_pos).and ((eventually_all_finset _).2 fun j _ => ?_)
    exact ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const
      (by simpa using hv (Nat.lt_add_one j))).and (eventually_lt_nhds (hδ₀ j))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hδ hδpos
  obtain ⟨hδ1, hδj⟩ := hδ
  have hgap : ∀ k < K, 2 * δ < v (k + 1) - v k := fun k hk => (hδj k (Finset.mem_range.2 hk)).1
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun u => Ψ (M.cutTransport G m S δ (v 0 - 1) (v K + 1) u))
      (Ψ (∑ j ∈ Finset.range K, M.cutTransport G m S δ (v (j + 1) + δ) (v K + δ) u *
        M.jump G m (v j) (v (j + 1)) (v (j + 2)) δ u *
        M.cutTransport G m S δ (v 0 - 1) (v (j + 1) + δ) u)) (Icc 0 1) u := fun u hu =>
    ((Ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (h.hasDerivAt_cutTransport hv hval hδpos
      hδ1 hgap m ⟨by linarith [hu.1], by linarith [hu.2]⟩)).hasDerivWithinAt
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' hd fun u hu => ?_
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hu
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjK : j + 1 ≤ K := Finset.mem_range.1 hj
  have hmono : v (j + 1) ≤ v K := hv.monotone hjK
  have h0j : v 0 ≤ v (j + 1) := hv.monotone (Nat.zero_le _)
  have hlo : v 0 - 1 ≤ v (j + 1) + δ := by linarith [mem_Ioi.1 hδpos]
  have hX : ‖M.cutTransport G m S δ (v (j + 1) + δ) (v K + δ) u‖ ≤ B * δ ^ (-(1 / 5 : ℝ)) :=
    hB u hu' δ ⟨hδpos, hδ1.le⟩ _ ⟨hlo, by linarith⟩ _
      ⟨by linarith [hv.monotone K.zero_le, mem_Ioi.1 hδpos], by linarith⟩ (by linarith)
  have hY : ‖M.cutTransport G m S δ (v 0 - 1) (v (j + 1) + δ) u‖ ≤ B * δ ^ (-(1 / 5 : ℝ)) :=
    hB u hu' δ ⟨hδpos, hδ1.le⟩ _ ⟨le_rfl, by linarith [hv.monotone K.zero_le]⟩ _
      ⟨hlo, by linarith⟩ hlo
  have hCj : 0 ≤ C j * √δ := mul_nonneg (hC j) (Real.sqrt_nonneg _)
  refine (hbd j δ ⟨hδpos, (hδj j hj).2⟩ u hu' _ _ (fun c hc hup =>
    (h.cutTransport_mem_avoiding hval hδpos hjK (by linarith) hc).1 hup le_rfl)
    (fun c hc hup =>
    (h.cutTransport_mem_avoiding hval hδpos hjK hlo hc).2 hup le_rfl)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hX hCj) hY (norm_nonneg _)
    (mul_nonneg hCj ((norm_nonneg _).trans hX))).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, show (1 / 10 : ℝ) = 1 / 2 + (-(1 / 5)) + (-(1 / 5)) by norm_num,
    Real.rpow_add hδpos, Real.rpow_add hδpos]
  ring

end Levels

/-- Along a family with constant critical parameters and values the integral is constant. -/
theorem hasIntegral {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m} (hZ : HasIntegral (G 0) Z) :
    HasIntegral (G 1) Z := by
  obtain ⟨Z₁, hZ₁⟩ := (h.mesh 1).toIsMorseCurves.exists_hasIntegral
  suffices hEq : ∀ m (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ), φ (Z₁ m) = φ (Z m) by
    have : Z₁ = Z := funext fun m => by
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
      intro φ
      rw [map_sub, hEq, sub_self]
    rwa [← this]
  intro m φ
  obtain ⟨v, K, hv, hval⟩ := exists_levels (M := M) (G := G)
  set S := (Finset.range (K + 1)).image v
  have hS : ∀ u q, M.value (G u) q ∈ S := fun u q => h.value_eq u q ▸ value_mem_image hval q
  have hends : ∀ x ∈ S, v 0 - 1 < x ∧ x < v K + 1 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hjK : j ≤ K := by have := Finset.mem_range.1 hj; omega
    exact ⟨by linarith [hv.monotone j.zero_le], by linarith [hv.monotone hjK]⟩
  have h0 := (h.mesh 0).tendsto_readOff_picardSum (hS 0) (fun x hx => (hends x hx).1)
    (fun x hx => (hends x hx).2) (hZ m) φ
  have h1 := (h.mesh 1).tendsto_readOff_picardSum (hS 1) (fun x hx => (hends x hx).1)
    (fun x hx => (hends x hx).2) (hZ₁ m) φ
  rw [h.goesUp_eq 1] at h1
  obtain ⟨C, hC⟩ := h.exists_sub_bound hv hval (m := m) φ
  have hsub := h1.sub h0
  simp only [← mul_sub] at hsub
  have hzero : Tendsto (fun δ : ℝ => ‖prefactor m‖ * (C * δ ^ (1 / 10 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun δ : ℝ => ‖prefactor m‖ * (C * δ ^ (1 / 10 : ℝ)) :=
      continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow (by norm_num : (1 / 10 : ℝ) ≠ 0)] using this
  refine sub_eq_zero.1 (tendsto_nhds_unique hsub (squeeze_zero_norm' ?_ hzero))
  filter_upwards [hC] with δ hδ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hδ (norm_nonneg _)

end IsConstantFamily

end Canon.Kontsevich
