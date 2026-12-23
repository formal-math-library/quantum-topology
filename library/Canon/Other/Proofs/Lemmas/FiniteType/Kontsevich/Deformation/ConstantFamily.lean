import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Inverse
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Junction
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Slab

/-!
# Families with constant critical parameters and values

Along such a family the arcs, their directions and the levels they span are fixed, and the position
on an arc at a level depends smoothly on the member and the level. Between two neighbouring values
the rates of the pairs form the pull-back of the Knizhnik–Zamolodchikov form, so the transport
across the slab changes with the member through the two boundary levels alone.

## Main definitions

* `Canon.Kontsevich.IsConstantFamily`: one critical mesh and constant values.
* `Mesh.arcPosition`, `Mesh.arcRate`: the position on an arc and the rates of two arcs.
* `Mesh.spanForm`: the rates in the member of the arcs across a slab.

## Main results

* `IsConstantFamily.contDiffAt_arcPosition`: the position is smooth.
* `IsConstantFamily.exists_transport`: the transport across a slab and its derivative.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType NilpotentODE

variable {n m : ℕ} {M : Mesh n} {G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

namespace Mesh

/-- The position on an arc of the member `x.1` at the level `x.2`. -/
def arcPosition (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (b : M.Arc)
    (x : ℝ × ℝ) : ℂ :=
  positionAt (G x.1) (M.arcPoint (G x.1) b x.2)

/-- The logarithmic derivative of the difference of the positions on two arcs in a direction. -/
def arcRate (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (v : ℝ × ℝ) (a b : M.Arc)
    (x : ℝ × ℝ) : ℂ :=
  (fderiv ℝ (M.arcPosition G a) x v - fderiv ℝ (M.arcPosition G b) x v) /
    (M.arcPosition G a x - M.arcPosition G b x)

/-- The rate does not depend on the order of the arcs. -/
lemma arcRate_comm (v : ℝ × ℝ) (a b : M.Arc) (x : ℝ × ℝ) :
    M.arcRate G v a b x = M.arcRate G v b a x := by
  rw [arcRate, arcRate, ← neg_sub (fderiv ℝ (M.arcPosition G b) x v),
    ← neg_sub (M.arcPosition G b x), neg_div_neg_eq]

/-- The arc reaches across the slab between two levels. -/
def Spans (M : Mesh n) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (lo hi : ℝ) (a : M.Arc) : Prop :=
  M.bottom γ a ≤ lo ∧ hi ≤ M.top γ a

open scoped Classical in
/-- The rate in the member of two arcs across a slab, zero unless both reach across it. -/
def spanRate (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (lo hi : ℝ) (a b : M.Arc)
    (x : ℝ × ℝ) : ℂ :=
  if M.Spans (G 0) lo hi a ∧ M.Spans (G 0) lo hi b then M.arcRate G (1, 0) a b x else 0

/-- The rates in the member at a level, as an operator on the words of arcs reaching across a
slab. -/
def spanForm (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℕ) (lo hi : ℝ)
    (x : ℝ × ℝ) : (M.pairMap (M.GoesUp (G 0)) m).Operator :=
  (1 / 2 : ℂ) • ∑ a, ∑ b, M.spanRate G lo hi a b x • M.pairOp (M.GoesUp (G 0)) m a b

set_option maxSynthPendingDepth 3 in
/-- Half the sum over ordered pairs of arcs is the sum over pairs. -/
lemma half_sum_smul_pairOp {up : M.Arc → Prop} {h : M.Arc → M.Arc → ℂ}
    (hh : ∀ a b, h a b = h b a) :
    (1 / 2 : ℂ) • ∑ a, ∑ b, h a b • M.pairOp up m a b =
      ∑ p : M.Pair, h p.1.1 p.1.2 • (M.pairMap up m).op p := by
  classical
  set F : M.Arc × M.Arc → (M.pairMap up m).Operator := fun x =>
    h x.1 x.2 • M.pairOp up m x.1 x.2
  have hsplit : ∀ x : M.Arc × M.Arc, F x =
      (if M.Precedes x.1 x.2 then F x else 0) +
        (if M.Precedes x.2 x.1 then F x.swap else 0) := by
    rintro ⟨a, b⟩
    rcases eq_or_ne a b with rfl | hab
    · have : ¬M.Precedes a a := fun h' => h'.not_swap h'
      simp [F, this, pairOp_self]
    · rcases M.precedes_or hab with hp | hp <;>
        simp [F, hp, hp.not_swap, hh b a, pairOp_comm b a]
  have hsum : ∑ p : M.Pair, h p.1.1 p.1.2 • (M.pairMap up m).op p =
      ∑ x : M.Arc × M.Arc, if M.Precedes x.1 x.2 then F x else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      (Finset.sum_subtype (p := fun x : M.Arc × M.Arc => M.Precedes x.1 x.2) _ (by simp) F).symm
    simp [F, pairOp, p.2]
  rw [← Fintype.sum_prod_type' fun a b => h a b • M.pairOp up m a b, hsum,
    Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib,
    ← (Equiv.prodComm M.Arc M.Arc).sum_comp
      fun x : M.Arc × M.Arc => if M.Precedes x.2 x.1 then F x.swap else 0]
  simp only [Equiv.prodComm_apply, Prod.snd_swap, Prod.fst_swap, Prod.swap_swap]
  rw [← two_smul ℂ, smul_smul]
  norm_num

end Mesh

/-- A smooth family of curves with one critical mesh and constant values at the critical points. -/
structure IsConstantFamily (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 i x.2
  mesh : ∀ u, IsCriticalMesh M (G u)
  value_eq : ∀ u q, M.value (G u) q = M.value (G 0) q

namespace IsConstantFamily

variable (h : IsConstantFamily M G)

include h

/-- The arcs keep their directions. -/
lemma goesUp_eq (u : ℝ) : M.GoesUp (G u) = M.GoesUp (G 0) :=
  funext fun b => by rw [(h.mesh u).goesUp_iff, (h.mesh 0).goesUp_iff, h.value_eq u, h.value_eq u]

/-- The lower end of an arc stays. -/
lemma bottom_eq (u : ℝ) (b : M.Arc) : M.bottom (G u) b = M.bottom (G 0) b := by
  rw [Mesh.bottom, Mesh.bottom, M.height_stop (h.mesh u).periodic,
    M.height_stop (h.mesh 0).periodic, ← h.value_eq u (M.next b)]
  exact congrArg (min · _) (h.value_eq u b)

/-- The upper end of an arc stays. -/
lemma top_eq (u : ℝ) (b : M.Arc) : M.top (G u) b = M.top (G 0) b := by
  rw [Mesh.top, Mesh.top, M.height_stop (h.mesh u).periodic,
    M.height_stop (h.mesh 0).periodic, ← h.value_eq u (M.next b)]
  exact congrArg (max · _) (h.value_eq u b)

/-- The height of the family is smooth. -/
lemma contDiff_height (i : Fin n) : ContDiff ℝ ∞ fun x : ℝ × ℝ => height (G x.1 i x.2) :=
  contDiff_euclidean.1 (h.smooth i) 2

/-- The horizontal position of the family is smooth. -/
lemma contDiff_horizontal (i : Fin n) : ContDiff ℝ ∞ fun x : ℝ × ℝ => horizontal (G x.1 i x.2) := by
  simpa [Function.comp_def] using horizontalCLM.contDiff.comp (h.smooth i)

/-- The slope of the height in the second variable. -/
lemma fderiv_height_snd (i : Fin n) (x : ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ => height (G x.1 i x.2)) x (0, 1) =
      deriv (height ∘ G x.1 i) x.2 :=
  (((h.contDiff_height i).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv.symm

/-- The parameter on an arc is smooth in the member and the level. -/
theorem contDiffAt_arcParam {b : M.Arc} {x : ℝ × ℝ}
    (hx : x.2 ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => M.arcParam (G z.1) b z.2) x := by
  refine contDiffAt_parameter (by simp) (G := fun z : ℝ × ℝ => height (G z.1 b.1 z.2)) isOpen_univ
    (l := M.start b) (r := M.stop b) (fun u _ s _ => (h.contDiff_height b.1).contDiffAt)
    (fun u _ s hs => by rw [h.fderiv_height_snd]; exact (h.mesh u).deriv_ne hs) (mem_univ _) ?_
  filter_upwards [continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx)] with z hz
  rw [← h.bottom_eq z.1, ← h.top_eq z.1] at hz
  exact ⟨(h.mesh z.1).arcParam_mem_Ioo hz,
    ((h.mesh z.1).arcParam_mem (Ioo_subset_Icc_self hz)).2⟩

/-- The position on an arc is smooth in the member and the level. -/
theorem contDiffAt_arcPosition {b : M.Arc} {x : ℝ × ℝ}
    (hx : x.2 ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b)) :
    ContDiffAt ℝ ∞ (M.arcPosition G b) x :=
  (h.contDiff_horizontal b.1).contDiffAt.comp x (contDiffAt_fst.prodMk (h.contDiffAt_arcParam hx))

/-- The derivative of the position in the level is the derivative of the branch. -/
lemma fderiv_arcPosition_snd {b : M.Arc} {x : ℝ × ℝ}
    (hx : x.2 ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b)) :
    fderiv ℝ (M.arcPosition G b) x (0, 1) = branchDeriv (G x.1) (M.arcPoint (G x.1) b x.2) := by
  have h1 := ((h.contDiffAt_arcPosition hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  have hx' : x.2 ∈ Ioo (M.bottom (G x.1) b) (M.top (G x.1) b) := by
    rwa [h.bottom_eq, h.top_eq]
  have hz : ContDiff ℝ ∞ (horizontal ∘ G x.1 b.1) :=
    (h.contDiff_horizontal b.1).comp (contDiff_const.prodMk contDiff_id)
  have h2 := (hz.differentiable (by simp) _).hasDerivAt.scomp x.2
    ((h.mesh x.1).hasDerivAt_arcParam hx')
  refine (h1.unique h2).trans ?_
  simp [branchDeriv, Mesh.arcPoint, heightSpeed, div_eq_inv_mul, Complex.real_smul]

/-- Two arcs have different positions at a common level. -/
theorem arcPosition_ne {a b : M.Arc} (hab : a ≠ b) {x : ℝ × ℝ}
    (ha : x.2 ∈ Ioo (M.bottom (G 0) a) (M.top (G 0) a))
    (hb : x.2 ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b)) :
    M.arcPosition G a x ≠ M.arcPosition G b x := by
  intro he
  rw [← h.bottom_eq x.1, ← h.top_eq x.1] at ha hb
  obtain ⟨hsa, hta⟩ := (h.mesh x.1).arcParam_mem (Ioo_subset_Icc_self ha)
  obtain ⟨hsb, htb⟩ := (h.mesh x.1).arcParam_mem (Ioo_subset_Icc_self hb)
  have hγ : G x.1 a.1 (M.arcParam (G x.1) a x.2) = G x.1 b.1 (M.arcParam (G x.1) b x.2) := by
    ext j
    fin_cases j
    · exact congrArg Complex.re he
    · exact congrArg Complex.im he
    · exact hta.trans htb.symm
  obtain ⟨hi, k, hk⟩ := (h.mesh x.1).eq_imp _ _ _ _ hγ
  have ha' := (h.mesh x.1).arcParam_mem_Ioo ha
  have hb' := (h.mesh x.1).arcParam_mem_Ioo hb
  have hk0 : k = 0 := by
    have h1 := M.zero_le_start a
    have h2 := M.stop_le_one b
    have h3 := M.zero_le_start b
    have h4 := M.stop_le_one a
    have h5 : ((k : ℤ) : ℝ) < 1 := by linarith [ha'.1, hb'.2]
    have h6 : (-1 : ℝ) < k := by linarith [ha'.2, hb'.1]
    norm_cast at h5 h6; omega
  subst hk0
  obtain ⟨i, c⟩ := a
  obtain ⟨i', d⟩ := b
  obtain rfl : i = i' := hi
  simp only [Int.cast_zero, add_zero] at hk
  rcases lt_trichotomy c d with hcd | rfl | hcd
  · exact (M.lt_of_precedes hcd ha' hb').ne hk.symm
  · exact hab rfl
  · exact (M.lt_of_precedes hcd hb' ha').ne hk

/-- A level without values on it is inside an arc of the pair iff the neighbouring ones are. -/
lemma mem_Ioo_bottom_top_iff {lo hi t : ℝ} (ht : t ∈ Ioo lo hi)
    (hv : ∀ q, M.value (G 0) q ∉ Ioo lo hi) (b : M.Arc) :
    t ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b) ↔
      M.bottom (G 0) b ≤ lo ∧ hi ≤ M.top (G 0) b := by
  have hb : M.bottom (G 0) b ∉ Ioo lo hi ∧ M.top (G 0) b ∉ Ioo lo hi := by
    rw [Mesh.bottom, Mesh.top, M.height_stop (h.mesh 0).periodic]
    exact ⟨by rcases min_choice (height (G 0 b.1 (M.start b))) (M.value (G 0) (M.next b)) with e | e
              <;> rw [e] <;> exact hv _,
      by rcases max_choice (height (G 0 b.1 (M.start b))) (M.value (G 0) (M.next b)) with e | e
         <;> rw [e] <;> exact hv _⟩
  simp only [mem_Ioo, not_and, not_lt] at hb
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨not_lt.1 fun h' => by linarith [hb.1 h', ht.2],
      not_lt.1 fun h' => by linarith [hb.2 (by linarith [ht.1]), h']⟩
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩

open scoped Classical in
set_option maxSynthPendingDepth 3 in
/-- Across a slab without values the transport of the rates of a member is differentiable in the
member, and its derivative is given by the rates in the member at the two boundary levels. -/
theorem exists_transport {lo hi p q : ℝ} (hv : ∀ v, M.value (G 0) v ∉ Ioo lo hi)
    (hp : p ∈ Ioo lo hi) (hq : q ∈ Ioo lo hi) (m : ℕ) :
    ∃ W : ℝ → (M.pairMap (M.GoesUp (G 0)) m).Operator, ∀ u ∈ Ioo (-1 : ℝ) 2,
      HasDerivAt W (M.spanForm G m lo hi (u, q) * W u - W u * M.spanForm G m lo hi (u, p)) u ∧
      ∀ Y, IsSolutionOn
          (fun t => ∑ r, M.pairRate (G u) r t • (M.pairMap (M.GoesUp (G 0)) m).op r) Y (Ioo lo hi) →
        Y q = W u * Y p := by
  set e := Fintype.equivFin M.Arc
  set P : M.Arc → Prop := M.Spans (G 0) lo hi with hP
  set T := M.arcFamily (M.GoesUp (G 0)) m
  set S : Finset (Fin (Fintype.card M.Arc)) := Finset.univ.filter fun i => P (e.symm i) with hS
  set w : Fin (Fintype.card M.Arc) → ℝ × ℝ → ℂ := fun i => M.arcPosition G (e.symm i)
  have hT : IsInfinitesimalBraidFamily T := Mesh.isInfinitesimalBraidFamily_arcFamily
  have hspan : ∀ i ∈ S, ∀ t ∈ Ioo lo hi,
      t ∈ Ioo (M.bottom (G 0) (e.symm i)) (M.top (G 0) (e.symm i)) := fun i hi t ht =>
    (h.mem_Ioo_bottom_top_iff ht hv _).2 (Finset.mem_filter.1 hi).2
  have hform : ∀ (v x : ℝ × ℝ), pullForm T S w v x = (1 / 2 : ℂ) • ∑ a, ∑ b,
      (if P a ∧ P b then M.arcRate G v a b x else 0) • M.pairOp (M.GoesUp (G 0)) m a b := by
    intro v x
    rw [pullForm, kzForm_eq_half hT, hS]
    congr 1
    rw [Finset.sum_filter, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, ← e.symm.sum_comp]
    by_cases hi : P (e.symm i)
    · simp only [hi, ite_true, true_and]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : P (e.symm j) <;> simp [hj, T, Mesh.arcFamily, w, Mesh.arcRate, e]
    · simp [hi]
  have hmem : ∀ i j, T i j ∈ (M.pairMap (M.GoesUp (G 0)) m).letters := fun i j => by
    show M.pairOp _ m _ _ ∈ _
    unfold Mesh.pairOp
    split_ifs
    exacts [BoundedWordMap.op_mem_letters _ _, BoundedWordMap.op_mem_letters _ _, zero_mem _]
  obtain ⟨W, hW⟩ := exists_slab_transport (M.pairMap (M.GoesUp (G 0)) m).letters_pow_eq_bot hT hmem
    (a := -1) (b := 2) hp hq (w := w) (S := S)
    (fun i hi x hx => ((h.contDiffAt_arcPosition (hspan i hi x.2 hx.2)).of_le
      (WithTop.coe_le_coe.2 (OrderTop.le_top _))).contDiffWithinAt)
    (fun x hx i hi j hj hij => by
      by_contra hne
      exact h.arcPosition_ne (fun e' => hne (e.symm.injective e')) (hspan i hi x.2 hx.2)
        (hspan j hj x.2 hx.2) hij)
  refine ⟨W, fun u hu => ⟨?_, fun Y hY => (hW u hu).2 Y fun t ht => ?_⟩⟩
  · have := (hW u hu).1
    rwa [hform, hform] at this
  · refine (hY t ht).congr_deriv ?_
    congr 1
    show _ = pullForm T S w (0, 1) (u, t)
    rw [hform, Mesh.half_sum_smul_pairOp (h := fun a b => if P a ∧ P b then
      M.arcRate G (0, 1) a b (u, t) else 0) (fun a b => by
        by_cases ha : P a <;> by_cases hb : P b <;> simp [ha, hb, Mesh.arcRate_comm])]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have hiff : ∀ b, (t ∈ Ioo (M.bottom (G u) b) (M.top (G u) b)) ↔ P b := fun b => by
      rw [h.bottom_eq, h.top_eq]; exact h.mem_Ioo_bottom_top_iff ht hv b
    have hlev : t ∈ M.pairLevels (G u) r ↔ P r.1.1 ∧ P r.1.2 := by
      rw [← hiff, ← hiff]
      simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff]
      tauto
    by_cases hr : P r.1.1 ∧ P r.1.2
    · rw [if_pos hr, Mesh.pairRate, indicator_of_mem (hlev.2 hr)]
      have h1 := (h.mem_Ioo_bottom_top_iff ht hv _).2 hr.1
      have h2 := (h.mem_Ioo_bottom_top_iff ht hv _).2 hr.2
      simp [chordRate, Mesh.chordOf, Mesh.arcRate, h.fderiv_arcPosition_snd (x := (u, t)) h1,
        h.fderiv_arcPosition_snd (x := (u, t)) h2, Mesh.arcPosition]
    · rw [if_neg hr, Mesh.pairRate, indicator_of_notMem (mt hlev.1 hr)]

end IsConstantFamily

end Canon.Kontsevich
