/-
The rates of monopoles on lines between two data.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Cores
import Canon.Lemmas.MonopoleFloer.Lines.EndRates
import Canon.Lemmas.MonopoleFloer.Lines.SameEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FormSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.RatesAcross
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Rates along lines

Along the monopoles on a line between two data the functional grows at most by a constant.  If it
does not fall too much, a bound for the rate at a slice of the first end gives one at the slices of
the second end.  The constants are the same for all perturbations near those of the data, up to
small hills, and for all metrics between the cylinders in a compact set.  The perturbations on the
ends may have other weights, as they do on the halves of a joined line.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.weighted`: a perturbation with a weight.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.partTerm`: the same on an end.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.HasBase`: lines whose forms are one-forms of the
  slices on the cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.SolvesUntil`: monopoles on a compact part of a line.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.IsLateWeight`: families of weights.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.solvesUntil_of_isSolution`: monopoles on the line.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_rate_le_of_family`: **the bound** for the
  rates, for a family of metrics and forms between the cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_rate_le`: the same for a family of metrics.
-/

open scoped Manifold ContDiff
open Set MonopoleFloer Filter
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The perturbation of the datum with the weight `w`.  Where it is missing, the one-form `c`
acts. -/
def SliceDatum.weighted (N : SliceDatum) (c : N.Slice → Fin 3 → ℝ) (w : ℝ) :
    MonopoleFloer.Field N.Slice → MonopoleFloer.Field N.Slice :=
  (fun _ => (c, 0)) + w • (N.perturbation - fun _ => (c, 0))

theorem SliceDatum.weighted_one (N : SliceDatum) (c : N.Slice → Fin 3 → ℝ) :
    N.weighted c 1 = N.perturbation := by
  rw [weighted, one_smul, add_sub_cancel]

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- The perturbation of the end `k` with the weight `w`, for the times on the end.  Where this is
less than the weight of `endTerm`, the one-form `c` acts. -/
def partTerm (k : κ) {c : (N k).Slice → Fin 3 → ℝ}
    (hc : IsTame (N k).isLocalFrameOn (N k).field fun _ => (c, 0)) (w : ℝ → ℝ) (v : M → PairSpace)
    (x : M) : PairSpace :=
  (W.toEnd k).term (fun t => w (ε k * t)) v x + ((W.toEnd k).toNeck.perturb hc).term
    (fun t => smoothTransition (ε k * t - 1) - w (ε k * t)) v x

/-- The usual weight. -/
theorem partTerm_smoothTransition (k : κ) {c : (N k).Slice → Fin 3 → ℝ}
    (hc : IsTame (N k).isLocalFrameOn (N k).field fun _ => (c, 0)) (v : M → PairSpace) (x : M) :
    W.partTerm k hc (fun t => smoothTransition (t - 1)) v x =
      (W.endTerm k).term (W.endTerm k).weight v x := by
  refine (congrArg ((W.endTerm k).term (W.endTerm k).weight v x + ·) ?_).trans (add_zero _)
  rw [Neck.term_eq_smul, sub_self, zero_smul]

variable {R : ℝ} (hR : 0 ≤ R) {k : κ}

/-- The slices of a pair on a later end. -/
private theorem slice_late (v : M → PairSpace) (t : ℝ) :
    ((W.late hR).toEnd k).slice v t = (W.toEnd k).slice v (t + ε k * R) :=
  (time_slice_eq_of_map (W := W) (W' := W.late hR) (fun y => W.late_map hR k (t, y)) v).2

variable {q : MonopoleFloer.Field (N k).Slice → MonopoleFloer.Field (N k).Slice}
  (hq : IsTame (N k).isLocalFrameOn (N k).field q) {β : ℝ → ℝ} (v : M → PairSpace)

/-- A perturbation on a later end. -/
private theorem late_term_map (hβ : ∀ t, ε k * t ≤ 0 → β t = 0) {t : ℝ} (ht : 0 < ε k * t)
    (y : (N k).Slice) : (((W.late hR).toEnd k).toNeck.perturb hq).term β v (W.map k (t, y)) =
      β (t - ε k * R) • (N k).pathEquiv (0, fun s => q ((W.toEnd k).slice v s)) (t, y) := by
  have h1 : (W.late hR).map k (t - ε k * R, y) = W.map k (t, y) := by
    rw [W.late_map hR, sub_add_cancel]
  rcases le_or_gt (ε k * (t - ε k * R)) 0 with h | h
  · rw [hβ _ h, zero_smul]
    refine if_neg fun hx => ?_
    have h2 := ((W.isEndSystem.mem_target_later hR k).1 hx).2
    rw [W.isEndSystem.apply_map k (t, y) ((W.mem_source_map k _).2 ht)] at h2
    have h3 : R < ε k * t := h2
    rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul] at h
    exact h.not_gt (sub_pos.2 h2)
  · refine (congrArg _ h1.symm).trans ((((W.late hR).toEnd k).toNeck.term_perturb_map hq β v
      (((W.late hR).mem_source_map k _).2 h)).trans (congrArg _ ?_))
    show toPath _ _ _ _ _ _ = toPath _ _ _ _ _ _
    have h2 := W.slice_late hR (k := k) v (t - ε k * R)
    rw [sub_add_cancel] at h2
    simp only [toPath, h2]
    rfl

/-- Perturbations on a later end do not act earlier. -/
private theorem late_term_eq_zero (hβ : ∀ t, ε k * t ≤ 1 → β t = 0) {x : M}
    (hx : x ∈ (W.map k).target → W.time x ≤ R + 1) :
    (((W.late hR).toEnd k).toNeck.perturb hq).term β v x = 0 := by
  rw [Neck.term_eq_smul]
  by_cases h : x ∈ ((W.late hR).map k).target
  · have h1 := (W.late hR).isEndSystem.apply_map k _ (((W.late hR).map k).map_target h)
    have h2 : W.time x - R = ε k * (((W.late hR).map k).symm x).1 :=
      (congrArg (W.late hR).time (((W.late hR).map k).right_inv h).symm).trans h1
    refine smul_eq_zero_of_left (hβ _ (h2.symm.trans_le ?_)) _
    exact sub_le_iff_le_add'.2 (hx ((W.isEndSystem.mem_target_later hR k).1 h).1)
  · exact smul_eq_zero_of_right _ (if_neg h)

variable {c : (N k).Slice → Fin 3 → ℝ}
  (hc : IsTame (N k).isLocalFrameOn (N k).field fun _ => (c, 0)) {w : ℝ → ℝ}
  (hw : ∀ t ≤ 1, w t = 0)
include hw

private theorem partTerm_eq_zero {x : M} (hx : x ∈ (W.map k).target → W.time x ≤ R + 1) :
    (W.late hR).partTerm k hc w v x = 0 := by
  refine (congrArg₂ (· + ·) (W.late_term_eq_zero hR (N k).isTame v (fun t ht => hw _ ht) hx)
    (W.late_term_eq_zero hR hc v (fun t ht => ?_) hx)).trans (add_zero 0)
  rw [hw _ ht, smoothTransition.zero_of_nonpos (sub_nonpos.2 ht), sub_zero]

/-- The sum of the perturbation and the one-form on a later end. -/
private theorem add_partTerm_map {t : ℝ} (ht : 0 < ε k * t) (y : (N k).Slice) {ζ : PairSpace}
    (hζ : ζ = (1 - smoothTransition (ε k * t - R - 1)) •
      (N k).pathEquiv (0, fun _ => (c, 0)) (t, y)) :
    ζ + (W.late hR).partTerm k hc w v (W.map k (t, y)) = (N k).pathEquiv
      (0, fun s => (N k).weighted c (w (ε k * s - R)) ((W.toEnd k).slice v s)) (t, y) := by
  have h0 (t) (ht : ε k * t ≤ 0) : w (ε k * t) = 0 := hw _ (ht.trans zero_le_one)
  have h1 : ε k * (t - ε k * R) = ε k * t - R := by
    rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
  have h2 := W.late_term_map hR (N k).isTame v h0 ht y
  have h3 := W.late_term_map hR hc v (β := fun t => smoothTransition (ε k * t - 1) - w (ε k * t))
    (fun t ht => by rw [h0 t ht, smoothTransition.zero_of_nonpos
        (sub_nonpos.2 (ht.trans zero_le_one)), sub_zero]) ht y
  rw [h1] at h2 h3
  set F := (N k).pathLinear.toLinearMap ∘ₗ LinearMap.inr ℝ (ℝ → (N k).Slice → ℝ) _
  have h4 : (N k).pathEquiv
      (0, fun s => (N k).weighted c (w (ε k * s - R)) ((W.toEnd k).slice v s)) (t, y) =
        F ((fun _ => (c, 0)) + w (ε k * t - R) • ((fun s => (N k).perturbation
          ((W.toEnd k).slice v s)) - fun _ => (c, 0))) (t, y) := (N k).pathEquiv_congr rfl rfl
  refine (congrArg₂ (· + ·) hζ (congrArg₂ (· + ·) h2 h3)).trans (Eq.trans ?_ h4.symm)
  rw [map_add, map_smul, map_sub]
  show (_ : ℝ) • F (fun _ => (c, 0)) (t, y) + ((_ : ℝ) • F (fun _ => (N k).perturbation _) (t, y) +
    (_ : ℝ) • F (fun _ => (c, 0)) (t, y)) = F _ (t, y) + (_ : ℝ) • (F _ (t, y) - F _ (t, y))
  module

end SpincBundle.Ends

namespace SliceDatum.Line

open SpincBundle.Ends (toEnd partTerm)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f') {c : D.Slice → Fin 3 → ℝ}
  {c' : D'.Slice → Fin 3 → ℝ}

variable (c c') in
/-- On the cylinders the form of the line `V` is the one-form `c` or `c'`, until the perturbations
of the ends act. -/
structure HasBase : Prop where
  base_inl {t : ℝ} (ht : t < 0) (y : D.Slice) : V.base (V.cylinders.map (.inl ()) (t, y)) =
    (1 - smoothTransition (-t - 21)) • D.pathEquiv (0, fun _ => (c, 0)) (t, y)
  base_inr {t : ℝ} (ht : 0 < t) (y : D'.Slice) : V.base (V.cylinders.map (.inr ()) (t, y)) =
    (1 - smoothTransition (t - 21)) • D'.pathEquiv (0, fun _ => (c', 0)) (t, y)

variable (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0))
  (hc' : IsTame D'.isLocalFrameOn D'.field fun _ => (c', 0))

/-- Up to the time `b + 5` on the first and `b' + 5` on the second end the pair `v` solves the
equations of the line `V` with the metric `G` and the form `η`, where the perturbations of the ends
have the weights `w` and `w'`. -/
def SolvesUntil (G : V.frame.Stretch) (w w' : ℝ → ℝ) (b b' : ℝ) (η v : ℝ × Y → PairSpace) : Prop :=
  ∀ x, (x ∈ (V.ends.map (.inl ())).target → V.ends.time x ≤ b + 5) →
    (x ∈ (V.ends.map (.inr ())).target → V.ends.time x ≤ b' + 5) →
    V.bundle.theory.equation G v x + (V.base x + (partTerm V.ends (.inl ()) hc w v x +
      partTerm V.ends (.inr ()) hc' w' v x)) + η x = 0

variable {V hc hc'} in
theorem SolvesUntil.mono {G : V.frame.Stretch} {w w' : ℝ → ℝ} {a a' b b' : ℝ}
    {η v : ℝ × Y → PairSpace} (h : V.SolvesUntil hc hc' G w w' b b' η v) (hb : a ≤ b)
    (hb' : a' ≤ b') : V.SolvesUntil hc hc' G w w' a a' η v := fun x hx hx' =>
  h x (fun h => (hx h).trans (by gcongr)) fun h => (hx' h).trans (by gcongr)

variable {V hc hc'} in
/-- Monopoles on the line, perturbed by a form. -/
theorem solvesUntil_of_isSolution {G : V.frame.Stretch} {η v : ℝ × Y → PairSpace}
    (h : (V.bundle.problem ((V.equation G).add fun _ => η)).IsSolution ((), v)) (b b' : ℝ) :
    V.SolvesUntil hc hc' G (fun t => smoothTransition (t - 1)) (fun t => smoothTransition (t - 1))
      b b' η v := by
  intro x _ _
  have h1 : V.bundle.theory.equation G v x + ((∑ k, (V.ends.endTerm k).term
    (V.ends.endTerm k).weight v x) + V.base x + η x) = 0 := by
    rw [← Finset.sum_apply]
    exact congrFun h.equation_eq_zero x
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h1
  have h2 := V.ends.partTerm_smoothTransition (.inl ()) hc v x
  have h3 := V.ends.partTerm_smoothTransition (.inr ()) hc' v x
  refine Eq.trans (congrArg (fun z => V.bundle.theory.equation G v x + (V.base x + z) + η x)
    (congrArg₂ (· + ·) h2 h3)) (Eq.trans ?_ h1)
  abel

variable {V} in
theorem hasBase_zero (h : V.base = 0) : V.HasBase 0 0 := by
  constructor <;> intro t ht y <;> rw [h] <;> refine (smul_eq_zero_of_right _ ?_).symm
  · exact congrFun (map_zero D.pathLinear) (t, y)
  · exact congrFun (map_zero D'.pathLinear) (t, y)

variable {V} in
/-- A point of one cylinder is not on the other one. -/
private theorem time_map {k : Unit ⊕ Unit} {t : ℝ} (ht : 0 < (toEnd V.cylinders k).sign * t)
    (y : (toEnd V.cylinders k).datum.Slice) :
    V.cylinders.time (V.cylinders.map k (t, y)) = (toEnd V.cylinders k).sign * t ∧
      ∀ l ≠ k, V.cylinders.map k (t, y) ∉ (V.cylinders.map l).target := by
  have hs : (t, y) ∈ (V.cylinders.map k).source := (V.cylinders.mem_source_map k _).2 ht
  exact ⟨V.cylinders.isEndSystem.apply_map k _ hs, fun l hl h => disjoint_left.1
    (V.cylinders.isEndSystem.disjoint hl) h ((V.cylinders.map k).map_source hs)⟩

namespace SolvesUntil

variable {V hc hc'} {G : V.frame.Stretch} {w w' : ℝ → ℝ} {b b' : ℝ} {η v : ℝ × Y → PairSpace}
  (h : V.SolvesUntil hc hc' G w w' b b' η v) (hw : ∀ t ≤ 1, w t = 0) (hw' : ∀ t ≤ 1, w' t = 0)
  (hb : 1 ≤ b) (hb' : 1 ≤ b')
include h hw hw' hb hb'

/-- Near the part between the cylinders there are no perturbations. -/
private theorem equation_eq {x : ℝ × Y} (hx : V.cylinders.time x ≤ 21) :
    V.bundle.theory.equation G v x + V.base x + η x = 0 := by
  have h0 : V.ends.time x = V.cylinders.time x - 20 := rfl
  have h1 := h x (fun _ => by linarith) fun _ => by linarith
  have h2 (_ : x ∈ (V.cylinders.map (.inl ())).target) : V.cylinders.time x ≤ 20 + 1 := by linarith
  have h3 (_ : x ∈ (V.cylinders.map (.inr ())).target) : V.cylinders.time x ≤ 20 + 1 := by linarith
  have h4 : partTerm V.ends (.inl ()) hc w v x = 0 :=
    V.cylinders.partTerm_eq_zero (k := .inl ()) (by norm_num) v hc hw h2
  have h5 : partTerm V.ends (.inr ()) hc' w' v x = 0 :=
    V.cylinders.partTerm_eq_zero (k := .inr ()) (by norm_num) v hc' hw' h3
  rwa [h4, h5, add_zero, add_zero] at h1

variable [CompactSpace Y] [T2Space Y] (hv : V.bundle.pairs.IsSmooth v)
  (hG : ∀ x ∉ V.core, G.toFun x = 1) (hη : tsupport η ⊆ V.core) (hV : V.HasBase c c')
include hv hG hη hV
omit hb hb'

/-- The equations on the first cylinder. -/
private theorem solvesOn_inl : (toEnd V.cylinders (.inl ())).SolvesOn
    (fun t => D.weighted c (w (-1 * t - 20))) {t | -1 * t ∈ Icc 1 (b + 25)} v := by
  intro t ht y
  have h0 : 0 < -1 * t := zero_lt_one.trans_le ht.1
  obtain ⟨h1, h2⟩ := time_map (V := V) (k := .inl ()) h0 y
  have h3 := V.time_pos_iff.1 (h0.trans_eq h1.symm)
  have h4 := h _ (fun _ => ?_) fun hx => absurd
    ((V.cylinders.isEndSystem.mem_target_later (by norm_num) (.inr ())).1 hx).1 (h2 _ nofun)
  · rw [V.bundle.theory_equation_eq hv ((V.isCompact_core.isClosed.isOpen_compl.eventually_mem
      h3).mono hG), image_eq_zero_of_notMem_tsupport fun hc => h3 (hη hc), add_zero,
      show partTerm V.ends (.inr ()) hc' w' v (V.cylinders.map (.inl ()) (t, y)) = 0 from
        V.cylinders.partTerm_eq_zero (k := .inr ()) (by norm_num) v hc' hw'
          fun hx => absurd hx (h2 _ nofun),
      add_zero] at h4
    refine Eq.trans (congrArg (V.bundle.equation v _ + ·) (Eq.symm ?_)) h4
    refine V.cylinders.add_partTerm_map (k := .inl ()) (by norm_num) v hc hw h0 y
      ((hV.base_inl (by linarith) y).trans ?_)
    exact congrArg (fun s => (1 - smoothTransition s) • D.pathEquiv (0, fun _ => (c, 0)) (t, y))
      (show -t - 21 = -1 * t - 20 - 1 by ring)
  · show V.cylinders.time _ - 20 ≤ _
    rw [h1]
    show -1 * t - 20 ≤ _
    linarith [ht.2]

/-- The equations on the second cylinder. -/
private theorem solvesOn_inr : (toEnd V.cylinders (.inr ())).SolvesOn
    (fun t => D'.weighted c' (w' (1 * t - 20))) {t | 1 * t ∈ Icc 1 (b' + 25)} v := by
  intro t ht y
  have h0 : 0 < 1 * t := zero_lt_one.trans_le ht.1
  obtain ⟨h1, h2⟩ := time_map (V := V) (k := .inr ()) h0 y
  have h3 := V.time_pos_iff.1 (h0.trans_eq h1.symm)
  have h4 := h _ (fun hx => absurd
    ((V.cylinders.isEndSystem.mem_target_later (by norm_num) (.inl ())).1 hx).1 (h2 _ nofun))
    fun _ => ?_
  · rw [V.bundle.theory_equation_eq hv ((V.isCompact_core.isClosed.isOpen_compl.eventually_mem
      h3).mono hG), image_eq_zero_of_notMem_tsupport fun hc => h3 (hη hc), add_zero,
      show partTerm V.ends (.inl ()) hc w v (V.cylinders.map (.inr ()) (t, y)) = 0 from
        V.cylinders.partTerm_eq_zero (k := .inl ()) (by norm_num) v hc hw
          fun hx => absurd hx (h2 _ nofun),
      zero_add] at h4
    refine Eq.trans (congrArg (V.bundle.equation v _ + ·) (Eq.symm ?_)) h4
    refine V.cylinders.add_partTerm_map (k := .inr ()) (by norm_num) v hc' hw' h0 y
      ((hV.base_inr (by linarith) y).trans ?_)
    exact congrArg (fun s => (1 - smoothTransition s) • D'.pathEquiv (0, fun _ => (c', 0)) (t, y))
      (show t - 21 = 1 * t - 20 - 1 by ring)
  · show V.cylinders.time _ - 20 ≤ _
    rw [h1]
    show 1 * t - 20 ≤ _
    linarith [ht.2]

end SolvesUntil

/-- Perturbations near a given one up to hills, minus another one. -/
private theorem tendsto_sub_nearHills (D : SliceDatum)
    (q r : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) :
    Tendsto (fun p => p - r) (nearHills D.isLocalFrameOn D.field q)
      (nearHills D.isLocalFrameOn D.field (q - r)) := fun _ hs =>
  eventually_nearHills_iff.2 fun Q k ε δ q' h =>
    (TendsToPerturbation.tendsto_nearHills (Q := Q) (k := k) (ε := ε) (δ := δ)
      (q' := fun n => q' n - r) ⟨h.contDiff, h.eq_zero, h.tendsto_parameter, h.pos,
        h.tendsto_radius, fun n => by rw [h.eq_add]; abel⟩).eventually hs

/-- The weights `w (l, t)` vanish until the time one and are constant from the time `T` on, for the
parameters `l` in `Z`. -/
structure IsLateWeight {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (Z : Set Λ) (T : ℝ)
    (w : Λ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ w
  mem_Icc (z : Λ × ℝ) : w z ∈ Icc 0 1
  eq_zero {l : Λ} {t : ℝ} : l ∈ Z → t ≤ 1 → w (l, t) = 0
  eq {l : Λ} {t : ℝ} : l ∈ Z → T ≤ t → w (l, t) = w (l, T)

theorem IsLateWeight.mono {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ} {T T' : ℝ}
    {w : Λ × ℝ → ℝ} (h : IsLateWeight Z T w) (hT : T ≤ T') : IsLateWeight Z T' w :=
  ⟨h.contDiff, h.mem_Icc, h.eq_zero, fun hl ht => (h.eq hl (hT.trans ht)).trans (h.eq hl hT).symm⟩

/-- The weights of the perturbations on the ends. -/
theorem isLateWeight_smoothTransition {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (Z : Set Λ) : IsLateWeight Z 2 fun z => smoothTransition (z.2 - 1) where
  contDiff := smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)
  mem_Icc _ := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  eq_zero _ ht := smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)
  eq _ ht := by
    rw [smoothTransition.one_of_one_le (le_sub_iff_add_le.2 (le_trans (by norm_num) ht)),
        smoothTransition.one_of_one_le (by norm_num)]

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Rates along a line.**  The functional grows at most by `C`.  If it falls at most by `E`, a
bound `L` for the rate at a slice of the first end gives the bound `L'` at the slices of the second
one, for all perturbations near those of `D` and `D'`, up to small hills.  Between the cylinders the
metrics and the forms of the family `Q` act. -/
theorem exists_rate_le_of_family (hV : V.HasBase c c')
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ} (hZ : IsCompact Z) {Q : V.bundle.Family Λ}
    (hQ : ∀ l, ∀ x ∉ V.core, (Q.metric l).toFun x = 1 ∧ Q.form l x = 0) {T : ℝ} {w w' : Λ × ℝ → ℝ}
    (hw : IsLateWeight Z T w) (hw' : IsLateWeight Z T w') (a : ℝ) :
    ∃ C, ∀ E L, ∃ L' B, V.bundle.IsFormRange V.core B ∧
      ∀ᶠ q in nearHills D.isLocalFrameOn D.field D.perturbation ×ˢ
          nearHills D'.isLocalFrameOn D'.field D'.perturbation,
        ∀ (p : D.Change) (p' : D'.Change), (p.perturbation, p'.perturbation) = q →
        let W := V.change p p'
        let e := toEnd W.ends (.inl ())
        let e' := toEnd W.ends (.inr ())
        ∀ η ∈ B, ∀ l ∈ Z, ∀ b b', 1 ≤ b → 1 ≤ b' → (w (l, T) = 1 ∨ b ≤ a) →
          (w' (l, T) = 1 ∨ b' ≤ a) → ∀ v, V.bundle.pairs.IsSmooth v →
          W.SolvesUntil hc hc' (Q.metric l) (fun t => w (l, t)) (fun t => w' (l, t)) b b'
            (Q.form l + (2 : ℝ) • η) v →
          let f t := perturbedValue D.isLocalFrameOn D.field (p.datum.weighted c (w (l, t)))
            (e.slice v (-t))
          let f' t := perturbedValue D'.isLocalFrameOn D'.field (p'.datum.weighted c' (w' (l, t)))
            (e'.slice v t)
          f' b' ≤ f b + C ∧
            (f (b + 4) ≤ f' (b' + 4) + E → e.HasRate v b L → e'.HasRate v b' L') := by
  have : ConnectedSpace Y := f.surjective.connectedSpace f.continuous
  set Φ := toEnd V.cylinders
  have hΦ : IsEndSystem V.cylinders.time fun k => (Φ k).toMetricEnd := V.cylinders.isEndSystem
  let κ : ∀ k, (Φ k).datum.Slice → Fin 3 → ℝ := Sum.rec (fun _ => c) fun _ => c'
  have hκ (k) : IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field fun _ => (κ k, 0) :=
    Sum.rec (fun _ => hc) (fun _ => hc') k
  have hq (k) : IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field
      ((Φ k).datum.perturbation - fun _ => (κ k, 0)) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    exact isTame_add (Φ k).datum.contMDiff_field (Φ k).datum.field_ne_zero (Φ k).datum.isTame
      ((hκ k).smul (-1))
  let P := Q.addForm (b := fun _ => 1) contDiff_const V.isForm_base
  have hP (l) (_ : l ∈ Z) (x) (hx : 1 ≤ V.cylinders.time x) : (P.metric l).toFun x = 1 :=
    (hQ l x (V.time_pos_iff.1 (zero_lt_one.trans_le hx))).1
  let u : Unit ⊕ Unit → Λ × ℝ → ℝ := Sum.elim (fun _ => w) fun _ => w'
  have hu (k) : IsLateWeight Z T (u k) := Sum.rec (fun _ => hw) (fun _ => hw') k
  let β (k : Unit ⊕ Unit) (z : Λ × ℝ) : ℝ := u k (z.1, z.2 - 20)
  have hβ (k) : ContDiff ℝ ∞ (β k) :=
    (hu k).contDiff.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have hβ0 (k) (l) (hl : l ∈ Z) (t) (ht : t ≤ 21) : β k (l, t) = 0 :=
    (hu k).eq_zero hl (sub_le_iff_le_add.2 (ht.trans (by norm_num)))
  have hβ1 (k) (l) (t) : β k (l, t + 20) = u k (l, t) :=
    congrArg (fun t => u k (l, t)) (add_sub_cancel_right t 20)
  have hβ2 (k) (l) (hl : l ∈ Z) (t) (ht : t ≥ T + 20) : β k (l, t) = β k (l, T + 20) :=
    ((hu k).eq hl (le_sub_iff_add_le.2 ht)).trans (hβ1 k l T).symm
  obtain ⟨C, hC⟩ := SpincBundle.exists_energy_le_of_weights hΦ hκ hq P hZ one_pos (R := 18)
    (by norm_num) hP hβ (fun k z => (hu k).mem_Icc _)
    (fun k l hl t ht => hβ0 k l hl t (ht.trans (by norm_num))) hβ2
  obtain ⟨A₀, hC⟩ := hC 0
  refine ⟨C, fun E L => ?_⟩
  obtain ⟨L', A, hA, hA', hA1, hL⟩ := SpincBundle.exists_rate_le hΦ ⟨rfl, rfl⟩ hκ hq
    (fun k x hx => by
      rw [add_sub_cancel] at hx ⊢
      rcases k with k | k
      exacts [ha.1 x hx, ha'.1 x hx]) P hZ one_pos hP hβ (fun k z => (hu k).mem_Icc _)
    (fun k l hl t ht => hβ0 k l hl t (ht.trans (by norm_num))) hβ2 (a + 20) E L
  have hs (a : ℝ) {η : ℝ × Y → PairSpace} (h : tsupport η ⊆ V.core) : tsupport (a • η) ⊆ V.core :=
    (tsupport_smul_subset_right (fun _ => a) η).trans h
  refine ⟨L', {η | V.bundle.IsForm η ∧ tsupport η ⊆ V.core ∧ (2 : ℝ) • η ∈ A}, ⟨?_, And.left,
    fun h => h.2.1, fun {η} h1 h2 => ?_⟩, ?_⟩
  · intro η hη ζ hζ x y hx hy hxy
    refine ⟨(hη.1.const_smul x).add (hζ.1.const_smul y), (tsupport_add _ _).trans
      (union_subset (hs x hη.2.1) (hs y hζ.2.1)), ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact hA hη.2.2 hζ.2.2 hx hy hxy
  · filter_upwards [hA' _ (h1.const_smul 2)] with x hx
    exact ⟨h1.const_smul x, hs x h2, smul_comm x (2 : ℝ) η ▸ hx⟩
  let q' (q : (MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) ×
      (MonopoleFloer.Field D'.Slice → MonopoleFloer.Field D'.Slice)) :
      ∀ k, MonopoleFloer.Field (Φ k).datum.Slice → MonopoleFloer.Field (Φ k).datum.Slice
    | .inl _ => q.1 - fun _ : MonopoleFloer.Field D.Slice => (c, 0)
    | .inr _ => q.2 - fun _ : MonopoleFloer.Field D'.Slice => (c', 0)
  have hT : Tendsto q' (nearHills D.isLocalFrameOn D.field D.perturbation ×ˢ
      nearHills D'.isLocalFrameOn D'.field D'.perturbation) (Filter.pi fun k =>
        nearHills (Φ k).datum.isLocalFrameOn (Φ k).datum.field
          ((Φ k).datum.perturbation - fun _ => (κ k, 0))) :=
    tendsto_pi.2 (by
      rintro (_ | _)
      exacts [(tendsto_sub_nearHills D _ _).comp tendsto_fst,
        (tendsto_sub_nearHills D' _ _).comp tendsto_snd])
  filter_upwards [hT.eventually hC, hT.eventually hL]
  rintro _ h2 h3 p p' rfl W e e' η hη l hl b b' hb hb' hbT hbT' v hv hW g g'
  have hw0 (t) (ht : t ≤ 1) : w (l, t) = 0 := hw.eq_zero hl ht
  have hw0' (t) (ht : t ≤ 1) : w' (l, t) = 0 := hw'.eq_zero hl ht
  let a' : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => b + 20) fun _ => b' + 20
  have h4 (x) (hx : V.cylinders.time x ≤ 21) : V.bundle.theory.equation (P.metric l) v x +
      P.form l x + ((2 : ℝ) • η) x = 0 := by
    refine Eq.trans ?_ (hW.equation_eq hw0 hw0' hb hb' hx)
    show V.bundle.theory.equation (Q.metric l) v x + (Q.form l x + (1 : ℝ) • V.base x) + _ =
      V.bundle.theory.equation (Q.metric l) v x + V.base x + (Q.form l x + _)
    rw [one_smul]
    abel
  have hl1 (x) (hx : x ∉ V.core) := (hQ l x hx).1
  have hη' : tsupport (Q.form l + (2 : ℝ) • η) ⊆ V.core := (tsupport_add _ _).trans (union_subset
    (closure_minimal (fun x hx => by_contra fun h => hx (hQ l x h).2) V.isCompact_core.isClosed)
      (hs 2 hη.2.1))
  have h5 (k) : (Φ k).SolvesOn (fun t => (fun _ => (κ k, 0)) +
      β k (l, (Φ k).sign * t) • q' (p.perturbation, p'.perturbation) k)
        {t | (Φ k).sign * t ∈ Icc 1 (a' k + 5)} v := by
    rcases k with k | k
    · exact (hW.solvesOn_inl hw0 hw0' hv hl1 hη' ⟨hV.base_inl, hV.base_inr⟩).mono
        fun t (ht : -1 * t ∈ Icc 1 (b + 20 + 5)) => ⟨ht.1, by linarith [ht.2]⟩
    · exact (hW.solvesOn_inr hw0 hw0' hv hl1 hη' ⟨hV.base_inl, hV.base_inr⟩).mono
        fun t (ht : 1 * t ∈ Icc 1 (b' + 20 + 5)) => ⟨ht.1, by linarith [ht.2]⟩
  have h6 (t : ℝ) : perturbedValue (Φ (.inl ())).datum.isLocalFrameOn (Φ (.inl ())).datum.field
      ((fun _ => (κ (.inl ()), 0)) + β (.inl ()) (l, t + 20) •
        q' (p.perturbation, p'.perturbation) (.inl ()))
          ((Φ (.inl ())).slice v ((Φ (.inl ())).sign * (t + 20))) = g t := by
    rw [hβ1]
    refine congrArg (perturbedValue D.isLocalFrameOn D.field (p.datum.weighted c (w (l, t))))
      (Eq.trans ?_ (W.cylinders.slice_late (k := .inl ()) (by norm_num) v (-t)).symm)
    exact congrArg ((Φ (.inl ())).slice v) (show -1 * (t + 20) = -t + -1 * 20 by ring)
  have h7 (t : ℝ) : perturbedValue (Φ (.inr ())).datum.isLocalFrameOn (Φ (.inr ())).datum.field
      ((fun _ => (κ (.inr ()), 0)) + β (.inr ()) (l, t + 20) •
        q' (p.perturbation, p'.perturbation) (.inr ()))
          ((Φ (.inr ())).slice v ((Φ (.inr ())).sign * (t + 20))) = g' t := by
    rw [hβ1]
    refine congrArg (perturbedValue D'.isLocalFrameOn D'.field (p'.datum.weighted c' (w' (l, t))))
      (Eq.trans ?_ (W.cylinders.slice_late (k := .inr ()) (by norm_num) v t).symm)
    exact congrArg ((Φ (.inr ())).slice v) (show 1 * (t + 20) = t + 1 * 20 by ring)
  constructor
  · have h8 := (h2 l hl _ v (hA1 _ hη.2.2) hv (fun x hx => h4 x (by linarith)) a' (by
      rintro (_ | _) <;> norm_num [a', hb, hb'] <;> linarith) fun k => (h5 k).mono
        fun t ht => ⟨ht.1, le_add_of_le_of_nonneg ht.2 (by norm_num)⟩).1
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h8
    have h9 : -1 * g b + 1 * g' b' ≤ C := by
      rw [← h6, ← h7]
      exact h8
    linarith
  · intro hE hr
    have h8 := h3 _ hη.2.2 l hl v hv (fun x hx => h4 x (by linarith)) a' (by
      rintro (_ | _)
      · exact ⟨by linarith [show a' (.inl ()) = b + 20 from rfl],
          hbT.imp ((hβ1 _ _ _).trans ·) fun h => add_le_add_left h 20⟩
      · exact ⟨by linarith [show a' (.inr ()) = b' + 20 from rfl],
          hbT'.imp ((hβ1 _ _ _).trans ·) fun h => add_le_add_left h 20⟩) h5
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h8
    have h9 : -E ≤ -1 * g (b + 4) + 1 * g' (b' + 4) := by linarith
    rw [← h6, ← h7, add_right_comm b, add_right_comm b'] at h9
    have h10 : (Φ (.inl ())).slice v (-1 * (b + 20)) = e.slice v (-1 * b) :=
      (congrArg ((Φ (.inl ())).slice v) (show -1 * (b + 20) = -1 * b + -1 * 20 from mul_add _ _
          _)).trans
        (W.cylinders.slice_late (k := .inl ()) (by norm_num) v (-1 * b)).symm
    have h11 : (Φ (.inl ())).slice v (-(b + 20)) = e.slice v (-1 * b) :=
      (congrArg ((Φ (.inl ())).slice v) (neg_one_mul (b + 20)).symm).trans h10
    have h12 : (Φ (.inr ())).slice v (1 * (b' + 20)) = e'.slice v (1 * b') :=
      (congrArg ((Φ (.inr ())).slice v) (show 1 * (b' + 20) = 1 * b' + 1 * 20 from mul_add _ _
          _)).trans
        (W.cylinders.slice_late (k := .inr ()) (by norm_num) v (1 * b')).symm
    have h13 : (Φ (.inr ())).slice v (b' + 20) = e'.slice v (1 * b') :=
      (congrArg ((Φ (.inr ())).slice v) (one_mul (b' + 20)).symm).trans h12
    have h14 := h8 h9 ⟨(congrArg Prod.snd h11).trans_ne hr.1,
      (congrArg (fun x => rate D.isLocalFrameOn D.field 0 (blowUp D.frame x)) h10).trans_le hr.2⟩
    exact ⟨(congrArg Prod.snd h13).symm.trans_ne h14.1,
      (congrArg (fun x => rate D'.isLocalFrameOn D'.field 0 (blowUp D'.frame x)) h12).symm.trans_le
        h14.2⟩

/-- Rates along a line for a family of metrics. -/
theorem exists_rate_le (hV : V.HasBase c c')
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ} (hZ : IsCompact Z)
    {G : Λ → V.frame.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (hG1 : ∀ l, ∀ x ∉ V.core, (G l).toFun x = 1) {T : ℝ} {w w' : Λ × ℝ → ℝ}
    (hw : IsLateWeight Z T w) (hw' : IsLateWeight Z T w') (a : ℝ) :
    ∃ C, ∀ E L, ∃ L' B, V.bundle.IsFormRange V.core B ∧
      ∀ᶠ q in nearHills D.isLocalFrameOn D.field D.perturbation ×ˢ
          nearHills D'.isLocalFrameOn D'.field D'.perturbation,
        ∀ (p : D.Change) (p' : D'.Change), (p.perturbation, p'.perturbation) = q →
        let W := V.change p p'
        let e := toEnd W.ends (.inl ())
        let e' := toEnd W.ends (.inr ())
        ∀ η ∈ B, ∀ l ∈ Z, ∀ b b', 1 ≤ b → 1 ≤ b' → (w (l, T) = 1 ∨ b ≤ a) →
          (w' (l, T) = 1 ∨ b' ≤ a) → ∀ v, V.bundle.pairs.IsSmooth v →
          W.SolvesUntil hc hc' (G l) (fun t => w (l, t)) (fun t => w' (l, t)) b b'
            ((2 : ℝ) • η) v →
          let f t := perturbedValue D.isLocalFrameOn D.field (p.datum.weighted c (w (l, t)))
            (e.slice v (-t))
          let f' t := perturbedValue D'.isLocalFrameOn D'.field (p'.datum.weighted c' (w' (l, t)))
            (e'.slice v t)
          f' b' ≤ f b + C ∧
            (f (b + 4) ≤ f' (b' + 4) + E → e.HasRate v b L → e'.HasRate v b' L') := by
  let Q := V.ends.family hG V.isCompact_core hG1 V.disjoint_core_endTerm (J := Empty)
    (R := Empty.elim) (fun j => j.elim) (fun j => j.elim) (b := Empty.elim) fun j => j.elim
  have h1 (l : Λ) (η : ℝ × Y → PairSpace) : Q.form l + (2 : ℝ) • η = (2 : ℝ) • η := zero_add _
  have h2 := V.exists_rate_le_of_family hc hc' hV ha ha' hZ (Q := Q)
    (fun l x hx => ⟨hG1 l x hx, rfl⟩) hw hw' a
  simp only [h1] at h2
  exact h2

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
