/-
Tangles without maxima and minima.
-/
import Canon.Tangle.Elementary
import Canon.Tangle.Isotopy
import Canon.Tangle.Morse
import Canon.Lemmas.Analysis.MorseFamily
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.MorsePieces.Levels
import Canon.Lemmas.Tangle.Product
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rising tangles

A tangle is rising when the height has no critical point inside the box, so that each strand runs up
or down from one face to the other and there is no circle.

## Main results

* `TangleB.IsSmoothFamily.isRising`: a deformation through Morse tangles keeps a rising tangle
  rising.
* `TangleB.IsProduct.isRising`, `TangleB.IsTensor.isRising`: the factors of a rising tangle are
  rising.
* `TangleB.IsRising.arcHeight_ne`: a strand with both ends on one face is not rising.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The height of a tangle has no critical point inside the box: all strands run up or down from
one face to the other. -/
def IsRising (T : TangleB a c) : Prop :=
  ∀ q ∈ T.orientedCarrier, q.1.2.2 ∈ Ioo 0 T.height → q.2.2.2 ≠ 0

/-- The derivative of the height along a curve is the height of its velocity. -/
theorem deriv_snd_snd {f : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun s => (f s).2.2) t = (deriv f t).2.2 :=
  (hasFDerivAt_iff_hasDerivAt.1 hf.hasDerivAt.hasFDerivAt.snd.snd).deriv.trans (by simp)

theorem isRising_iff (T : TangleB a c) : T.IsRising ↔
    (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, deriv (T.arcHeight i) t ≠ 0) ∧ IsEmpty (Fin c) := by
  have ha : ∀ i t, deriv (T.arcHeight i) t = (deriv (T.arc i) t).2.2 := fun i t =>
    deriv_snd_snd ((T.arc_contDiff i).differentiable (by simp) t)
  have hc : ∀ j t, deriv (T.circleHeight j) t = (deriv (T.circle j) t).2.2 := fun j t =>
    deriv_snd_snd ((T.circle_contDiff j).differentiable (by simp) t)
  constructor
  · refine fun h => ⟨fun i t ht e => ?_, ⟨fun j => ?_⟩⟩
    · refine h _ (T.mem_orientedCarrier_arc i (Ioo_subset_Icc_self ht) one_pos)
        (T.arcHeight_mem_Ioo i ht) ?_
      rw [one_smul, ← ha, e]
    · obtain ⟨t, -, e⟩ := exists_deriv_eq_zero (zero_lt_one' ℝ)
        (contDiff_circleHeight T j).continuous.continuousOn
        (by simpa using (circleHeight_periodic T j 0).symm)
      refine h _ (T.mem_orientedCarrier_circle j t one_pos)
        ⟨(T.circle_mem_openBox j t).2.2.2.2.1, (T.circle_mem_openBox j t).2.2.2.2.2⟩ ?_
      rw [one_smul, ← hc, e]
  · rintro ⟨h, hc⟩ q (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, -⟩) hq
    · rw [Prod.smul_snd, Prod.smul_snd, ← ha, smul_eq_mul]
      exact mul_ne_zero hk.ne' (h i t (mem_Ioo_of_arcHeight_mem_Ioo T i ht hq))
    · exact hc.elim j

/-- A change of parametrisation keeps a rising tangle rising. -/
theorem IsReparam.isRising_iff {T T' : TangleB a c} (h : T.IsReparam T') :
    T.IsRising ↔ T'.IsRising := by
  have hh : T.height = T'.height := by
    obtain ⟨_, _, _, _, h⟩ := h
    exact h.2.1
  rw [IsRising, IsRising, h.orientedCarrier_eq, hh]

/-- So does a rescaling of the box. -/
theorem IsRescaling.isRising_iff {T T' : TangleB a c} (h : T.IsRescaling T') :
    T.IsRising ↔ T'.IsRising := by
  obtain ⟨f, g, -, hg, -, -, -, -, ha, -⟩ := h
  rw [TangleB.isRising_iff, TangleB.isRising_iff]
  refine and_congr_left fun _ => forall_congr' fun i => forall₂_congr fun t _ => ?_
  have e : T'.arcHeight i = g ∘ T.arcHeight i := funext fun t => by
    rw [arcHeight, ha]; rfl
  rw [e, deriv_comp _ (hg.1.differentiable (by simp) _)
    ((contDiff_arcHeight T i).differentiable (by simp) _), mul_ne_zero_iff]
  exact (and_iff_right (hg.2.1 _).ne').symm

/-- In a smooth family of tangles an end point is always above or always below the points inside
the box. -/
theorem IsSmoothFamily.forall_lt_or_forall_lt {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (i : Fin a) (b : Bool) :
    (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (F s).arcHeight i t < (F s).arcHeight i (if b then 1 else 0)) ∨
      ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (F s).arcHeight i (if b then 1 else 0) < (F s).arcHeight i t := by
  by_cases h : (F 0).IsTopEnd (i, b)
  · exact Or.inl fun s t ht => ((F s).arcHeight_mem_Ioo i ht).2.trans_eq
      (((hF.isTopEnd_iff (i, b) s).2 h).symm)
  · refine Or.inr fun s t ht => ?_
    have e := ((F s).endPoint_mem_endLines (i, b)).2.2.2.resolve_right fun e =>
      h ((hF.isTopEnd_iff (i, b) s).1 e)
    exact e.trans_lt ((F s).arcHeight_mem_Ioo i ht).1

/-- No maximum and no minimum appears in a smooth family of Morse tangles. -/
theorem IsSmoothFamily.isRising {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hM : ∀ u, (F u).IsMorse) {s : ℝ} (hs : (F s).IsRising) (u : ℝ) : (F u).IsRising := by
  rw [isRising_iff] at hs ⊢
  exact ⟨fun i => NondegenerateCritical.deriv_ne_zero_of_family
    (h := fun s => (F s).arcHeight i) ((hF.2.2.1 i).snd.snd) (fun s => (hM s).1 i)
    (by simpa using hF.forall_lt_or_forall_lt i false)
    (by simpa using hF.forall_lt_or_forall_lt i true) (hs.1 i) u, hs.2⟩

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- The factors of a rising product are rising. -/
theorem IsProduct.isRising (h : IsProduct T₁ T₂ T) (hT : T.IsRising) :
    T₁.IsRising ∧ T₂.IsRising := by
  constructor
  · intro q hq hz
    refine hT (q.1 + (0, 0, T₂.height), q.2) ?_ ?_
    · rw [h.orientedCarrier_eq_union]
      exact Or.inr ⟨q, hq, rfl⟩
    · rw [h.height_eq]
      exact ⟨add_pos hz.1 T₂.height_pos, by simpa using hz.2⟩
  · intro q hq hz
    refine hT q ?_ ⟨hz.1, ?_⟩
    · rw [h.orientedCarrier_eq_union]
      exact Or.inl hq
    · rw [h.height_eq]
      exact hz.2.trans (lt_add_of_pos_left _ T₁.height_pos)

/-- The factors of a rising tensor product are rising. -/
theorem IsTensor.isRising (h : IsTensor T₁ T₂ T) (hT : T.IsRising) :
    T₁.IsRising ∧ T₂.IsRising := by
  obtain ⟨h12, h1, -, e⟩ := h
  constructor
  · intro q hq hz
    exact hT q (e ▸ Or.inl hq) (h1 ▸ hz)
  · intro q hq hz
    exact hT (q.1 + (T₁.width, 0, 0), q.2) (e ▸ Or.inr ⟨q, hq, rfl⟩)
      (by simpa [h1, h12] using hz)

/-- On a rising tangle no strand has both ends on one face. -/
theorem IsRising.arcHeight_ne (h : T.IsRising) (i : Fin a) :
    T.arcHeight i 0 ≠ T.arcHeight i 1 := fun e => by
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_zero (zero_lt_one' ℝ)
    (contDiff_arcHeight T i).continuous.continuousOn e
  exact ((isRising_iff T).1 h).1 i t ht e

/-- Vertical strands are rising. -/
theorem isRising_strands (w : List Bool) : (strands w).IsRising := by
  refine (isRising_iff _).2 ⟨fun i t _ => ?_, inferInstance⟩
  have e : (strands w).arcHeight i = fun t => if w.get i then 1 - t else t :=
    funext fun t => congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (strands_arc w i t)
  rw [e]
  split_ifs
  · rw [((hasDerivAt_id' t).const_sub 1).deriv]
    norm_num
  · rw [deriv_id'']
    exact one_ne_zero

end TangleB
