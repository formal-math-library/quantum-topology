import Canon.Lemmas.Supplements.CobordismAction.FlatTuple

/-!
# Straight strands in flat bordisms

In a flat bordism of dimension three the points near a line parallel to the last axis carry a strand
of a standard cell: the picture widens the tube to a gap of the first two directions, and the height
is a function of the last coordinate.

## Main definitions

* `Supplements.gapTube a b φ`: the points which functions of the coordinates take to a gap.
* `Supplements.IsStrandHeight len χ`: the height functions.
* `Supplements.strandCoord`, `Supplements.strandTube`: the functions and the tube of a strand of
  constant width.

## Main results

* `Supplements.isStraightPicture_gap`: increasing functions give a straight picture on the points
  which they take to a gap.
* `Supplements.isStraightPicture_gap_of_time`: the same when the height is the last time.
* `Supplements.isStraightPicture_strand`: strands of constant width.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {k len : Fin 3 → ℕ} {a b : ℕ} {ε : ℝ} {c : Fin 2 → (Fin (l + 1) → ℝ) → ℝ}
  {χ : ℝ × (Fin (l + 1) → ℝ) → ℝ} {φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {I : ∀ i : Fin 3, IntSimplex (k i) l}
  {τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ} {D : Set (SpacePoint l)}

/-- The height `t` lies in one of the standard intervals of the last direction. -/
def InStandard (n : ℕ) (t : ℝ) : Prop :=
  ∃ j : Fin (n + 1), 4 * ((j : ℕ) : ℝ) - 3 ≤ t ∧ t ≤ 4 * ((j : ℕ) : ℝ) - 1

/-- The points which the functions `φ` of the coordinates take to the gap `(a, b)` of the first two
directions. -/
def gapTube (a b : ℕ) (φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ) : Set (SpacePoint l) :=
  {q | |φ 0 (q.1 0, q.2.1) - 4 * a| < 1 ∧ |φ 1 (q.1 1, q.2.1) - 4 * b| < 1}

/-- The distance to the middle of a gap is continuous. -/
theorem continuous_abs_sub (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : Fin 3) (t : ℝ) :
    Continuous fun q : SpacePoint l => |φ i (q.1 i, q.2.1) - t| :=
  (((hφ i).continuous.comp (((continuous_apply i).comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).sub continuous_const).abs

/-- The tube is open. -/
theorem isOpen_gapTube (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) : IsOpen (gapTube a b φ) :=
  (isOpen_lt (continuous_abs_sub hφ 0 _) continuous_const).inter
    (isOpen_lt (continuous_abs_sub hφ 1 _) continuous_const)

/-- The points next to the tube. -/
theorem mem_closure_gapTube (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {q : SpacePoint l}
    (hq : q ∈ closure (gapTube a b φ)) :
    |φ 0 (q.1 0, q.2.1) - 4 * a| ≤ 1 ∧ |φ 1 (q.1 1, q.2.1) - 4 * b| ≤ 1 := by
  have hcl : IsClosed {q : SpacePoint l |
      |φ 0 (q.1 0, q.2.1) - 4 * a| ≤ 1 ∧ |φ 1 (q.1 1, q.2.1) - 4 * b| ≤ 1} :=
    (isClosed_le (continuous_abs_sub hφ 0 _) continuous_const).inter
      (isClosed_le (continuous_abs_sub hφ 1 _) continuous_const)
  exact hcl.closure_subset_iff.2 (fun q hq => ⟨hq.1.le, hq.2.le⟩) hq

/-- A point between two standard intervals is in none of them. -/
theorem not_inStandard {n m : ℕ} {t : ℝ} (h : |t - 4 * m| < 1) : ¬ InStandard n t := by
  rintro ⟨j, h₁, h₂⟩
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h
  have h₅ : (j : ℕ) < m + 1 := by
    have : ((j : ℕ) : ℝ) < (m : ℝ) + 1 := by linarith
    exact_mod_cast this
  have h₆ : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 h₅
  linarith

/-- At the edge of a gap there is an interval. -/
theorem inStandard_of_abs_eq_one {n m : ℕ} {t : ℝ} (h : m < n) (ht : |t - 4 * m| = 1) :
    InStandard n t := by
  rcases eq_or_eq_neg_of_abs_eq ht with ht | ht
  · refine ⟨⟨m + 1, by omega⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  · refine ⟨⟨m, by omega⟩, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Near the tube the picture is inside the standard cell. -/
theorem coordinateTarget_mem_box (op : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1))
    (ha : a < len 0) (hb : b < len 1) {q : SpacePoint l}
    (hχ : -3 < φ 2 (q.1 2, q.2.1) ∧ φ 2 (q.1 2, q.2.1) < 4 * (len 2 : ℝ) - 1)
    (h₀ : |φ 0 (q.1 0, q.2.1) - 4 * a| ≤ 1) (h₁ : |φ 1 (q.1 1, q.2.1) - 4 * b| ≤ 1) :
    coordinateTarget op φ q ∈ boxFamily (Cell.standard len).I := by
  have hn : ∀ {n m : ℕ} {t : ℝ}, m < n → |t - 4 * m| ≤ 1 →
      4 * (((0 : Fin (n + 1)) : ℕ) : ℝ) - 3 < t ∧
        t < 4 * (((Fin.last n : Fin (n + 1)) : ℕ) : ℝ) - 1 := fun {n m t} h ht => by
    have h₁ : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have h₂ : (0 : ℝ) ≤ m := m.cast_nonneg
    obtain ⟨h₃, h₄⟩ := abs_le.1 ht
    rw [Fin.val_last, Fin.val_zero]
    constructor
    · push_cast
      linarith
    · linarith
  intro i
  fin_cases i
  · exact hn ha h₀
  · exact hn hb h₁
  · refine ⟨?_, hχ.2⟩
    change 4 * (((0 : Fin (len 2 + 1)) : ℕ) : ℝ) - 3 < φ 2 (q.1 2, q.2.1)
    rw [Fin.val_zero]
    push_cast
    linarith [hχ.1]

/-- Functions of the coordinates give a straight picture to a standard cell on the points which they
take to the gap `(a, b)`, when the first two increase, the height keeps inside the cell, does not
decrease and rests only over intervals, the tube avoids the cuts in the first two directions, and
the strand crosses the cuts in the last direction over intervals, with a height that is constant
along them. -/
theorem isStraightPicture_gap (op : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1))
    (ha : a < len 0) (hb : b < len 1) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ q ∈ timeDomain I τ D, ∀ i ≠ 2, 0 < coordinateSlope φ (q.1, q.2.1) i)
    (hmem : ∀ q ∈ timeDomain I τ D,
      -3 < φ 2 (q.1 2, q.2.1) ∧ φ 2 (q.1 2, q.2.1) < 4 * (len 2 : ℝ) - 1)
    (hnonneg : ∀ q ∈ timeDomain I τ D, 0 ≤ fderiv ℝ (φ 2) (q.1 2, q.2.1) (1, 0))
    (hrest : ∀ q ∈ timeDomain I τ D, fderiv ℝ (φ 2) (q.1 2, q.2.1) (1, 0) = 0 →
      InStandard (len 2) (φ 2 (q.1 2, q.2.1)))
    (havoid : ∀ q ∈ timeDomain I τ D ∩ gapTube a b φ, ∀ i ≠ 2, ∀ j,
      ¬ ((I i).a j q.2 ≤ τ (q.1, q.2.1) i ∧ τ (q.1, q.2.1) i ≤ (I i).b j q.2))
    (hcut : ∀ q ∈ timeDomain I τ D ∩ gapTube a b φ, ∀ j,
      (I 2).a j q.2 ≤ τ (q.1, q.2.1) 2 → τ (q.1, q.2.1) 2 ≤ (I 2).b j q.2 →
        InStandard (len 2) (φ 2 (q.1 2, q.2.1)) ∧
          (∀ v, fderiv ℝ τ (q.1, q.2.1) (v, 0) 2 = 0 →
            fderiv ℝ (φ 2) (q.1 2, q.2.1) (1, 0) * v 2 = 0) ∧
          fderiv ℝ τ (q.1, q.2.1) (Pi.single 2 1, 0) 2 ≠ 0) :
    IsStraightPicture (Cell.standard len) op I τ D φ (gapTube a b φ) := by
  refine ⟨hφ, isOpen_gapTube hφ, fun q hq => ?_, fun q hq => hpos q hq.1,
    fun q hq => hnonneg q hq.1, fun q hq => hrest q hq.1, havoid, fun q hq j h₁ h₂ => ?_,
    fun q hq hU => ?_⟩
  · refine ⟨coordinateTarget_mem_box op ha hb (hmem q hq.1) hq.2.1.le hq.2.2.le, ?_, ?_⟩
    · exact not_inStandard (n := len 0) hq.2.1
    · exact not_inStandard (n := len 1) hq.2.2
  · obtain ⟨h₃, h₄, h₅⟩ := hcut q hq j h₁ h₂
    refine ⟨h₃, h₄, fun w => ?_⟩
    let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 2).comp
      ((fderiv ℝ τ (q.1, q.2.1)).comp (ContinuousLinearMap.inl ℝ _ _)).toLinearMap
    have h₆ : L (Pi.single 2 1) ≠ 0 := h₅
    have h₇ : L (w - (L w / L (Pi.single 2 1)) • Pi.single 2 1) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h₆, sub_self]
    exact ⟨_, h₇, by simp, by simp⟩
  · obtain ⟨h₀, h₁⟩ := mem_closure_gapTube hφ hq.2
    refine ⟨coordinateTarget_mem_box op ha hb (hmem q hq.1) h₀ h₁, ?_⟩
    rcases h₀.lt_or_eq with h₀ | h₀
    · exact .inr (inStandard_of_abs_eq_one (n := len 1) hb
        (h₁.antisymm (not_lt.1 fun h => hU ⟨h₀, h⟩)))
    · exact .inl (inStandard_of_abs_eq_one (n := len 0) ha h₀)

/-- Increasing functions of the first two coordinates, with the last coordinate as height, give a
straight picture when the last time is the last coordinate and the intervals of this direction are
among those of the cell. -/
theorem isStraightPicture_gap_of_time (op : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1))
    (ha : a < len 0) (hb : b < len 1) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ₂ : φ 2 = Prod.fst)
    (hpos : ∀ q ∈ timeDomain I τ D, ∀ i ≠ 2, 0 < coordinateSlope φ (q.1, q.2.1) i)
    (hτ : ContDiff ℝ ∞ τ) (hτ₂ : ∀ q, τ q 2 = q.1 2) (g : Fin (k 2 + 1) →o Fin (len 2 + 1))
    (hI : I 2 = (HigherTangle.standardIntervals (len 2) l).reindex g)
    (havoid : ∀ q ∈ timeDomain I τ D ∩ gapTube a b φ, ∀ i ≠ 2, ∀ j,
      ¬ ((I i).a j q.2 ≤ τ (q.1, q.2.1) i ∧ τ (q.1, q.2.1) i ≤ (I i).b j q.2)) :
    IsStraightPicture (Cell.standard len) op I τ D φ (gapTube a b φ) := by
  have hd : ∀ q v, fderiv ℝ τ q (v, 0) 2 = v 2 := fun q v => by
    have h₁ := hasFDerivAt_pi'.1 ((hτ.differentiable (by simp)) q).hasFDerivAt 2
    have h₂ : HasFDerivAt (fun q => τ q 2) ((ContinuousLinearMap.proj 2).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ))) q := by
      simp only [hτ₂]
      exact ((ContinuousLinearMap.proj 2).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt
    exact DFunLike.congr_fun (h₁.unique h₂) (v, 0)
  have h1 : ∀ p : ℝ × (Fin (l + 1) → ℝ), fderiv ℝ (φ 2) p (1, 0) = 1 := fun p => by
    rw [hφ₂, fderiv_fst]
    rfl
  refine isStraightPicture_gap op ha hb hφ hpos (fun q hq => ?_)
    (fun q _ => (h1 _).symm ▸ zero_le_one) (fun q _ h => absurd ((h1 _).symm.trans h) one_ne_zero)
    havoid fun q hq j h₁ h₂ => ⟨⟨g j, ?_⟩, fun v hv => ?_, ?_⟩
  · have h := hq.2 2
    rw [hI] at h
    change 4 * ((g 0 : ℕ) : ℝ) - 3 < τ (q.1, q.2.1) 2 ∧
      τ (q.1, q.2.1) 2 < 4 * ((g (Fin.last _) : ℕ) : ℝ) - 1 at h
    rw [hτ₂] at h
    have h₃ : ((g (Fin.last (k 2)) : ℕ) : ℝ) ≤ len 2 := by
      exact_mod_cast Nat.lt_succ_iff.1 (g (Fin.last (k 2))).2
    have h₄ : (0 : ℝ) ≤ ((g 0 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hφ₂]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [hI, hτ₂] at h₁ h₂
    rw [hφ₂]
    exact ⟨h₁, h₂⟩
  · rw [hd] at hv
    exact mul_eq_zero_of_right _ hv
  · rw [hd]
    simp

/-- The function `χ` of the last coordinate, which may depend on parameters, is the height of a
strand of a standard cell: it is smooth, does not decrease, keeps inside the cell and rests only
over its intervals. -/
structure IsStrandHeight (n : ℕ) (χ : ℝ × (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The height is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The height does not decrease. -/
  nonneg : ∀ p, 0 ≤ fderiv ℝ χ p (1, 0)
  /-- The height is inside the cell. -/
  mem : ∀ p, -3 < χ p ∧ χ p < 4 * (n : ℝ) - 1
  /-- The height rests over the intervals. -/
  rest : ∀ p, fderiv ℝ χ p (1, 0) = 0 → InStandard n (χ p)

/-- The functions of the coordinates for a strand through the gap `(a, b)` at the place `c`, in a
tube of width `ε`, with the height `χ`. -/
def strandCoord (a b : ℕ) (ε : ℝ) (c : Fin 2 → (Fin (l + 1) → ℝ) → ℝ)
    (χ : ℝ × (Fin (l + 1) → ℝ) → ℝ) : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ :=
  ![fun p => 4 * a + ε⁻¹ * (p.1 - c 0 p.2), fun p => 4 * b + ε⁻¹ * (p.1 - c 1 p.2), χ]

/-- The tube of width `ε` at the place `c`. -/
def strandTube (ε : ℝ) (c : Fin 2 → (Fin (l + 1) → ℝ) → ℝ) : Set (SpacePoint l) :=
  {q | |q.1 0 - c 0 q.2.1| < ε ∧ |q.1 1 - c 1 q.2.1| < ε}

/-- The functions of a strand are smooth. -/
theorem contDiff_strandCoord (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hχ : ContDiff ℝ ∞ χ) (i : Fin 3) :
    ContDiff ℝ ∞ (strandCoord a b ε c χ i) := by
  have h : ∀ (t : ℝ) (j : Fin 2), ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) =>
      t + ε⁻¹ * (p.1 - c j p.2) := fun t j =>
    contDiff_const.add (contDiff_const.mul (contDiff_fst.sub ((hc j).comp contDiff_snd)))
  fin_cases i
  exacts [h _ 0, h _ 1, hχ]

/-- The slopes of a strand in the first two directions. -/
theorem coordinateSlope_strandCoord (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) {i : Fin 3} (hi : i ≠ 2) :
    coordinateSlope (strandCoord a b ε c χ) q i = ε⁻¹ := by
  have h : ∀ (t : ℝ) (j : Fin 2) (p : ℝ × (Fin (l + 1) → ℝ)),
      fderiv ℝ (fun p : ℝ × (Fin (l + 1) → ℝ) => t + ε⁻¹ * (p.1 - c j p.2)) p (1, 0) = ε⁻¹ :=
    fun t j p => by
      have h₁ : HasFDerivAt (fun p : ℝ × (Fin (l + 1) → ℝ) => t + ε⁻¹ * (p.1 - c j p.2)) _ p :=
        ((hasFDerivAt_fst.sub ((((hc j).differentiable (by simp)) p.2).hasFDerivAt.comp p
          hasFDerivAt_snd)).const_mul ε⁻¹).const_add t
      rw [h₁.fderiv]
      simp
  fin_cases i
  exacts [h _ 0 _, h _ 1 _, absurd rfl hi]

/-- A tube of constant width consists of the points which the functions of the strand take to the
gap. -/
theorem gapTube_strandCoord (hε : 0 < ε) :
    gapTube a b (strandCoord a b ε c χ) = strandTube ε c := by
  have h : ∀ t u : ℝ, |t + ε⁻¹ * u - t| < 1 ↔ |u| < ε := fun t u => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_lt_iff₀ hε, mul_one]
  exact Set.ext fun q => and_congr (h _ _) (h _ _)

/-- The functions of a strand give a straight picture to a standard cell when the tube avoids the
cuts in the first two directions and the strand crosses the cuts in the last direction at rest. -/
theorem isStraightPicture_strand (op : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1))
    (ha : a < len 0) (hb : b < len 1) (hε : 0 < ε) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hχ : IsStrandHeight (len 2) χ)
    (havoid : ∀ q ∈ timeDomain I τ D ∩ strandTube ε c, ∀ i ≠ 2, ∀ j,
      ¬ ((I i).a j q.2 ≤ τ (q.1, q.2.1) i ∧ τ (q.1, q.2.1) i ≤ (I i).b j q.2))
    (hcut : ∀ q ∈ timeDomain I τ D ∩ strandTube ε c, ∀ j,
      (I 2).a j q.2 ≤ τ (q.1, q.2.1) 2 → τ (q.1, q.2.1) 2 ≤ (I 2).b j q.2 →
        fderiv ℝ χ (q.1 2, q.2.1) (1, 0) = 0 ∧
          fderiv ℝ τ (q.1, q.2.1) (Pi.single 2 1, 0) 2 ≠ 0) :
    IsStraightPicture (Cell.standard len) op I τ D (strandCoord a b ε c χ) (strandTube ε c) := by
  rw [← gapTube_strandCoord (a := a) (b := b) (χ := χ) hε] at havoid hcut ⊢
  exact isStraightPicture_gap op ha hb (contDiff_strandCoord hc hχ.smooth)
    (fun q _ i hi => (coordinateSlope_strandCoord hc _ hi).symm ▸ inv_pos.2 hε)
    (fun _ _ => hχ.mem _) (fun _ _ => hχ.nonneg _) (fun _ _ => hχ.rest _) havoid
    fun q hq j h₁ h₂ =>
      let ⟨h₃, h₄⟩ := hcut q hq j h₁ h₂
      ⟨hχ.rest _ h₃, fun _ _ => mul_eq_zero_of_left h₃ _, h₄⟩

end Supplements
