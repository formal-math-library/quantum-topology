import Canon.Lemmas.Supplements.CobordismAction.PictureMotion
import Canon.Lemmas.Supplements.CobordismAction.RoundStrand

/-!
# The places of a strand in a disc

The flat discs with a strand at different places are joined by a path, along which the strand moves.

## Main definitions

* `Supplements.discStrand`: the disc with a strand at a given place.

## Main results

* `Supplements.π₀_discStrand`: all places give the same component.
-/

open scoped ContDiff Simplicial
open CategoryTheory HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l n a b : ℕ} {k len : Fin 3 → ℕ}

/-- Of the first two directions only the intervals beyond the disc are selected. -/
def IsOuterSelection (g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)) : Prop :=
  (∀ j, g 0 j = (0 : Fin 4) ∨ g 0 j = (3 : Fin 4)) ∧ ∀ j, g 1 j = (0 : Fin 3) ∨ g 1 j = (2 : Fin 3)

/-- The places of strands inside the disc. -/
def IsInnerPlace (c : Fin 2 → ℝ) : Prop :=
  |c 0| ≤ 7 / 16 ∧ |c 1| ≤ 3 / 2

/-- The tube of a strand inside the disc avoids the intervals beyond the disc. -/
theorem IsOuterSelection.tubeAvoids {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)}
    (hg : IsOuterSelection g) {c : Fin 2 → (Fin (l + 1) → ℝ) → ℝ}
    (hc : ∀ s : ExtSimplex l, IsInnerPlace fun i => c i s.1) : TubeAvoids g c := by
  rintro q ⟨h₀, h₁⟩ i hi j ⟨h₂, h₃⟩
  obtain ⟨h₄, h₅⟩ := hc q.2
  rw [abs_lt] at h₀ h₁
  rw [abs_le] at h₄ h₅
  match i with
  | 0 =>
    change (crossIntervals l).a (g 0 j) q.2 ≤ q.1 0 / 2 at h₂
    change q.1 0 / 2 ≤ (crossIntervals l).b (g 0 j) q.2 at h₃
    rcases hg.1 j with h | h <;> rw [h] at h₂ h₃
    · change _ ≤ (-1 : ℝ) at h₃
      linarith
    · change (1 : ℝ) ≤ _ at h₂
      linarith
  | 1 =>
    change (levelIntervals l).a (g 1 j) q.2 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 - 1 at h₂
    change q.1 0 ^ 2 + q.1 1 ^ 2 - 1 ≤ (levelIntervals l).b (g 1 j) q.2 at h₃
    rcases hg.2 j with h | h <;> rw [h] at h₂ h₃
    · change _ ≤ (-2 : ℝ) at h₃
      linarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
    · change (2 : ℝ) ≤ _ at h₂
      have h₆ : q.1 0 ^ 2 ≤ (9 / 16) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have h₇ : q.1 1 ^ 2 ≤ (13 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith
  | 2 => exact hi rfl

variable (ha : a < len 0) (hb : b < len 1)
  {g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsOuterSelection g)

/-- The data of a disc with a strand at a place that may depend on parameters. -/
def discTuple {c : Fin 2 → (Fin (l + 1) → ℝ) → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hin : ∀ s : ExtSimplex l, IsInnerPlace fun i => c i s.1) :
    FlatTuple (Cell.standard len) 1 k l 3 :=
  roundTuple ha hb (.inl hg.1) (part := fun _ => Set.univ) (fun _ => isOpen_univ)
    Subsingleton.pairwise (fun _ _ => Set.mem_iUnion_of_mem 0 trivial) hc (hg.tubeAvoids hin)

/-- The disc with a strand at the place `c`. -/
def discStrand {c : Fin 2 → ℝ} (hc : IsInnerPlace c) : PictureTuple (Cell.standard len) 1 k 0 :=
  (discTuple ha hb hg (fun i => contDiff_const (c := c i)) fun _ => hc).toTuple

/-- The place of the strand at the side is inside the disc. -/
theorem isInnerPlace_sidePlace : IsInnerPlace sidePlace := by
  change |(-7 / 16 : ℝ)| ≤ 7 / 16 ∧ |(3 / 2 : ℝ)| ≤ 3 / 2
  constructor <;> norm_num [abs_of_pos, abs_of_neg]

/-- The centre is inside the disc. -/
theorem isInnerPlace_zero : IsInnerPlace 0 := by
  constructor <;> norm_num

/-- The places between two places. -/
theorem IsInnerPlace.between {c c' : Fin 2 → ℝ} (hc : IsInnerPlace c) (hc' : IsInnerPlace c')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsInnerPlace fun i => (1 - t) * c i + t * c' i := by
  have h : ∀ {x y r : ℝ}, |x| ≤ r → |y| ≤ r → |(1 - t) * x + t * y| ≤ r := fun hx hy => by
    rw [abs_le] at hx hy ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  exact ⟨h hc.1 hc'.1, h hc.2 hc'.2⟩

/-- All places of the strand in the disc give the same component. -/
theorem π₀_discStrand (ha : a < len 0) (hb : b < len 1) {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    {g : ∀ i, Fin ((K.unop i).len + 1) →o Fin (roundLength (len 2) i + 1)}
    (hg : IsOuterSelection g) {c c' : Fin 2 → ℝ} (hc : IsInnerPlace c) (hc' : IsInnerPlace c') :
    SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj K)
        (discStrand ha hb hg hc) =
      SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj K)
        (discStrand ha hb hg hc') := by
  let p : Fin 2 → (Fin (1 + 1) → ℝ) → ℝ := fun i s =>
    (1 - ramp s) * c i + ramp s * c' i
  have hp : ∀ i, ContDiff ℝ ∞ (p i) := fun i =>
    ((contDiff_const.sub contDiff_ramp).mul contDiff_const).add
      (contDiff_ramp.mul contDiff_const)
  let X := discTuple ha hb hg hp fun s => hc.between hc' (ramp_mem_Icc s.1)
  have key : ∀ (f : Fin (0 + 1) →o Fin (1 + 1)) {d : Fin 2 → ℝ} (hd : IsInnerPlace d),
      (∀ i, (1 - ((f 0 : ℕ) : ℝ)) * c i + ((f 0 : ℕ) : ℝ) * c' i = d i) →
        (X.spatial f).toTuple = discStrand ha hb hg hd := fun f d hd h => by
    have hpd : ∀ i, ∀ s : ExtSimplex 0, p i (ExtSimplex.pushforward f s.1) = d i := fun i s => by
      simp only [p, ramp_vertex, h]
    refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i t s => ?_) (fun _ => rfl) fun _ q _ => ?_
    · exact congrArg (IntSimplex.reindex (g i)) (roundIntervals_spatial f i)
    · match i with
      | 0 => exact congrArg (fun x => 4 * (a : ℝ) + (1 / 8)⁻¹ * (t - x)) (hpd 0 s)
      | 1 => exact congrArg (fun x => 4 * (b : ℝ) + (1 / 8)⁻¹ * (t - x)) (hpd 1 s)
      | 2 => rfl
    · change |q.1 0 - p 0 (ExtSimplex.pushforward f q.2.1)| < 1 / 8 ∧
        |q.1 1 - p 1 (ExtSimplex.pushforward f q.2.1)| < 1 / 8 ↔ _
      rw [hpd, hpd]
      rfl
  refine Eq.trans (congrArg _ (key _ hc fun i => ?_).symm) (X.π₀_mk_eq.trans
    (congrArg _ (key _ hc' fun i => ?_)))
  · change (1 - ((0 : ℕ) : ℝ)) * c i + ((0 : ℕ) : ℝ) * c' i = c i
    simp
  · change (1 - ((1 : ℕ) : ℝ)) * c i + ((1 : ℕ) : ℝ) * c' i = c' i
    simp

end Supplements
