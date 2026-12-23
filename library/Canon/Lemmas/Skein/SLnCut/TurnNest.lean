/-
The windows next to the wall of straight legs and an arc turning back.
-/
import Canon.Lemmas.Skein.SLnCut.Nest
import Canon.Lemmas.Skein.SLnCut.TurnTangle

/-!
# Level legs next to the wall in a web with an arc turning back

Near the wall straight legs and the two parts of an arc turning back are level legs in a flat
half-box.  So a web with such a tangle is a web with level legs there.

## Main results

* `Skein.WallTangle.isNestable_turn`: straight legs and an arc are level near the wall.
* `Skein.WallTangle.IsBase.isBase_turn`: the windows near the wall.
* `Skein.WallTangle.IsBase.plug_turn`: level legs plugged in there give straight legs and an arc.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n k : ℕ}

/-- The half-box an eighth as deep as the standard one. -/
def flatBox : SubBox where
  lam := 1 / 8
  mu := 1
  nu := 1
  y₀ := 0
  h₀ := 0
  lam_pos := by norm_num
  mu_pos := one_pos
  nu_pos := one_pos
  lam_lt := by norm_num
  mu_le := by norm_num
  nu_le := by norm_num

/-- The ends on the wall of straight legs and an arc. -/
def turnEnds (side : Fin k → Bool) : Fin (k + 2) → (Fin k ⊕ Fin 1) × Bool :=
  Fin.append (fun i => (.inl i, side i)) ![(.inr 0, false), (.inr 0, true)]

/-- The lengths of the windows at these ends. -/
def turnLens (k : ℕ) : Fin (k + 2) → ℝ :=
  Fin.append (fun _ => 1 / 8) ![1 / 6, 1 / 6]

/-- The height of the turn vanishes on its middle interval. -/
theorem turnH_of_mem {hA hB t : ℝ} (h : t ∈ Icc (-1 : ℝ) 1) : turnH hA hB t = 0 := by
  rw [turnH, smoothTransition.zero_of_nonpos (by linarith [h.1]),
    smoothTransition.zero_of_nonpos (by linarith [h.2]), mul_zero, mul_zero, add_zero]

variable {side : Fin k → Bool} {line h : Fin k → ℝ} {a b hA hB : ℝ} {st : Fin k → Fin n}
  {sA sB : Fin n}

/-- Straight legs and an arc are level near the wall. -/
theorem isNestable_turn (hl : ∀ i, |Fin.append line ![a, b] i| ≤ 3)
    (hh : ∀ i, |Fin.append h ![hA, hB] i| ≤ 3) :
    IsNestable side (turnTangle side line h a b hA hB st sA sB) flatBox (turnEnds side)
      (turnLens k) (Fin.append line ![a, b]) (Fin.append h ![hA, hB]) where
  inner i := by
    induction i using Fin.addCases with
    | left i => simp [turnEnds, InnerEnd]
    | right i => fin_cases i <;> simp [turnEnds, InnerEnd]
  injective i j hij := by
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simp [turnEnds] at hij; rw [hij.1]
      | right j => fin_cases j <;> simp [turnEnds] at hij
    | right i => induction j using Fin.addCases with
      | left j => fin_cases i <;> simp [turnEnds] at hij
      | right j => fin_cases i <;> fin_cases j <;> simp [turnEnds] at hij ⊢
  eta_pos i := by
    induction i using Fin.addCases with
    | left i => simp [turnLens]
    | right i => fin_cases i <;> simp [turnLens]
  eta_lt i := by
    induction i using Fin.addCases with
    | left i => norm_num [turnLens]
    | right i => fin_cases i <;> norm_num [turnLens]
  line_le := hl
  height_le := hh
  near i τ hτ hd := by
    refine ⟨?_, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [turnEnds, turnLens, Fin.append_left] at hd ⊢
      have hY : ∀ x, stageY (fun _ => line i) (line i) x = line i := fun x => by simp [stageY]
      have hx : 4 * depth (side i) τ ≤ 3 / 2 := by linarith
      show stagePoint _ _ _ _ = flatBox.toModel (stagePoint _ _ _ _)
      refine Prod.ext ?_ ?_
      · ext l
        fin_cases l
        · show 4 * depth (side i) τ = 1 / 8 * (4 * (depth (side i) τ / (1 / 8)))
          ring
        · show stageY (fun _ => line i) (line i) _ =
            (0 : ℝ) + 1 * stageY (fun _ => line i) (line i) _
          rw [hY, hY, zero_add, one_mul]
      · show stageH (nearH (h i)) _ = (0 : ℝ) + 1 * stageH (fun _ => h i) _
        rw [stageH_of_le hx, zero_add, one_mul, nearH, stageH,
          show 8 * (4 * depth (side i) τ) = 4 * (depth (side i) τ / (1 / 8)) by ring]
    | right i =>
      simp only [turnEnds, turnLens, Fin.append_right] at hd ⊢
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, depth,
          cond_true, cond_false] at hd ⊢ <;>
        show turnPoint a b hA hB (3 * τ - 3 / 2) = flatBox.toModel (stagePoint _ _ _ _)
      · have ht : 3 * τ - 3 / 2 ≤ -1 := by linarith
        refine Prod.ext ?_ ?_
        · ext l
          fin_cases l
          · show turnX _ = 1 / 8 * (4 * (τ / (1 / 6)))
            rw [turnX, turnProfile_of_le ht]
            ring
          · show turnY a b _ = (0 : ℝ) + 1 * stageY (fun _ => a) a _
            simp [turnY, stageY, smoothTransition.zero_of_nonpos
              (show (3 * τ - 3 / 2 + 1) / 2 ≤ 0 by linarith)]
        · show turnH hA hB _ = (0 : ℝ) + 1 * stageH (fun _ => hA) _
          rw [turnH, smoothTransition.zero_of_nonpos
            (show 5 / 2 - 8 * (3 / 2 - (3 * τ - 3 / 2)) ≤ 0 by linarith), mul_zero, add_zero,
            zero_add, one_mul, stageH]
          congr 2
          ring
      · have ht : 1 ≤ 3 * τ - 3 / 2 := by linarith
        refine Prod.ext ?_ ?_
        · ext l
          fin_cases l
          · show turnX _ = 1 / 8 * (4 * ((1 - τ) / (1 / 6)))
            rw [turnX, turnProfile_of_ge ht]
            ring
          · show turnY a b _ = (0 : ℝ) + 1 * stageY (fun _ => b) b _
            simp [turnY, stageY, smoothTransition.one_of_one_le
              (show 1 ≤ (3 * τ - 3 / 2 + 1) / 2 by linarith)]
        · show turnH hA hB _ = (0 : ℝ) + 1 * stageH (fun _ => hB) _
          rw [turnH, smoothTransition.zero_of_nonpos
            (show 5 / 2 - 8 * (3 * τ - 3 / 2 + 3 / 2) ≤ 0 by linarith), mul_zero, zero_add,
            zero_add, one_mul, stageH]
          congr 2
          ring
  far p τ hτ x hx he := by
    have hx3 : (Data.pos (turnTangle side line h a b hA hB st sA sB) p τ).1 0 ≤ 3 / 8 := by
      rw [he]
      show 1 / 8 * x.1 0 ≤ 3 / 8
      linarith [(abs_le.1 (hx.2.1 0)).2]
    rcases p with i | q
    · refine ⟨Fin.castAdd 2 i, side i, by simp [turnEnds], ?_⟩
      change 4 * depth (side i) τ ≤ 3 / 8 at hx3
      simp only [turnLens, Fin.append_left]
      linarith
    · change turnX (3 * τ - 3 / 2) ≤ 3 / 8 at hx3
      obtain rfl : q = 0 := Subsingleton.elim _ _
      rw [turnX] at hx3
      rcases le_total (3 * τ - 3 / 2) (-1) with ht | ht
      · refine ⟨Fin.natAdd k 0, false, by simp [turnEnds], ?_⟩
        rw [turnProfile_of_le ht] at hx3
        simp only [turnLens, Fin.append_right, depth, cond_false, Matrix.cons_val_zero]
        linarith
      rcases le_total 1 (3 * τ - 3 / 2) with ht' | ht'
      · refine ⟨Fin.natAdd k 1, true, by simp [turnEnds], ?_⟩
        rw [turnProfile_of_ge ht'] at hx3
        simp only [turnLens, Fin.append_right, depth, cond_true, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        linarith
      · linarith [(turnProfile_mem ⟨ht, ht'⟩).2]
  wall := by
    rintro ⟨i | q, e⟩ he -
    · obtain rfl : e = side i := he
      exact ⟨Fin.castAdd 2 i, by simp [turnEnds]⟩
    · obtain rfl : q = 0 := Subsingleton.elim _ _
      cases e
      · exact ⟨Fin.natAdd k 0, by simp [turnEnds]⟩
      · exact ⟨Fin.natAdd k 1, by simp [turnEnds]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ}

/-- A web with straight legs and an arc has windows near the wall. -/
theorem IsBase.isBase_turn (hbase : IsBase o ψ f n c e loc δ line)
    (hl : ∀ i, |Fin.append line ![a, b] i| ≤ 3) (hh : ∀ i, |Fin.append h ![hA, hB] i| ≤ 3)
    (hT : IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line h a b hA hB st sA sB)) :
    IsBase o (ψ ∘ flatBox.toHalf) (f ∘ flatBox.toHeight) n c
      (plugEdge ψ f e loc δ (turnTangle (fun i => (loc i).2) line h a b hA hB st sA sB))
      (nestLoc loc (turnEnds fun i => (loc i).2))
      (nestLen δ (turnEnds fun i => (loc i).2) (turnLens k)) (Fin.append line ![a, b]) :=
  (isNestable_turn hl hh).isBase rfl hbase hT

/-- Level legs plugged into the windows near the wall give straight legs and an arc with the
heights and states of these legs. -/
theorem IsBase.plug_turn (hbase : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    (hl : ∀ i, |Fin.append line ![a, b] i| ≤ 3) (hh : ∀ i, |Fin.append h ![hA, hB] i| ≤ 3)
    (hT : IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line h a b hA hB st sA sB))
    {h' : Fin k → ℝ} {hA' hB' : ℝ} {st' : Fin k → Fin n} {sA' sB' : Fin n}
    (hh' : ∀ i, |Fin.append h' ![hA', hB'] i| ≤ 3)
    (hT' : IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line h' a b hA' hB' st' sA' sB'))
    (hL : IsTangle (fun i => (nestLoc loc (turnEnds fun i => (loc i).2) i).2)
      (Fin.append line ![a, b])
      (levelTangle (fun i => (nestLoc loc (turnEnds fun i => (loc i).2) i).2)
        (Fin.append line ![a, b]) (Fin.append line ![a, b]) (Fin.append h' ![hA', hB'])
        (Fin.append st' ![sA', sB']))) :
    (hbase.isBase_turn hl hh hT).plug
        (plugState s loc (turnTangle (fun i => (loc i).2) line h a b hA hB st sA sB)) hL =
      hbase.plug s hT' := by
  refine (isNestable_turn hl hh).plug_nest (isNestable_turn hl hh') rfl hbase s hT hT'
    (fun p τ hτ hp => ?_) (fun i => ?_) hL
  · refine ⟨?_, rfl⟩
    rcases p with i | q
    · have hd := hp (Fin.castAdd 2 i) (loc i).2 (by simp [turnEnds])
      simp only [turnLens, Fin.append_left] at hd
      show stagePoint _ (nearH (h i)) _ _ = stagePoint _ (nearH (h' i)) _ _
      simp only [stagePoint, stageH, nearH, smoothTransition.zero_of_nonpos
        (show 5 / 2 - 8 * (4 * depth (loc i).2 τ) ≤ 0 by linarith), mul_zero, zero_mul]
    · obtain rfl : q = 0 := Subsingleton.elim _ _
      have h0 := hp (Fin.natAdd k 0) false (by simp [turnEnds])
      have h1 := hp (Fin.natAdd k 1) true (by simp [turnEnds])
      simp only [turnLens, Fin.append_right, depth, cond_true, cond_false, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h0 h1
      have ht : 3 * τ - 3 / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      show turnPoint a b hA hB _ = turnPoint a b hA' hB' _
      simp only [turnPoint, turnH_of_mem ht]
  · induction i using Fin.addCases with
    | left i => simp [turnEnds, turnTangle, arcTangle, vertical]
    | right i => fin_cases i <;> simp [turnEnds, turnTangle, arcTangle, vertical]

end WallTangle

end Skein
