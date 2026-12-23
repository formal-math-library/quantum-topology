/-
The strands through the dotted unknot of an elementary diagram.
-/
import Canon.Lemmas.StatementNotions.KirbyDrawing.PassesThrough
import Canon.Lemmas.StatementNotions.KirbyDrawing.Ring
import Canon.Lemmas.StatementNotions.RelativeCobordism.ErasedDots

/-!
# Strands that rise through a dotted unknot

The strands of the elementary diagram with a dotted unknot pass behind the unknot on their way up,
and then in front of it.  A planar isotopy keeps this.

## Main results

* `StatementNotions.Draws.risesToFront`.
-/

open Kirby Metric Set TangleB
open scoped ContDiff

namespace StatementNotions

variable {a c m : ℕ} {K K' : KirbyTangle a c m}

namespace KirbyTangle

/-- On the way from its lower to its upper end each strand of `K` passes behind each dotted unknot
and later in front of it. -/
def RisesToFront (K : KirbyTangle a c m) : Prop :=
  ∀ i j, ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, ∃ w ∈ sphere (0 : ℂ) 1,
    ∃ w' ∈ sphere (0 : ℂ) 1, InFront (K.disk j w) (K.arc i t) ∧
      InFront (K.arc i t') (K.disk j w') ∧ 0 < ((K.arc i 1).2.2 - (K.arc i 0).2.2) * (t' - t)

theorem mul_sub_pos_iff {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) {x x' y y' : ℝ} :
    0 < (f x' - f x) * (g y' - g y) ↔ 0 < (x' - x) * (y' - y) := by
  simp [mul_pos_iff, hf.lt_iff_lt, hg.lt_iff_lt]

theorem RisesToFront.of_isRescaling (hK : K.RisesToFront) (h : K.IsRescaling K') :
    K'.RisesToFront := fun i j => by
  obtain ⟨f, g, h, hd⟩ := h
  obtain ⟨t, ht, t', ht', w, hw, w', hw', h₁, h₂, h₃⟩ := hK i j
  have hI {p q : ℝ × ℝ × ℝ} (h : InFront p q) :
      InFront (f p.1, p.2.1, g p.2.2) (f q.1, q.2.1, g q.2.2) :=
    ⟨Prod.ext (congrArg f (Prod.ext_iff.1 h.1).1) (congrArg g (Prod.ext_iff.1 h.1).2), h.2⟩
  refine ⟨t, ht, t', ht', w, hw, w', hw', ?_, ?_, ?_⟩
  · rw [hd, h.arc_eq]
    exact hI h₁
  · rw [hd, h.arc_eq]
    exact hI h₂
  · rw [h.arc_eq, h.arc_eq]
    exact (mul_sub_pos_iff h.diffeo_snd.strictMono strictMono_id).2 h₃

theorem RisesToFront.of_isReparam (hK : K.RisesToFront)
    (h : K.toFramedTangleB.IsReparam K'.toFramedTangleB) (hd : range K.disk = range K'.disk) :
    K'.RisesToFront := fun i j => by
  obtain ⟨σ, τ, φ, ψ, h, -⟩ := h
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j', hj⟩ : K'.disk j ∈ range K.disk := hd ▸ mem_range_self j
  obtain ⟨t, ht, t', ht', w, hw, w', hw', h₁, h₂, h₃⟩ := hK i j'
  have hφ := h.arc_diffeo i
  have hu {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ u ∈ Icc (0 : ℝ) 1, φ i u = t := by
    obtain ⟨u, rfl⟩ := hφ.surjective t
    exact ⟨u, ⟨hφ.strictMono.le_iff_le.1 ((h.arc_zero i).trans_le ht.1),
      hφ.strictMono.le_iff_le.1 (ht.2.trans_eq (h.arc_one i).symm)⟩, rfl⟩
  obtain ⟨u, hu₀, rfl⟩ := hu ht
  obtain ⟨u', hu₀', rfl⟩ := hu ht'
  refine ⟨u, hu₀, u', hu₀', w, hw, w', hw', ?_, ?_, ?_⟩
  · rwa [h.arc_eq i hu₀, ← hj]
  · rwa [h.arc_eq i hu₀', ← hj]
  · rw [h.arc_eq i (right_mem_Icc.2 zero_le_one), h.arc_eq i (left_mem_Icc.2 zero_le_one),
      h.arc_one, h.arc_zero]
    exact (mul_sub_pos_iff strictMono_id hφ.strictMono).1 h₃

theorem exists_inFront_iff {i : Fin a} {j : Fin m} {d : ℝ} :
    (∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, ∃ w ∈ sphere (0 : ℂ) 1, ∃ w' ∈ sphere (0 : ℂ) 1,
      InFront (K.disk j w) (K.arc i t) ∧ InFront (K.arc i t') (K.disk j w') ∧ 0 < d * (t' - t)) ↔
      PassesThrough K.eraseDots.toTangleB i (Fin.natAdd c j) d := by
  have hs : sphere (0 : ℂ) 1 = range fun θ : ℝ => circleMap 0 1 (2 * Real.pi * θ) := by
    refine .trans ?_ ((mul_left_surjective₀ Real.two_pi_pos.ne').range_comp (circleMap 0 1)).symm
    rw [range_circleMap, abs_one]
  simp only [hs, exists_range_iff, PassesThrough]
  simp [eraseDots, withBoundaries]

theorem RisesToFront.of_family {T : ℝ → KirbyTangle a c m}
    (hT : FramedTangleB.IsSmoothFamily fun s => (T s).toFramedTangleB)
    (hd : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => (T p.1).disk i p.2)
    (hr : ∀ s, (T s).HasRegularProjection) (h : (T 0).RisesToFront) (s : ℝ) : (T s).RisesToFront :=
  fun i j => by
  have h1 : ((T s).arc i 1).2.2 = ((T 0).arc i 1).2.2 := height_endPoint hT.1 (i, true) s
  have h0 : ((T s).arc i 0).2.2 = ((T 0).arc i 0).2.2 := height_endPoint hT.1 (i, false) s
  have h := h i j
  have hne : ((T 0).arc i 1).2.2 - ((T 0).arc i 0).2.2 ≠ 0 := fun e => by simp [e] at h
  rw [exists_inFront_iff] at h ⊢
  rw [h1, h0]
  exact (passesThrough_iff (isSmoothFamily_eraseDots hT hd).1 (fun s => (hr s).1) hne s 0).2 h

/-- Planar isotopy keeps the direction in which the strands rise through the dotted unknots. -/
theorem IsPlanarIsotopic.risesToFront (h : K.IsPlanarIsotopic K') (hK : K.RisesToFront) :
    K'.RisesToFront := by
  obtain ⟨K₁, T, hr, hT, hd, hg, h0, hd0, h1, hd1⟩ := h
  exact (((hK.of_isRescaling hr).of_isReparam h0 hd0).of_family hT hd hg 1).of_isReparam h1 hd1

theorem risesToFront_ring (v : List Bool) (s : Bool) : (ring v s).RisesToFront := fun i j => by
  have hr : (1 : ℝ) ≤ max 1 (v.length : ℝ) := le_max_left _ _
  have hr' : (v.length : ℝ) ≤ max 1 (v.length : ℝ) := le_max_right _ _
  have hd := disk_ring v s j
  have hi : ((i : ℕ) : ℝ) + 1 ≤ v.length := by exact_mod_cast i.2
  have hi' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have ha := strands_arc v i
  change ∀ t, (ring v s).arc i t = _ at ha
  generalize max 1 (v.length : ℝ) = W at *
  -- the strand crosses the unknot over the two points of the circle with the real part `x`
  set x : ℝ := (1 / 2 + (i : ℕ) - W / 2) / (W / 2 - 1 / 4) with hx
  have hx' : |x| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < W / 2 - 1 / 4), div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  have hc {y : ℝ} (hy : x ^ 2 + y ^ 2 = 1) : ∃ w ∈ sphere (0 : ℂ) 1,
      (ring v s).disk j w = ((1 / 2 + (i : ℕ) : ℝ), y / 2, 1 / 2 + y / 4) := by
    refine ⟨⟨x, cond s y (-y)⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        Complex.sq_norm, Complex.normSq_apply, ← hy]
      cases s <;> simp <;> ring
    · rw [hd, hx, mul_div_cancel₀ _ (by linarith)]
      cases s <;> simp
  have hy' : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hx'.le))
  have hy : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hx'))
  have hy₁ : √(1 - x ^ 2) ≤ 1 := by nlinarith [sq_nonneg x]
  obtain ⟨w, hw, h₁⟩ := hc (y := -√(1 - x ^ 2)) (by linarith [neg_sq √(1 - x ^ 2)])
  obtain ⟨w', hw', h₂⟩ := hc (y := √(1 - x ^ 2)) (by linarith)
  generalize √(1 - x ^ 2) = y at *
  refine ⟨if v.get i then 1 / 2 + y / 4 else 1 / 2 - y / 4, ?_,
    if v.get i then 1 / 2 - y / 4 else 1 / 2 + y / 4, ?_, w, hw, w', hw', ?_, ?_, ?_⟩
  · split_ifs <;> constructor <;> linarith
  · split_ifs <;> constructor <;> linarith
  · rw [h₁, ha]
    refine ⟨Prod.ext rfl ?_, show -y / 2 < 0 by linarith⟩
    simp only [proj]
    split_ifs <;> ring
  · rw [h₂, ha]
    refine ⟨Prod.ext rfl ?_, show 0 < y / 2 by linarith⟩
    simp only [proj]
    split_ifs <;> ring
  · rw [ha, ha]
    split_ifs <;> linarith

end KirbyTangle

/-- If `D` is an elementary diagram with a dotted unknot, the strands of `K` rise through the dotted
unknots from behind. -/
def IsRising : {p q : ℕ} → KirbyDiagram p q → {a c m : ℕ} → KirbyTangle a c m → Prop
  | _, _, .ring _, _, _, _, K => K.RisesToFront
  | _, _, _, _, _, _, _ => True

/-- **The strands of an elementary diagram rise through its dotted unknot from behind.** -/
theorem Draws.risesToFront {n : ℕ} (h : Draws (KirbyDiagram.ring n) K) : K.RisesToFront := by
  have key : ∀ {p q : ℕ} {D : KirbyDiagram p q} {a c m : ℕ} {K : KirbyTangle a c m},
      Draws D K → IsRising D K := by
    intro p q D a c m K h
    induction h with
    | id | cup | cap | comp | tensor => trivial
    | crossing o | bundleCrossing o => cases o <;> trivial
    | ring v s => exact KirbyTangle.risesToFront_ring v s
    | @planarIsotopy p q D a c m K K' _ h ih =>
      cases D
      case ring => exact h.risesToFront ih
      all_goals trivial
  exact key h

end StatementNotions
