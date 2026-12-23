import Canon.Lemmas.Tangle.GraphBraid.Basic
import Canon.Published3.Tangle.GeometricBraid

/-!
# Geometric braids as tangles in the two parts of the library

A braid of graphs `TangleB.IsGraphBraid W H P` is given by the places of its strands at every height
from `0` to `H`, an official geometric braid by points that move from the time `0` to the time `1`.
The time is the height divided by `H`; the tangles and the framed tangles are the same.

## Main results

* `Published3.Links.GeometricBraid.tangle_eq`, `tangle_places_eq`: the tangles.
* `Published3.Links.GeometricBraid.graphBraid_eq`, `graphBraid_places_eq`: the framed tangles.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Published3.Links.GeometricBraid

variable {n : ℕ} {W H : ℝ}

section

variable {P : Fin n → ℝ → ℝ × ℝ} {θ : Fin n → ℝ → ℝ}

/-- The points that move through the strands of a braid of graphs. -/
def motion (H : ℝ) (P : Fin n → ℝ → ℝ × ℝ) (i : Fin n) (t : ℝ) : ℂ :=
  ⟨(P i (H * t)).1, (P i (H * t)).2⟩

/-- The strands of a braid of graphs form an official geometric braid. -/
theorem isSmoothBraid_motion (h : TangleB.IsGraphBraid W H P) :
    IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => ((P i 0).1 : ℂ)) (fun i => ((P i H).1 : ℂ))
      (motion H P) where
  contDiff i := Complex.equivRealProdCLM.symm.contDiff.comp
    ((h.contDiff i).comp (contDiff_const.mul contDiff_id))
  apply_zero i := by simp [motion, Complex.ext_iff, h.bot i]
  apply_one i := by simp [motion, Complex.ext_iff, h.top i]
  injective t ht i j hij := h.inj i j (H * t)
    ⟨mul_nonneg h.height_pos.le ht.1, mul_le_of_le_one_right h.height_pos.le ht.2⟩
    (Prod.ext (congrArg Complex.re hij) (congrArg Complex.im hij))
  mem t ht i := by
    have h1 := h.mem i (H * t)
      ⟨mul_nonneg h.height_pos.le ht.1, mul_le_of_le_one_right h.height_pos.le ht.2⟩
    exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩

/-- **The tangles agree.** -/
theorem tangle_eq (h : TangleB.IsGraphBraid W H P) (d : Fin n → Bool) :
    h.tangle d = (isSmoothBraid_motion h).tangle h.width_pos h.height_pos d := by
  unfold TangleB.IsGraphBraid.tangle TangleB.ofStrands IsSmoothBraid.tangle
  congr 1
  exact funext fun j => j.elim0

/-- Framed tangles without closed components are equal if they have the same underlying tangle and
the same framing vectors. -/
theorem framedTangle_ext {S T : FramedTangleB n 0} (h : S.toTangleB = T.toTangleB)
    (h' : S.arcFrame = T.arcFrame) : S = T := by
  cases S
  cases T
  cases h
  cases h'
  congr 1
  exact funext fun j => j.elim0

/-- The angles of a framing over the time are smooth. -/
theorem contDiff_angle (hθ : TangleB.IsGraphFraming H θ) (i : Fin n) :
    ContDiff ℝ ∞ fun t => θ i (H * t) :=
  (hθ.contDiff i).comp (contDiff_const.mul contDiff_id)

/-- **The framed tangles agree.** -/
theorem graphBraid_eq (h : TangleB.IsGraphBraid W H P) (hθ : TangleB.IsGraphFraming H θ)
    (d : Fin n → Bool) :
    FramedTangleB.graphBraid h hθ d =
      (isSmoothBraid_motion h).framedTangle h.width_pos h.height_pos (contDiff_angle hθ)
        (fun i => by rw [mul_zero]; exact hθ.cos_bot i)
        (fun i => by rw [mul_one]; exact hθ.cos_top i) d := by
  refine framedTangle_ext (tangle_eq h d) (funext fun i => funext fun t => ?_)
  change _ = TangleB.Curve.directed (!d i)
    (fun t => (Real.sin (θ i (H * t)), -Real.cos (θ i (H * t)), 0)) t
  rw [FramedTangleB.graphBraid_arcFrame]
  cases d i <;> rfl

end

section

variable {P Q : Fin n → ℝ} {γ : Fin n → ℝ → ℂ} {θ : Fin n → ℝ → ℝ}

/-- The places at each height of the strands through which points move. -/
def places (H : ℝ) (γ : Fin n → ℝ → ℂ) (i : Fin n) (z : ℝ) : ℝ × ℝ :=
  ((γ i (z / H)).re, (γ i (z / H)).im)

/-- The strands of an official geometric braid form a braid of graphs. -/
theorem isGraphBraid_places (hW : 0 < W) (hH : 0 < H)
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ) :
    TangleB.IsGraphBraid W H (places H γ) where
  width_pos := hW
  height_pos := hH
  contDiff i := Complex.equivRealProdCLM.contDiff.comp
    ((h.contDiff i).comp (contDiff_id.div_const H))
  mem i z hz := by
    have h1 := h.mem (z / H) ⟨div_nonneg hz.1 hH.le, (div_le_one hH).2 hz.2⟩ i
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  bot i := by simp [places, h.apply_zero]
  top i := by simp [places, div_self hH.ne', h.apply_one]
  inj i j z hz hij := h.injective (z / H) ⟨div_nonneg hz.1 hH.le, (div_le_one hH).2 hz.2⟩
    (Complex.ext (congrArg Prod.fst hij) (congrArg Prod.snd hij))

/-- The motion through the strands of a geometric braid is the given one. -/
theorem motion_places (hH : 0 < H) : motion H (places H γ) = γ := by
  funext i t
  simp [motion, places, mul_div_cancel_left₀ t hH.ne']

/-- **Every official tangle of a geometric braid is that of a braid of graphs.** -/
theorem tangle_places_eq (hW : 0 < W) (hH : 0 < H)
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ)
    (d : Fin n → Bool) : (isGraphBraid_places hW hH h).tangle d = h.tangle hW hH d := by
  rw [tangle_eq]
  unfold IsSmoothBraid.tangle
  congr 1
  simp only [motion_places hH]

/-- The angles of an official framing at each height frame a braid of graphs. -/
theorem isGraphFraming_div (hH : 0 < H) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hθ₀ : ∀ i, Real.cos (θ i 0) = 1) (hθ₁ : ∀ i, Real.cos (θ i 1) = 1) :
    TangleB.IsGraphFraming H fun i z => θ i (z / H) where
  contDiff i := (hθ i).comp (contDiff_id.div_const H)
  sin_bot i := by rw [zero_div]; exact Real.sin_eq_zero_iff_cos_eq.2 (Or.inl (hθ₀ i))
  cos_bot i := by rw [zero_div]; exact hθ₀ i
  sin_top i := by rw [div_self hH.ne']; exact Real.sin_eq_zero_iff_cos_eq.2 (Or.inl (hθ₁ i))
  cos_top i := by rw [div_self hH.ne']; exact hθ₁ i

/-- **Every official framed tangle of a geometric braid is that of a braid of graphs.** -/
theorem graphBraid_places_eq (hW : 0 < W) (hH : 0 < H)
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ)
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hθ₀ : ∀ i, Real.cos (θ i 0) = 1)
    (hθ₁ : ∀ i, Real.cos (θ i 1) = 1) (d : Fin n → Bool) :
    FramedTangleB.graphBraid (isGraphBraid_places hW hH h) (isGraphFraming_div hH hθ hθ₀ hθ₁) d =
      h.framedTangle hW hH hθ hθ₀ hθ₁ d := by
  refine framedTangle_ext (tangle_places_eq hW hH h d) (funext fun i => funext fun t => ?_)
  change _ = TangleB.Curve.directed (!d i) (fun t => (Real.sin (θ i t), -Real.cos (θ i t), 0)) t
  rw [FramedTangleB.graphBraid_arcFrame, mul_div_cancel_left₀ _ hH.ne']
  cases d i <;> rfl

end

end Published3.Links.GeometricBraid
