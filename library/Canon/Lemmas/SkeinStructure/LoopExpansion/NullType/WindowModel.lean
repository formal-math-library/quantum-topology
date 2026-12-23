/-
Coordinates for the window at a node of a clasper.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.Layers

/-!
# The coordinates of a window

In the frame turned towards the lens of the cores at the slots `0` and `2` of a node, a shear of
the plane makes a height along which the three cores run monotonically near the lens.  The window
is the part of a disc round the lens between two of these heights.

## Main definitions

* `SkeinStructure.NullType.lensCentre`: the centre of the disc.
* `SkeinStructure.NullType.windowHeight`: the height in the frame of a node.
* `SkeinStructure.NullType.windowCoord`, `windowPoint`: the coordinates and their inverse.
* `SkeinStructure.NullType.InWindow`: the points over the window.
* `SkeinStructure.NullType.windowLift`: the trivial state, lifted inside the window only.

## Main results

* `SkeinStructure.NullType.not_inWindow_of_le`: the slots are outside the window.
* `SkeinStructure.NullType.windowLift_eq`, `windowLift_of_notMem`: where the lift is full
  or nothing.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The centre of the lens of the cores at the slots `0` and `2`. -/
def lensCentre : ℂ := -slotDir 1 / 2

/-- The frame turned so that the axis of the lens is horizontal and its centre is `1/2`. -/
def windowTurn (z : ℂ) : ℂ := -(starRingEnd ℂ) (slotDir 1) * z

/-- The shear of the turned frame. -/
def windowShear (w : ℂ) : ℝ := w.re + w.im / 10 + w.im ^ 3 / 2

/-- The height of a point of the frame of a node. -/
def windowHeight (z : ℂ) : ℝ := windowShear (windowTurn z)

/-- The abscissa, the depth and the height of a point at a node. -/
def windowCoord (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  (-(windowTurn p.2).im, -p.1, windowHeight p.2)

/-- The point at a node with given abscissa, depth and height. -/
def windowPoint (q : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (-q.2.1, -slotDir 1 * ⟨q.2.2 + q.1 / 10 + q.1 ^ 3 / 2, -q.1⟩)

/-- A point of the plane lies in the window. -/
def InWindow (z : ℂ) : Prop :=
  ‖z - lensCentre‖ < 39 / 20 ∧ windowHeight z ∈ Icc (-(33 / 25) : ℝ) (58 / 25)

/-- The half of the square root of three. -/
theorem sqrt_three_half_mem :
    √3 / 2 ∈ Ioo (866 / 1000 : ℝ) (8661 / 10000) ∧ (√3 / 2) ^ 2 = 3 / 4 := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- The direction of the slot `1`. -/
theorem slotDir_one : slotDir 1 = ⟨-1 / 2, √3 / 2⟩ := by
  simp [slotDir_eq_cases 1]

/-- The turned frame in coordinates. -/
theorem windowTurn_coords (z : ℂ) :
    (windowTurn z).re = z.re / 2 - √3 / 2 * z.im ∧
      (windowTurn z).im = √3 / 2 * z.re + z.im / 2 := by
  simp [windowTurn, slotDir_one, Complex.mul_re, Complex.mul_im]
  constructor <;> ring

/-- Turning back. -/
theorem neg_slotDir_mul_windowTurn (z : ℂ) : -slotDir 1 * windowTurn z = z := by
  rw [windowTurn, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, Complex.mul_conj', norm_slotDir]
  simp

/-- Turning forth. -/
theorem windowTurn_neg_slotDir_mul (w : ℂ) : windowTurn (-slotDir 1 * w) = w := by
  rw [windowTurn, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, Complex.conj_mul', norm_slotDir]
  simp

/-- Distances from the centre of the lens in the turned frame. -/
theorem norm_windowTurn_sub (z : ℂ) : ‖windowTurn z - 1 / 2‖ = ‖z - lensCentre‖ := by
  have e : windowTurn z - 1 / 2 = windowTurn (z - lensCentre) := by
    have h : windowTurn lensCentre = 1 / 2 := by
      rw [show lensCentre = -slotDir 1 * (1 / 2) by rw [lensCentre]; ring,
        windowTurn_neg_slotDir_mul]
    rw [← h]
    simp [windowTurn, mul_sub]
  rw [e, windowTurn, norm_mul, norm_neg, Complex.norm_conj, norm_slotDir, one_mul]

/-- A point is recovered from its coordinates. -/
theorem windowPoint_windowCoord (p : ℝ × ℂ) : windowPoint (windowCoord p) = p := by
  refine Prod.ext (neg_neg _) ?_
  have e : (⟨windowHeight p.2 + -(windowTurn p.2).im / 10 + (-(windowTurn p.2).im) ^ 3 / 2,
      - -(windowTurn p.2).im⟩ : ℂ) = windowTurn p.2 := by
    refine Complex.ext ?_ (neg_neg _)
    simp only [windowHeight, windowShear]
    ring
  show -slotDir 1 * (⟨_, _⟩ : ℂ) = p.2
  simp only [windowCoord]
  rw [e, neg_slotDir_mul_windowTurn]

/-- Coordinates are recovered from their point. -/
theorem windowCoord_windowPoint (q : ℝ × ℝ × ℝ) : windowCoord (windowPoint q) = q := by
  simp only [windowCoord, windowPoint, windowHeight, windowTurn_neg_slotDir_mul, windowShear,
    neg_neg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ring

/-- The coordinates determine the point. -/
theorem injective_windowCoord : Function.Injective windowCoord :=
  Function.LeftInverse.injective windowPoint_windowCoord

/-- The projection of the coordinates depends on the point of the plane alone and determines it. -/
theorem proj_windowCoord_eq_iff (p q : ℝ × ℂ) :
    ((windowCoord p).1, (windowCoord p).2.2) = ((windowCoord q).1, (windowCoord q).2.2) ↔
      p.2 = q.2 := by
  refine ⟨fun h => ?_, fun h => by simp [windowCoord, h]⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e : windowCoord (0, p.2) = windowCoord (0, q.2) := Prod.ext h1 (Prod.ext rfl h2)
  have h' := injective_windowCoord e
  exact (Prod.ext_iff.1 h').2

/-- The turned frame is smooth. -/
theorem contDiff_windowTurn : ContDiff ℝ ∞ windowTurn :=
  contDiff_const.mul contDiff_id

/-- The height is smooth. -/
theorem contDiff_windowHeight : ContDiff ℝ ∞ windowHeight := by
  have h1 : ContDiff ℝ ∞ fun z => (windowTurn z).re :=
    Complex.reCLM.contDiff.comp contDiff_windowTurn
  have h2 : ContDiff ℝ ∞ fun z => (windowTurn z).im :=
    Complex.imCLM.contDiff.comp contDiff_windowTurn
  unfold windowHeight windowShear
  fun_prop

/-- The coordinates are smooth. -/
theorem contDiff_windowCoord : ContDiff ℝ ∞ windowCoord :=
  ((Complex.imCLM.contDiff.comp (contDiff_windowTurn.comp contDiff_snd)).neg).prodMk
    (contDiff_fst.neg.prodMk (contDiff_windowHeight.comp contDiff_snd))

/-- The point is a smooth function of its coordinates. -/
theorem contDiff_windowPoint : ContDiff ℝ ∞ windowPoint := by
  have e : windowPoint = fun q : ℝ × ℝ × ℝ => (-q.2.1,
      -slotDir 1 * (((q.2.2 + q.1 / 10 + q.1 ^ 3 / 2 : ℝ) : ℂ) + ((-q.1 : ℝ) : ℂ) * Complex.I)) :=
    funext fun q => Prod.ext rfl (congrArg (-slotDir 1 * ·) (Complex.ext
        (by simp; norm_cast) (by simp; norm_cast)))
  rw [e]
  have h : ∀ f : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q => ((f q : ℝ) : ℂ) :=
    fun f hf => Complex.ofRealCLM.contDiff.comp hf
  exact (contDiff_snd.fst.neg).prodMk (contDiff_const.mul
    ((h _ (by fun_prop)).add ((h _ (by fun_prop)).mul contDiff_const)))

/-- **The slots are outside the window.** -/
theorem not_inWindow_of_le {k : Fin 3} {z : ℂ}
    (h : 11 / 5 ≤ ((starRingEnd ℂ) (slotDir k) * z).re) : ¬ InWindow z := by
  rintro ⟨hz, -⟩
  have h1 : ((starRingEnd ℂ) (slotDir k) * lensCentre).re ≤ 1 / 4 := by
    have := sqrt_three_half_mem.2
    rw [lensCentre, slotDir_eq_cases k, slotDir_one]
    fin_cases k <;> simp [Complex.mul_re] <;> nlinarith
  have h2 := Complex.re_le_norm ((starRingEnd ℂ) (slotDir k) * (z - lensCentre))
  rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul, mul_sub, Complex.sub_re] at h2
  linarith

/-! ### The lift -/

/-- One between the ends of the band, nothing outside. -/
def bandBump (H : ℝ) : ℝ :=
  smoothTransition (100 * (H + 33 / 25)) * smoothTransition (100 * (58 / 25 - H))

/-- One in the middle of the disc, nothing outside. -/
def discBump (z : ℂ) : ℝ :=
  smoothTransition (20 * ((19 / 10) ^ 2 - Complex.normSq (z - lensCentre)))

/-- The state of the slot `k` lifted in the window by the layer times `v`. -/
def windowLift (k : Fin 3) (v : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + layer k * v * bandBump (windowHeight p.2) * discBump p.2, p.2)

/-- Nothing is lifted outside the window. -/
theorem windowLift_of_notMem (k : Fin 3) (v : ℝ) {p : ℝ × ℂ}
    (h : 19 / 10 ≤ ‖p.2 - lensCentre‖ ∨ windowHeight p.2 ≤ -(33 / 25) ∨
      58 / 25 ≤ windowHeight p.2) : windowLift k v p = p := by
  rcases h with h | h | h
  · have : discBump p.2 = 0 := smoothTransition.zero_of_nonpos (by
      rw [Complex.normSq_eq_norm_sq]; nlinarith)
    simp [windowLift, this]
  all_goals
    have : bandBump (windowHeight p.2) = 0 := by
      simp only [bandBump, mul_eq_zero]
      first
        | exact Or.inl (smoothTransition.zero_of_nonpos (by linarith))
        | exact Or.inr (smoothTransition.zero_of_nonpos (by linarith))
    simp [windowLift, this]

/-- A point outside the window is not lifted. -/
theorem windowLift_of_not_inWindow (k : Fin 3) (v : ℝ) {p : ℝ × ℂ} (h : ¬ InWindow p.2) :
    windowLift k v p = p := by
  refine windowLift_of_notMem k v ?_
  by_contra hc
  simp only [not_or, not_le] at hc
  exact h ⟨by linarith [hc.1], hc.2.1.le, hc.2.2.le⟩

/-- In the middle of the window the lift is full. -/
theorem windowLift_eq (k : Fin 3) (v : ℝ) {p : ℝ × ℂ} (hd : ‖p.2 - lensCentre‖ ≤ 37 / 20)
    (hH : windowHeight p.2 ∈ Icc (-(131 / 100) : ℝ) (231 / 100)) :
    windowLift k v p = (p.1 + layer k * v, p.2) := by
  have h1 : discBump p.2 = 1 := smoothTransition.one_of_one_le (by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (p.2 - lensCentre)])
  have h2 : bandBump (windowHeight p.2) = 1 := by
    rw [bandBump, smoothTransition.one_of_one_le (by linarith [hH.1]),
      smoothTransition.one_of_one_le (by linarith [hH.2]), one_mul]
  simp [windowLift, h1, h2]

end SkeinStructure.NullType

end
