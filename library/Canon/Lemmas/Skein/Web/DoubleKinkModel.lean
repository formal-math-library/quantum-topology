import Canon.Lemmas.Skein.Web.KinkModel

/-!
# An arc with two kinks

A labelled graph in `ℂ` that agrees with the straight arc `arcGraph` of `KinkModel` off the open
disc of radius `2` about the origin: `dkGraph` runs from `-3` along the real axis, makes a kink
at `-1` and a second kink at `1` (each a lobe in the upper half plane, entered with slope `1` and
left with slope `-1`) and follows the real axis to `3`.

The file records what a local move between the two needs at the level of graphs: the tangents at
the two double points, the points on the circle of radius `2`, the parts inside the closed disc,
the agreement off the open disc, and the sign of each lobe read in the chart `kinkPhi`.  The
over and under data `dkOver s` come in two versions: for `s = false` the two kinks have opposite
signs, for `s = true` equal signs.  The file does not use crossings, so that it can be read over
any definition of diagrams with crossings built on `LabeledManifoldGraph`.
-/

open Set Metric
open scoped Manifold ContDiff

namespace ManifoldGraph.KinkModel

/-! ### Narrow bends -/

/-- The height `σ (x - c) χ(2 (x - c))` of a strand that passes `c` with slope `σ` and is flat off
`(c - 1/2, c + 1/2)`; `χ` is `cutoff`. -/
noncomputable def nbend (σ c x : ℝ) : ℝ := bend σ (2 * (x - c)) / 2

/-- The narrow bend is smooth. -/
theorem contDiff_nbend (σ c : ℝ) : ContDiff ℝ ∞ (nbend σ c) :=
  ((contDiff_bend σ).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 2

/-- The narrow bend is flat off `(c - 1/2, c + 1/2)`. -/
theorem nbend_of_half_le (σ : ℝ) {c x : ℝ} (h : 1 / 2 ≤ |x - c|) : nbend σ c x = 0 := by
  rw [nbend, bend_of_one_le σ (by rw [abs_mul, abs_two]; linarith), zero_div]

/-- The narrow bend passes `c` at height `0`. -/
theorem nbend_self (σ c : ℝ) : nbend σ c c = 0 := by simp [nbend, bend_zero]

/-- The narrow bend has slope `σ` at `c`. -/
theorem hasDerivAt_nbend_self (σ c : ℝ) : HasDerivAt (nbend σ c) σ c := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * (x - c)) 2 c := by
    simpa using ((hasDerivAt_id c).sub_const c).const_mul 2
  have h2 : HasDerivAt (bend σ) σ (2 * (c - c)) := by simpa using hasDerivAt_bend_zero σ
  exact ((h2.comp c h1).div_const 2).congr_deriv (by ring)

/-- The narrow bend of slope at most `1` in size has height at most `1/2` in size. -/
theorem abs_nbend_le {σ : ℝ} (hσ : |σ| ≤ 1) (c x : ℝ) : |nbend σ c x| ≤ 1 / 2 := by
  by_cases h : 1 / 2 ≤ |x - c|
  · rw [nbend_of_half_le σ h, abs_zero]; norm_num
  · have h1 := abs_bend_le hσ (2 * (x - c))
    rw [abs_mul, abs_two] at h1
    rw [nbend, abs_div, abs_two]
    linarith [not_le.1 h]

/-- The narrow bend lies on or below the axis where `σ (x - c) ≤ 0`. -/
theorem nbend_nonpos {σ c x : ℝ} (h : σ * (x - c) ≤ 0) : nbend σ c x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (bend_nonpos (by nlinarith)) zero_le_two

/-- The narrow bend vanishes near every point at distance more than `1/2` from `c`. -/
theorem nbend_eventuallyEq (σ : ℝ) {c x₀ : ℝ} (h : 1 / 2 < |x₀ - c|) :
    nbend σ c =ᶠ[nhds x₀] fun _ => 0 := by
  have hc : ContinuousAt (fun x : ℝ => |x - c|) x₀ := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds h)] with x hx
  exact nbend_of_half_le σ hx.le

/-! ### The strand through `-1` and `1` -/

/-- The height of a strand that passes `-1` with slope `σ` and `1` with slope `σ'` and is flat
off `(-3/2, -1/2)` and `(1/2, 3/2)`. -/
noncomputable def dkHeight (σ σ' x : ℝ) : ℝ := nbend σ (-1) x + nbend σ' 1 x

/-- The strand is smooth. -/
theorem contDiff_dkHeight (σ σ' : ℝ) : ContDiff ℝ ∞ (dkHeight σ σ') :=
  (contDiff_nbend σ (-1)).add (contDiff_nbend σ' 1)

/-- The strand is flat where `3/2 ≤ |x|`. -/
theorem dkHeight_of_le (σ σ' : ℝ) {x : ℝ} (h : 3 / 2 ≤ |x|) : dkHeight σ σ' x = 0 := by
  have h1 : 1 / 2 ≤ |x - -1| := by
    rcases le_abs.1 h with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have h2 : 1 / 2 ≤ |x - 1| := by
    rcases le_abs.1 h with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  rw [dkHeight, nbend_of_half_le σ h1, nbend_of_half_le σ' h2, add_zero]

/-- The strand passes `-1` at height `0`. -/
theorem dkHeight_neg_one (σ σ' : ℝ) : dkHeight σ σ' (-1) = 0 := by
  rw [dkHeight, nbend_self, nbend_of_half_le σ' (by norm_num), add_zero]

/-- The strand passes `1` at height `0`. -/
theorem dkHeight_one (σ σ' : ℝ) : dkHeight σ σ' 1 = 0 := by
  rw [dkHeight, nbend_self, nbend_of_half_le σ (by norm_num), add_zero]

/-- The strand has slope `σ` at `-1`. -/
theorem hasDerivAt_dkHeight_neg_one (σ σ' : ℝ) : HasDerivAt (dkHeight σ σ') σ (-1) := by
  have h2 : HasDerivAt (nbend σ' 1) 0 (-1) :=
    (hasDerivAt_const (-1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (nbend_eventuallyEq σ' (by norm_num))
  exact ((hasDerivAt_nbend_self σ (-1)).add h2).congr_deriv (add_zero σ)

/-- The strand has slope `σ'` at `1`. -/
theorem hasDerivAt_dkHeight_one (σ σ' : ℝ) : HasDerivAt (dkHeight σ σ') σ' 1 := by
  have h1 : HasDerivAt (nbend σ (-1)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (nbend_eventuallyEq σ (by norm_num))
  exact (h1.add (hasDerivAt_nbend_self σ' 1)).congr_deriv (zero_add σ')

/-- The strand is differentiable everywhere. -/
theorem hasDerivAt_dkHeight (σ σ' x : ℝ) :
    HasDerivAt (dkHeight σ σ') (deriv (dkHeight σ σ') x) x :=
  ((contDiff_dkHeight σ σ').differentiable (by simp)).differentiableAt.hasDerivAt

/-- The strand with slopes at most `1` in size has height at most `1` in size. -/
theorem abs_dkHeight_le {σ σ' : ℝ} (hσ : |σ| ≤ 1) (hσ' : |σ'| ≤ 1) (x : ℝ) :
    |dkHeight σ σ' x| ≤ 1 :=
  (abs_add_le _ _).trans (by linarith [abs_nbend_le hσ (-1) x, abs_nbend_le hσ' 1 x])

/-- The strand lies on or below the axis where both bends do. -/
theorem dkHeight_nonpos {σ σ' x : ℝ} (h1 : σ * (x + 1) ≤ 0) (h2 : σ' * (x - 1) ≤ 0) :
    dkHeight σ σ' x ≤ 0 :=
  add_nonpos (nbend_nonpos (by rwa [sub_neg_eq_add])) (nbend_nonpos h2)

/-- A point of the strand with `3/2 ≤ |x|` lies on the real axis. -/
theorem graphPt_dkHeight_of_le (σ σ' : ℝ) {x : ℝ} (hx : 3 / 2 ≤ |x|) :
    graphPt (dkHeight σ σ') x = (x : ℂ) := by
  apply Complex.ext <;> simp [graphPt, dkHeight_of_le σ σ' hx]

/-- The norm of a point of the strand against `2`: it compares as the abscissa does. -/
theorem norm_graphPt_dkHeight_cmp {σ σ' : ℝ} (hσ : |σ| ≤ 1) (hσ' : |σ'| ≤ 1) (x : ℝ) :
    (‖graphPt (dkHeight σ σ') x‖ < 2 ↔ |x| < 2) ∧ (‖graphPt (dkHeight σ σ') x‖ ≤ 2 ↔ |x| ≤ 2) ∧
      (‖graphPt (dkHeight σ σ') x‖ = 2 ↔ |x| = 2) := by
  have hn := sq_norm_graphPt (dkHeight σ σ') x
  have h0 := norm_nonneg (graphPt (dkHeight σ σ') x)
  have hax := abs_nonneg x
  have hx2 := sq_abs x
  by_cases h1 : 3 / 2 ≤ |x|
  · rw [dkHeight_of_le σ σ' h1] at hn
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      <;> nlinarith
  · replace h1 := not_le.1 h1
    have hb := abs_dkHeight_le hσ hσ' x
    have hb2 : dkHeight σ σ' x ^ 2 ≤ 1 := by
      rw [← sq_abs (dkHeight σ σ' x)]; nlinarith [abs_nonneg (dkHeight σ σ' x)]
    have hlt : ‖graphPt (dkHeight σ σ') x‖ < 2 := by nlinarith
    exact ⟨iff_of_true hlt (by linarith), iff_of_true hlt.le (by linarith),
      iff_of_false hlt.ne (by linarith)⟩

/-! ### The lobes at `-1` and `1` -/

/-- The lobe moved to the real point `c`. -/
def lobeAt (c t : ℝ) : ℂ := (c : ℂ) + lobe t

/-- The moved lobe is smooth. -/
theorem contDiff_lobeAt (c : ℝ) : ContDiff ℝ ∞ (lobeAt c) := contDiff_const.add contDiff_lobe

/-- The velocity of the moved lobe. -/
theorem hasDerivAt_lobeAt (c t : ℝ) : HasDerivAt (lobeAt c) (lobeDeriv t) t :=
  (hasDerivAt_lobe t).const_add (c : ℂ)

/-- The abscissa of a point of the moved lobe. -/
theorem lobeAt_re (c t : ℝ) : (lobeAt c t).re = c + 3 * (t - t ^ 2) * (1 - 2 * t) := by
  simp [lobeAt, lobe]

/-- The height of a point of the moved lobe. -/
theorem lobeAt_im (c t : ℝ) : (lobeAt c t).im = 3 * (t - t ^ 2) := by
  simp [lobeAt, lobe]

/-- The lobe stays within `3/4` of its base point, sideways. -/
theorem abs_lobe_re_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |3 * (t - t ^ 2) * (1 - 2 * t)| ≤ 3 / 4 := by
  have hu0 : 0 ≤ t - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hu1 : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  rw [abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

/-- The lobes at `-1` and `1` stay inside the open disc of radius `2`. -/
theorem norm_lobeAt_lt {c : ℝ} (hc : |c| = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖lobeAt c t‖ < 2 := by
  have hn : ‖lobeAt c t‖ ^ 2 = (c + 3 * (t - t ^ 2) * (1 - 2 * t)) ^ 2 + (3 * (t - t ^ 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, lobeAt_re, lobeAt_im]; ring
  have hp := abs_le.1 (abs_lobe_re_le ht)
  have hu0 : 0 ≤ t - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hu1 : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hc' := abs_le.1 hc.le
  have : ‖lobeAt c t‖ ^ 2 ≤ 58 / 16 := by
    rw [hn]; nlinarith [sq_abs c]
  nlinarith [norm_nonneg (lobeAt c t)]

/-! ### The edges of the double kink -/

/-- The five edges of the double kink: from `-3` into `-1`, the lobe at `-1`, from `-1` to `1`,
the lobe at `1`, from `1` to `3`. -/
noncomputable def dkEdge : Fin 5 → ℝ → ℂ
  | 0 => fun t => graphPt (dkHeight 1 0) (-3 + 2 * t)
  | 1 => lobeAt (-1)
  | 2 => fun t => graphPt (dkHeight (-1) 1) (-1 + 2 * t)
  | 3 => lobeAt 1
  | 4 => fun t => graphPt (dkHeight 0 (-1)) (1 + 2 * t)

/-- The velocities of the edges of the double kink. -/
noncomputable def dkVel : Fin 5 → ℝ → ℂ
  | 0 => fun t => (2 : ℝ) • (⟨1, deriv (dkHeight 1 0) (-3 + 2 * t)⟩ : ℂ)
  | 1 => lobeDeriv
  | 2 => fun t => (2 : ℝ) • (⟨1, deriv (dkHeight (-1) 1) (-1 + 2 * t)⟩ : ℂ)
  | 3 => lobeDeriv
  | 4 => fun t => (2 : ℝ) • (⟨1, deriv (dkHeight 0 (-1)) (1 + 2 * t)⟩ : ℂ)

/-- The edges of the double kink are smooth. -/
theorem contDiff_dkEdge (i : Fin 5) : ContDiff ℝ ∞ (dkEdge i) := by
  fin_cases i
  · exact contDiff_graphEdge (contDiff_dkHeight 1 0) _ _
  · exact contDiff_lobeAt (-1)
  · exact contDiff_graphEdge (contDiff_dkHeight (-1) 1) _ _
  · exact contDiff_lobeAt 1
  · exact contDiff_graphEdge (contDiff_dkHeight 0 (-1)) _ _

/-- The velocity of each edge of the double kink. -/
theorem hasDerivAt_dkEdge (i : Fin 5) (t : ℝ) : HasDerivAt (dkEdge i) (dkVel i t) t := by
  fin_cases i
  · exact hasDerivAt_graphEdge (hasDerivAt_dkHeight 1 0 _)
  · exact hasDerivAt_lobeAt (-1) t
  · exact hasDerivAt_graphEdge (hasDerivAt_dkHeight (-1) 1 _)
  · exact hasDerivAt_lobeAt 1 t
  · exact hasDerivAt_graphEdge (hasDerivAt_dkHeight 0 (-1) _)

/-- The velocity of the lobe does not vanish. -/
theorem lobeDeriv_ne_zero (t : ℝ) : lobeDeriv t ≠ 0 := by
  intro h
  have h1 : 3 * (1 - 6 * t + 6 * t ^ 2) = 0 := congrArg Complex.re h
  have h2 : 3 * (1 - 2 * t) = 0 := congrArg Complex.im h
  have ht : t = 1 / 2 := by linarith
  subst ht
  norm_num at h1

/-- The edges of the double kink are immersed. -/
theorem dkVel_ne_zero (i : Fin 5) (t : ℝ) : dkVel i t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  fin_cases i
  · simp [dkVel] at hre
  · exact lobeDeriv_ne_zero t h
  · simp [dkVel] at hre
  · exact lobeDeriv_ne_zero t h
  · simp [dkVel] at hre

/-! ### Vertices and edge ends -/

/-- The vertices of the double kink: the ends `-3`, `3` and the double points `-1`, `1`. -/
def dkVtx : Fin 4 → ℂ := ![-3, -1, 1, 3]

/-- The vertex at each edge end of the double kink. -/
def dkEndIdx : Fin 5 × Bool → Fin 4
  | (0, false) => 0 | (0, true) => 1 | (1, _) => 1 | (2, false) => 1 | (2, true) => 2
  | (3, _) => 2 | (4, false) => 2 | (4, true) => 3

/-- The over and under data of the double kink. At `-1` the strand entering the lobe is over. At
`1` the strand entering the lobe is under for `s = false` (kinks of opposite signs) and over for
`s = true` (kinks of equal signs). -/
def dkOver (s : Bool) : Fin 5 × Bool → Bool
  | (0, _) => true | (1, false) => true | (1, true) => false | (2, false) => false
  | (2, true) => s | (3, false) => s | (3, true) => !s | (4, _) => !s

/-- The outward tangents of the edge ends at the two double points (`0` at the two far ends). -/
def dkOut : Fin 5 × Bool → ℂ
  | (0, true) => ⟨-2, -2⟩ | (1, false) => ⟨3, 3⟩ | (1, true) => ⟨-3, 3⟩ | (2, false) => ⟨2, -2⟩
  | (2, true) => ⟨-2, -2⟩ | (3, false) => ⟨3, 3⟩ | (3, true) => ⟨-3, 3⟩ | (4, false) => ⟨2, -2⟩
  | _ => 0

/-- The four vertices of the double kink are distinct. -/
theorem dkVtx_injective : Function.Injective dkVtx := by
  intro k k' h
  have h1 := congrArg Complex.re h
  fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; revert h1; norm_num [dkVtx])

/-- The ends of the edges of the double kink are the listed vertices. -/
theorem dkEdge_end : ∀ p : Fin 5 × Bool,
    dkEdge p.1 (if p.2 then 1 else 0) = dkVtx (dkEndIdx p)
  | (0, false) => by
    show graphPt (dkHeight 1 0) (-3 + 2 * 0) = (-3 : ℂ)
    rw [graphPt_dkHeight_of_le 1 0 (by norm_num)]; norm_num
  | (0, true) => by
    show graphPt (dkHeight 1 0) (-3 + 2 * 1) = (-1 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, dkHeight_neg_one]
  | (1, false) => by
    show lobeAt (-1) 0 = (-1 : ℂ)
    apply Complex.ext <;> norm_num [lobeAt, lobe]
  | (1, true) => by
    show lobeAt (-1) 1 = (-1 : ℂ)
    apply Complex.ext <;> norm_num [lobeAt, lobe]
  | (2, false) => by
    show graphPt (dkHeight (-1) 1) (-1 + 2 * 0) = (-1 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, dkHeight_neg_one]
  | (2, true) => by
    show graphPt (dkHeight (-1) 1) (-1 + 2 * 1) = (1 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, dkHeight_one]
  | (3, false) => by
    show lobeAt 1 0 = (1 : ℂ)
    apply Complex.ext <;> norm_num [lobeAt, lobe]
  | (3, true) => by
    show lobeAt 1 1 = (1 : ℂ)
    apply Complex.ext <;> norm_num [lobeAt, lobe]
  | (4, false) => by
    show graphPt (dkHeight 0 (-1)) (1 + 2 * 0) = (1 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, dkHeight_one]
  | (4, true) => by
    show graphPt (dkHeight 0 (-1)) (1 + 2 * 1) = (3 : ℂ)
    rw [graphPt_dkHeight_of_le 0 (-1) (by norm_num)]; norm_num

/-- An edge end of the double kink is at vertex `k` exactly as listed. -/
theorem dkEnd_eq_iff (p : Fin 5 × Bool) (k : Fin 4) :
    dkEdge p.1 (if p.2 then 1 else 0) = dkVtx k ↔ dkEndIdx p = k := by
  rw [dkEdge_end]; exact dkVtx_injective.eq_iff

/-- An edge end of the double kink is at a double point exactly as listed. -/
theorem dkEnd_mem_iff (p : Fin 5 × Bool) :
    dkEdge p.1 (if p.2 then 1 else 0) ∈ ({-1, 1} : Set ℂ) ↔ dkEndIdx p = 1 ∨ dkEndIdx p = 2 := by
  rw [mem_insert_iff, mem_singleton_iff, ← dkEnd_eq_iff p 1, ← dkEnd_eq_iff p 2]
  simp [dkVtx]

/-- Two edge ends of the double kink at one point are at the same listed vertex. -/
theorem dkEndIdx_eq {p q : Fin 5 × Bool}
    (h : dkEdge q.1 (if q.2 then 1 else 0) = dkEdge p.1 (if p.2 then 1 else 0)) :
    dkEndIdx q = dkEndIdx p := by
  rw [dkEdge_end, dkEdge_end] at h
  exact dkVtx_injective h

/-- The loops of the double kink are its two lobes. -/
theorem dkEdge_loop_iff (ℓ : Fin 5) : dkEdge ℓ 0 = dkEdge ℓ 1 ↔ ℓ = 1 ∨ ℓ = 3 := by
  have h0 := dkEdge_end (ℓ, false)
  have h1 := dkEdge_end (ℓ, true)
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  rw [h0, h1, dkVtx_injective.eq_iff]
  clear h0 h1
  revert ℓ
  decide

/-- The outward tangents of the edges of the double kink at the double points. -/
theorem outTangent_dkEdge : ∀ p : Fin 5 × Bool, dkEndIdx p = 1 ∨ dkEndIdx p = 2 →
    outTangent (dkEdge p.1) p.2 = dkOut p
  | (0, false) => fun hp => absurd hp (by decide)
  | (0, true) => fun _ => by
    rw [outTangent_eq true (hasDerivAt_dkEdge 0 _)]
    show (-1 : ℝ) • (2 : ℝ) • (⟨1, deriv (dkHeight 1 0) (-3 + 2 * 1)⟩ : ℂ) = ⟨-2, -2⟩
    rw [show (-3 + 2 * 1 : ℝ) = -1 by norm_num, (hasDerivAt_dkHeight_neg_one 1 0).deriv]
    apply Complex.ext <;> norm_num
  | (1, false) => fun _ => by
    rw [outTangent_eq false (hasDerivAt_dkEdge 1 _)]
    show (1 : ℝ) • lobeDeriv 0 = ⟨3, 3⟩
    apply Complex.ext <;> norm_num [lobeDeriv]
  | (1, true) => fun _ => by
    rw [outTangent_eq true (hasDerivAt_dkEdge 1 _)]
    show (-1 : ℝ) • lobeDeriv 1 = ⟨-3, 3⟩
    apply Complex.ext <;> norm_num [lobeDeriv]
  | (2, false) => fun _ => by
    rw [outTangent_eq false (hasDerivAt_dkEdge 2 _)]
    show (1 : ℝ) • (2 : ℝ) • (⟨1, deriv (dkHeight (-1) 1) (-1 + 2 * 0)⟩ : ℂ) = ⟨2, -2⟩
    rw [show (-1 + 2 * 0 : ℝ) = -1 by norm_num, (hasDerivAt_dkHeight_neg_one (-1) 1).deriv]
    apply Complex.ext <;> norm_num
  | (2, true) => fun _ => by
    rw [outTangent_eq true (hasDerivAt_dkEdge 2 _)]
    show (-1 : ℝ) • (2 : ℝ) • (⟨1, deriv (dkHeight (-1) 1) (-1 + 2 * 1)⟩ : ℂ) = ⟨-2, -2⟩
    rw [show (-1 + 2 * 1 : ℝ) = 1 by norm_num, (hasDerivAt_dkHeight_one (-1) 1).deriv]
    apply Complex.ext <;> norm_num
  | (3, false) => fun _ => by
    rw [outTangent_eq false (hasDerivAt_dkEdge 3 _)]
    show (1 : ℝ) • lobeDeriv 0 = ⟨3, 3⟩
    apply Complex.ext <;> norm_num [lobeDeriv]
  | (3, true) => fun _ => by
    rw [outTangent_eq true (hasDerivAt_dkEdge 3 _)]
    show (-1 : ℝ) • lobeDeriv 1 = ⟨-3, 3⟩
    apply Complex.ext <;> norm_num [lobeDeriv]
  | (4, false) => fun _ => by
    rw [outTangent_eq false (hasDerivAt_dkEdge 4 _)]
    show (1 : ℝ) • (2 : ℝ) • (⟨1, deriv (dkHeight 0 (-1)) (1 + 2 * 0)⟩ : ℂ) = ⟨2, -2⟩
    rw [show (1 + 2 * 0 : ℝ) = 1 by norm_num, (hasDerivAt_dkHeight_one 0 (-1)).deriv]
    apply Complex.ext <;> norm_num
  | (4, true) => fun hp => absurd hp (by decide)

/-- The edge ends whose outward tangent at a double point is along the diagonal `1 + i`. -/
def dkDiag (p : Fin 5 × Bool) : Prop :=
  p = (0, true) ∨ p = (1, false) ∨ p = (2, true) ∨ p = (3, false)

/-- The edge ends whose outward tangent at a double point is along the antidiagonal `1 - i`. -/
def dkAnti (p : Fin 5 × Bool) : Prop :=
  p = (1, true) ∨ p = (2, false) ∨ p = (3, true) ∨ p = (4, false)

/-- The two ends of one strand at a double point have opposite outward tangents. -/
theorem dk_opposite (s : Bool) (p q : Fin 5 × Bool) (hpq : p ≠ q)
    (hp : dkEndIdx p = 1 ∨ dkEndIdx p = 2) (hq : dkEndIdx q = dkEndIdx p)
    (ho : dkOver s q = dkOver s p) :
    ∃ c : ℝ, c < 0 ∧ outTangent (dkEdge q.1) q.2 = c • outTangent (dkEdge p.1) p.2 := by
  rw [outTangent_dkEdge p hp, outTangent_dkEdge q (hq ▸ hp)]
  have key : ∀ (s : Bool) (p q : Fin 5 × Bool), p ≠ q → (dkEndIdx p = 1 ∨ dkEndIdx p = 2) →
      dkEndIdx q = dkEndIdx p → dkOver s q = dkOver s p →
      (p = (0, true) ∧ q = (1, false)) ∨ (p = (1, false) ∧ q = (0, true)) ∨
        (p = (1, true) ∧ q = (2, false)) ∨ (p = (2, false) ∧ q = (1, true)) ∨
        (p = (2, true) ∧ q = (3, false)) ∨ (p = (3, false) ∧ q = (2, true)) ∨
        (p = (3, true) ∧ q = (4, false)) ∨ (p = (4, false) ∧ q = (3, true)) := by decide
  rcases key s p q hpq hp hq ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨-3 / 2, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩
  · exact ⟨-2 / 3, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩
  · exact ⟨-2 / 3, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩
  · exact ⟨-3 / 2, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩
  · exact ⟨-3 / 2, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩
  · exact ⟨-2 / 3, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩
  · exact ⟨-2 / 3, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩
  · exact ⟨-3 / 2, by norm_num, by apply Complex.ext <;> norm_num [dkOut]⟩

/-- The two strands at a double point are transverse. -/
theorem dk_transverse (s : Bool) (p q : Fin 5 × Bool) (hp : dkEndIdx p = 1 ∨ dkEndIdx p = 2)
    (hq : dkEndIdx q = dkEndIdx p) (ho : dkOver s q ≠ dkOver s p) :
    LinearIndependent ℝ ![outTangent (dkEdge p.1) p.2, outTangent (dkEdge q.1) q.2] := by
  rw [outTangent_dkEdge p hp, outTangent_dkEdge q (hq ▸ hp)]
  have key : ∀ (s : Bool) (p q : Fin 5 × Bool), (dkEndIdx p = 1 ∨ dkEndIdx p = 2) →
      dkEndIdx q = dkEndIdx p → dkOver s q ≠ dkOver s p →
      dkDiag p ∧ dkAnti q ∨ dkAnti p ∧ dkDiag q := by unfold dkDiag dkAnti; decide
  apply linearIndependent_of_det_ne_zero
  rcases key s p q hp hq ho with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ |
    ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;> norm_num [dkOut]

/-- Each strand passes each double point once: two edge ends there are over, two are under. -/
theorem dk_card_strand (s : Bool) (k : Fin 4) (hk : k = 1 ∨ k = 2) (b : Bool) :
    Nat.card {p : Fin 5 × Bool //
      dkEdge p.1 (if p.2 then 1 else 0) = dkVtx k ∧ dkOver s p = b} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_left' (dkEnd_eq_iff p k)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases hk with rfl | rfl <;> cases s <;> cases b <;> decide

/-! ### The edges are embedded and disjoint -/

/-- Each strand passes each double point once, in terms of the point. -/
theorem dk_card_strand_mem (s : Bool) {x : ℂ} (hx : x ∈ ({-1, 1} : Set ℂ)) (b : Bool) :
    Nat.card {p : Fin 5 × Bool //
      dkEdge p.1 (if p.2 then 1 else 0) = x ∧ dkOver s p = b} = 2 := by
  rcases hx with rfl | rfl
  · have := dk_card_strand s 1 (Or.inl rfl) b
    rwa [show dkVtx 1 = (-1 : ℂ) by simp [dkVtx]] at this
  · have := dk_card_strand s 2 (Or.inr rfl) b
    rwa [show dkVtx 2 = (1 : ℂ) by simp [dkVtx]] at this

/-- The region that the interior of each edge of the double kink lies in: the open upper half
plane, left and right, for the two lobes, and below it three vertical strips. -/
noncomputable def dkRegion (z : ℂ) : Fin 5 :=
  if 0 < z.im then (if z.re < 0 then 1 else 3)
  else if z.re < -1 then 0 else if z.re < 1 then 2 else 4

/-- The interior of each edge of the double kink lies in its region. -/
theorem dkRegion_dkEdge : ∀ (i : Fin 5) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → dkRegion (dkEdge i s) = i
  | 0, s, hs => by
    have him : ¬ (0 : ℝ) < dkHeight 1 0 (-3 + 2 * s) :=
      not_lt.2 (dkHeight_nonpos (by linarith [hs.2]) (by simp))
    have hre : -3 + 2 * s < -1 := by linarith [hs.2]
    show (if 0 < dkHeight 1 0 (-3 + 2 * s) then (if -3 + 2 * s < 0 then (1 : Fin 5) else 3)
      else if -3 + 2 * s < -1 then 0 else if -3 + 2 * s < 1 then 2 else 4) = 0
    rw [if_neg him, if_pos hre]
  | 1, s, hs => by
    have him : (0 : ℝ) < (lobeAt (-1) s).im := by rw [lobeAt_im]; nlinarith [hs.1, hs.2]
    have hre : (lobeAt (-1) s).re < 0 := by
      rw [lobeAt_re]; linarith [(abs_le.1 (abs_lobe_re_le ⟨hs.1.le, hs.2.le⟩)).2]
    show (if 0 < (lobeAt (-1) s).im then (if (lobeAt (-1) s).re < 0 then (1 : Fin 5) else 3)
      else _) = 1
    rw [if_pos him, if_pos hre]
  | 2, s, hs => by
    have him : ¬ (0 : ℝ) < dkHeight (-1) 1 (-1 + 2 * s) :=
      not_lt.2 (dkHeight_nonpos (by linarith [hs.1]) (by linarith [hs.2]))
    have hre : ¬ (-1 + 2 * s < -1) := by linarith [hs.1]
    have hre' : -1 + 2 * s < 1 := by linarith [hs.2]
    show (if 0 < dkHeight (-1) 1 (-1 + 2 * s) then (if -1 + 2 * s < 0 then (1 : Fin 5) else 3)
      else if -1 + 2 * s < -1 then 0 else if -1 + 2 * s < 1 then 2 else 4) = 2
    rw [if_neg him, if_neg hre, if_pos hre']
  | 3, s, hs => by
    have him : (0 : ℝ) < (lobeAt 1 s).im := by rw [lobeAt_im]; nlinarith [hs.1, hs.2]
    have hre : ¬ (lobeAt 1 s).re < 0 := by
      rw [lobeAt_re]; linarith [(abs_le.1 (abs_lobe_re_le ⟨hs.1.le, hs.2.le⟩)).1]
    show (if 0 < (lobeAt 1 s).im then (if (lobeAt 1 s).re < 0 then (1 : Fin 5) else 3)
      else _) = 3
    rw [if_pos him, if_neg hre]
  | 4, s, hs => by
    have him : ¬ (0 : ℝ) < dkHeight 0 (-1) (1 + 2 * s) :=
      not_lt.2 (dkHeight_nonpos (by simp) (by linarith [hs.1]))
    have hre : ¬ (1 + 2 * s < -1) := by linarith [hs.1]
    have hre' : ¬ (1 + 2 * s < 1) := by linarith [hs.1]
    show (if 0 < dkHeight 0 (-1) (1 + 2 * s) then (if 1 + 2 * s < 0 then (1 : Fin 5) else 3)
      else if 1 + 2 * s < -1 then 0 else if 1 + 2 * s < 1 then 2 else 4) = 4
    rw [if_neg him, if_neg hre, if_neg hre']

/-- The lobe is injective on the open interval. -/
theorem lobeAt_inj {c s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : lobeAt c s = lobeAt c s') :
    s = s' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [lobeAt_re, lobeAt_re] at h1
  rw [lobeAt_im, lobeAt_im] at h2
  have hu : 0 < s - s ^ 2 := by nlinarith [hs.1, hs.2]
  have key : (s - s ^ 2) * (s' - s) = 0 := by
    linear_combination (1 / 6) * h1 - (1 / 6) * (1 - 2 * s') * h2
  linarith [(mul_eq_zero.1 key).resolve_left hu.ne']

/-- The open edges of the double kink are disjoint and embedded. -/
theorem dkEdge_inj {i i' : Fin 5} {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : dkEdge i s = dkEdge i' s') : i = i' ∧ s = s' := by
  have hi : i = i' := by rw [← dkRegion_dkEdge i hs, ← dkRegion_dkEdge i' hs', h]
  subst hi
  refine ⟨rfl, ?_⟩
  have hre := congrArg Complex.re h
  match i, h, hre with
  | 0, _, hre =>
    have : -3 + 2 * s = -3 + 2 * s' := hre
    linarith
  | 1, h, _ => exact lobeAt_inj hs h
  | 2, _, hre =>
    have : -1 + 2 * s = -1 + 2 * s' := hre
    linarith
  | 3, h, _ => exact lobeAt_inj hs h
  | 4, _, hre =>
    have : 1 + 2 * s = 1 + 2 * s' := hre
    linarith

/-- The open edges of the double kink avoid its vertices. -/
theorem dkEdge_notMem_V {i : Fin 5} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    dkEdge i s ∉ range dkVtx := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  have hk0 : (dkVtx k).im = 0 := by fin_cases k <;> simp [dkVtx]
  have hkr : (dkVtx k).re = -3 ∨ (dkVtx k).re = -1 ∨ (dkVtx k).re = 1 ∨ (dkVtx k).re = 3 := by
    fin_cases k <;> simp [dkVtx]
  rw [hk0] at him
  match i, hre, him with
  | 0, hre, _ =>
    have : (dkVtx k).re = -3 + 2 * s := hre
    rcases hkr with h | h | h | h <;> linarith [hs.1, hs.2]
  | 1, _, him =>
    have : (0 : ℝ) = (lobeAt (-1) s).im := him
    rw [lobeAt_im] at this
    nlinarith [hs.1, hs.2]
  | 2, hre, _ =>
    have : (dkVtx k).re = -1 + 2 * s := hre
    rcases hkr with h | h | h | h <;> linarith [hs.1, hs.2]
  | 3, _, him =>
    have : (0 : ℝ) = (lobeAt 1 s).im := him
    rw [lobeAt_im] at this
    nlinarith [hs.1, hs.2]
  | 4, hre, _ =>
    have : (dkVtx k).re = 1 + 2 * s := hre
    rcases hkr with h | h | h | h <;> linarith [hs.1, hs.2]

/-! ### The graph -/

/-- The double kink as a labelled graph in the plane: five edges, the ends `-3` and `3` of
valence one and the double points `-1` and `1` of valence four; every label is the point of
`Unit`. -/
noncomputable def dkGraph : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Unit id where
  V := range dkVtx
  finite_V := finite_range _
  nE := 5
  nC := 0
  edge := dkEdge
  loop j := j.elim0
  contMDiffOn_edge i := contMDiffOn_iff_contDiffOn.2 (contDiff_dkEdge i).contDiffOn
  mfderivWithin_edge_ne_zero i t ht :=
    mfderivWithin_ne_zero (hasDerivAt_dkEdge i t) (dkVel_ne_zero i t) ht
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := ⟨_, (dkEdge_end (i, b)).symm⟩
  cell_notMem c s hs := by
    rcases c with i | j
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      exact dkEdge_notMem_V hs
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · exact (dkEdge_inj hs hs' h).imp (congrArg Sum.inl) id
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨k, rfl⟩ := hv
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => dkEnd_eq_iff p k),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases k <;> decide
  valence_ext v _ hv := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
  label _ _ := ()
  involutive _ := rfl
  label_not _ _ := rfl

/-! ### The disc of radius `2` -/

/-- Edge `0` of the double kink against the disc, in terms of its abscissa. -/
theorem norm_dkEdge_zero (t : ℝ) :
    (‖dkEdge 0 t‖ < 2 ↔ |-3 + 2 * t| < 2) ∧ (‖dkEdge 0 t‖ ≤ 2 ↔ |-3 + 2 * t| ≤ 2) ∧
      (‖dkEdge 0 t‖ = 2 ↔ |-3 + 2 * t| = 2) :=
  norm_graphPt_dkHeight_cmp (by norm_num) (by norm_num) _

/-- Edge `2` of the double kink against the disc, in terms of its abscissa. -/
theorem norm_dkEdge_two (t : ℝ) :
    (‖dkEdge 2 t‖ < 2 ↔ |-1 + 2 * t| < 2) ∧ (‖dkEdge 2 t‖ ≤ 2 ↔ |-1 + 2 * t| ≤ 2) ∧
      (‖dkEdge 2 t‖ = 2 ↔ |-1 + 2 * t| = 2) :=
  norm_graphPt_dkHeight_cmp (by norm_num) (by norm_num) _

/-- Edge `4` of the double kink against the disc, in terms of its abscissa. -/
theorem norm_dkEdge_four (t : ℝ) :
    (‖dkEdge 4 t‖ < 2 ↔ |1 + 2 * t| < 2) ∧ (‖dkEdge 4 t‖ ≤ 2 ↔ |1 + 2 * t| ≤ 2) ∧
      (‖dkEdge 4 t‖ = 2 ↔ |1 + 2 * t| = 2) :=
  norm_graphPt_dkHeight_cmp (by norm_num) (by norm_num) _

/-- The middle edge of the double kink stays inside the open disc. -/
theorem norm_dkEdge_two_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖dkEdge 2 t‖ < 2 :=
  (norm_dkEdge_two t).1.2 (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Edge `0` of the double kink meets the circle at `-2`, at the parameter `1/2`. -/
theorem dkEdge_zero_half : dkEdge 0 (1 / 2) = -2 := by
  show graphPt (dkHeight 1 0) (-3 + 2 * (1 / 2)) = -2
  rw [graphPt_dkHeight_of_le 1 0 (by norm_num)]; norm_num

/-- Edge `4` of the double kink meets the circle at `2`, at the parameter `1/2`. -/
theorem dkEdge_four_half : dkEdge 4 (1 / 2) = 2 := by
  show graphPt (dkHeight 0 (-1)) (1 + 2 * (1 / 2)) = 2
  rw [graphPt_dkHeight_of_le 0 (-1) (by norm_num)]; norm_num

/-- A point of an edge of the double kink on the circle of radius `2` is `-2` or `2`. -/
theorem dkEdge_rim : ∀ (i : Fin 5) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ‖dkEdge i t‖ = 2 →
    dkEdge i t ∈ ({-2, 2} : Set ℂ)
  | 0, t, ht, h => by
    have hx : -3 + 2 * t = -2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 ((norm_dkEdge_zero t).2.2.1 h) with h | h
      · linarith [ht.2]
      · exact h
    left
    show graphPt (dkHeight 1 0) (-3 + 2 * t) = -2
    rw [hx, graphPt_dkHeight_of_le 1 0 (by norm_num)]; norm_num
  | 1, t, ht, h => absurd h (norm_lobeAt_lt (by norm_num) ht).ne
  | 2, t, ht, h => absurd h (norm_dkEdge_two_lt ht).ne
  | 3, t, ht, h => absurd h (norm_lobeAt_lt (by norm_num) ht).ne
  | 4, t, ht, h => by
    have hx : 1 + 2 * t = 2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 ((norm_dkEdge_four t).2.2.1 h) with h | h
      · exact h
      · linarith [ht.1]
    right
    show graphPt (dkHeight 0 (-1)) (1 + 2 * t) = 2
    rw [hx, graphPt_dkHeight_of_le 0 (-1) (by norm_num)]; norm_num

/-- A point of an edge of the double kink is on the double kink. -/
theorem dkEdge_mem_support {i : Fin 5} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dkEdge i t ∈ dkGraph.support :=
  Or.inr (mem_iUnion.2 ⟨.inl i, t, ht, rfl⟩)

/-- The vertices of the double kink have norm `3`, but for the double points `-1` and `1`. -/
theorem norm_dkVtx (k : Fin 4) : ‖dkVtx k‖ = 3 ∨ dkVtx k = -1 ∨ dkVtx k = 1 := by
  fin_cases k <;> simp [dkVtx]

/-- The double kink meets the circle of radius `2` in the two points `-2` and `2`. -/
theorem dkGraph_support_rim : dkGraph.support ∩ kinkPhi '' sphere 0 1 = {-2, 2} := by
  ext y
  rw [mem_inter_iff, mem_kinkPhi_sphere]
  constructor
  · rintro ⟨⟨k, rfl⟩ | hy, hn⟩
    · rcases norm_dkVtx k with h | h | h <;> rw [h] at hn <;> norm_num at hn
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      rcases c with i | j
      · exact dkEdge_rim i ht hn
      · exact j.elim0
  · rintro (rfl | rfl)
    · refine ⟨?_, by simp⟩
      have := dkEdge_mem_support (i := 0) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [dkEdge_zero_half] at this
    · refine ⟨?_, by simp⟩
      have := dkEdge_mem_support (i := 4) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [dkEdge_four_half] at this

/-- The double kink meets the circle of radius `2` in exactly two points. -/
theorem ncard_dkGraph_support_rim : (dkGraph.support ∩ kinkPhi '' sphere 0 1).ncard = 2 := by
  rw [dkGraph_support_rim, ncard_rim]

/-- The vertices of the double kink in the closed disc are the two double points. -/
theorem dkGraph_V_inter_disc : dkGraph.V ∩ kinkPhi '' closedBall 0 1 = {-1, 1} := by
  ext y
  rw [mem_inter_iff, mem_kinkPhi_closedBall, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, hn⟩
    rcases norm_dkVtx k with h | h | h
    · rw [h] at hn; norm_num at hn
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by simp [dkVtx]⟩, by simp⟩
    · exact ⟨⟨2, by simp [dkVtx]⟩, by simp⟩

/-- The two double points of the double kink are distinct. -/
theorem ncard_dkX : ({-1, 1} : Set ℂ).ncard = 2 :=
  ncard_pair (by norm_num)

/-- The two double points of the double kink lie in the open disc. -/
theorem dkX_subset_ball : ({-1, 1} : Set ℂ) ⊆ kinkPhi '' ball 0 1 := by
  rintro y (rfl | rfl) <;> rw [mem_kinkPhi_ball] <;> norm_num

/-- No vertex of the double kink lies on the circle of radius `2`. -/
theorem disjoint_dkGraph_V_rim : Disjoint dkGraph.V (kinkPhi '' sphere 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k, rfl⟩ hk
  rw [mem_kinkPhi_sphere] at hk
  rcases norm_dkVtx k with h | h | h <;> rw [h] at hk <;> norm_num at hk

/-- The inner part of edge `0` of the double kink lies in the closed disc. -/
theorem dkEdge_zero_mem_disc {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    dkEdge 0 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 ((norm_dkEdge_zero t).2.1.2
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))

/-- The lobe at `-1` lies in the closed disc. -/
theorem dkEdge_one_mem_disc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dkEdge 1 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 (norm_lobeAt_lt (by norm_num) ht).le

/-- The middle edge of the double kink lies in the closed disc. -/
theorem dkEdge_two_mem_disc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dkEdge 2 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 (norm_dkEdge_two_lt ht).le

/-- The lobe at `1` lies in the closed disc. -/
theorem dkEdge_three_mem_disc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dkEdge 3 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 (norm_lobeAt_lt (by norm_num) ht).le

/-- The inner part of edge `4` of the double kink lies in the closed disc. -/
theorem dkEdge_four_mem_disc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    dkEdge 4 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 ((norm_dkEdge_four t).2.1.2
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))

/-- A point of an edge of the double kink in the closed disc lies on the inner part of an outer
edge, on the middle edge or on a lobe. -/
theorem dkEdge_disc_subset : ∀ (i : Fin 5) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ‖dkEdge i t‖ ≤ 2 →
    dkEdge i t ∈ dkEdge 0 '' Icc (1 / 2) 1 ∪ dkEdge 1 '' Icc 0 1 ∪ dkEdge 2 '' Icc 0 1 ∪
      dkEdge 3 '' Icc 0 1 ∪ dkEdge 4 '' Icc 0 (1 / 2)
  | 0, t, ht, hn => by
    have := abs_le.1 ((norm_dkEdge_zero t).2.1.1 hn)
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ⟨by linarith [this.1], ht.2⟩, rfl⟩)))
  | 1, t, ht, _ => Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))
  | 2, t, ht, _ => Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
  | 3, t, ht, _ => Or.inl (Or.inr ⟨t, ht, rfl⟩)
  | 4, t, ht, hn => by
    have := abs_le.1 ((norm_dkEdge_four t).2.1.1 hn)
    exact Or.inr ⟨t, ⟨ht.1, by linarith [this.2]⟩, rfl⟩

/-- The part of the double kink in the closed disc: the inner parts of the two outer edges, the
middle edge and the two lobes. -/
theorem dkGraph_support_disc : dkGraph.support ∩ kinkPhi '' closedBall 0 1 =
    dkEdge 0 '' Icc (1 / 2) 1 ∪ dkEdge 1 '' Icc 0 1 ∪ dkEdge 2 '' Icc 0 1 ∪ dkEdge 3 '' Icc 0 1 ∪
      dkEdge 4 '' Icc 0 (1 / 2) := by
  ext y
  constructor
  · rintro ⟨⟨k, rfl⟩ | hy, hn⟩
    · rw [mem_kinkPhi_closedBall] at hn
      rcases norm_dkVtx k with h | h | h
      · rw [h] at hn; norm_num at hn
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩,
          (dkEdge_end (1, false)).trans (by rw [h]; simp [dkVtx, dkEndIdx])⟩)))
      · exact Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩,
          (dkEdge_end (3, false)).trans (by rw [h]; simp [dkVtx, dkEndIdx])⟩)
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      rw [mem_kinkPhi_closedBall] at hn
      rcases c with i | j
      · exact dkEdge_disc_subset i ht hn
      · exact j.elim0
  · rintro ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨dkEdge_mem_support ⟨by linarith [ht.1], ht.2⟩, dkEdge_zero_mem_disc ht⟩
    · exact ⟨dkEdge_mem_support ht, dkEdge_one_mem_disc ht⟩
    · exact ⟨dkEdge_mem_support ht, dkEdge_two_mem_disc ht⟩
    · exact ⟨dkEdge_mem_support ht, dkEdge_three_mem_disc ht⟩
    · exact ⟨dkEdge_mem_support ⟨ht.1, by linarith [ht.2]⟩, dkEdge_four_mem_disc ht⟩

/-- The part of the double kink in the closed disc is connected. -/
theorem isConnected_dkGraph_disc :
    IsConnected (dkGraph.support ∩ kinkPhi '' closedBall 0 1) := by
  rw [dkGraph_support_disc]
  have h0 : dkEdge 0 1 = -1 := (dkEdge_end (0, true)).trans (by simp [dkVtx, dkEndIdx])
  have h1 : dkEdge 1 0 = -1 := (dkEdge_end (1, false)).trans (by simp [dkVtx, dkEndIdx])
  have h2 : dkEdge 2 0 = -1 := (dkEdge_end (2, false)).trans (by simp [dkVtx, dkEndIdx])
  have h2' : dkEdge 2 1 = 1 := (dkEdge_end (2, true)).trans (by simp [dkVtx, dkEndIdx])
  have h3 : dkEdge 3 0 = 1 := (dkEdge_end (3, false)).trans (by simp [dkVtx, dkEndIdx])
  have h4 : dkEdge 4 0 = 1 := (dkEdge_end (4, false)).trans (by simp [dkVtx, dkEndIdx])
  have c0 : IsConnected (dkEdge 0 '' Icc (1 / 2) 1) :=
    (isConnected_Icc (by norm_num)).image _ (contDiff_dkEdge 0).continuous.continuousOn
  have c1 : IsConnected (dkEdge 1 '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (contDiff_dkEdge 1).continuous.continuousOn
  have c2 : IsConnected (dkEdge 2 '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (contDiff_dkEdge 2).continuous.continuousOn
  have c3 : IsConnected (dkEdge 3 '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (contDiff_dkEdge 3).continuous.continuousOn
  have c4 : IsConnected (dkEdge 4 '' Icc 0 (1 / 2)) :=
    (isConnected_Icc (by norm_num)).image _ (contDiff_dkEdge 4).continuous.continuousOn
  have c01 : IsConnected (dkEdge 0 '' Icc (1 / 2) 1 ∪ dkEdge 1 '' Icc 0 1) :=
    IsConnected.union ⟨-1, ⟨1, ⟨by norm_num, le_rfl⟩, h0⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, h1⟩⟩ c0 c1
  have c012 : IsConnected (dkEdge 0 '' Icc (1 / 2) 1 ∪ dkEdge 1 '' Icc 0 1 ∪ dkEdge 2 '' Icc 0 1) :=
    IsConnected.union ⟨-1, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, h1⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, h2⟩⟩ c01 c2
  have c0123 : IsConnected (dkEdge 0 '' Icc (1 / 2) 1 ∪ dkEdge 1 '' Icc 0 1 ∪
      dkEdge 2 '' Icc 0 1 ∪ dkEdge 3 '' Icc 0 1) :=
    IsConnected.union ⟨1, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, h2'⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, h3⟩⟩ c012 c3
  exact IsConnected.union ⟨1, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, h3⟩,
    ⟨0, ⟨le_rfl, by norm_num⟩, h4⟩⟩ c0123 c4

/-! ### Agreement with the arc off the open disc -/

/-- The flat strand has height `0`. -/
theorem bend_zero_left (x : ℝ) : bend 0 x = 0 := by simp [bend]

/-- Off the open disc, each edge of the double kink runs along the arc. -/
theorem dkEdge_agree : ∀ (i : Fin 5) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 2 ≤ ‖dkEdge i s‖ →
    ∃ ψ : ℝ → ℝ, ∃ ε > 0, StrictMonoOn ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) ∧
      MapsTo ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - ε) (s + ε), dkEdge i t = arcEdge (ψ t)
  | 0, s, hs, hn => by
    have hx : 2 ≤ |-3 + 2 * s| := not_lt.1 fun h => not_lt.2 hn ((norm_dkEdge_zero s).1.2 h)
    have hs3 : s ≤ 1 / 2 := by rcases le_abs.1 hx with h | h <;> linarith [hs.2]
    have key := graph_agree (f := dkHeight 1 0) (g := bend 0) (a := -3) (ℓ := 2) (a' := -3)
      (ℓ' := 6) (s := s) (ε := 1 / 8) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 3 / 2 ≤ |-3 + 2 * t| := by rw [abs_of_neg (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [dkHeight_of_le 1 0 h1, bend_zero_left]⟩
    exact ⟨_, 1 / 8, by norm_num, key.1, key.2.1, key.2.2⟩
  | 1, s, hs, hn => absurd hn (not_le.2 (norm_lobeAt_lt (by norm_num) hs))
  | 2, s, hs, hn => absurd hn (not_le.2 (norm_dkEdge_two_lt hs))
  | 3, s, hs, hn => absurd hn (not_le.2 (norm_lobeAt_lt (by norm_num) hs))
  | 4, s, hs, hn => by
    have hx : 2 ≤ |1 + 2 * s| := not_lt.1 fun h => not_lt.2 hn ((norm_dkEdge_four s).1.2 h)
    have hs3 : 1 / 2 ≤ s := by rcases le_abs.1 hx with h | h <;> linarith [hs.1]
    have key := graph_agree (f := dkHeight 0 (-1)) (g := bend 0) (a := 1) (ℓ := 2) (a' := -3)
      (ℓ' := 6) (s := s) (ε := 1 / 8) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 3 / 2 ≤ |1 + 2 * t| := by rw [abs_of_pos (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [dkHeight_of_le 0 (-1) h1, bend_zero_left]⟩
    exact ⟨_, 1 / 8, by norm_num, key.1, key.2.1, key.2.2⟩

/-- Off the open disc, the arc runs along an outer edge of the double kink. -/
theorem arcEdge_agree_dk {s : ℝ} (hn : 2 ≤ ‖arcEdge s‖) :
    ∃ i : Fin 5, ∃ ψ : ℝ → ℝ, ∃ ε > 0, StrictMonoOn ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) ∧
      MapsTo ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - ε) (s + ε), arcEdge t = dkEdge i (ψ t) := by
  have hx : 2 ≤ |-3 + 6 * s| := not_lt.1 fun h => not_lt.2 hn ((norm_arcEdge s).1.2 h)
  rcases le_abs.1 hx with hpos | hneg
  · have key := graph_agree (f := bend 0) (g := dkHeight 0 (-1)) (a := -3) (ℓ := 6) (a' := 1)
      (ℓ' := 2) (s := s) (ε := 1 / 24) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 3 / 2 ≤ |-3 + 6 * t| := by rw [abs_of_pos (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [dkHeight_of_le 0 (-1) h1, bend_zero_left]⟩
    exact ⟨4, _, 1 / 24, by norm_num, key.1, key.2.1, key.2.2⟩
  · have key := graph_agree (f := bend 0) (g := dkHeight 1 0) (a := -3) (ℓ := 6) (a' := -3)
      (ℓ' := 2) (s := s) (ε := 1 / 24) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 3 / 2 ≤ |-3 + 6 * t| := by rw [abs_of_neg (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [dkHeight_of_le 1 0 h1, bend_zero_left]⟩
    exact ⟨0, _, 1 / 24, by norm_num, key.1, key.2.1, key.2.2⟩

/-- Off the open disc, the cells of the double kink run along the arc. -/
theorem dk_cellsAgree : CellsAgreeOff (kinkPhi '' ball 0 1) dkGraph arcGraph := by
  rintro (i | j) s hs hS
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change dkEdge i s ∉ _ at hS
    rw [mem_kinkPhi_ball, not_lt] at hS
    obtain ⟨ψ, ε, hε, h1, h2, h3⟩ := dkEdge_agree i hs hS
    exact ⟨.inl (0 : Fin 1), false, ψ, ε, hε, h1, h2, h3, fun _ => rfl⟩
  · exact j.elim0

/-- Off the open disc, the arc runs along the cells of the double kink. -/
theorem arc_cellsAgree_dk : CellsAgreeOff (kinkPhi '' ball 0 1) arcGraph dkGraph := by
  rintro (i | j) s - hS
  · change arcEdge s ∉ _ at hS
    rw [mem_kinkPhi_ball, not_lt] at hS
    obtain ⟨k, ψ, ε, hε, h1, h2, h3⟩ := arcEdge_agree_dk hS
    exact ⟨.inl k, false, ψ, ε, hε, h1, h2, h3, fun _ => rfl⟩
  · exact j.elim0

/-- Off the open disc, the double kink and the arc have the same vertices, `-3` and `3`. -/
theorem dk_V_sdiff : dkGraph.V \ kinkPhi '' ball 0 1 = arcGraph.V \ kinkPhi '' ball 0 1 := by
  ext y
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    refine ⟨?_, hk⟩
    rw [mem_kinkPhi_ball] at hk
    fin_cases k
    · exact ⟨0, by simp [arcVtx, dkVtx]⟩
    · exact absurd (by simp [dkVtx]) hk
    · exact absurd (by simp [dkVtx]) hk
    · exact ⟨1, by simp [arcVtx, dkVtx]⟩
  · rintro ⟨⟨k, rfl⟩, hk⟩
    refine ⟨?_, hk⟩
    fin_cases k
    · exact ⟨0, by simp [arcVtx, dkVtx]⟩
    · exact ⟨3, by simp [arcVtx, dkVtx]⟩

/-- The double kink and the arc agree off the open disc of radius `2`, each way. -/
theorem agreesOff_dk_arc :
    LabeledManifoldGraph.AgreesOff (kinkPhi '' ball 0 1) dkGraph arcGraph ∧
      LabeledManifoldGraph.AgreesOff (kinkPhi '' ball 0 1) arcGraph dkGraph :=
  agreesOff_of dk_V_sdiff dk_cellsAgree arc_cellsAgree_dk

/-- Each point where the double kink meets the circle of radius `2` is a limit of points of the
double kink outside the closed disc. -/
theorem dkGraph_crosses : ∀ y ∈ dkGraph.support ∩ kinkPhi '' sphere 0 1,
    y ∈ closure (dkGraph.support \ kinkPhi '' closedBall 0 1) := by
  intro y hy
  rw [dkGraph_support_rim] at hy
  have cover : ∀ x : ℝ, 2 < |x| → |x| ≤ 3 → (x : ℂ) ∈ dkGraph.support := by
    intro x h2 h3
    rcases lt_or_ge x 0 with hneg | hpos
    · rw [abs_of_neg hneg] at h2 h3
      have := dkEdge_mem_support (i := 0) (t := (x + 3) / 2) ⟨by linarith, by linarith⟩
      have he : dkEdge 0 ((x + 3) / 2) = (x : ℂ) := by
        show graphPt (dkHeight 1 0) (-3 + 2 * ((x + 3) / 2)) = (x : ℂ)
        rw [show -3 + 2 * ((x + 3) / 2) = x by ring,
          graphPt_dkHeight_of_le 1 0 (by rw [abs_of_neg hneg]; linarith)]
      rwa [he] at this
    · rw [abs_of_nonneg hpos] at h2 h3
      have := dkEdge_mem_support (i := 4) (t := (x - 1) / 2) ⟨by linarith, by linarith⟩
      have he : dkEdge 4 ((x - 1) / 2) = (x : ℂ) := by
        show graphPt (dkHeight 0 (-1)) (1 + 2 * ((x - 1) / 2)) = (x : ℂ)
        rw [show 1 + 2 * ((x - 1) / 2) = x by ring,
          graphPt_dkHeight_of_le 0 (-1) (by rw [abs_of_nonneg hpos]; linarith)]
      rwa [he] at this
  have key : ∀ a : ℝ, |a| = 2 →
      (a : ℂ) ∈ closure (dkGraph.support \ kinkPhi '' closedBall 0 1) := by
    intro a ha
    have hcont : Continuous (fun x : ℝ => ((a * x : ℝ) : ℂ)) := by fun_prop
    have ht : Filter.Tendsto (fun x : ℝ => ((a * x : ℝ) : ℂ)) (nhdsWithin 1 (Ioi 1))
        (nhds (a : ℂ)) := by
      have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa using h1
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 3 / 2 by norm_num)] with x hx
    have hax : |a * x| = 2 * x := by rw [abs_mul, ha, abs_of_pos (by linarith [hx.1])]
    refine ⟨cover _ (by rw [hax]; linarith [hx.1]) (by rw [hax]; linarith [hx.2]), fun hm => ?_⟩
    rw [mem_kinkPhi_closedBall, Complex.norm_real, Real.norm_eq_abs, hax] at hm
    linarith [hx.1]
  rcases hy with rfl | rfl
  · simpa using key (-2) (by norm_num)
  · simpa using key 2 (by norm_num)

/-! ### The signs of the two lobes in the chart `kinkPhi` -/

/-- The derivative of the scaling `kinkPhi` is multiplication by `2`. -/
theorem mfderiv_kinkPhi (z a : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) kinkPhi z a : ℂ) = (2 : ℝ) • a := by
  have h : HasFDerivAt kinkPhi ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := by
    have h1 : HasFDerivAt (fun w : ℂ => (2 : ℝ) • w) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_smul (2 : ℝ)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    show 2 * w = (2 : ℝ) • w
    rw [Complex.real_smul]; norm_num
  rw [mfderiv_eq_fderiv, h.fderiv]
  rfl

/-- The outward tangents of a lobe of the double kink. -/
theorem outTangent_dkEdge_lobe {ℓ : Fin 5} (hℓ : ℓ = 1 ∨ ℓ = 3) :
    outTangent (dkEdge ℓ) false = ⟨3, 3⟩ ∧ outTangent (dkEdge ℓ) true = ⟨-3, 3⟩ := by
  rcases hℓ with rfl | rfl
  · exact ⟨outTangent_dkEdge (1, false) (by decide), outTangent_dkEdge (1, true) (by decide)⟩
  · exact ⟨outTangent_dkEdge (3, false) (by decide), outTangent_dkEdge (3, true) (by decide)⟩

/-- The sign of a lobe of the double kink read in the chart `kinkPhi`: if `kinkPhi` carries `a`
to the outward tangent at the start of the lobe, reversed when `o` is false, and `b` to the
velocity at its end, then `a × b` is negative for `o` true and positive for `o` false. -/
theorem dk_lobe_sign {ℓ : Fin 5} (hℓ : ℓ = 1 ∨ ℓ = 3) (o : Bool) {z a b : ℂ}
    (ha : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) kinkPhi z a : ℂ) =
      (if o then 1 else -1 : ℝ) • outTangent (dkEdge ℓ) false)
    (hb : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) kinkPhi z b : ℂ) = -outTangent (dkEdge ℓ) true) :
    SignType.sign (a.re * b.im - a.im * b.re) = if o then -1 else 1 := by
  obtain ⟨hf, ht⟩ := outTangent_dkEdge_lobe hℓ
  rw [mfderiv_kinkPhi, hf] at ha
  rw [mfderiv_kinkPhi, ht] at hb
  replace ha : (2 : ℝ) • a = (if o then 1 else -1 : ℝ) • (⟨3, 3⟩ : ℂ) := ha
  replace hb : (2 : ℝ) • b = -(⟨-3, 3⟩ : ℂ) := hb
  rw [Complex.ext_iff] at ha hb
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.neg_re, Complex.neg_im]
    at ha hb
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨ha1, ha2⟩ := ha
  cases o
  · have : a.re * b.im - a.im * b.re = 9 / 2 := by
      simp only [Bool.false_eq_true, if_false] at ha1 ha2
      nlinarith
    rw [this, sign_pos (by norm_num)]
    rfl
  · have : a.re * b.im - a.im * b.re = -(9 / 2) := by
      simp only [if_true] at ha1 ha2
      nlinarith
    rw [this, sign_neg (by norm_num)]
    rfl

/-- The vectors that realise the sign of a lobe of the double kink in the chart `kinkPhi`. -/
theorem dk_lobe_vectors {ℓ : Fin 5} (hℓ : ℓ = 1 ∨ ℓ = 3) (o : Bool) (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) kinkPhi z ((if o then 1 else -1 : ℝ) • (⟨3 / 2, 3 / 2⟩ : ℂ)) : ℂ) =
        (if o then 1 else -1 : ℝ) • outTangent (dkEdge ℓ) false ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) kinkPhi z (⟨3 / 2, -3 / 2⟩ : ℂ) : ℂ) =
        -outTangent (dkEdge ℓ) true := by
  obtain ⟨hf, ht⟩ := outTangent_dkEdge_lobe hℓ
  rw [mfderiv_kinkPhi, mfderiv_kinkPhi, hf, ht]
  refine ⟨show (2 : ℝ) • (if o then 1 else -1 : ℝ) • (⟨3 / 2, 3 / 2⟩ : ℂ) =
    (if o then 1 else -1 : ℝ) • (⟨3, 3⟩ : ℂ) from ?_,
    show (2 : ℝ) • (⟨3 / 2, -3 / 2⟩ : ℂ) = -(⟨-3, 3⟩ : ℂ) from ?_⟩
  · cases o <;> apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Bool.false_eq_true, if_false,
        if_true] <;> norm_num
  · apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.neg_re, Complex.neg_im] <;>
      norm_num

end ManifoldGraph.KinkModel
