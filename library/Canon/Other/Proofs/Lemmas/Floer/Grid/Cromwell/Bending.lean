import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.AnnularCoordinates
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Tilt
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.UnitFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bending the plane of a grid diagram round a cylinder

The coordinates are permuted, the plane is bent a little and then nearly all the way round: the
columns become directions from an axis, the rows the distance along it and the height the distance
from it, counted from the radius `2`.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The column coordinate of the piece of the grid link in a column. -/
def planarX (i : Fin n) (f : ℝ) : ℝ := i + ((G.componentPerm i : ℝ) - i) * horizontalTime f

theorem hasDerivAt_planarX (i : Fin n) (f : ℝ) : HasDerivAt (G.planarX i)
    (((G.componentPerm i : ℝ) - i) * deriv horizontalTime f) f :=
  ((hasDerivAt_horizontalTime f).const_mul _).const_add _

theorem planarX_contDiff (i : Fin n) : ContDiff ℝ ∞ (G.planarX i) :=
  contDiff_const.add (contDiff_const.mul horizontalTime_contDiff)

theorem planarX_mem (i : Fin n) (f : ℝ) : G.planarX i f ∈ Ico (0 : ℝ) n := by
  have h := horizontalTime_mem f
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : (G.componentPerm i : ℝ) + 1 ≤ n := by exact_mod_cast (G.componentPerm i).isLt
  have h₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h₁ : (0 : ℝ) ≤ G.componentPerm i := Nat.cast_nonneg _
  simp only [planarX, mem_Ico]
  constructor <;> nlinarith [h.1, h.2]

theorem planarX_of_le_half (i : Fin n) {f : ℝ} (h : f ≤ 1 / 2) : G.planarX i f = i := by
  simp [planarX, horizontalTime_of_le_half h]

theorem planarX_of_one_le (i : Fin n) {f : ℝ} (h : 1 ≤ f) :
    G.planarX i f = G.componentPerm i := by
  simp [planarX, horizontalTime_of_one_le h]

/-- The velocity of the piece in a column does not vanish. -/
theorem planar_velocity_ne_zero (i : Fin n) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1)
    (hx : ((G.componentPerm i : ℝ) - i) * deriv horizontalTime f = 0)
    (hy : deriv (G.annularY i) f = 0) (hz : 2 * π * cos (2 * π * f) = 0) : False := by
  rcases eq_or_eq_of_cos_two_pi_mul_eq_zero hf (by simpa [pi_ne_zero] using hz) with rfl | rfl
  · exact G.deriv_annularY_quarter i hy
  · exact mul_ne_zero (sub_ne_zero.2 fun e => G.componentPerm_ne i (natCast_fin_inj.1 e))
      (deriv_horizontalTime_pos (by norm_num) (by norm_num)).ne' hx

/-- A family of maps of space, given in coordinates, which is injective with injective
differential on the box of an `n`-by-`n` diagram. -/
structure IsBend (n : ℕ) (Φ : ℝ × ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  injective : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y z x' y' z' : ℝ, x ∈ Ico (0 : ℝ) n →
    x' ∈ Ico (0 : ℝ) n → z ∈ Icc (-1 : ℝ) 1 → z' ∈ Icc (-1 : ℝ) 1 →
    Φ (u, x, y, z) = Φ (u, x', y', z') → x = x' ∧ y = y' ∧ z = z'
  regular : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (x y z : ℝ → ℝ) (a b c f : ℝ), HasDerivAt x a f →
    HasDerivAt y b f → HasDerivAt z c f → x f ∈ Ico (0 : ℝ) n → z f ∈ Icc (-1 : ℝ) 1 →
    HasDerivAt (fun t => Φ (u, x t, y t, z t)) 0 f → a = 0 ∧ b = 0 ∧ c = 0

/-- The piece of a column bent by a family of maps. -/
def bentPiece (Φ : ℝ × ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Φ (p.1, G.planarX i p.2, G.annularY i p.2, sin (2 * π * p.2))

theorem isUnitFamily_bentPiece {Φ : ℝ × ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsBend n Φ) : G.IsUnitFamily (G.bentPiece Φ)
      fun i p => Φ (p.1, (G.componentPerm i : ℝ), (G.O i : ℝ), sin (2 * π * p.2)) where
  smooth i p _ := by
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (2 * π * p.2) := by fun_prop
    exact (hΦ.smooth.comp (contDiff_fst.prodMk (((G.planarX_contDiff i).comp contDiff_snd).prodMk
      (((G.annularY_contDiff i).comp contDiff_snd).prodMk hz)))).contDiffAt
  smooth_joint i p _ := (hΦ.smooth.comp (by fun_prop)).contDiffAt
  after i u _ ε hε := by
    have hs : sin (2 * π * (1 + ε)) = sin (2 * π * ε) := by
      rw [show 2 * π * (1 + ε) = 2 * π * ε + 2 * π by ring, sin_add_two_pi]
    simp only [bentPiece, hs, G.planarX_of_one_le i (by linarith [hε.1] : (1 : ℝ) ≤ 1 + ε),
      G.annularY_of_half_le i (by linarith [hε.1] : (1 / 2 : ℝ) ≤ 1 + ε)]
  before i u _ ε hε := by
    simp only [bentPiece, G.planarX_of_le_half _ (by linarith [hε.2] : ε ≤ 1 / 2),
      G.annularY_of_nonpos _ hε.2, X_componentPerm]
  injective u hu i j f hf g hg h := by
    obtain ⟨hx, hy, hz⟩ := hΦ.injective u hu _ _ _ _ _ _ (G.planarX_mem i f) (G.planarX_mem j g)
      ⟨neg_one_le_sin _, sin_le_one _⟩ ⟨neg_one_le_sin _, sin_le_one _⟩ h
    have key : ∀ k, ∀ t ∈ Ico (0 : ℝ) 1, G.strand k t =
        !₂[G.planarX k t, G.annularY k t, sin (2 * π * t)] := fun k t ht => by
      simp [strand, columnAt, planarX, annularY, horizontalTime, Int.floor_eq_zero_iff.2 ht,
        Int.fract_eq_self.2 ⟨ht.1, ht.2⟩]
    obtain ⟨hcol, hfr⟩ := G.strand_eq_imp (b := i) (b' := j) (s := f) (s' := g)
      (by rw [key i f hf, key j g hg, hx, hy, hz])
    simp only [columnAt, Int.floor_eq_zero_iff.2 hf, Int.floor_eq_zero_iff.2 hg, zpow_zero,
      Equiv.Perm.one_apply] at hcol
    rw [Int.fract_eq_self.2 ⟨hf.1, hf.2⟩, Int.fract_eq_self.2 ⟨hg.1, hg.2⟩] at hfr
    exact ⟨hcol, hfr⟩
  regular u hu i f hf h := by
    have hd : DifferentiableAt ℝ (fun t => G.bentPiece Φ i (u, t)) f := by
      refine ((hΦ.smooth.comp (contDiff_const.prodMk ((G.planarX_contDiff i).prodMk
        ((G.annularY_contDiff i).prodMk ?_)))).differentiable (by simp)) f
      fun_prop
    have := h ▸ hd.hasDerivAt
    obtain ⟨hx, hy, hz⟩ := hΦ.regular u hu (G.planarX i) (G.annularY i)
      (fun t => sin (2 * π * t)) _ _ _ f (G.hasDerivAt_planarX i f) (G.hasDerivAt_annularY i f)
      (hasDerivAt_sin_two_pi_mul f) (G.planarX_mem i f) ⟨neg_one_le_sin _, sin_le_one _⟩ this
    exact G.planar_velocity_ne_zero i hf hx hy hz

/-! ### The four families -/

/-- The coordinates move one place on. -/
def permuteBend (p : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - p.1) * p.2.1 + p.1 * p.2.2.2, (1 - p.1) * p.2.2.1 + p.1 * p.2.1,
    (1 - p.1) * p.2.2.2 + p.1 * p.2.2.1]

/-- The plane is moved to the distance `2` from the axis and shrunk. -/
def shrinkBend (n : ℕ) (p : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2.2.2 + 2 * p.1, p.2.1 * ((1 - p.1) + p.1 / n * (2 + p.2.2.2)), p.2.2.1]

/-- The plane is bent a little. -/
def smallBend (n : ℕ) (p : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + p.2.2.2) * ((1 - p.1) + p.1 * cos (p.2.1 / n)),
    (2 + p.2.2.2) * ((1 - p.1) * (p.2.1 / n) + p.1 * sin (p.2.1 / n)), p.2.2.1]

/-- The angle of a column while the plane is bent round the cylinder. -/
def bendAngle (n : ℕ) (u x : ℝ) : ℝ := ((1 - u) / n + u * (2 * π) / n) * (x + u / 2)

/-- The plane is bent round the cylinder. -/
def roundBend (n : ℕ) (p : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + p.2.2.2) * cos (bendAngle n p.1 p.2.1),
    (2 + p.2.2.2) * sin (bendAngle n p.1 p.2.1), p.2.2.1]

theorem hasDerivAt_coord {F : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ} (h : HasDerivAt F 0 f)
    (k : Fin 3) : HasDerivAt (fun t => F t k) 0 f := by
  simpa [Function.comp_def] using
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt f h

/-- A point given by a distance and an angle stands still only if both do. -/
theorem polar_velocity_eq_zero {r θ : ℝ → ℝ} {a b f : ℝ} (hr : HasDerivAt r b f)
    (hθ : HasDerivAt θ a f) (hr₀ : r f ≠ 0) (h₀ : HasDerivAt (fun t => r t * cos (θ t)) 0 f)
    (h₁ : HasDerivAt (fun t => r t * sin (θ t)) 0 f) : b = 0 ∧ a = 0 := by
  have e₀ := h₀.unique (hr.fun_mul hθ.cos)
  have e₁ := h₁.unique (hr.fun_mul hθ.sin)
  have hb : b = 0 := by
    linear_combination -cos (θ f) * e₀ - sin (θ f) * e₁ - b * sin_sq_add_cos_sq (θ f)
  have ha : r f * a = 0 := by
    linear_combination sin (θ f) * e₀ - cos (θ f) * e₁ - r f * a * sin_sq_add_cos_sq (θ f)
  exact ⟨hb, (mul_eq_zero.1 ha).resolve_left hr₀⟩

theorem isBend_permute (n : ℕ) : IsBend n permuteBend where
  smooth := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [permuteBend] <;> fun_prop
  injective u hu x y z x' y' z' _ _ _ _ h := by
    have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [permuteBend, Matrix.cons_val] at h₀ h₁ h₂
    have hdet : 0 < (1 - u) ^ 3 + u ^ 3 := by
      nlinarith [hu.1, hu.2, sq_nonneg (u - 1 / 2)]
    refine ⟨mul_left_cancel₀ hdet.ne' ?_, mul_left_cancel₀ hdet.ne' ?_,
      mul_left_cancel₀ hdet.ne' ?_⟩
    · linear_combination (1 - u) ^ 2 * h₀ + u ^ 2 * h₁ - u * (1 - u) * h₂
    · linear_combination -(u * (1 - u)) * h₀ + (1 - u) ^ 2 * h₁ + u ^ 2 * h₂
    · linear_combination u ^ 2 * h₀ - u * (1 - u) * h₁ + (1 - u) ^ 2 * h₂
  regular u hu x y z a b c f hx hy hz _ _ h := by
    have h₀ := (hasDerivAt_coord h 0)
    have h₁ := (hasDerivAt_coord h 1)
    have h₂ := (hasDerivAt_coord h 2)
    simp only [permuteBend, Matrix.cons_val] at h₀ h₁ h₂
    have e₀ := h₀.unique ((hx.const_mul (1 - u)).fun_add (hz.const_mul u))
    have e₁ := h₁.unique ((hy.const_mul (1 - u)).fun_add (hx.const_mul u))
    have e₂ := h₂.unique ((hz.const_mul (1 - u)).fun_add (hy.const_mul u))
    have hdet : 0 < (1 - u) ^ 3 + u ^ 3 := by
      nlinarith [hu.1, hu.2, sq_nonneg (u - 1 / 2)]
    refine ⟨mul_left_cancel₀ hdet.ne' ?_, mul_left_cancel₀ hdet.ne' ?_,
      mul_left_cancel₀ hdet.ne' ?_⟩
    · linear_combination -(1 - u) ^ 2 * e₀ - u ^ 2 * e₁ + u * (1 - u) * e₂
    · linear_combination u * (1 - u) * e₀ - (1 - u) ^ 2 * e₁ - u ^ 2 * e₂
    · linear_combination -u ^ 2 * e₀ + u * (1 - u) * e₁ - (1 - u) ^ 2 * e₂

theorem shrink_pos (hn : 0 < n) {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 < (1 - u) + u / n * (2 + z) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases hu.2.eq_or_lt with rfl | h
  · have : 0 < 2 + z := by linarith [hz.1]
    rw [sub_self, zero_add]
    positivity
  · have : 0 ≤ u / n * (2 + z) := mul_nonneg (div_nonneg hu.1 (by linarith)) (by linarith [hz.1])
    linarith

theorem isBend_shrink (hn : 0 < n) : IsBend n (shrinkBend n) where
  smooth := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [shrinkBend] <;> fun_prop
  injective u hu x y z x' y' z' _ _ hz _ h := by
    have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [shrinkBend, Matrix.cons_val] at h₀ h₁ h₂
    obtain rfl : z = z' := by linarith
    refine ⟨mul_right_cancel₀ ?_ h₁, h₂, rfl⟩
    exact (shrink_pos hn hu hz).ne'
  regular u hu x y z a b c f hx hy hz _ hzf h := by
    have h₀ := (hasDerivAt_coord h 0)
    have h₁ := (hasDerivAt_coord h 1)
    have h₂ := (hasDerivAt_coord h 2)
    simp only [shrinkBend, Matrix.cons_val] at h₀ h₁ h₂
    have e₀ := h₀.unique (hz.add_const (2 * u))
    have e₁ := h₁.unique (hx.fun_mul (((hz.const_add 2).const_mul (u / n)).const_add (1 - u)))
    subst e₀
    simp only [mul_zero, add_zero] at e₁
    exact ⟨(mul_eq_zero.1 e₁.symm).resolve_right (shrink_pos hn hu hzf).ne',
      (h₂.unique hy).symm, rfl⟩

theorem div_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) n) : x / n ∈ Ico (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := hx.1.trans_lt hx.2
  exact ⟨div_nonneg hx.1 hn.le, (div_lt_one hn).2 hx.2⟩

theorem smallBend_pos {u φ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hφ : φ ∈ Ico (0 : ℝ) 1) :
    0 < (1 - u) + u * cos φ := by
  have hc : 0 < cos φ :=
    cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2, pi_gt_three]⟩
  rcases hu.2.eq_or_lt with rfl | h
  · simpa using hc
  · linarith [mul_nonneg hu.1 hc.le]

/-- The slope of a slightly bent ray grows with the column. -/
theorem smallBend_det_pos {u φ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hφ : φ ∈ Ico (0 : ℝ) 1) :
    0 < ((1 - u) + u * cos φ) ^ 2 + ((1 - u) * φ + u * sin φ) * (u * sin φ) := by
  have hs : 0 ≤ sin φ :=
    sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, pi_gt_three])
  have h₁ : 0 ≤ 1 - u := by linarith [hu.2]
  have := smallBend_pos hu hφ
  have := hφ.1
  have := hu.1
  positivity

theorem slope_strictMonoOn {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun φ => ((1 - u) * φ + u * sin φ) / ((1 - u) + u * cos φ)) (Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun φ hφ => (smallBend_pos hu hφ).ne') fun φ hφ => ?_
  have hφ' : φ ∈ Ico (0 : ℝ) 1 := interior_subset hφ
  rw [((((hasDerivAt_id' φ).const_mul (1 - u)).fun_add ((hasDerivAt_sin φ).const_mul u)).fun_div
    (((hasDerivAt_cos φ).const_mul u).const_add (1 - u)) (smallBend_pos hu hφ').ne').deriv]
  refine div_pos ?_ (pow_pos (smallBend_pos hu hφ') 2)
  linarith [smallBend_det_pos hu hφ']

theorem isBend_small (hn : 0 < n) : IsBend n (smallBend n) where
  smooth := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [smallBend] <;> fun_prop
  injective u hu x y z x' y' z' hx hx' hz hz' h := by
    have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [smallBend, Matrix.cons_val] at h₀ h₁ h₂
    have hr : 0 < 2 + z := by linarith [hz.1]
    have hr' : 0 < 2 + z' := by linarith [hz'.1]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hp := smallBend_pos hu (div_mem_Ico hx)
    have hp' := smallBend_pos hu (div_mem_Ico hx')
    have hxx : x = x' := by
      refine (div_left_inj' hn').1 ((slope_strictMonoOn hu).injOn (div_mem_Ico hx)
        (div_mem_Ico hx') ?_)
      rw [← mul_div_mul_left _ _ hr.ne', h₁, h₀, mul_div_mul_left _ _ hr'.ne']
    subst hxx
    exact ⟨rfl, h₂, by linarith [mul_right_cancel₀ hp.ne' h₀]⟩
  regular u hu x y z a b c f hx hy hz hxf hzf h := by
    have h₀ := (hasDerivAt_coord h 0)
    have h₁ := (hasDerivAt_coord h 1)
    have h₂ := (hasDerivAt_coord h 2)
    simp only [smallBend, Matrix.cons_val] at h₀ h₁ h₂
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have e₀ := h₀.unique ((hz.const_add 2).fun_mul
      (((hx.div_const (n : ℝ)).cos.const_mul u).const_add (1 - u)))
    have e₁ := h₁.unique ((hz.const_add 2).fun_mul
      (((hx.div_const (n : ℝ)).const_mul (1 - u)).fun_add
        ((hx.div_const (n : ℝ)).sin.const_mul u)))
    have hφ := div_mem_Ico hxf
    have hr : 0 < 2 + z f := by linarith [hzf.1]
    have ha : a / n = 0 := by
      refine ((mul_eq_zero.1 ?_).resolve_right (mul_pos hr (smallBend_det_pos hu hφ)).ne')
      linear_combination (((1 - u) * (x f / n) + u * sin (x f / n))) * e₀ -
        ((1 - u) + u * cos (x f / n)) * e₁
    obtain rfl : a = 0 := (div_eq_zero_iff.1 ha).resolve_right hn'
    simp only [zero_div, mul_zero, add_zero] at e₀
    exact ⟨rfl, (h₂.unique hy).symm,
      (mul_eq_zero.1 e₀.symm).resolve_right (smallBend_pos hu hφ).ne'⟩

theorem bendRate_mem (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - u) / n + u * (2 * π) / n ∧ ((1 - u) / n + u * (2 * π) / n) * n ≤ 2 * π := by
  have h : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp := pi_gt_three
  constructor
  · rw [← add_div]
    exact div_pos (by nlinarith [hu.1, hu.2]) h
  · rw [← add_div, div_mul_cancel₀ _ h.ne']
    nlinarith [hu.1, hu.2]

theorem isBend_round (hn : 0 < n) : IsBend n (roundBend n) where
  smooth := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [roundBend, bendAngle] <;> fun_prop
  injective u hu x y z x' y' z' hx hx' hz hz' h := by
    have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [roundBend, Matrix.cons_val] at h₀ h₁ h₂
    obtain ⟨hzz, k, hk⟩ := (PolarGraphs.polarPoint_eq_iff (s := bendAngle n u x / (2 * π))
      (t := bendAngle n u x' / (2 * π)) (show 0 < 2 + z by linarith [hz.1])
      (show 0 < 2 + z' by linarith [hz'.1])).1
      (by simp [polarPoint, mul_div_cancel₀ _ two_pi_pos.ne', h₀, h₁])
    simp only [bendAngle] at hk
    obtain ⟨hl, hl'⟩ := bendRate_mem hn hu
    set l := (1 - u) / n + u * (2 * π) / n
    have hp := pi_pos
    field_simp at hk
    have g₀ : l * (x - x') < 2 * π :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith [hx.2, hx'.1]) hl) hl'
    have g₁ : l * (x' - x) < 2 * π :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith [hx'.2, hx.1]) hl) hl'
    have h₃ : (k : ℝ) < 1 := by nlinarith
    have h₄ : (-1 : ℝ) < k := by nlinarith
    obtain rfl : k = 0 := by
      have : k < 1 := by exact_mod_cast h₃
      have : -1 < k := by exact_mod_cast h₄
      omega
    have hxx : l * (x + u / 2) = l * (x' + u / 2) := by
      push_cast at hk
      linarith
    exact ⟨by linarith [mul_left_cancel₀ hl.ne' hxx], h₂, by linarith⟩
  regular u hu x y z a b c f hx hy hz hxf hzf h := by
    have h₀ := (hasDerivAt_coord h 0)
    have h₁ := (hasDerivAt_coord h 1)
    have h₂ := (hasDerivAt_coord h 2)
    simp only [roundBend, bendAngle, Matrix.cons_val] at h₀ h₁ h₂
    obtain ⟨hc, ha⟩ := polar_velocity_eq_zero (hz.const_add 2)
      ((hx.add_const (u / 2)).const_mul ((1 - u) / n + u * (2 * π) / n))
      (by linarith [hzf.1] : 2 + z f ≠ 0) h₀ h₁
    exact ⟨(mul_eq_zero.1 ha).resolve_left (bendRate_mem hn hu).1.ne', (h₂.unique hy).symm, hc⟩

theorem unitCurve_planar (c : G.Component) (t : ℝ) :
    G.unitCurve (fun i f => G.bentPiece permuteBend i (0, f)) c t = G.componentCurve c t := by
  simp only [unitCurve, bentPiece, permuteBend, componentCurve, strand, planarX, annularY,
    horizontalTime, sin_two_pi_mul_fract]
  ext k
  fin_cases k <;> simp

/-- The grid link is isotopic to the grid bent round the cylinder. -/
theorem exists_link_bent : ∃ (L : Link) (e : G.Component ≃ Fin L.numComponents),
    (∀ c t, L.curve (e c) t = G.unitCurve (fun i f => G.bentPiece (roundBend n) i (1, f)) c t) ∧
      G.link.IsIsotopic L := by
  have h₁ := G.isUnitFamily_bentPiece (isBend_permute n)
  have h₂ := G.isUnitFamily_bentPiece (isBend_shrink G.pos)
  have h₃ := G.isUnitFamily_bentPiece (isBend_small G.pos)
  have h₄ := G.isUnitFamily_bentPiece (isBend_round G.pos)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 G.pos.ne'
  obtain ⟨L₁, e₁, hL₁⟩ := h₁.exists_link 1
  obtain ⟨L₂, e₂, hL₂⟩ := h₂.exists_link 1
  obtain ⟨L₃, e₃, hL₃⟩ := h₃.exists_link 1
  obtain ⟨L₄, e₄, hL₄⟩ := h₄.exists_link 1
  simp only [smoothTransition.one] at hL₁ hL₂ hL₃ hL₄
  refine ⟨L₄, e₄, hL₄, ?_⟩
  have join : ∀ {Φ Ψ : ℝ × ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ x y z, Φ (1, x, y, z) = Ψ (0, x, y, z)) → ∀ c t,
      G.unitCurve (fun i f => G.bentPiece Φ i (1, f)) c t =
        G.unitCurve (fun i f => G.bentPiece Ψ i (0, f)) c t := fun h c t => h _ _ _
  refine (h₁.isIsotopic (Fintype.equivFin G.Component) e₁ (fun c t => ?_) hL₁).trans
    ((h₂.isIsotopic e₁ e₂ (fun c t => ?_) hL₂).trans
      ((h₃.isIsotopic e₂ e₃ (fun c t => ?_) hL₃).trans
        (h₄.isIsotopic e₃ e₄ (fun c t => ?_) hL₄)))
  · rw [unitCurve_planar]
    show G.componentCurve _ t = _
    exact congrArg (fun d => G.componentCurve d t) (Equiv.symm_apply_apply _ c)
  · rw [hL₁]
    exact join (fun x y z => by ext k; fin_cases k <;> simp [permuteBend, shrinkBend]) c t
  · rw [hL₂]
    exact join (fun x y z => by
      ext k; fin_cases k <;> simp [shrinkBend, smallBend] <;> ring) c t
  · rw [hL₃]
    exact join (fun x y z => by
      ext k; fin_cases k <;> simp [smallBend, roundBend, bendAngle, inv_mul_eq_div]) c t

end Canon.GridDiagram
