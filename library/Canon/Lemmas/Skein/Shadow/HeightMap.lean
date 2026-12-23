/-
The vertical affine map which puts the heights of a crossing of a diagram in standard form.
-/
import Canon.Lemmas.Skein.Shadow.FibreMap
import Canon.Lemmas.Diagram.LatticeStraighten

/-!
# The vertical map at a crossing

At a crossing of a diagram of a framed link of the thickened torus, in the coordinates of the
universal cover, two strands pass over the same point of the plane at different heights.  This
file builds a diffeomorphism of `ℝ³` which keeps the shadows, commutes with the lattice
`ℤ² × 0`, is affine and increasing on every vertical line, and carries the heights of the two
strands near the crossing to the heights `hill` and `-hill` of the standard crossing
(`Skein.crossingTangle`).

## Main definitions and results

* `Skein.Shadow.coordFst u v`, `Skein.Shadow.coordSnd u v`: the coordinates of a vector of the
  plane in the basis `u`, `v`.
* `Skein.Shadow.IsFibreData.isotopic_of_id`: a fibred map which keeps the shadows moves the
  framed link of a diagram by an isotopy.
* `Skein.Shadow.exists_heightData`: the vertical map at a crossing.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace Shadow

open SmoothPerturbation (periodize latticeVec nearestLattice)

/-! ### Two cut-off functions -/

/-- A smooth function with values in `[0, 1]`, equal to `1` on `[-3, 3]` and to `0` outside
`(-4, 4)`. -/
def cubeCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((16 - t * t) / 7)

/-- The cut-off function of the cube is smooth. -/
theorem contDiff_cubeCutoff : ContDiff ℝ ∞ cubeCutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const 7)

/-- The cut-off function of the cube is `1` on `[-3, 3]`. -/
theorem cubeCutoff_of_abs_le {t : ℝ} (h : |t| ≤ 3) : cubeCutoff t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 := abs_le.1 h
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [h1.1, h1.2]

/-- The cut-off function of the cube is `0` outside `(-4, 4)`. -/
theorem cubeCutoff_of_le_abs {t : ℝ} (h : 4 ≤ |t|) : cubeCutoff t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 16 ≤ t * t := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg t]
  rw [div_nonpos_iff]
  right
  exact ⟨by linarith, by norm_num⟩

/-- The cut-off function of the cube is nonnegative. -/
theorem cubeCutoff_nonneg (t : ℝ) : 0 ≤ cubeCutoff t :=
  Real.smoothTransition.nonneg _

/-- The cut-off function of the cube is at most `1`. -/
theorem cubeCutoff_le_one (t : ℝ) : cubeCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- A smooth function with values in `[0, 1]`, equal to `0` on `[-1/4, 1/4]` and to `1` outside
`(-1/2, 1/2)`. -/
def stripCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((16 * (t * t) - 1) / 3)

/-- The cut-off function of the strip is smooth. -/
theorem contDiff_stripCutoff : ContDiff ℝ ∞ stripCutoff :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.mul contDiff_id)).sub contDiff_const).div_const 3)

/-- The cut-off function of the strip is `0` on `[-1/4, 1/4]`. -/
theorem stripCutoff_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 4) : stripCutoff t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 := abs_le.1 h
  rw [div_nonpos_iff]
  right
  exact ⟨by nlinarith [h1.1, h1.2], by norm_num⟩

/-- The cut-off function of the strip is nonnegative. -/
theorem stripCutoff_nonneg (t : ℝ) : 0 ≤ stripCutoff t :=
  Real.smoothTransition.nonneg _

/-- The hill and the cut-off function of the strip do not vanish together. -/
theorem hill_add_stripCutoff_pos (t : ℝ) : 0 < hill t + stripCutoff t := by
  by_cases h : t * t < 1 / 4
  · have h1 : 0 < hill t := Real.smoothTransition.pos_of_pos (by linarith)
    linarith [stripCutoff_nonneg t]
  · have h1 : stripCutoff t = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_div_iff₀ (by norm_num)]
      linarith [not_lt.1 h]
    have h2 : 0 ≤ hill t := Real.smoothTransition.nonneg _
    linarith

/-! ### Coordinates in a basis of the plane -/

/-- The first coordinate of a vector of the plane in the basis `u`, `v`. -/
def coordFst (u v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (v.2 / det u v) • ContinuousLinearMap.fst ℝ ℝ ℝ - (v.1 / det u v) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The second coordinate of a vector of the plane in the basis `u`, `v`. -/
def coordSnd (u v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (u.1 / det u v) • ContinuousLinearMap.snd ℝ ℝ ℝ - (u.2 / det u v) • ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The first coordinate in the basis `u`, `v`, by Cramer's rule. -/
theorem coordFst_apply (u v w : ℝ × ℝ) : coordFst u v w = det w v / det u v := by
  show v.2 / det u v * w.1 - v.1 / det u v * w.2 = _
  simp only [det]
  ring

/-- The second coordinate in the basis `u`, `v`, by Cramer's rule. -/
theorem coordSnd_apply (u v w : ℝ × ℝ) : coordSnd u v w = det u w / det u v := by
  show u.1 / det u v * w.2 - u.2 / det u v * w.1 = _
  simp only [det]
  ring

/-- The first coordinate of a combination of the basis vectors. -/
theorem coordFst_add_smul {u v : ℝ × ℝ} (hdet : det u v ≠ 0) (a c : ℝ) :
    coordFst u v (a • u + c • v) = a := by
  rw [coordFst_apply, div_eq_iff hdet]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The second coordinate of a combination of the basis vectors. -/
theorem coordSnd_add_smul {u v : ℝ × ℝ} (hdet : det u v ≠ 0) (a c : ℝ) :
    coordSnd u v (a • u + c • v) = c := by
  rw [coordSnd_apply, div_eq_iff hdet]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A vector of the plane is the combination of the basis vectors with its coordinates. -/
theorem coordFst_smul_add_coordSnd_smul {u v : ℝ × ℝ} (hdet : det u v ≠ 0) (w : ℝ × ℝ) :
    coordFst u v w • u + coordSnd u v w • v = w := by
  rw [coordFst_apply, coordSnd_apply]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    simp only [det]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    simp only [det]
    ring

/-- The norm of a vector of the plane is bounded by its coordinates in a basis. -/
theorem norm_le_abs_coord {u v : ℝ × ℝ} (hdet : det u v ≠ 0) (w : ℝ × ℝ) :
    ‖w‖ ≤ |coordFst u v w| * ‖u‖ + |coordSnd u v w| * ‖v‖ := by
  conv_lhs => rw [← coordFst_smul_add_coordSnd_smul hdet w]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-! ### Vertical maps are isotopies -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Vertical maps are isotopies.**  A fibred map which does not move the shadows moves the
framed link of a diagram by an isotopy: the heights are changed gradually. -/
theorem IsFibreData.isotopic_of_id [T2Space M] [IsManifold I ∞ M] {α β : ℝ × ℝ → ℝ}
    (h : IsFibreData id id α β)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π gridLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b) :
    (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link (h.isDiagram hb).isBandFamilyMod) := by
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 + p.1 * (α p.2 - 1) :=
    contDiff_const.add (contDiff_fst.mul ((h.smooth_scale.comp contDiff_snd).sub contDiff_const))
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 * β p.2 :=
    contDiff_fst.mul (h.smooth_shift.comp contDiff_snd)
  have hfd : ∀ u ∈ Icc (0 : ℝ) 1,
      IsFibreData id id (fun x => 1 + u * (α x - 1)) fun x => u * β x := by
    intro u hu
    refine ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      contDiff_const.add (contDiff_const.mul (h.smooth_scale.sub contDiff_const)),
      contDiff_const.mul h.smooth_shift, fun x k l => ?_, fun x k l => ?_, fun x => ?_⟩
    · show 1 + u * (α (x + ((k : ℝ), (l : ℝ))) - 1) = 1 + u * (α x - 1)
      rw [h.periodic_scale]
    · show u * β (x + ((k : ℝ), (l : ℝ))) = u * β x
      rw [h.periodic_shift]
    · have h1 : 0 ≤ u * α x := mul_nonneg hu.1 (h.pos x).le
      rcases hu.2.lt_or_eq with h2 | h2
      · linarith
      · rw [h2]
        linarith [h.pos x]
  have hid : ∀ p : EuclideanSpace ℝ (Fin 3),
      fibreMap id (fun x => 1 + (0 : ℝ) * (α x - 1)) (fun x => (0 : ℝ) * β x) p = p := by
    intro p
    refine eq_of_shadow_eq_of_apply_two_eq ?_ ?_
    · rw [shadow_fibreMap]
      rfl
    · rw [fibreMap_apply_two]
      ring
  have key : ∀ (f : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (hf : IsBandFamilyMod gridLattice f),
      f = (fun i p => fibreMap id (fun x => 1 + (1 : ℝ) * (α x - 1)) (fun x => (1 : ℝ) * β x)
        (b i p)) → (hπ.link hb.isBandFamilyMod).BandIsotopic (hπ.link hf) := by
    rintro f hf rfl
    exact bandIsotopic_fibreMap hπ (Ψ := fun _ => id) (Ψ' := fun _ => id)
      (A := fun u x => 1 + u * (α x - 1)) (B := fun u x => u * β x) contDiff_snd hA hB hfd hid
      hb.isBandFamilyMod hf
  refine (key _ _ ?_).isotopic
  funext i p
  congr 1
  · funext x
    ring
  · funext x
    ring

/-! ### The vertical map at a crossing -/

/-- The slope of the vertical map at the point with the coordinates `a`, `c`: the quotient of
the difference of the new heights of the two strands by the difference of their old heights. -/
def heightSlope (h₁ h₂ : ℝ → ℝ) (l a c : ℝ) : ℝ :=
  (hill (a / l) + stripCutoff (c / l) + (hill (c / l) + stripCutoff (a / l))) /
    (h₁ (a * cubeCutoff (a / l)) - h₂ (c * cubeCutoff (c / l)))

/-- The shift of the vertical map at the point with the coordinates `a`, `c`. -/
def heightShift (h₁ h₂ : ℝ → ℝ) (l a c : ℝ) : ℝ :=
  -(hill (c / l) + stripCutoff (a / l)) - h₂ (c * cubeCutoff (c / l)) * heightSlope h₁ h₂ l a c

/-- The difference between the vertical map at a crossing and the identity, before it is
repeated along the lattice: its slope minus one and its shift, cut off outside the parallelogram
of the points with coordinates at most `4 l` in the basis `u`, `v` at `x₀`. -/
def heightGerm (u v x₀ : ℝ × ℝ) (h₁ h₂ : ℝ → ℝ) (l : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cubeCutoff (coordFst u v (x - x₀) / l) * cubeCutoff (coordSnd u v (x - x₀) / l) *
      (heightSlope h₁ h₂ l (coordFst u v (x - x₀)) (coordSnd u v (x - x₀)) - 1),
    cubeCutoff (coordFst u v (x - x₀) / l) * cubeCutoff (coordSnd u v (x - x₀) / l) *
      heightShift h₁ h₂ l (coordFst u v (x - x₀)) (coordSnd u v (x - x₀)))

/-- A coordinate multiplied by its cut-off function is at most `4 l`. -/
theorem abs_mul_cubeCutoff_le {l : ℝ} (hl : 0 < l) (a : ℝ) :
    |a * cubeCutoff (a / l)| ≤ 4 * l := by
  by_cases h : 4 ≤ |a / l|
  · rw [cubeCutoff_of_le_abs h, mul_zero, abs_zero]
    linarith
  · rw [not_le, abs_div, abs_of_pos hl, div_lt_iff₀ hl] at h
    rw [abs_mul, abs_of_nonneg (cubeCutoff_nonneg _)]
    calc |a| * cubeCutoff (a / l) ≤ |a| * 1 :=
          mul_le_mul_of_nonneg_left (cubeCutoff_le_one _) (abs_nonneg a)
      _ ≤ 4 * l := by linarith

/-- **The vertical map at a crossing.**  Let `h₁`, `h₂` be the heights of two strands along the
lines `x₀ + a u` and `x₀ + c v` of the plane, the first above the second at `x₀`.  For every
small `l > 0` there is a fibred map which does not move the shadows, commutes with the lattice,
and over the parallelogram `|a|, |c| ≤ 3 l` carries the first strand, with its band of
half-width `l / 4`, to the height `hill (a / l)` and the second strand, with its band of
half-width `l / 4`, to the height `-hill (c / l)`. -/
theorem exists_heightData {u v : ℝ × ℝ} (hdet : det u v ≠ 0) (x₀ : ℝ × ℝ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂) (h0 : h₂ 0 < h₁ 0) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∃ α β : ℝ × ℝ → ℝ, IsFibreData id id α β ∧
      (∀ a c : ℝ, |a| ≤ 3 * l → |c| ≤ l / 4 →
        α (x₀ + a • u + c • v) * h₁ a + β (x₀ + a • u + c • v) = hill (a / l)) ∧
      ∀ a c : ℝ, |a| ≤ l / 4 → |c| ≤ 3 * l →
        α (x₀ + a • u + c • v) * h₂ c + β (x₀ + a • u + c • v) = -hill (c / l) := by
  set δ := h₁ 0 - h₂ 0 with hδdef
  have hδ : 0 < δ := sub_pos.2 h0
  -- the heights vary little near the crossing
  obtain ⟨ε₁, hε₁, hc₁⟩ := Metric.continuousAt_iff.1 hh₁.continuous.continuousAt (δ / 4)
    (by positivity)
  obtain ⟨ε₂, hε₂, hc₂⟩ := Metric.continuousAt_iff.1 hh₂.continuous.continuousAt (δ / 4)
    (by positivity)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hdet (by simp [det])
  have hS : 0 < ‖u‖ + ‖v‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.2 hu0) (norm_nonneg v)
  refine ⟨min (min ε₁ ε₂ / 8) (1 / (32 * (‖u‖ + ‖v‖))), lt_min (by positivity) (by positivity),
    fun l hl hl₀ => ?_⟩
  have hlε : 4 * l < min ε₁ ε₂ := by
    have := hl₀.trans (min_le_left _ _)
    have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    linarith
  have hlS : 4 * l * (‖u‖ + ‖v‖) ≤ 1 / 8 := by
    have h1 := hl₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the difference of the old heights is bounded below
  have hD : ∀ a c : ℝ, δ / 2 ≤ h₁ (a * cubeCutoff (a / l)) - h₂ (c * cubeCutoff (c / l)) := by
    intro a c
    have h1 : dist (h₁ (a * cubeCutoff (a / l))) (h₁ 0) < δ / 4 := by
      refine hc₁ ?_
      rw [Real.dist_eq, sub_zero]
      exact ((abs_mul_cubeCutoff_le hl a).trans_lt hlε).trans_le (min_le_left _ _)
    have h2 : dist (h₂ (c * cubeCutoff (c / l))) (h₂ 0) < δ / 4 := by
      refine hc₂ ?_
      rw [Real.dist_eq, sub_zero]
      exact ((abs_mul_cubeCutoff_le hl c).trans_lt hlε).trans_le (min_le_right _ _)
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_lt.1 h1
    have h4 := abs_lt.1 h2
    linarith [h3.1, h4.2]
  have hDpos : ∀ a c : ℝ, 0 < h₁ (a * cubeCutoff (a / l)) - h₂ (c * cubeCutoff (c / l)) :=
    fun a c => lt_of_lt_of_le (by positivity) (hD a c)
  have hSl : ∀ a c : ℝ, 0 < heightSlope h₁ h₂ l a c := by
    intro a c
    refine div_pos ?_ (hDpos a c)
    linarith [hill_add_stripCutoff_pos (a / l), hill_add_stripCutoff_pos (c / l)]
  -- smoothness
  have hcA : ContDiff ℝ ∞ fun x : ℝ × ℝ => coordFst u v (x - x₀) :=
    (coordFst u v).contDiff.comp (contDiff_id.sub contDiff_const)
  have hcC : ContDiff ℝ ∞ fun x : ℝ × ℝ => coordSnd u v (x - x₀) :=
    (coordSnd u v).contDiff.comp (contDiff_id.sub contDiff_const)
  have hmA : ContDiff ℝ ∞ fun x : ℝ × ℝ => cubeCutoff (coordFst u v (x - x₀) / l) :=
    contDiff_cubeCutoff.comp (hcA.div_const l)
  have hmC : ContDiff ℝ ∞ fun x : ℝ × ℝ => cubeCutoff (coordSnd u v (x - x₀) / l) :=
    contDiff_cubeCutoff.comp (hcC.div_const l)
  have hnum : ContDiff ℝ ∞ fun x : ℝ × ℝ => hill (coordFst u v (x - x₀) / l) +
      stripCutoff (coordSnd u v (x - x₀) / l) + (hill (coordSnd u v (x - x₀) / l) +
        stripCutoff (coordFst u v (x - x₀) / l)) :=
    ((contDiff_hill.comp (hcA.div_const l)).add (contDiff_stripCutoff.comp (hcC.div_const l))).add
      ((contDiff_hill.comp (hcC.div_const l)).add (contDiff_stripCutoff.comp (hcA.div_const l)))
  have hh₂' : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      h₂ (coordSnd u v (x - x₀) * cubeCutoff (coordSnd u v (x - x₀) / l)) :=
    hh₂.comp (hcC.mul hmC)
  have hden : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      h₁ (coordFst u v (x - x₀) * cubeCutoff (coordFst u v (x - x₀) / l)) -
        h₂ (coordSnd u v (x - x₀) * cubeCutoff (coordSnd u v (x - x₀) / l)) :=
    (hh₁.comp (hcA.mul hmA)).sub hh₂'
  have hslope : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      heightSlope h₁ h₂ l (coordFst u v (x - x₀)) (coordSnd u v (x - x₀)) :=
    hnum.div hden fun x => (hDpos _ _).ne'
  have hshift : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      heightShift h₁ h₂ l (coordFst u v (x - x₀)) (coordSnd u v (x - x₀)) :=
    ((contDiff_hill.comp (hcC.div_const l)).add
      (contDiff_stripCutoff.comp (hcA.div_const l))).neg.sub (hh₂'.mul hslope)
  have hg : ContDiff ℝ ∞ (heightGerm u v x₀ h₁ h₂ l) :=
    ((hmA.mul hmC).mul (hslope.sub contDiff_const)).prodMk ((hmA.mul hmC).mul hshift)
  -- the support
  have hsupp : ∀ z : ℝ × ℝ, 1 / 4 ≤ dist z x₀ → heightGerm u v x₀ h₁ h₂ l z = 0 := by
    intro z hz
    have hcut : cubeCutoff (coordFst u v (z - x₀) / l) * cubeCutoff (coordSnd u v (z - x₀) / l)
        = 0 := by
      by_contra hne
      have h1 : |coordFst u v (z - x₀) / l| < 4 := by
        by_contra h
        exact hne (by rw [cubeCutoff_of_le_abs (not_lt.1 h), zero_mul])
      have h2 : |coordSnd u v (z - x₀) / l| < 4 := by
        by_contra h
        exact hne (by rw [cubeCutoff_of_le_abs (not_lt.1 h), mul_zero])
      rw [abs_div, abs_of_pos hl, div_lt_iff₀ hl] at h1 h2
      have h3 := norm_le_abs_coord hdet (z - x₀)
      rw [← dist_eq_norm] at h3
      have h4 : |coordFst u v (z - x₀)| * ‖u‖ ≤ 4 * l * ‖u‖ :=
        mul_le_mul_of_nonneg_right h1.le (norm_nonneg u)
      have h5 : |coordSnd u v (z - x₀)| * ‖v‖ ≤ 4 * l * ‖v‖ :=
        mul_le_mul_of_nonneg_right h2.le (norm_nonneg v)
      linarith
    show ((_ : ℝ), (_ : ℝ)) = ((0 : ℝ), (0 : ℝ))
    rw [hcut, zero_mul, zero_mul]
  have hG : ContDiff ℝ ∞ (periodize x₀ (heightGerm u v x₀ h₁ h₂ l)) :=
    SmoothPerturbation.contDiff_periodize (by norm_num) (by norm_num) hsupp hg
  -- over the parallelogram the map is given by the slope and the shift
  have hval : ∀ a c : ℝ, |a| ≤ 3 * l → |c| ≤ 3 * l →
      periodize x₀ (heightGerm u v x₀ h₁ h₂ l) (x₀ + a • u + c • v) =
        ((hill (a / l) + stripCutoff (c / l) + (hill (c / l) + stripCutoff (a / l))) /
            (h₁ a - h₂ c) - 1,
          -(hill (c / l) + stripCutoff (a / l)) - h₂ c *
            ((hill (a / l) + stripCutoff (c / l) + (hill (c / l) + stripCutoff (a / l))) /
              (h₁ a - h₂ c))) := by
    intro a c ha hc
    have hx : x₀ + a • u + c • v - x₀ = a • u + c • v := by abel
    have hd : dist (x₀ + a • u + c • v) x₀ < 1 / 2 := by
      rw [dist_eq_norm, hx]
      have h1 : ‖a • u + c • v‖ ≤ |a| * ‖u‖ + |c| * ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h2 : |a| * ‖u‖ ≤ 3 * l * ‖u‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg u)
      have h3 : |c| * ‖v‖ ≤ 3 * l * ‖v‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
      have h4 : 0 ≤ l * (‖u‖ + ‖v‖) := by positivity
      linarith
    have hca : cubeCutoff (a / l) = 1 := by
      refine cubeCutoff_of_abs_le ?_
      rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
      exact ha
    have hcc : cubeCutoff (c / l) = 1 := by
      refine cubeCutoff_of_abs_le ?_
      rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
      exact hc
    rw [SmoothPerturbation.periodize_of_dist_lt _ hd]
    simp only [heightGerm, heightSlope, heightShift, hx, coordFst_add_smul hdet,
      coordSnd_add_smul hdet, hca, hcc, mul_one, one_mul]
  have hstrip : ∀ t : ℝ, |t| ≤ l / 4 → stripCutoff (t / l) = 0 := by
    intro t ht
    refine stripCutoff_of_abs_le ?_
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    linarith
  have hden' : ∀ a c : ℝ, |a| ≤ 3 * l → |c| ≤ 3 * l → h₁ a - h₂ c ≠ 0 := by
    intro a c ha hc
    have h1 := hDpos a c
    have hca : cubeCutoff (a / l) = 1 := by
      refine cubeCutoff_of_abs_le ?_
      rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
      exact ha
    have hcc : cubeCutoff (c / l) = 1 := by
      refine cubeCutoff_of_abs_le ?_
      rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
      exact hc
    rw [hca, hcc, mul_one, mul_one] at h1
    exact h1.ne'
  refine ⟨fun x => 1 + (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) x).1,
    fun x => (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) x).2, ?_, ?_, ?_⟩
  · refine ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      contDiff_const.add hG.fst, hG.snd, fun x k m => ?_, fun x k m => ?_, fun x => ?_⟩
    · show 1 + (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) (x + latticeVec k m)).1 = _
      rw [SmoothPerturbation.periodize_add]
    · show (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) (x + latticeVec k m)).2 = _
      rw [SmoothPerturbation.periodize_add]
    · show 0 < 1 + (heightGerm u v x₀ h₁ h₂ l (x - nearestLattice x₀ x)).1
      set y := x - nearestLattice x₀ x
      have hμ0 : 0 ≤ cubeCutoff (coordFst u v (y - x₀) / l) *
          cubeCutoff (coordSnd u v (y - x₀) / l) :=
        mul_nonneg (cubeCutoff_nonneg _) (cubeCutoff_nonneg _)
      have hμ1 : cubeCutoff (coordFst u v (y - x₀) / l) *
          cubeCutoff (coordSnd u v (y - x₀) / l) ≤ 1 :=
        mul_le_one₀ (cubeCutoff_le_one _) (cubeCutoff_nonneg _) (cubeCutoff_le_one _)
      have hs := hSl (coordFst u v (y - x₀)) (coordSnd u v (y - x₀))
      show 0 < 1 + cubeCutoff (coordFst u v (y - x₀) / l) *
        cubeCutoff (coordSnd u v (y - x₀) / l) *
          (heightSlope h₁ h₂ l (coordFst u v (y - x₀)) (coordSnd u v (y - x₀)) - 1)
      rcases hμ1.lt_or_eq with h2 | h2
      · nlinarith [mul_nonneg hμ0 hs.le]
      · rw [h2]
        linarith
  · intro a c ha hc
    have hc3 : |c| ≤ 3 * l := by linarith
    show (1 + (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) (x₀ + a • u + c • v)).1) * h₁ a +
      (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) (x₀ + a • u + c • v)).2 = hill (a / l)
    rw [hval a c ha hc3, hstrip c hc]
    have hne := hden' a c ha hc3
    field_simp
    ring
  · intro a c ha hc
    have ha3 : |a| ≤ 3 * l := by linarith
    show (1 + (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) (x₀ + a • u + c • v)).1) * h₂ c +
      (periodize x₀ (heightGerm u v x₀ h₁ h₂ l) (x₀ + a • u + c • v)).2 = -hill (c / l)
    rw [hval a c ha3 hc, hstrip a ha]
    have hne := hden' a c ha3 hc
    field_simp
    ring

end Shadow

end Skein
