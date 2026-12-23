import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockReshape

/-!
# The exterior in the boundary of a 4-simplex with round tubes

The projected part of the level set inside a 4-simplex is carried to the boundary less the
tetrahedra of gauge `γ` about the centres of the facets and the tubes of radius `ε` about the
chords of their directions. The map and its inverse are reshapes by formulas in the ranks of the
coordinates, so one map serves all facets. It keeps the facets, takes the level to the gauge `γ`
and the rims of the drop to the walls of the tubes, and keeps the meridional angle.

## Main definitions

* `Canon.CraneYetter.roundExterior`;
* `Canon.CraneYetter.roundMap`, `roundInv`: the map and its inverse.

## Main results

* `Canon.CraneYetter.bijOn_roundMap`, `continuousOn_roundMap`;
* `Canon.CraneYetter.roundMap_eq_zero_iff`, `height_eq_level_iff`, `drop_eq_iff`;
* `Canon.CraneYetter.FaceRanking.triangleVector_roundMap`, `roundMap_comp`.
-/

open Finset

noncomputable section

namespace Canon.CraneYetter

/-- The radius in a triangle of the boundary of a facet of the round tube at the gauge `t`. -/
def tubeShare (ε t : ℝ) : ℝ := ε * (3 + 5 * t) / (60 * t)

/-- The boundary less the tetrahedra about the centres of the facets and the tubes between
them. -/
def roundExterior (γ ε : ℝ) : Set (Fin 5 → ℝ) :=
  {z | z ∈ stdSimplex ℝ (Fin 5) ∧ (∃ i, z i = 0) ∧ γ ≤ nodeGauge z ∧
    ε * (3 + 5 * nodeGauge z) / 60 ≤ √(faceSpread z)}

/-- The gauge of the point of height `level` on the ray from the centre of the facet. -/
def levelGauge (y : Fin 5 → ℝ) : ℝ := level / (1 - 3 * faceThird y)

/-- The factor of the fourth coordinate that takes the gauge `levelGauge` to `γ`. -/
def roundFactor (γ : ℝ) (y : Fin 5 → ℝ) : ℝ := (1 - γ) / (1 - levelGauge y)

/-- The flare that takes the rim of the drop to the round tube. -/
def roundFlare (γ ε : ℝ) (y : Fin 5 → ℝ) : ℝ :=
  (6 - 9 * (tubeShare ε (1 - 4 * (roundFactor γ y * ranked 3 y)) / rimLength y)) /
    (1 - 3 * faceThird y)

/-- The map onto the exterior with round tubes. -/
def roundMap (γ ε : ℝ) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  reshape (roundFactor γ y) (roundFlare γ ε y) y

/-- The third coordinate that `roundMap` brings to that of `z`. -/
def sourceThird (ε : ℝ) (z : Fin 5 → ℝ) : ℝ :=
  faceThird z * rimLength z / (3 * (rimLength z - tubeShare ε (nodeGauge z)))

/-- The factor that undoes `roundFactor`. -/
def levelFactor (γ ε : ℝ) (z : Fin 5 → ℝ) : ℝ :=
  (1 - level / (1 - 3 * sourceThird ε z)) / (1 - γ)

/-- The flare that undoes `roundFlare`. -/
def levelFlare (ε : ℝ) (z : Fin 5 → ℝ) : ℝ :=
  (rimLength z / (rimLength z - tubeShare ε (nodeGauge z)) - 3) / (1 - 3 * faceThird z)

/-- The inverse of `roundMap`. -/
def roundInv (γ ε : ℝ) (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  reshape (levelFactor γ ε z) (levelFlare ε z) z

variable {γ ε : ℝ} {y z : Fin 5 → ℝ} {p : Equiv.Perm (Fin 5)}

theorem mul_tubeShare {t : ℝ} (ht : 0 < t) : t * tubeShare ε t = ε * (3 + 5 * t) / 60 := by
  rw [tubeShare]
  field_simp

/-- What lies in the projected part of the level set. -/
theorem FaceRanking.exterior_bounds (h : FaceRanking y p) (hy : y ∈ blockExterior level corner) :
    0 < nodeGauge y ∧ 0 < height y ∧ 0 ≤ faceThird y ∧ faceThird y ≤ 1 / 9 ∧
      0 < levelGauge y ∧ levelGauge y < 1 ∧ levelGauge y ≤ nodeGauge y := by
  obtain ⟨-, -, hh, hd⟩ := hy
  have hh0 : 0 < height y := level_pos.trans_le hh
  have hdn : 0 ≤ drop y := drop_nonneg (by simp) y
  have hT : 0 < nodeGauge y := by linarith [h.height_add_drop]
  have hm0 : 0 ≤ faceThird y := div_nonneg hdn hT.le
  have hm : faceThird y ≤ 1 / 9 := by
    rw [faceThird, div_le_iff₀ hT]
    norm_num [level, corner] at hd
    linarith [h.height_add_drop]
  have hlev : level = 1 / 2 := rfl
  refine ⟨hT, hh0, hm0, hm, div_pos level_pos (by linarith), ?_, ?_⟩
  · rw [levelGauge, div_lt_one (by linarith)]
    linarith
  · rw [levelGauge, div_le_iff₀ (by linarith), ← h.height_eq_mul hT]
    exact hh

section

variable (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) (hε : 0 < ε) (hεγ : ε ≤ γ / 4)
include hγ hγ' hε hεγ

omit hγ hγ' in
theorem tubeShare_bounds {t : ℝ} (ht : γ ≤ t) (ht1 : t ≤ 1) :
    0 < tubeShare ε t ∧ tubeShare ε t ≤ 1 / 30 := by
  have h0 : 0 < t := by linarith
  refine ⟨by rw [tubeShare]; positivity, ?_⟩
  rw [tubeShare, div_le_iff₀ (by linarith)]
  nlinarith

/-- What the map does. -/
theorem FaceRanking.roundMap_spec (h : FaceRanking y p) (hy : y ∈ blockExterior level corner) :
    FaceRanking (roundMap γ ε y) p ∧
      roundMap γ ε y (p 3) = roundFactor γ y * y (p 3) ∧
      γ ≤ nodeGauge (roundMap γ ε y) ∧ nodeGauge (roundMap γ ε y) ≤ 1 ∧
      rimLength (roundMap γ ε y) = rimLength y ∧
      faceThird (roundMap γ ε y) =
        3 * faceThird y * (1 - tubeShare ε (nodeGauge (roundMap γ ε y)) / rimLength y) ∧
      0 < height (roundMap γ ε y) ∧
      0 < 1 - roundFlare γ ε y * faceThird y ∧
      0 ≤ 1 + roundFlare γ ε y * (1 / 3 - faceThird y) ∧
      (1 - roundFlare γ ε y * faceThird y) * (1 - 3 * faceThird y) =
        1 - 3 * faceThird (roundMap γ ε y) := by
  obtain ⟨hT, hh, hm0, hm, ha0, ha1, haT⟩ := h.exterior_bounds hy
  set β := roundFactor γ y with hβdef
  set m := faceThird y with hmdef
  set t := 1 - 4 * (β * y (p 3)) with htdef
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have htγ : γ ≤ t := by
    have e : 1 - γ = β * (1 - levelGauge y) :=
      (div_mul_cancel₀ _ (sub_pos.2 ha1).ne').symm
    have := mul_le_mul_of_nonneg_left
      (show 4 * y (p 3) ≤ 1 - levelGauge y by linarith [h.nodeGauge_eq]) hβ
    linarith
  have ht1 : t ≤ 1 := by linarith [mul_nonneg hβ h.nonneg]
  obtain ⟨hs0, hs1⟩ := tubeShare_bounds hε hεγ htγ ht1
  have hR := h.half_le_rimLength hh
  set r := tubeShare ε t / rimLength y with hrdef
  have hr0 : 0 < r := div_pos hs0 (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hk : roundFlare γ ε y = (6 - 9 * r) / (1 - 3 * m) := by
    rw [roundFlare, show CraneYetter.ranked 3 y = _ from h.ranked 3]
  have hl : (1 - roundFlare γ ε y * m) * (1 - 3 * m) = 1 - 9 * m * (1 - r) := by
    rw [hk, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (by linarith : 1 - 3 * m ≠ 0)]
    ring
  have hl0 : 0 < 1 - 9 * m * (1 - r) := by
    rcases hm0.eq_or_lt with e | e
    · rw [← e]; simp
    · nlinarith [mul_pos e hr0]
  have hpos : 0 < 1 - roundFlare γ ε y * m :=
    pos_of_mul_pos_left (by rw [hl]; exact hl0) (by linarith : 0 ≤ 1 - 3 * m)
  have hup : 0 ≤ 1 + roundFlare γ ε y * (1 / 3 - m) := by
    have : roundFlare γ ε y * (1 / 3 - m) = 2 - 3 * r := by
      rw [hk]; field_simp [(by linarith : 1 - 3 * m ≠ 0)]; ring
    linarith
  have h2 : facePoint y (p 2) = m := h.facePoint_two hT
  obtain ⟨hz, hz3, -, hH, hS⟩ := h.reshape (β := β) (κ := roundFlare γ ε y) hT hβ
    (by linarith) (h2 ▸ hpos.le) (h2 ▸ hup)
  change FaceRanking (roundMap γ ε y) p at hz
  change roundMap γ ε y (p 3) = _ at hz3
  rw [h2, h.height_eq_mul hT, ← hmdef, mul_div_cancel_left₀ _ hT.ne', hl, ← htdef] at hH
  rw [h2, ← htdef] at hS
  have ht0 : 0 < t := hγ.trans_le htγ
  have hTz : nodeGauge (roundMap γ ε y) = t := by rw [hz.nodeGauge_eq, hz3]
  have hHz : 0 < height (roundMap γ ε y) := by
    rw [show height (roundMap γ ε y) = _ from hH]
    positivity
  have hm' : faceThird (roundMap γ ε y) = 3 * m * (1 - r) := by
    have e := hz.height_eq_mul (hTz ▸ ht0)
    rw [hTz, show height (roundMap γ ε y) = _ from hH] at e
    linarith [mul_left_cancel₀ ht0.ne' e]
  refine ⟨hz, hz3, hTz ▸ htγ, hTz ▸ ht1, ?_, ?_, hHz, hpos, hup, ?_⟩
  · rw [rimLength, rimLength, show faceSpread (roundMap γ ε y) = _ from hS,
      show height (roundMap γ ε y) = _ from hH, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), ← hl, h.height_eq_mul hT, ← hmdef]
    field_simp [(by linarith : 1 - 3 * m ≠ 0)]
  · rw [hm', hTz]
  · rw [hl, hm']
    ring

/-- The image lies outside the tubes and the tetrahedra about the centres. -/
theorem roundMap_mem (hy : y ∈ blockExterior level corner) :
    roundMap γ ε y ∈ roundExterior γ ε := by
  obtain ⟨p, h⟩ := exists_faceRanking hy.1 hy.2.1
  obtain ⟨-, hh, -, hm, -⟩ := h.exterior_bounds hy
  obtain ⟨hz, -, ht, ht1, hR, hw, hH, -⟩ := h.roundMap_spec hγ hγ' hε hεγ hy
  refine ⟨hz.mem.1, hz.mem.2, ht, ?_⟩
  set t := nodeGauge (roundMap γ ε y)
  have ht0 : 0 < t := hγ.trans_le ht
  obtain ⟨hs0, hs1⟩ := tubeShare_bounds hε hεγ ht ht1
  have hR0 := h.half_le_rimLength hh
  have hs : √(faceSpread (roundMap γ ε y)) = rimLength y * height (roundMap γ ε y) := by
    rw [← hR, rimLength, div_mul_cancel₀ _ hH.ne']
  have e : rimLength y * (tubeShare ε t / rimLength y) = tubeShare ε t :=
    mul_div_cancel₀ _ (by linarith)
  rw [hs, hz.height_eq_mul ht0, hw, ← mul_tubeShare ht0]
  have := mul_nonneg (show 0 ≤ 1 - 9 * faceThird y by linarith)
    (show 0 ≤ rimLength y - tubeShare ε t by linarith)
  calc t * tubeShare ε t ≤ t * (rimLength y *
      (1 - 3 * (3 * faceThird y * (1 - tubeShare ε t / rimLength y)))) := by
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        linear_combination this - 9 * faceThird y * e
    _ = _ := by ring

/-- What lies outside the tubes and the tetrahedra about the centres. -/
theorem FaceRanking.round_bounds (h : FaceRanking z p) (hz : z ∈ roundExterior γ ε) :
    0 < nodeGauge z ∧ nodeGauge z ≤ 1 ∧ 0 < height z ∧ 0 < tubeShare ε (nodeGauge z) ∧
      1 / 3 < rimLength z - tubeShare ε (nodeGauge z) ∧
      0 ≤ faceThird z ∧ faceThird z < 1 / 3 ∧ 0 ≤ sourceThird ε z ∧
      sourceThird ε z ≤ 1 / 9 := by
  obtain ⟨-, -, ht, hr⟩ := hz
  set t := nodeGauge z with htdef
  have ht0 : 0 < t := hγ.trans_le ht
  have ht1 : t ≤ 1 := by rw [htdef, h.nodeGauge_eq]; linarith [h.nonneg]
  have hh : 0 < height z := by
    have hs0 : 0 < faceSpread z := Real.sqrt_pos.1 (lt_of_lt_of_le (by positivity) hr)
    nlinarith [h.faceSpread_bounds.2, h.le₀₁, h.le₁₂, h.height_eq]
  have hR := h.half_le_rimLength hh
  obtain ⟨hs0, hs1⟩ := tubeShare_bounds hε hεγ ht ht1
  have hd : 1 / 3 < rimLength z - tubeShare ε t := by linarith
  have hm0 : 0 ≤ faceThird z := div_nonneg (drop_nonneg (by simp) z) ht0.le
  have e3 := h.height_eq_mul ht0
  have hm1 : faceThird z < 1 / 3 := by nlinarith
  refine ⟨ht0, ht1, hh, hs0, hd, hm0, hm1, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  · rw [sourceThird, div_le_iff₀ (by linarith)]
    have e : rimLength z * height z = √(faceSpread z) := div_mul_cancel₀ _ hh.ne'
    rw [← mul_tubeShare ht0, ← e, e3] at hr
    nlinarith [le_of_mul_le_mul_left (a := t)
      (show t * tubeShare ε t ≤ t * (rimLength z * (1 - 3 * faceThird z)) by linarith) ht0]

/-- What the inverse does. -/
theorem FaceRanking.roundInv_spec (h : FaceRanking z p) (hz : z ∈ roundExterior γ ε) :
    FaceRanking (roundInv γ ε z) p ∧ roundInv γ ε z ∈ blockExterior level corner ∧
      roundInv γ ε z (p 3) = levelFactor γ ε z * z (p 3) ∧
      rimLength (roundInv γ ε z) = rimLength z ∧
      faceThird (roundInv γ ε z) = sourceThird ε z ∧
      0 ≤ levelFactor γ ε z ∧ 4 * (levelFactor γ ε z * z (p 3)) < 1 ∧
      0 < 1 - levelFlare ε z * faceThird z ∧
      0 ≤ 1 + levelFlare ε z * (1 / 3 - faceThird z) ∧
      (1 - levelFlare ε z * faceThird z) * (1 - 3 * faceThird z) =
        1 - 3 * sourceThird ε z := by
  obtain ⟨ht0, -, hh, hs0, hd, hm0, hm1, hS0, hS1⟩ := h.round_bounds hγ hγ' hε hεγ hz
  set m := faceThird z with hmdef
  set r := rimLength z / (rimLength z - tubeShare ε (nodeGauge z)) with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith [h.half_le_rimLength hh]) (by linarith)
  have hSr : 3 * sourceThird ε z = m * r := by
    rw [sourceThird, ← hmdef, hr]
    field_simp
  have hk : levelFlare ε z = (r - 3) / (1 - 3 * m) := rfl
  have hl : (1 - levelFlare ε z * m) * (1 - 3 * m) = 1 - 3 * sourceThird ε z := by
    rw [hk, hSr, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (by linarith : 1 - 3 * m ≠ 0)]
    ring
  have hup : 0 ≤ 1 + levelFlare ε z * (1 / 3 - m) := by
    have : levelFlare ε z * (1 / 3 - m) = r / 3 - 1 := by
      rw [hk]; field_simp [(by linarith : 1 - 3 * m ≠ 0)]
    linarith
  have hpos : 0 < 1 - levelFlare ε z * m :=
    pos_of_mul_pos_left (by rw [hl]; linarith) (by linarith : 0 ≤ 1 - 3 * m)
  -- the new gauge is at least that of the level
  set a := level / (1 - 3 * sourceThird ε z) with ha
  have ha0 : 0 < a := div_pos level_pos (by linarith)
  have ha1 : a < 1 := by
    rw [ha, div_lt_one (by linarith)]
    linarith [show level = 1 / 2 from rfl]
  set β := levelFactor γ ε z with hβdef
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  set T := 1 - 4 * (β * z (p 3)) with hTdef
  have hTa : a ≤ T := by
    have e : β * (1 - γ) = 1 - a := div_mul_cancel₀ _ (by linarith)
    have := mul_le_mul_of_nonneg_left
      (show 4 * z (p 3) ≤ 1 - γ by linarith [h.nodeGauge_eq, hz.2.2.1]) hβ
    linarith
  have h2 : facePoint z (p 2) = m := h.facePoint_two ht0
  obtain ⟨hy, hy3, -, hH, hSp⟩ :=
    h.reshape (β := β) (κ := levelFlare ε z) ht0 hβ (by linarith) (h2 ▸ hpos.le) (h2 ▸ hup)
  change FaceRanking (roundInv γ ε z) p at hy
  change roundInv γ ε z (p 3) = _ at hy3
  rw [h2, h.height_eq_mul ht0, ← hmdef, mul_div_cancel_left₀ _ ht0.ne', hl, ← hTdef] at hH
  change height (roundInv γ ε z) = _ at hH
  rw [h2, ← hTdef] at hSp
  have hT0 : 0 < T := ha0.trans_le hTa
  have hTy : nodeGauge (roundInv γ ε z) = T := by rw [hy.nodeGauge_eq, hy3]
  have hm' : faceThird (roundInv γ ε z) = sourceThird ε z := by
    have e := hy.height_eq_mul (hTy ▸ hT0)
    rw [hTy, hH] at e
    linarith [mul_left_cancel₀ hT0.ne' e]
  refine ⟨hy, ⟨hy.mem.1, hy.mem.2, ?_, ?_⟩, hy3, ?_, hm', hβ, by linarith, hpos, hup, hl⟩
  · rw [hH]
    rwa [ha, div_le_iff₀ (by linarith)] at hTa
  · have e := hy.height_add_drop
    rw [hH, hTy] at e
    norm_num [level, corner]
    rw [hH]
    nlinarith [mul_le_mul_of_nonneg_left hS1 hT0.le]
  · rw [rimLength, rimLength, show faceSpread (roundInv γ ε z) = _ from hSp, hH,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← hl, h.height_eq_mul ht0,
      ← hmdef]
    field_simp [(by linarith : 1 - 3 * m ≠ 0)]

theorem roundInv_roundMap (hy : y ∈ blockExterior level corner) :
    roundInv γ ε (roundMap γ ε y) = y := by
  obtain ⟨p, h⟩ := exists_faceRanking hy.1 hy.2.1
  obtain ⟨hT, hh, -, hm, -, ha1, -⟩ := h.exterior_bounds hy
  obtain ⟨hz, hz3, ht, ht1, hR, hw, -, hpos, hup, hl⟩ := h.roundMap_spec hγ hγ' hε hεγ hy
  have hzr := roundMap_mem hγ hγ' hε hεγ hy
  obtain ⟨ht0, -, -, -, hd, -, hw1, -, -⟩ := hz.round_bounds hγ hγ' hε hεγ hzr
  obtain ⟨-, -, -, -, -, -, -, -, -, hl'⟩ := hz.roundInv_spec hγ hγ' hε hεγ hzr
  have hS : sourceThird ε (roundMap γ ε y) = faceThird y := by
    rw [hR] at hd
    rw [sourceThird, hR, hw, div_eq_iff (by linarith)]
    have : rimLength y ≠ 0 := by linarith [h.half_le_rimLength hh]
    field_simp
  have h2 : facePoint y (p 2) = faceThird y := h.facePoint_two hT
  have hβ : 0 ≤ roundFactor γ y := div_nonneg (by linarith) (by linarith)
  have hb : 4 * (roundFactor γ y * y (p 3)) < 1 := by linarith [hz.nodeGauge_eq, hz3]
  have hf := (h.reshape hT hβ hb (h2 ▸ hpos.le) (h2 ▸ hup)).2.2.1
  refine h.reshape_reshape hT hβ hb (h2 ▸ hpos.le) (h2 ▸ hup) ?_ ?_
  · show levelFactor γ ε (roundMap γ ε y) * roundFactor γ y = 1
    rw [levelFactor, hS, roundFactor, ← levelGauge]
    field_simp [(by linarith : 1 - γ ≠ 0), (by linarith : 1 - levelGauge y ≠ 0)]
  · rw [← hf]
    show (1 - levelFlare ε (roundMap γ ε y) * facePoint (roundMap γ ε y) (p 2)) * _ = 1
    rw [hz.facePoint_two ht0, h2]
    rw [hS] at hl'
    refine mul_right_cancel₀ (b := 1 - 3 * faceThird y) (by linarith) ?_
    linear_combination (1 - levelFlare ε (roundMap γ ε y) * faceThird (roundMap γ ε y)) * hl + hl'

theorem roundMap_roundInv (hz : z ∈ roundExterior γ ε) :
    roundMap γ ε (roundInv γ ε z) = z := by
  obtain ⟨p, h⟩ := exists_faceRanking hz.1 hz.2.1
  obtain ⟨ht0, -, hh, -, hd, -, hm1, -, hS1⟩ := h.round_bounds hγ hγ' hε hεγ hz
  obtain ⟨hy, hym, hy3, hR, hS, hβ, hb, hpos, hup, hl⟩ := h.roundInv_spec hγ hγ' hε hεγ hz
  have h2 : facePoint z (p 2) = faceThird z := h.facePoint_two ht0
  have hf := (h.reshape ht0 hβ hb (h2 ▸ hpos.le) (h2 ▸ hup)).2.2.1
  have hTy : 0 < nodeGauge (roundInv γ ε z) := (hy.exterior_bounds hym).1
  have hβe : roundFactor γ (roundInv γ ε z) * levelFactor γ ε z = 1 := by
    have : level / (1 - 3 * sourceThird ε z) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith [show level = 1 / 2 from rfl]
    rw [roundFactor, levelGauge, hS, levelFactor]
    field_simp [(by linarith : 1 - γ ≠ 0),
      (by linarith : 1 - level / (1 - 3 * sourceThird ε z) ≠ 0)]
  have ht : 1 - 4 * (roundFactor γ (roundInv γ ε z) * ranked 3 (roundInv γ ε z)) =
      nodeGauge z := by
    rw [show ranked 3 (roundInv γ ε z) = _ from hy.ranked 3, hy3,
      ← mul_assoc (roundFactor γ _), hβe, one_mul, h.nodeGauge_eq]
  obtain ⟨-, -, -, -, -, hw, -, -, -, hl'⟩ := hy.roundMap_spec hγ hγ' hε hεγ hym
  refine h.reshape_reshape ht0 hβ hb (h2 ▸ hpos.le) (h2 ▸ hup) hβe ?_
  rw [← hf]
  show (1 - roundFlare γ ε (roundInv γ ε z) * facePoint (roundInv γ ε z) (p 2)) * _ = 1
  rw [hy.facePoint_two hTy, h2, hS]
  have h1 : 1 - 3 * sourceThird ε z ≠ 0 := by linarith
  have e : (1 - roundFlare γ ε (roundInv γ ε z) * sourceThird ε z) *
      (1 - 3 * sourceThird ε z) = 1 - 3 * faceThird z := by
    have hR0 : rimLength z ≠ 0 := by linarith [h.half_le_rimLength hh]
    have hd0 : rimLength z - tubeShare ε (nodeGauge z) ≠ 0 := by linarith
    rw [roundFlare, hS, hR, ht, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ h1, sourceThird]
    field_simp
    ring
  refine mul_right_cancel₀ (b := 1 - 3 * faceThird z) (by linarith) ?_
  linear_combination (1 - roundFlare γ ε (roundInv γ ε z) * sourceThird ε z) * hl + e

/-- The map is a bijection onto the exterior with round tubes. -/
theorem bijOn_roundMap :
    Set.BijOn (roundMap γ ε) (blockExterior level corner) (roundExterior γ ε) := by
  refine Set.InvOn.bijOn (f' := roundInv γ ε) ⟨?_, ?_⟩ ?_ ?_
  · exact fun y hy => roundInv_roundMap hγ hγ' hε hεγ hy
  · exact fun z hz => roundMap_roundInv hγ hγ' hε hεγ hz
  · exact fun y hy => roundMap_mem hγ hγ' hε hεγ hy
  · intro z hz
    obtain ⟨p, h⟩ := exists_faceRanking hz.1 hz.2.1
    exact (h.roundInv_spec hγ hγ' hε hεγ hz).2.1

theorem continuousOn_roundMap :
    ContinuousOn (roundMap γ ε) (blockExterior level corner) := by
  have hb : ∀ y ∈ blockExterior (ι := Fin 5) level corner, 0 < nodeGauge y ∧ 0 < height y ∧
      1 / 2 ≤ rimLength y ∧ 0 < 1 - 3 * faceThird y ∧ 0 < 1 - levelGauge y ∧
      γ ≤ 1 - 4 * (roundFactor γ y * ranked 3 y) := fun y hy => by
    obtain ⟨p, h⟩ := exists_faceRanking hy.1 hy.2.1
    obtain ⟨hT, hh, -, hm, -, ha, -⟩ := h.exterior_bounds hy
    obtain ⟨hz, hz3, ht, -⟩ := h.roundMap_spec hγ hγ' hε hεγ hy
    rw [show ranked 3 y = _ from h.ranked 3, ← hz3, ← hz.nodeGauge_eq]
    exact ⟨hT, hh, h.half_le_rimLength hh, by linarith, by linarith, ht⟩
  have hn : Continuous nodeGauge := continuous_const.sub ((continuous_ranked 3).const_mul 4)
  have hq : ContinuousOn facePoint (blockExterior level corner) :=
    continuousOn_pi.2 fun i => (((continuous_apply i).sub (continuous_ranked 3)).max
      continuous_const).continuousOn.div hn.continuousOn fun y hy => (hb y hy).1.ne'
  have h2 := (continuous_ranked 2).comp_continuousOn hq
  have hsp : Continuous faceSpread := by
    have := continuous_ranked (ι := Fin 5) 0
    have := continuous_ranked (ι := Fin 5) 1
    have := continuous_ranked (ι := Fin 5) 2
    unfold faceSpread
    fun_prop
  have hR : ContinuousOn rimLength (blockExterior level corner) :=
    hsp.sqrt.continuousOn.div continuous_height.continuousOn fun y hy => (hb y hy).2.1.ne'
  have hm : ContinuousOn faceThird (blockExterior level corner) :=
    continuous_drop.continuousOn.div hn.continuousOn fun y hy => (hb y hy).1.ne'
  have hfac : ContinuousOn (roundFactor γ) (blockExterior level corner) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul hm)) fun y hy => (hb y hy).2.2.2.1.ne'))
      fun y hy => (hb y hy).2.2.2.2.1.ne'
  have hts : ContinuousOn (tubeShare ε) (Set.Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun t (ht : 0 < t) => by positivity
  have hflare : ContinuousOn (roundFlare γ ε) (blockExterior level corner) := by
    refine (continuousOn_const.sub (continuousOn_const.mul ((hts.comp
      (continuousOn_const.sub (continuousOn_const.mul (hfac.mul
        (continuous_ranked 3).continuousOn))) fun y hy => ?_).div hR fun y hy => ?_))).div
      (continuousOn_const.sub (continuousOn_const.mul hm)) fun y hy => (hb y hy).2.2.2.1.ne'
    · exact hγ.trans_le (hb y hy).2.2.2.2.2
    · linarith [(hb y hy).2.2.1]
  refine continuousOn_pi.2 fun i => ?_
  simp only [roundMap, reshape, flare]
  have hqi := continuousOn_pi.1 hq i
  exact (hfac.mul ((continuous_apply i).min (continuous_ranked 3)).continuousOn).add
    ((continuousOn_const.sub (continuousOn_const.mul
      (hfac.mul (continuous_ranked 3).continuousOn))).mul
      (hqi.add (hflare.mul ((((continuous_fst.min continuous_snd).comp_continuousOn
        (hqi.prodMk h2)).div_const 3).sub (h2.mul hqi)))))

/-- The facets are kept. -/
theorem roundMap_eq_zero_iff (hy : y ∈ blockExterior level corner) {i : Fin 5} :
    roundMap γ ε y i = 0 ↔ y i = 0 := by
  obtain ⟨p, h⟩ := exists_faceRanking hy.1 hy.2.1
  refine ⟨fun hi => ?_, h.reshape_eq_zero (h.exterior_bounds hy).1 _ _⟩
  have hz := roundMap_mem hγ hγ' hε hεγ hy
  rw [← roundInv_roundMap hγ hγ' hε hεγ hy]
  exact (h.roundMap_spec hγ hγ' hε hεγ hy).1.reshape_eq_zero (hγ.trans_le hz.2.2.1) _ _ hi

/-- The level goes to the gauge `γ`. -/
theorem height_eq_level_iff (hy : y ∈ blockExterior level corner) :
    height y = level ↔ nodeGauge (roundMap γ ε y) = γ := by
  obtain ⟨p, h⟩ := exists_faceRanking hy.1 hy.2.1
  obtain ⟨hT, -, -, hm, -, ha1, -⟩ := h.exterior_bounds hy
  obtain ⟨hz, hz3, -⟩ := h.roundMap_spec hγ hγ' hε hεγ hy
  have e : nodeGauge (roundMap γ ε y) - γ =
      (nodeGauge y - levelGauge y) * roundFactor γ y := by
    rw [hz.nodeGauge_eq, hz3, h.nodeGauge_eq, roundFactor]
    field_simp [(by linarith : 1 - levelGauge y ≠ 0)]
    ring
  have hβ : roundFactor γ y ≠ 0 := by
    rw [roundFactor]
    exact div_ne_zero (by linarith) (by linarith)
  rw [← sub_eq_zero (b := γ), e, mul_eq_zero, or_iff_left hβ, sub_eq_zero, levelGauge,
    eq_div_iff (by linarith), ← h.height_eq_mul hT]

/-- The rim of the drop goes to the wall of the round tube. -/
theorem drop_eq_iff (hy : y ∈ blockExterior level corner) :
    level * drop y = corner * height y ↔
      √(faceSpread (roundMap γ ε y)) = ε * (3 + 5 * nodeGauge (roundMap γ ε y)) / 60 := by
  obtain ⟨p, h⟩ := exists_faceRanking hy.1 hy.2.1
  obtain ⟨hT, hh, -, -⟩ := h.exterior_bounds hy
  obtain ⟨hz, -, ht, ht1, hR, hw, hH, -⟩ := h.roundMap_spec hγ hγ' hε hεγ hy
  set t := nodeGauge (roundMap γ ε y)
  have ht0 : 0 < t := hγ.trans_le ht
  obtain ⟨-, hs1⟩ := tubeShare_bounds hε hεγ ht ht1
  have hR0 := h.half_le_rimLength hh
  have hs : √(faceSpread (roundMap γ ε y)) = rimLength y * height (roundMap γ ε y) := by
    rw [← hR, rimLength, div_mul_cancel₀ _ hH.ne']
  have hRn : rimLength y ≠ 0 := by linarith
  have e : rimLength y * (t * (1 - 3 * (3 * faceThird y * (1 - tubeShare ε t / rimLength y)))) -
      t * tubeShare ε t = t * ((1 - 9 * faceThird y) * (rimLength y - tubeShare ε t)) := by
    field_simp
    ring
  rw [hs, hz.height_eq_mul ht0, hw, ← mul_tubeShare ht0,
    ← sub_eq_zero (b := t * tubeShare ε t), e, mul_eq_zero, or_iff_right ht0.ne', mul_eq_zero,
    or_iff_left (by linarith : rimLength y - tubeShare ε t ≠ 0), faceThird, sub_eq_zero,
    mul_div_assoc', eq_div_iff hT.ne', one_mul]
  have := h.height_add_drop
  norm_num [level, corner]
  constructor <;> intro <;> linarith

/-- The vector of three leading coordinates is scaled by a positive factor. -/
theorem FaceRanking.triangleVector_roundMap (h : FaceRanking y p)
    (hy : y ∈ blockExterior level corner) {q : Fin 3 → Fin 5} (hq : ∀ i, y (p 2) ≤ y (q i)) :
    ∃ r : ℝ, 0 < r ∧ triangleVector q (roundMap γ ε y) = r • triangleVector q y := by
  obtain ⟨hT, -⟩ := h.exterior_bounds hy
  obtain ⟨hz, hz3, ht, -, -, -, -, hpos, -⟩ := h.roundMap_spec hγ hγ' hε hεγ hy
  refine ⟨_, ?_, h.triangleVector_reshape hT (roundFactor γ y) (roundFlare γ ε y) hq⟩
  rw [← hz3, ← hz.nodeGauge_eq]
  exact div_pos (mul_pos (hγ.trans_le ht) hpos) hT

end

/-- The map commutes with a renumbering of the vertices. -/
theorem roundMap_comp (γ ε : ℝ) (x : Fin 5 → ℝ) (σ : Equiv.Perm (Fin 5)) :
    roundMap γ ε (x ∘ σ) = roundMap γ ε x ∘ σ := by
  have r := fun k hk => ranked_comp_perm (k := k) hk x σ
  have hn : nodeGauge (x ∘ σ) = nodeGauge x := by rw [nodeGauge, nodeGauge, r 3 (by norm_num)]
  have hm : faceThird (x ∘ σ) = faceThird x := by
    rw [faceThird, faceThird, hn, drop, drop, r 2 (by norm_num), r 3 (by norm_num)]
  have hq : facePoint (x ∘ σ) = facePoint x ∘ σ := by
    funext i; simp only [facePoint, hn, r 3 (by norm_num), Function.comp_apply]
  have rq := fun k hk => ranked_comp_perm (k := k) hk (facePoint x) σ
  have hf : roundFactor γ (x ∘ σ) = roundFactor γ x := by
    rw [roundFactor, roundFactor, levelGauge, levelGauge, hm]
  have hR : rimLength (x ∘ σ) = rimLength x := by
    simp only [rimLength, faceSpread, height, r 0 (by norm_num), r 1 (by norm_num),
      r 2 (by norm_num)]
  have hk : roundFlare γ ε (x ∘ σ) = roundFlare γ ε x := by
    rw [roundFlare, roundFlare, hf, r 3 (by norm_num), hR, hm]
  funext i
  simp only [roundMap, reshape, flare, hf, hk, r 3 (by norm_num), hq, rq 2 (by norm_num),
    Function.comp_apply]

end Canon.CraneYetter
