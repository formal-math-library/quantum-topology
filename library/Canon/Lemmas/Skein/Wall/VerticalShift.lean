/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TangencyPoint
import Canon.Lemmas.Skein.Wall.VerticalPush
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Vertical shifts of the thickened surface in a wall chart

A function `D` of the point of `ℝ³` gives, through a wall chart `ψ : ℝ³ → S × ℝ`, the *vertical
shift* of the thickened surface which raises the point `ψ q` by `D q` and fixes the points which
are not values of `ψ`.  For a smooth `D` with compact support and Lipschitz constant `1 / 4` it is
a diffeomorphism, and the shifts of the segment between two such functions form a smooth family
of diffeomorphisms.  A vertical shift does not change the shadows: wall points, transversality to
the wall and the tangency points of a family are those of the given germs; the heights of the
points of the cores change by the values of `D`, linearly in `D`.

## Main definitions

* `Skein.KRel.shiftAt ψ D x`: the amount by which the point `x` is raised.
* `Skein.vertShift ψ D`: the vertical shift.
* `Skein.KRel.IsShiftDisp D`: `D` is smooth with compact support and Lipschitz constant `1 / 4`.
* `Skein.KRel.segDisp D₀ D₁ v`: the segment from `D₀` to `D₁`, with the parameter clamped
  outside `[0, 1]`.

## Main results

* `Skein.KRel.IsWallChart.exists_diffeomorph_family_vertShift_segDisp`: the vertical shifts of a
  segment form a smooth family of diffeomorphisms.
* `Skein.KRel.IsTangleGermFamily.comp_vertShift`, `Skein.KRel.IsTangleGerm.isTangleGermFamily_segDisp`:
  vertical shifts carry families of germs of tangles to families of germs of tangles, and the
  shifts of a segment carry a germ to a family of germs.
* `Skein.KRel.isCoreTransverse_vertShift_iff`, `Skein.KRel.IsWallTangencyPoint.comp_vertShift`:
  transversality and tangency points under vertical shifts.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The shift -/

open Classical in
/-- The amount by which the vertical shift with the displacement `D`, a function of the point
in the coordinates of `ψ`, raises the point `x`: the value of `D` at the point carried to `x`,
zero if `x` is not a value of `ψ`. -/
def shiftAt (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (D : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : S × ℝ) : ℝ :=
  if x ∈ range ψ then D (Fibred.fibreInv ψ x) else 0

/-- The vertical shift of the thickened surface with the displacement `D` in the coordinates of
`ψ`: the point `ψ q` is raised by `D q`, the points which are not values of `ψ` are fixed. -/
def vertShift (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (D : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : S × ℝ) : S × ℝ :=
  (x.1, x.2 + shiftAt ψ D x)

section Shift

variable {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {D D' : EuclideanSpace ℝ (Fin 3) → ℝ}
  {x : S × ℝ}

omit [TopologicalSpace S] in
/-- A vertical shift does not change the shadow. -/
@[simp]
theorem vertShift_fst : (vertShift ψ D x).1 = x.1 :=
  rfl

omit [TopologicalSpace S] in
/-- The height after a vertical shift. -/
@[simp]
theorem vertShift_snd : (vertShift ψ D x).2 = x.2 + shiftAt ψ D x :=
  rfl

omit [TopologicalSpace S] in
/-- A point which is not a value of the chart is not raised. -/
theorem shiftAt_of_notMem (hx : x ∉ range ψ) : shiftAt ψ D x = 0 := by
  simp [shiftAt, hx]

omit [TopologicalSpace S] in
/-- A value of the chart is raised by the displacement at the point carried to it. -/
theorem shiftAt_of_mem (hx : x ∈ range ψ) : shiftAt ψ D x = D (Fibred.fibreInv ψ x) := by
  simp [shiftAt, hx]

omit [TopologicalSpace S] in
/-- The zero displacement raises no point. -/
@[simp]
theorem shiftAt_zero : shiftAt ψ (fun _ => 0) x = 0 := by
  by_cases hx : x ∈ range ψ <;> simp [shiftAt, hx]

omit [TopologicalSpace S] in
/-- The shift with the zero displacement is the identity. -/
@[simp]
theorem vertShift_zero : vertShift ψ (fun _ => 0) x = x := by
  simp [vertShift]

omit [TopologicalSpace S] in
/-- The amount by which a point is raised is linear in the displacement. -/
theorem shiftAt_combo (a b : ℝ) :
    shiftAt ψ (fun q => a * D q + b * D' q) x = a * shiftAt ψ D x + b * shiftAt ψ D' x := by
  by_cases hx : x ∈ range ψ <;> simp [shiftAt, hx]

end Shift

/-! ### Displacements -/

/-- The function `D` on `ℝ³` is an admissible displacement of a vertical shift: it is smooth
with compact support and Lipschitz constant `1 / 4`. -/
structure IsShiftDisp (D : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The displacement is smooth. -/
  contDiff : ContDiff ℝ ∞ D
  /-- The displacement has compact support. -/
  hasCompactSupport : HasCompactSupport D
  /-- The displacement has Lipschitz constant `1 / 4`. -/
  lipschitzWith : LipschitzWith (1 / 4) D

/-- The zero displacement is admissible. -/
theorem isShiftDisp_zero : IsShiftDisp fun _ => 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, (LipschitzWith.const 0).weaken zero_le⟩

/-- The parameter of a segment clamped outside `[0, 1]`: a smooth function which is the identity
on `[0, 1]` and has its values in `[-1 / 2, 3 / 2]`. -/
def segClamp (v : ℝ) : ℝ :=
  1 / 2 + bandClamp (v - 1 / 2)

/-- The clamp is smooth. -/
theorem contDiff_segClamp : ContDiff ℝ ∞ segClamp :=
  contDiff_const.add (contDiff_bandClamp.comp (contDiff_id.sub contDiff_const))

/-- The clamp is the identity on `[0, 1]`. -/
theorem segClamp_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : segClamp v = v := by
  have h : |v - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [segClamp, bandClamp_of_abs_le h]
  ring

/-- The clamp has its values in `[-1 / 2, 3 / 2]`. -/
theorem abs_segClamp_sub_half_le (v : ℝ) : |segClamp v - 1 / 2| ≤ 1 := by
  have h : segClamp v - 1 / 2 = bandClamp (v - 1 / 2) := by
    rw [segClamp]
    ring
  rw [h]
  exact abs_bandClamp_le _

/-- The segment from the displacement `D₀` to the displacement `D₁`, with the parameter clamped
outside `[0, 1]`. -/
def segDisp (D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (v : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - segClamp v) * D₀ q + segClamp v * D₁ q

/-- The segment at a parameter of `[0, 1]`. -/
theorem segDisp_of_mem_Icc (D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : segDisp D₀ D₁ v = fun q => (1 - v) * D₀ q + v * D₁ q := by
  funext q
  rw [segDisp, segClamp_of_mem_Icc hv]

/-- The segment from a displacement to itself is constant. -/
@[simp]
theorem segDisp_self (D : EuclideanSpace ℝ (Fin 3) → ℝ) (v : ℝ) : segDisp D D v = D := by
  funext q
  rw [segDisp]
  ring

/-- The segment begins at the first displacement. -/
@[simp]
theorem segDisp_zero (D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ) : segDisp D₀ D₁ 0 = D₀ := by
  rw [segDisp_of_mem_Icc D₀ D₁ (left_mem_Icc.2 zero_le_one)]
  funext q
  ring

/-- The segment ends at the second displacement. -/
@[simp]
theorem segDisp_one (D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ) : segDisp D₀ D₁ 1 = D₁ := by
  rw [segDisp_of_mem_Icc D₀ D₁ (right_mem_Icc.2 zero_le_one)]
  funext q
  ring

/-- The displacements of a segment between admissible displacements have Lipschitz constant
`1 / 2`. -/
theorem IsShiftDisp.lipschitzWith_segDisp {D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₀ : IsShiftDisp D₀) (h₁ : IsShiftDisp D₁) (v : ℝ) :
    LipschitzWith (1 / 2) (segDisp D₀ D₁ v) := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  have hc := abs_le.1 (abs_segClamp_sub_half_le v)
  have hsum : |1 - segClamp v| + |segClamp v| ≤ 2 := by
    rcases abs_cases (1 - segClamp v) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases abs_cases (segClamp v) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith [hc.1, hc.2]
  have hd₀ := h₀.lipschitzWith.dist_le_mul q q'
  have hd₁ := h₁.lipschitzWith.dist_le_mul q q'
  have hq : (0 : ℝ) ≤ dist q q' := dist_nonneg
  have e1 : segDisp D₀ D₁ v q - segDisp D₀ D₁ v q' =
      (1 - segClamp v) * (D₀ q - D₀ q') + segClamp v * (D₁ q - D₁ q') := by
    simp only [segDisp]
    ring
  rw [Real.dist_eq] at hd₀ hd₁ ⊢
  have hcoe : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  have hcoe' : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe] at hd₀ hd₁
  rw [hcoe', e1]
  calc |(1 - segClamp v) * (D₀ q - D₀ q') + segClamp v * (D₁ q - D₁ q')|
      ≤ |1 - segClamp v| * |D₀ q - D₀ q'| + |segClamp v| * |D₁ q - D₁ q'| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |1 - segClamp v| * (1 / 4 * dist q q') + |segClamp v| * (1 / 4 * dist q q') :=
        add_le_add (mul_le_mul_of_nonneg_left hd₀ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hd₁ (abs_nonneg _))
    _ = (|1 - segClamp v| + |segClamp v|) * (1 / 4 * dist q q') := by ring
    _ ≤ 2 * (1 / 4 * dist q q') := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 1 / 2 * dist q q' := by ring

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {n m : ℕ}

/-! ### Shifts in a wall chart -/

/-- A value of a wall chart is raised by the displacement at its point. -/
theorem IsWallChart.shiftAt_apply (hψ : IsWallChart o W e ψ) (D : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : shiftAt ψ D (ψ q) = D q := by
  rw [shiftAt_of_mem (mem_range_self q), hψ.isFibreChart.fibreInv_apply]

/-- A vertical shift in a wall chart is the implanted map of `ℝ³` which adds the displacement to
the third coordinate. -/
theorem IsWallChart.vertShift_eq_implant (hψ : IsWallChart o W e ψ)
    (D : EuclideanSpace ℝ (Fin 3) → ℝ) (x : S × ℝ) :
    vertShift ψ D x =
      Fibred.implant ψ (fun q => q + D q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x := by
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    rw [hψ.isFibreChart.implant_apply, fibreChart_add_smul_single hψ.isFibreChart hψ.height,
      vertShift, hψ.shiftAt_apply]
  · simp [vertShift, shiftAt_of_notMem hx, Fibred.implant, hx]

/-- A vertical shift in a wall chart fixes the points which do not lie over the domain of the
base chart. -/
theorem IsWallChart.vertShift_of_notMem_source (hψ : IsWallChart o W e ψ)
    (D : EuclideanSpace ℝ (Fin 3) → ℝ) {x : S × ℝ} (hx : x.1 ∉ e.source) :
    vertShift ψ D x = x := by
  have hr : x ∉ range ψ := fun h => hx (hψ.mem_range_iff.1 h)
  simp [vertShift, shiftAt_of_notMem hr]

/-- A vertical shift in a wall chart fixes the points over the boundary. -/
theorem IsWallChart.vertShift_of_mem_boundary (hψ : IsWallChart o W e ψ)
    (D : EuclideanSpace ℝ (Fin 3) → ℝ) {x : S × ℝ} (hx : x.1 ∈ I.boundary S) :
    vertShift ψ D x = x :=
  hψ.vertShift_of_notMem_source D fun h =>
    (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot
      ⟨hψ.isInteriorPoint h, hx⟩

/-- **Diffeomorphisms from vertical displacements in a wall chart.**  A smooth family of
functions on `ℝ³` which vanish outside a compact set and have a common Lipschitz constant less
than one gives the smooth family of diffeomorphisms of the thickened surface of its vertical
shifts. -/
theorem IsWallChart.exists_diffeomorph_family_vertShift [T2Space S] (hψ : IsWallChart o W e ψ)
    {F : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ∞ F)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hsupp : ∀ v q, q ∉ K → F (v, q) = 0) {c : ℝ≥0} (hc : c < 1)
    (hlip : ∀ v, LipschitzWith c fun q => F (v, q)) :
    ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × S × ℝ => φ z.1 z.2) ∧
      ∀ v x, φ v x = vertShift ψ (fun q => F (v, q)) x := by
  have hnorm : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp
  have hl : ∀ v : ℝ, LipschitzWith c fun q : EuclideanSpace ℝ (Fin 3) =>
      F (v, q) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    intro v
    refine LipschitzWith.of_dist_le_mul fun q q' => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, hnorm, mul_one, ← dist_eq_norm]
    exact (hlip v).dist_le_mul q q'
  obtain ⟨φ, hφ, hφψ, hφK⟩ := hψ.isFibreChart.exists_diffeomorph_family
    (W := fun z => F z • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    (hF.smul contDiff_const) hK (fun v q hq => by rw [hsupp v q hq, zero_smul]) hc hl
  refine ⟨φ, hφ, fun v x => ?_⟩
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    rw [hφψ, fibreChart_add_smul_single hψ.isFibreChart hψ.height, vertShift, hψ.shiftAt_apply]
  · rw [hφK v x fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩, vertShift, shiftAt_of_notMem hx, add_zero]

/-- **The vertical shifts of a segment form a smooth family of diffeomorphisms.** -/
theorem IsWallChart.exists_diffeomorph_family_vertShift_segDisp [T2Space S]
    (hψ : IsWallChart o W e ψ) {D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (h₀ : IsShiftDisp D₀)
    (h₁ : IsShiftDisp D₁) :
    ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × S × ℝ => φ z.1 z.2) ∧
      ∀ v x, φ v x = vertShift ψ (segDisp D₀ D₁ v) x := by
  have hF : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => segDisp D₀ D₁ z.1 z.2 := by
    have hc : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => segClamp z.1 :=
      contDiff_segClamp.comp contDiff_fst
    exact ((contDiff_const.sub hc).mul (h₀.contDiff.comp contDiff_snd)).add
      (hc.mul (h₁.contDiff.comp contDiff_snd))
  have hK : IsCompact (tsupport D₀ ∪ tsupport D₁) :=
    h₀.hasCompactSupport.isCompact.union h₁.hasCompactSupport.isCompact
  have hsupp : ∀ (v : ℝ) (q : EuclideanSpace ℝ (Fin 3)), q ∉ tsupport D₀ ∪ tsupport D₁ →
      segDisp D₀ D₁ v q = 0 := by
    intro v q hq
    have h0 : D₀ q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (Or.inl h)
    have h1 : D₁ q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (Or.inr h)
    simp [segDisp, h0, h1]
  exact hψ.exists_diffeomorph_family_vertShift hF hK hsupp (c := 1 / 2)
    (by norm_num) fun v => h₀.lipschitzWith_segDisp h₁ v

/-- A vertical shift with an admissible displacement is a diffeomorphism of the thickened
surface. -/
theorem IsWallChart.exists_diffeomorph_vertShift [T2Space S] (hψ : IsWallChart o W e ψ)
    {D : EuclideanSpace ℝ (Fin 3) → ℝ} (hD : IsShiftDisp D) :
    ∃ Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ), ∀ x, Φ x = vertShift ψ D x := by
  obtain ⟨φ, -, hφ⟩ := hψ.exists_diffeomorph_family_vertShift_segDisp hD hD
  exact ⟨φ 0, fun x => by rw [hφ 0 x, segDisp_self]⟩

/-! ### Germs of tangles under vertical shifts -/

section Germ

variable {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
  {D D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A vertical shift with an admissible displacement carries germs of tangles to germs of
tangles. -/
theorem IsTangleGerm.comp_vertShift [T2Space S] (hg : IsTangleGerm I X c a)
    (hψ : IsWallChart o W e ψ) (hD : IsShiftDisp D) :
    IsTangleGerm I X (fun i q => vertShift ψ D (c i q)) fun j q => vertShift ψ D (a j q) := by
  obtain ⟨Φ, hΦ⟩ := hψ.exists_diffeomorph_vertShift hD
  have h := hg.comp_diffeomorph Φ fun x hx => by rw [hΦ, hψ.vertShift_of_mem_boundary D hx]
  simpa only [hΦ] using h

/-- A vertical shift with an admissible displacement carries families of germs of tangles to
families of germs of tangles. -/
theorem IsTangleGermFamily.comp_vertShift [T2Space S] (hG : IsTangleGermFamily I X C A)
    (hψ : IsWallChart o W e ψ) (hD : IsShiftDisp D) :
    IsTangleGermFamily I X (fun u i q => vertShift ψ D (C u i q))
      fun u j q => vertShift ψ D (A u j q) := by
  obtain ⟨Φ, hΦ⟩ := hψ.exists_diffeomorph_vertShift hD
  have h : IsTangleGermFamily I X (fun u i q => Φ (C u i q)) fun u j q => Φ (A u j q) :=
    ⟨fun i => Φ.contMDiff.comp (hG.contMDiff i),
      fun j => Φ.contMDiff.comp_contMDiffOn (hG.contMDiffOn j),
      fun u hu => (hG.isTangleGerm hu).comp_diffeomorph Φ fun x hx => by
        rw [hΦ, hψ.vertShift_of_mem_boundary D hx]⟩
  simpa only [hΦ] using h

/-- The vertical shifts of a segment between admissible displacements carry a germ of a tangle
to a family of germs of tangles. -/
theorem IsTangleGerm.isTangleGermFamily_segDisp [T2Space S] (hg : IsTangleGerm I X c a)
    (hψ : IsWallChart o W e ψ) (h₀ : IsShiftDisp D₀) (h₁ : IsShiftDisp D₁) :
    IsTangleGermFamily I X (fun v i q => vertShift ψ (segDisp D₀ D₁ v) (c i q))
      fun v j q => vertShift ψ (segDisp D₀ D₁ v) (a j q) := by
  obtain ⟨φ, hφ, hφv⟩ := hψ.exists_diffeomorph_family_vertShift_segDisp h₀ h₁
  have h := hg.isTangleGermFamily_diffeomorph hφ fun v x hx => by
    rw [hφv, hψ.vertShift_of_mem_boundary _ hx]
  simpa only [hφv] using h

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The shadows of the cores of a germ do not change under a vertical shift. -/
theorem core_vertShift_fst (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (D : EuclideanSpace ℝ (Fin 3) → ℝ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin n ⊕ Fin m) (s : ℝ) :
    (core (fun i q => vertShift ψ D (c i q)) (fun j q => vertShift ψ D (a j q)) k s).1 =
      (core c a k s).1 := by
  rw [core_comp]
  rfl

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The heights of the cores of a germ after a vertical shift. -/
theorem core_vertShift_snd (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (D : EuclideanSpace ℝ (Fin 3) → ℝ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin n ⊕ Fin m) (s : ℝ) :
    (core (fun i q => vertShift ψ D (c i q)) (fun j q => vertShift ψ D (a j q)) k s).2 =
      (core c a k s).2 + shiftAt ψ D (core c a k s) := by
  rw [core_comp]
  rfl

/-- Transversality of the cores to the wall does not change under a vertical shift. -/
theorem isCoreTransverse_vertShift_iff :
    IsCoreTransverse o W (fun i q => vertShift ψ D (c i q)) (fun j q => vertShift ψ D (a j q)) ↔
      IsCoreTransverse o W c a := by
  simp only [IsCoreTransverse, core_vertShift_fst]

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A family which moves only over a set still does after a vertical shift. -/
theorem IsLocalTangleFamilyOn.comp_vertShift {Q : Set S} (h : IsLocalTangleFamilyOn Q C A)
    (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (D : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsLocalTangleFamilyOn Q (fun u i q => vertShift ψ D (C u i q))
      fun u j q => vertShift ψ D (A u j q) := by
  intro k s hs
  rcases h k s hs with h1 | h1
  · refine Or.inl fun u hu t => ?_
    have h2 := h1 u hu t
    rcases k with i | j
    · exact congrArg (vertShift ψ D) h2
    · exact congrArg (vertShift ψ D) h2
  · refine Or.inr fun u hu => ?_
    rw [core_vertShift_fst]
    exact h1 u hu

/-- **Tangency points under vertical shifts.**  A tangency point of a family of germs of tangles
is a tangency point of the family shifted vertically, if the displacement is constant near the
point of the wall chart carried to the point of tangency. -/
theorem IsWallTangencyPoint.comp_vertShift (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (h : IsWallTangencyPoint o W e C A u₀ k s₀) {c₀ : ℝ}
    (hD : ∀ᶠ q in 𝓝 (Fibred.fibreInv ψ (core (C u₀) (A u₀) k s₀)), D q = c₀) :
    IsWallTangencyPoint o W e (fun u i q => vertShift ψ D (C u i q))
      (fun u j q => vertShift ψ D (A u j q)) u₀ k s₀ := by
  have hg := hG.isTangleGerm ⟨h.mem.1.le, h.mem.2.le⟩
  have hr : core (C u₀) (A u₀) k s₀ ∈ range ψ := hψ.mem_range_iff.2 h.mem_source
  have hcont : ContinuousAt (core (C u₀) (A u₀) k) s₀ :=
    (hg.continuousOn_core k).continuousAt (mem_interior_iff_mem_nhds.1 h.mem_dom)
  have hev : ∀ᶠ s in 𝓝 s₀, shiftAt ψ D (core (C u₀) (A u₀) k s) = c₀ := by
    have h1 : ∀ᶠ s in 𝓝 s₀, core (C u₀) (A u₀) k s ∈ range ψ :=
      hcont.eventually (hψ.isFibreChart.isOpen_range.mem_nhds hr)
    have h2 : ∀ᶠ s in 𝓝 s₀, D (Fibred.fibreInv ψ (core (C u₀) (A u₀) k s)) = c₀ :=
      ((hψ.isFibreChart.contMDiffAt_fibreInv hr).continuousAt.comp hcont).eventually hD
    filter_upwards [h1, h2] with s hs1 hs2
    rw [shiftAt_of_mem hs1, hs2]
  refine ⟨h.mem, h.mem_dom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [core_vertShift_fst] using h.mem_source
  · simpa only [core_vertShift_fst] using h.wall
  · simpa only [core_vertShift_fst] using h.tangent
  · simpa only [core_vertShift_fst] using h.deriv2
  · have h1 : (fun s => (core (fun i q => vertShift ψ D (C u₀ i q))
        (fun j q => vertShift ψ D (A u₀ j q)) k s).2) =ᶠ[𝓝 s₀]
        fun s => (core (C u₀) (A u₀) k s).2 + c₀ := by
      filter_upwards [hev] with s hs
      rw [core_vertShift_snd, hs]
    rw [h1.deriv_eq, deriv_add_const]
    exact h.slope
  · simpa only [core_vertShift_fst] using h.shadow
  · simpa only [core_vertShift_fst] using h.speed
  · simpa only [core_vertShift_fst] using h.unique

end Germ

end Skein.KRel
