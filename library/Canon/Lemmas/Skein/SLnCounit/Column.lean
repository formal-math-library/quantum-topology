/-
A column over a small box next to the wall, up to the top of the cube.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SpaceCube

/-!
# The column over a box at the wall

A box of half width `r ρ` and half depth `6 r / 5` around the middle of the square, between the
levels `1/4 - 11r/8` and `1/4`, is continued to a column up to the top: between the levels `3/10`
and `35/100` it is carried to the block `[1/2, 3/4]` of second coordinates, and then it widens.
Diagrams over the square which agree outside the column and have in it parts of equal value have
equal values.

## Main definitions

* `Skein.SLnCounit.column`: the column, as a map of the cube.

## Main results

* `Skein.SLnCounit.mem_column_image_iff`: its points.
* `Skein.SLnCounit.presentedVal_eq_of_column`: replacing its contents.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe w₀ u₀

namespace Skein.SLnCounit

/-- How far the column at a level has moved towards the block. -/
def columnShare (z : ℝ) : ℝ :=
  smoothStep (3 / 10) (35 / 100) z

/-- The middle second coordinate of the column at a level. -/
def columnMid (z : ℝ) : ℝ :=
  (1 - columnShare z) * (1 / 2) + columnShare z * (5 / 8)

/-- The extent of the column in the second coordinate at a level. -/
def columnDepth (r z : ℝ) : ℝ :=
  (1 - columnShare z) * (12 / 5 * r) + columnShare z * (1 / 4)

/-- The extent of the column in the first coordinate at a level. -/
def columnWidth (r ρ z : ℝ) : ℝ :=
  (1 - smoothStep (36 / 100) (39 / 100) z) * (2 * r * ρ) +
    smoothStep (36 / 100) (39 / 100) z * (49 / 50)

/-- The column with the levels `Z`, as a map of the cube. -/
def column (r ρ : ℝ) (Z : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + columnWidth r ρ (Z p.2.2) * (p.1 - 1 / 2),
    columnMid (Z p.2.2) + columnDepth r (Z p.2.2) * (p.2.1 - 1 / 2), Z p.2.2)

/-- The levels of a column: translated by its bottom below, the levels themselves above. -/
structure IsColumnLevel (r : ℝ) (Z : ℝ → ℝ) : Prop where
  /-- They are smooth. -/
  contDiff : ContDiff ℝ ∞ Z
  /-- They increase. -/
  deriv_pos : ∀ t, 0 < deriv Z t
  /-- The bottom. -/
  eq_add : ∀ t ≤ 1 / 20, Z t = t + (1 / 4 - 11 / 8 * r)
  /-- The top. -/
  eq_self : ∀ t, 45 / 100 ≤ t → Z t = t

variable {r ρ : ℝ} {Z : ℝ → ℝ}

/-- There are levels of a column. -/
theorem exists_isColumnLevel (hr : 0 < r) : ∃ Z, IsColumnLevel r Z := by
  obtain ⟨Z, h1, h2, h3, h4⟩ := exists_smooth_increasing_glue
    (f := fun t => t + (1 / 4 - 11 / 8 * r)) (g := id) (contDiff_id.add contDiff_const) contDiff_id
    (fun t => by simp) (fun t => by simp) (show (1 / 20 : ℝ) < 45 / 100 by norm_num)
    (by simp only [id_eq]; linarith)
  exact ⟨Z, h1, h2, h3, h4⟩

/-- The width of a column is positive and less than one. -/
theorem columnWidth_mem (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    columnWidth r ρ z ∈ Ioo (0 : ℝ) 1 := by
  have h : 2 * r * ρ ∈ Ioo (0 : ℝ) 1 := ⟨by have := hρ.1; positivity, by nlinarith [hρ.1, hρ.2]⟩
  have := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem h
    (show (49 / 50 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    (t := smoothStep (36 / 100) (39 / 100) z)
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  rw [columnWidth]
  convert this using 1
  simp only [smul_eq_mul]
  ring

/-- The column stays inside in the second coordinate. -/
theorem columnDepth_mem (hr : 0 < r) (hr' : r ≤ 1 / 32) (z : ℝ) :
    0 < columnDepth r z ∧ columnDepth r z / 2 < columnMid z ∧
      columnMid z + columnDepth r z / 2 < 1 := by
  have h0 := smoothStep_nonneg (3 / 10) (35 / 100) z
  have h1 := smoothStep_le_one (3 / 10) (35 / 100) z
  simp only [columnDepth, columnMid, columnShare]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The column is smooth. -/
theorem contDiff_column (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ (column r ρ Z) := by
  have hs : ∀ a b : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => smoothStep a b (Z p.2.2) := fun a b =>
    (contDiff_smoothStep a b).comp (hZ.comp contDiff_snd.snd)
  refine (contDiff_const.add (ContDiff.mul ?_ (contDiff_fst.sub contDiff_const))).prodMk
    ((ContDiff.add ?_ (ContDiff.mul ?_ (contDiff_snd.fst.sub contDiff_const))).prodMk
      (hZ.comp contDiff_snd.snd))
  · exact ((contDiff_const.sub (hs _ _)).mul contDiff_const).add ((hs _ _).mul contDiff_const)
  · exact ((contDiff_const.sub (hs _ _)).mul contDiff_const).add ((hs _ _).mul contDiff_const)
  · exact ((contDiff_const.sub (hs _ _)).mul contDiff_const).add ((hs _ _).mul contDiff_const)

/-- The derivative of the column in the horizontal directions. -/
theorem fderiv_column_horizontal (hZ : ContDiff ℝ ∞ Z) (p : ℝ × ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ (column r ρ Z) p (a, b, 0) =
      (columnWidth r ρ (Z p.2.2) * a, columnDepth r (Z p.2.2) * b, 0) := by
  have hd := ((contDiff_column (r := r) (ρ := ρ) hZ).differentiable (by simp) p)
  have hl : HasDerivAt (fun t : ℝ => p + t • ((a, b, 0) : ℝ × ℝ × ℝ)) (a, b, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b, 0) : ℝ × ℝ × ℝ)).const_add p
  have h1 : HasFDerivAt (column r ρ Z) (fderiv ℝ (column r ρ Z) p)
      (p + (0 : ℝ) • ((a, b, 0) : ℝ × ℝ × ℝ)) := by simpa using hd.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ =>
      ((1 / 2 + columnWidth r ρ (Z p.2.2) * (p.1 + t * a - 1 / 2),
        columnMid (Z p.2.2) + columnDepth r (Z p.2.2) * (p.2.1 + t * b - 1 / 2), Z p.2.2) :
        ℝ × ℝ × ℝ)) (columnWidth r ρ (Z p.2.2) * a, columnDepth r (Z p.2.2) * b, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
    · convert ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1).sub_const
        (1 / 2)).const_mul (columnWidth r ρ (Z p.2.2)) |>.const_add (1 / 2) using 1 <;> simp
    · convert ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add p.2.1).sub_const
        (1 / 2)).const_mul (columnDepth r (Z p.2.2)) |>.const_add (columnMid (Z p.2.2))
        using 1 <;> simp
  refine (h1.comp_hasDerivAt (0 : ℝ) hl).unique (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  simp [column]

/-- The derivative of the column in the last coordinate. -/
theorem fderiv_column_level (hZ : ContDiff ℝ ∞ Z) (p w : ℝ × ℝ × ℝ) :
    (fderiv ℝ (column r ρ Z) p w).2.2 = deriv Z p.2.2 * w.2.2 := by
  have hd := (((contDiff_column (r := r) (ρ := ρ) hZ).differentiable (by simp) p).hasFDerivAt)
  have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp p hd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Z q.2.2) _ p :=
    ((hZ.differentiable (by simp) p.2.2).hasDerivAt).comp_hasFDerivAt p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  exact congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L w) (h1.unique h2)

/-- The column is injective. -/
theorem column_injective (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) : Function.Injective (column r ρ Z) := by
  intro p q h
  simp only [column, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : p.2.2 = q.2.2 := (strictMono_of_deriv_pos hZ.deriv_pos).injective h3
  rw [e] at h1 h2
  refine Prod.ext ?_ (Prod.ext ?_ e)
  · simpa [(columnWidth_mem hr hr' hρ (Z q.2.2)).1.ne'] using h1
  · simpa [(columnDepth_mem hr hr' (Z q.2.2)).1.ne'] using h2

/-- **The points of the column.** -/
theorem mem_column_image_iff (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) {p : ℝ × ℝ × ℝ} :
    p ∈ column r ρ Z '' Icc 0 1 ↔ p.2.2 ∈ Icc (1 / 4 - 11 / 8 * r) 1 ∧
      |p.1 - 1 / 2| ≤ columnWidth r ρ p.2.2 / 2 ∧
      |p.2.1 - columnMid p.2.2| ≤ columnDepth r p.2.2 / 2 := by
  have hz0 : Z 0 = 1 / 4 - 11 / 8 * r := by rw [hZ.eq_add 0 (by norm_num), zero_add]
  have hz1 : Z 1 = 1 := hZ.eq_self 1 (by norm_num)
  have hmono := strictMono_of_deriv_pos hZ.deriv_pos
  constructor
  · rintro ⟨q, ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩, rfl⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2 c1 c2
    simp only [column, add_sub_cancel_left]
    refine ⟨⟨hz0 ▸ hmono.monotone c1, hz1 ▸ hmono.monotone c2⟩, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (columnWidth_mem hr hr' hρ _).1, div_eq_mul_inv _ (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩)
        (columnWidth_mem hr hr' hρ _).1.le
    · rw [abs_mul, abs_of_pos (columnDepth_mem hr hr' _).1, div_eq_mul_inv _ (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩)
        (columnDepth_mem hr hr' _).1.le
  · rintro ⟨hz, hx, hy⟩
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one hZ.contDiff.continuous.continuousOn
      (by rwa [hz0, hz1] : p.2.2 ∈ Icc (Z 0) (Z 1))
    have hW := (columnWidth_mem hr hr' hρ p.2.2).1
    have hH := (columnDepth_mem hr hr' p.2.2).1
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    refine ⟨(1 / 2 + (p.1 - 1 / 2) / columnWidth r ρ p.2.2,
      1 / 2 + (p.2.1 - columnMid p.2.2) / columnDepth r p.2.2, t), ⟨⟨?_, ?_, ht.1⟩, ?_, ?_, ht.2⟩,
      ?_⟩
    · have : -(1 / 2) ≤ (p.1 - 1 / 2) / columnWidth r ρ p.2.2 :=
        (le_div_iff₀ hW).2 (by linarith)
      simp only [Prod.fst_zero]
      linarith
    · have : -(1 / 2) ≤ (p.2.1 - columnMid p.2.2) / columnDepth r p.2.2 :=
        (le_div_iff₀ hH).2 (by linarith)
      simp only [Prod.fst_zero, Prod.snd_zero]
      linarith
    · have : (p.1 - 1 / 2) / columnWidth r ρ p.2.2 ≤ 1 / 2 := (div_le_iff₀ hW).2 (by linarith)
      simp only [Prod.fst_one]
      linarith
    · have : (p.2.1 - columnMid p.2.2) / columnDepth r p.2.2 ≤ 1 / 2 :=
        (div_le_iff₀ hH).2 (by linarith)
      simp only [Prod.fst_one, Prod.snd_one]
      linarith
    · simp only [column, hte, add_sub_cancel_left, mul_div_cancel₀ _ hW.ne',
        mul_div_cancel₀ _ hH.ne']
      exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

/-- **Up to the level `3/10` the column is the box.** -/
theorem mem_column_image_iff_of_le (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 3 / 10) :
    p ∈ column r ρ Z '' Icc 0 1 ↔ 1 / 4 - 11 / 8 * r ≤ p.2.2 ∧ |p.1 - 1 / 2| ≤ r * ρ ∧
      |p.2.1 - 1 / 2| ≤ r * (6 / 5) := by
  rw [mem_column_image_iff hr hr' hρ hZ]
  simp only [columnWidth, columnMid, columnDepth, columnShare,
    smoothStep_of_le (show (36 / 100 : ℝ) < 39 / 100 by norm_num) (by linarith : p.2.2 ≤ 36 / 100),
    smoothStep_of_le (show (3 / 10 : ℝ) < 35 / 100 by norm_num) hp, mem_Icc]
  refine ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ => ⟨h1, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, by linarith⟩, ?_, ?_⟩⟩
  all_goals ring_nf at *; linarith

/-- The column as a cube of the plane times the line. -/
theorem isSurfaceCube_column (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) : IsSurfaceCube openSquareOpens (surfacePt ∘ column r ρ Z) := by
  have hc := contDiff_column (r := r) (ρ := ρ) hZ.contDiff
  refine ⟨contMDiff_iff_contDiff.2 (hc.fst.prodMk hc.snd.fst), hc.snd.snd,
    fun x _ y _ h => column_injective hr hr' hρ hZ (surfacePt_injective h), fun x hx => ?_⟩
  obtain ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩ := hx
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2 c1 c2
  have hW := columnWidth_mem hr hr' hρ (Z x.2.2)
  obtain ⟨hH, hH1, hH2⟩ := columnDepth_mem hr hr' (Z x.2.2)
  obtain ⟨hz0, hz1⟩ := ((mem_column_image_iff hr hr' hρ hZ).1
    ⟨x, ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩, rfl⟩).1
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨show 0 ≤ (column r ρ Z x).2.2 by linarith, hz1⟩, ?_⟩
  · show 0 < 1 / 2 + _
    nlinarith [hW.1, hW.2]
  · show 1 / 2 + _ < 1
    nlinarith [hW.1, hW.2]
  · show 0 < columnMid _ + _
    nlinarith
  · show columnMid _ + _ < 1
    nlinarith
  · have hd : ∀ w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ column r ρ Z) x w =
        fderiv ℝ (column r ρ Z) x w := fun w => spaceDeriv_plane (hc.differentiable (by simp) x) w
    rw [hd, hd, hd, fderiv_column_horizontal hZ.contDiff, fderiv_column_horizontal hZ.contDiff]
    simp only [det3, mul_one, mul_zero, fderiv_column_level hZ.contDiff]
    have := mul_pos (mul_pos hW.1 hH) (hZ.deriv_pos x.2.2)
    linarith

variable {V : Type u₀} [Category.{w₀} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Replacing the contents of the column.**  Two diagrams that agree outside the column and
consist in it of parts of equal values have equal values. -/
theorem presentedVal_eq_of_column (hθ : TensorCat.IsRibbon θ) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) {A B X Y : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred) (T : Fin 2 → Diagram A B)
    (E : Fin 2 → Diagram X Y)
    (hin : ∀ i, {z | z ∈ (T i).figure.1 ∧ z.1 ∈ column r ρ Z '' Icc 0 1} =
        ((E i).figure.map (column r ρ Z)).1 ∧
      {w | w ∈ (T i).figure.2 ∧ (range w.1 ∩ column r ρ Z '' Icc 0 1).Nonempty} =
        ((E i).figure.map (column r ρ Z)).2)
    (hout : ∀ i j, ∀ z ∈ (T i).figure.1, z.1 ∉ column r ρ Z '' Icc 0 1 → z ∈ (T j).figure.1)
    (hout' : ∀ i j, ∀ w ∈ (T i).figure.2, Disjoint (range w.1) (column r ρ Z '' Icc 0 1) →
      w ∈ (T j).figure.2)
    (hE : (E 0).presentedVal hθ hX hY = (E 1).presentedVal hθ hX hY) :
    (T 0).presentedVal hθ hA hB = (T 1).presentedVal hθ hA hB :=
  Diagram.presentedVal_eq_of_isSpaceCube hθ ((contDiff_column hZ.contDiff).differentiable (by simp))
    (isSurfaceCube_column hr hr' hρ hZ) hA hB hX hY T E hin hout hout' hE

end Skein.SLnCounit

end
