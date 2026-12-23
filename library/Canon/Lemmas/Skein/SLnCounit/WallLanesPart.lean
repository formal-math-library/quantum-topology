/-
The lanes as pictures of strands at the wall, in the column.
-/
import Canon.Lemmas.Skein.SLnCounit.ColouredPoints
import Canon.Lemmas.Skein.SLnCounit.WallExchange
import Canon.Lemmas.Skein.SLnCounit.WallLanes
import Canon.Lemmas.Skein.SLnCounit.WallParts
import Canon.Lemmas.Skein.SLnCounit.WallPictureFrames

/-!
# The part of strands running through the column

A strand of a picture at the wall is, in the scaled box, a curve graded by the level, and with the
collar over its end point it is the image of a lane in the lower half of the column.  In the upper
half the column shrinks lanes towards the centre line, so they are lanes in the middle of a row.

## Main definitions

* `Skein.SLnCounit.strandCurve`, `Skein.SLnCounit.strandSet`: a strand in the box of the cube.

## Main results

* `Skein.SLnCounit.wallFrame_wallStrand`: it is the strand of the picture.
* `Skein.SLnCounit.IsWallData.map_colouredPoints`: the lanes in the lower half of the column.
* `Skein.SLnCounit.exists_shrunk`: lanes in the upper half of the column.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein WebPicture

variable {R : Type u} [CommRing R] {n m : ℕ} (v : Rˣ) {r ρ : ℝ} {Z : ℝ → ℝ}

/-- A strand from the place `b` to the end point of height `a` at the place `a`, at a level of
the cube. -/
def strandCurve (r a b z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * a * Real.smoothTransition (5 / 2 - (1 / 2 - z) / r),
    1 / 2 + r * (a + (b - a) * Real.smoothTransition ((1 / 2 - z) / r - 1)), z)

/-- The oriented framed points of a strand in the box, directed upwards if `k`. -/
def strandSet (r a b : ℝ) (k : Bool) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  framedSet (Icc (1 / 2 - 11 / 4 * r) (1 / 2)) (strandCurve r a b)
    (fun z => outward k • deriv (strandCurve r a b) z) fun _ => (1, 0, 0)

/-- The curve of a strand is smooth. -/
theorem contDiff_strandCurve (r a b : ℝ) : ContDiff ℝ ∞ (strandCurve r a b) := by
  have ht : ContDiff ℝ ∞ fun z : ℝ => (1 / 2 - z) / r :=
    (contDiff_const.sub contDiff_id).div_const _
  exact (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub ht)))).prodMk
    ((contDiff_const.add (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (ht.sub contDiff_const)))))).prodMk contDiff_id)

/-- The point of a strand of the picture at the time `t`, in the box of the cube. -/
theorem wallMap_wallStrandPoint (hr : r ≠ 0) (a b t : ℝ) :
    wallMap r (wallStrandPoint a b a t) = strandCurve r a b (1 / 2 - r * t) := by
  have e : (1 / 2 - (1 / 2 - r * t)) / r = t := by rw [sub_sub_cancel, mul_div_cancel_left₀ _ hr]
  simp only [wallMap, wallStrandPoint, strandCurve, e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mul_assoc]

/-- Its velocity there. -/
theorem wallLin_deriv_wallStrandPoint (hr : r ≠ 0) (a b t : ℝ) :
    wallLin r (deriv (wallStrandPoint a b a) t) =
      (-r) • deriv (strandCurve r a b) (1 / 2 - r * t) := by
  have h1 := (hasFDerivAt_wallMap r (wallStrandPoint a b a t)).comp_hasDerivAt t
    ((contDiff_wallStrandPoint a b a).differentiable (by simp) t).hasDerivAt
  have hl : HasDerivAt (fun t => 1 / 2 - r * t) (-r) t :=
    (((hasDerivAt_id t).const_mul r).const_sub (1 / 2)).congr_deriv (by simp)
  have h2 := ((contDiff_strandCurve r a b).differentiable (by simp)
    (1 / 2 - r * t)).hasDerivAt.scomp t hl
  exact h1.unique (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => wallMap_wallStrandPoint hr a b s))

/-- **A strand of a picture at the wall in the box of the cube.** -/
theorem wallFrame_wallStrand (hr : 0 < r) (hρ : ρ ≤ 1) {a b : ℝ} (ha : |a| < ρ) (hb : |b| ≤ 1)
    (d : Bool) :
    wallFrame r id '' (oriented d (WebPicture.wallStrand a b a) ∩ pairsOver (standardWallBox ρ)) =
      strandSet r a b (!d) := by
  have hbox : ∀ t : ℝ, 0 ≤ t →
      (modelPoint (wallStrandPoint a b a t) ∈ standardWallBox ρ ↔ t ≤ 11 / 4) := by
    intro t ht
    have hc : ((modelPoint (wallStrandPoint a b a t)).1.1,
        (modelPoint (wallStrandPoint a b a t)).2) = wallStrandPoint a b a t :=
      coe_modelPoint (x := wallStrandPoint a b a t) ht
    obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc
    have h0 := Real.smoothTransition.nonneg (t - 1)
    have h1 := Real.smoothTransition.le_one (t - 1)
    have g0 := Real.smoothTransition.nonneg (5 / 2 - t)
    have g1 := Real.smoothTransition.le_one (5 / 2 - t)
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    have hh : |a * Real.smoothTransition (5 / 2 - t)| ≤ ρ := by
      rw [abs_mul, abs_of_nonneg g0]
      exact (mul_le_of_le_one_right (abs_nonneg a) g1).trans ha.le
    have hx : |a + (b - a) * Real.smoothTransition (t - 1)| ≤ 6 / 5 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    simp only [standardWallBox, mem_ofPred_eq, hc1, hc2]
    exact ⟨fun h => by simpa using h.2.2, fun h => ⟨hh, by simpa using hx, by simpa using h⟩⟩
  have hsign : ∀ t, outward d • wallLin r (deriv (wallStrandPoint a b a) t) =
      r • (outward (!d) • deriv (strandCurve r a b) (1 / 2 - r * t)) := fun t => by
    rw [wallLin_deriv_wallStrandPoint hr.ne', smul_smul, smul_smul]
    cases d <;> simp [outward]
  have hvert : wallLin r (0, 1) = r • ((1, 0, 0) : ℝ × ℝ × ℝ) := by simp [wallLin]
  have h := image_wallFrame_iUnion (ι := Unit) r id (g := fun _ => wallStrandPoint a b a)
    (g' := fun _ => deriv (wallStrandPoint a b a)) (K := Ici 0)
    (fun _ t _ => ((contDiff_wallStrandPoint a b a).differentiable (by simp) t).hasDerivAt
      |>.hasDerivWithinAt) (fun _ _ ht => ht) (uniqueDiffOn_Ici 0) d (standardWallBox ρ)
  rw [iUnion_const, iUnion_const] at h
  refine h.trans (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨t, ⟨ht, htB⟩, hp, α, β, γ, hα, hβ, hv, hν⟩
    simp only [fderiv_id, ContinuousLinearMap.id_apply, id, hsign, hvert, smul_smul]
      at hp hv hν
    have ht' := (hbox t ht).1 htB
    refine ⟨1 / 2 - r * t, ⟨by nlinarith, by nlinarith [mem_Ici.1 ht]⟩,
      hp.trans (wallMap_wallStrandPoint hr.ne' a b t), α * r, β * r, γ * r, mul_pos hα hr,
      mul_pos hβ hr, ?_, ?_⟩
    · rw [hv, smul_smul, mul_assoc]
    · simp only [hν, smul_smul, mul_assoc]
  · rintro ⟨u, ⟨hu1, hu2⟩, hp, α, β, γ, hα, hβ, hv, hν⟩
    obtain ⟨t, rfl⟩ : ∃ t, u = 1 / 2 - r * t :=
      ⟨(1 / 2 - u) / r, by rw [mul_div_cancel₀ _ hr.ne', sub_sub_cancel]⟩
    have ht : 0 ≤ t := by nlinarith
    have ht' : t ≤ 11 / 4 := by nlinarith
    refine ⟨t, ⟨ht, (hbox t ht).2 ht'⟩, hp.trans (wallMap_wallStrandPoint hr.ne' a b t).symm,
      α / r, β / r, γ / r, div_pos hα hr, div_pos hβ hr, ?_, ?_⟩
    · simp only [fderiv_id, ContinuousLinearMap.id_apply, hsign]
      rw [hv, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne']
    · simp only [fderiv_id, ContinuousLinearMap.id_apply, hsign, hvert]
      simp only [hν, smul_smul, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

variable {v}

/-- Framed points along a curve in the lower half are the ribbon along it. -/
theorem lowFigure_framedSet_deriv {K : Set ℝ} {c : ℝ → ℝ × ℝ × ℝ} (hc : Differentiable ℝ c)
    (k : Bool) :
    lowFigure (R := R) (n := n) v
        (framedSet K c (fun z => outward k • deriv c z) fun _ => (1, 0, 0)) =
      curveFigureOn K (squeeze false ∘ c) (fun _ => (1, 0, 0)) (outward k) (colour v) := by
  rw [lowFigure_framedSet v K c _ (outward_ne_zero k), curveFigureOn_map_squeeze false hc]
  simp

/-- Framed points of several sets. -/
theorem lowFigure_iUnion {ι : Type*}
    (S : ι → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    lowFigure (R := R) (n := n) v (⋃ i, S i) = ⨆ i, lowFigure v (S i) :=
  Prod.ext (by simp only [lowFigure, Figure.map, image_iUnion, Prod.fst_iSup, iSup_eq_iUnion])
    (by simp [lowFigure, Figure.map, Prod.snd_iSup])

/-- A ribbon in another increasing parameter, with framings scaled by positive factors. -/
theorem curveFigureOn_reparam {C : Type*} [Category C] {p l : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hpos : ∀ s, 0 < deriv p s) {a b : ℝ} (hab : a ≤ b) {γ ν ν' : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) (hl : ∀ s ∈ Icc a b, 0 < l s ∧ ν s = l s • ν' (p s)) (σ : ℝ)
    (X : C) :
    curveFigureOn (Icc a b) (γ ∘ p) ν σ X = curveFigureOn (Icc (p a) (p b)) γ ν' σ X := by
  have hd : ∀ s, deriv (γ ∘ p) s = deriv p s • deriv γ (p s) := fun s =>
    ((hγ (p s)).hasDerivAt.scomp s (hp s).hasDerivAt).deriv
  have hmono := (strictMono_of_deriv_pos hpos).monotone
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨p s, ⟨hmono hs.1, hmono hs.2⟩, x * deriv p s, mul_pos hx (hpos s), y * l s,
      mul_pos hy (hl s hs).1, e * deriv p s, ?_⟩
    rw [hd, (hl s hs).2, smul_smul, smul_smul, smul_smul, mul_right_comm x σ]
    rfl
  · rintro ⟨u, hu, x, hx, y, hy, e, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab hp.continuous.continuousOn hu
    have hp' := (hpos s).ne'
    have hl' := (hl s hs).1.ne'
    refine ⟨s, hs, x / deriv p s, div_pos hx (hpos s), y / l s, div_pos hy (hl s hs).1,
      e / deriv p s, ?_⟩
    rw [hd, (hl s hs).2, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hl',
      div_mul_cancel₀ _ hp', show x / deriv p s * σ * deriv p s = x * σ by field_simp]
    rfl

/-- A strand with its collar, over all levels. -/
def wallCurve (r a b q z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * a * (Real.smoothTransition (5 / 2 - (1 / 2 - z) / r) *
      (1 - smoothStep (8 / 10) (9 / 10) z)),
    (1 - smoothStep (6 / 10) (7 / 10) z) *
        (1 / 2 + r * (a + (b - a) * Real.smoothTransition ((1 / 2 - z) / r - 1))) +
      smoothStep (6 / 10) (7 / 10) z * q, z)

/-- The strand with its collar is smooth. -/
theorem contDiff_wallCurve (r a b q : ℝ) : ContDiff ℝ ∞ (wallCurve r a b q) := by
  have ht : ContDiff ℝ ∞ fun z : ℝ => (1 / 2 - z) / r :=
    (contDiff_const.sub contDiff_id).div_const _
  exact (contDiff_const.add (contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ht)).mul (contDiff_const.sub (contDiff_smoothStep _ _))))).prodMk
    ((((contDiff_const.sub (contDiff_smoothStep _ _)).mul (contDiff_const.add (contDiff_const.mul
      (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (ht.sub contDiff_const))))))).add
      ((contDiff_smoothStep _ _).mul contDiff_const)).prodMk contDiff_id)

/-- The ribbon of a strand with its collar is that of both. -/
theorem lowFigure_strandSet_union (hr : 0 < r) (hr' : r ≤ 1 / 32) (a b q : ℝ) (k : Bool) :
    lowFigure (R := R) (n := n) v (strandSet r a b k ∪ collarSet r a q k) =
      curveFigureOn (Icc (1 / 2 - 11 / 4 * r) 1) (squeeze false ∘ wallCurve r a b q)
        (fun _ => (1, 0, 0)) (outward k) (colour v) := by
  have hs : Differentiable ℝ (squeeze false) := (contDiff_squeeze false).differentiable (by simp)
  rw [lowFigure_union, strandSet, collarSet,
    lowFigure_framedSet_deriv ((contDiff_strandCurve r a b).differentiable (by simp)),
    lowFigure_framedSet_deriv ((contDiff_collarCurve r a q).differentiable (by simp)),
    ← Icc_union_Icc_eq_Icc (by linarith : 1 / 2 - 11 / 4 * r ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) ≤ 1), curveFigureOn_union]
  have hlow : ∀ z ≤ (1 / 2 : ℝ), strandCurve r a b z = wallCurve r a b q z := fun z hz => by
    simp [strandCurve, wallCurve,
      smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num) (by linarith : z ≤ 8 / 10),
      smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (by linarith : z ≤ 6 / 10)]
  have hhigh : ∀ z, (1 / 2 : ℝ) ≤ z → collarCurve r a q z = wallCurve r a b q z := fun z hz => by
    have h : (1 / 2 - z) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    simp only [collarCurve, wallCurve,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 5 / 2 - (1 / 2 - z) / r by linarith),
      Real.smoothTransition.zero_of_nonpos (show (1 / 2 - z) / r - 1 ≤ 0 by linarith),
      mul_zero, add_zero, one_mul]
  have hd : ∀ {c : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ c → Differentiable ℝ (squeeze false ∘ c) :=
    fun hc => hs.comp (hc.differentiable (by simp))
  exact congrArg₂ (· ⊔ ·)
    (curveFigureOn_congr (by linarith) (hd (contDiff_strandCurve r a b))
      (hd (contDiff_wallCurve r a b q)) (fun z hz => congrArg (squeeze false) (hlow z hz.2))
      (fun _ _ => rfl) _ _)
    (curveFigureOn_congr (by norm_num) (hd (contDiff_collarCurve r a q))
      (hd (contDiff_wallCurve r a b q)) (fun z hz => congrArg (squeeze false) (hhigh z hz.1))
      (fun _ _ => rfl) _ _)

/-- The ribbon of a moving point drawn by a map of space. -/
theorem map_figure_colouredPoints (L : Lanes m) (k : Fin m → Bool)
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f) :
    (colouredPoints (R := R) (n := n) v L k).figure.map f =
      ⨆ i, curveFigureOn (Icc 0 1) (f ∘ fun s => ((L.pos i s).1, (L.pos i s).2, s))
        (fun s => fderiv ℝ f ((L.pos i s).1, (L.pos i s).2, s) (1, 0, 0))
        (outward (k i)) (colour v) := by
  rw [MovingPoints.figure_eq_iSup_curveFigure, Figure.map_iSup]
  exact iSup_congr fun i => curveFigureOn_map hf
    (((colouredPoints v L k).contDiff_curve i).differentiable (by simp)) _ _ _ _

/-- The column composed with a half stretches the first coordinate direction by its width. -/
theorem fderiv_column_squeeze (hZ : ContDiff ℝ ∞ Z) (top : Bool) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (column r ρ Z ∘ squeeze top) p (1, 0, 0) =
      columnWidth r ρ (Z ((level top + p.2.2) / 2)) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  rw [fderiv_comp p ((contDiff_column hZ).differentiable (by simp) _)
    ((contDiff_squeeze top).differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    fderiv_squeeze, squeezeL_apply]
  simp [squeeze, fderiv_column_horizontal hZ]

variable {a b w : Fin m → ℝ}

/-- A lane in the lower half of the column is at a point of its strand with the collar. -/
theorem IsWallData.column_squeeze_lanes (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) (i : Fin m) (s : ℝ) :
    column r ρ Z (squeeze false
        (((hd.lanes hr hr' hρ hZ).pos i s).1, ((hd.lanes hr hr' hρ hZ).pos i s).2, s)) =
      squeeze false (wallCurve r (a i) (b i) (1 / 2 + w i / 4) (2 * Z (s / 2))) := by
  have hss : smoothStep (6 / 10) (7 / 10) (2 * Z (s / 2)) = columnShare (Z (s / 2)) := by
    simp only [columnShare, smoothStep]
    congr 1
    ring
  have e (x y z : ℝ) : squeeze false (x, y, z) = (x, y, z / 2) := by simp [squeeze, level]
  rw [e, hd.column_lanes hr hr' hρ hZ, wallCurve, e, hss, wallHeight, wallSide]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · ring_nf
  · simp

/-- **The lanes in the lower half of the column are the strands with their collars.** -/
theorem IsWallData.map_colouredPoints (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) (k : Fin m → Bool)
    {X Y : Boundary (VectorCat R n v)} (D : Diagram X Y)
    (hD : D.figure = (colouredPoints v (hd.lanes hr hr' hρ hZ) k).figure) :
    (D.figure.map (squeeze false)).map (column r ρ Z) =
      lowFigure v (⋃ i, (strandSet r (a i) (b i) (k i) ∪
        collarSet r (a i) (1 / 2 + w i / 4) (k i))) := by
  have hs : Differentiable ℝ (squeeze false) := (contDiff_squeeze false).differentiable (by simp)
  have hc : Differentiable ℝ (column r ρ Z) :=
    (contDiff_column hZ.contDiff).differentiable (by simp)
  rw [Figure.map_map hs hc, hD, map_figure_colouredPoints _ k (hc.comp hs), lowFigure_iUnion]
  refine iSup_congr fun i => ?_
  rw [lowFigure_strandSet_union hr hr']
  have hp : ∀ s, HasDerivAt (fun s => 2 * Z (s / 2)) (deriv Z (s / 2)) s := fun s => by
    have h := (((hZ.contDiff.differentiable (by simp)) (s / 2)).hasDerivAt.comp s
      ((hasDerivAt_id s).div_const 2)).const_mul 2
    exact h.congr_deriv (by ring)
  have h0 : 2 * Z ((0 : ℝ) / 2) = 1 / 2 - 11 / 4 * r := by
    rw [zero_div, hZ.eq_add 0 (by norm_num)]
    ring
  have h1 : 2 * Z ((1 : ℝ) / 2) = 1 := by
    rw [hZ.eq_self (1 / 2) (by norm_num)]
    norm_num
  have hcurve := funext (hd.column_squeeze_lanes hr hr' hρ hZ i)
  generalize hd.lanes hr hr' hρ hZ = L at hcurve ⊢
  have hν : (fun s => fderiv ℝ (column r ρ Z ∘ squeeze false) ((L.pos i s).1, (L.pos i s).2, s)
      (1, 0, 0)) =
      fun s => columnWidth r ρ (Z ((level false + s) / 2)) • ((1, 0, 0) : ℝ × ℝ × ℝ) :=
    funext fun s => fderiv_column_squeeze hZ.contDiff false _
  rw [show (column r ρ Z ∘ squeeze false) ∘ (fun s => ((L.pos i s).1, (L.pos i s).2, s)) =
      (squeeze false ∘ wallCurve r (a i) (b i) (1 / 2 + w i / 4)) ∘ fun s => 2 * Z (s / 2) from
    hcurve, hν]
  refine (curveFigureOn_reparam (C := VectorCat R n v) (fun s => (hp s).differentiableAt)
    (fun s => (hp s).deriv.symm ▸ hZ.deriv_pos _) zero_le_one
    (hs.comp ((contDiff_wallCurve _ _ _ _).differentiable (by simp)))
    (l := fun s => columnWidth r ρ (Z ((level false + s) / 2)))
    (ν' := fun _ => (1, 0, 0))
    (fun s _ => ⟨(columnWidth_mem hr hr' hρ _).1, rfl⟩) _ _).trans ?_
  rw [h0, h1]

/-- **Lanes in the upper half of the column** are lanes, shrunk towards the centre line, in the
middle of a row. -/
theorem exists_shrunk (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hZ : IsColumnLevel r Z) (L : Lanes m) (k : Fin m → Bool)
    {X Y : Boundary (VectorCat R n v)} (hX : X.pts = ((colouredPoints v L k).boundary 0).pts)
    (hY : Y.pts = ((colouredPoints v L k).boundary 1).pts) (D : Diagram X Y)
    (hD : D.figure = (colouredPoints v L k).figure) :
    ∃ (L' : Lanes m) (P : Diagram X Y),
      (∀ i t, L'.pos i t = (1 / 2 + 49 / 50 * ((L.pos i t).1 - 1 / 2), (L.pos i t).2)) ∧
      P.figure = (colouredPoints v L' k).figure ∧
      P.figure.map middleTop = (D.figure.map (squeeze true)).map (column r ρ Z) := by
  let L' : Lanes m :=
    { pos := fun i t => (1 / 2 + 49 / 50 * ((L.pos i t).1 - 1 / 2), (L.pos i t).2)
      contDiff_pos := fun i => (contDiff_const.add (contDiff_const.mul
        ((L.contDiff_pos i).fst.sub contDiff_const))).prodMk (L.contDiff_pos i).snd
      pos_mem := fun i t => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := L.pos_mem i t
        exact ⟨⟨by linarith, by linarith⟩, h3⟩
      pos_injective := fun i j t h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact L.pos_injective i j t (Prod.ext (by linarith) h2)
      const_near := by
        obtain ⟨δ, hδ, h⟩ := L.const_near
        exact ⟨δ, hδ, fun i t => ⟨fun ht => by rw [(h i t).1 ht],
          fun ht => by rw [(h i t).2 ht]⟩⟩
      fst_zero := fun i => by simp [L.fst_zero i]
      fst_one := fun i => by simp [L.fst_one i] }
  have hb : ∀ t, (∀ i, L'.pos i t = L.pos i t) →
      ((colouredPoints (R := R) (n := n) v L' k).boundary t).pts =
        ((colouredPoints v L k).boundary t).pts := fun t h =>
    congrArg range (funext fun i => by simp [colouredPoints, Lanes.points, Lanes.tracks, h])
  obtain ⟨P, hP⟩ := (colouredPoints (R := R) (n := n) v L' k).exists_diagram X Y
    (hX.trans (hb 0 fun i => Prod.ext (by simp [L', L.fst_zero i]) rfl).symm)
    (hY.trans (hb 1 fun i => Prod.ext (by simp [L', L.fst_one i]) rfl).symm)
  refine ⟨L', P, fun _ _ => rfl, hP, ?_⟩
  have hm : ∀ p, HasFDerivAt middleTop ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((1 / 4 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod ((1 / 2 : ℝ) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
    intro p
    have e : middleTop = fun p => ((0 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) +
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (((1 / 4 : ℝ) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
            ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
      funext p
      simp [middleTop]
      refine ⟨?_, ?_⟩ <;> ring
    rw [e]
    exact (ContinuousLinearMap.hasFDerivAt _).const_add _
  have hs : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
  have hc : Differentiable ℝ (column r ρ Z) :=
    (contDiff_column hZ.contDiff).differentiable (by simp)
  have hm' : Differentiable ℝ middleTop := fun p => (hm p).differentiableAt
  rw [hP, Figure.map_map hs hc, hD, map_figure_colouredPoints _ k (hc.comp hs),
    map_figure_colouredPoints _ k hm']
  refine iSup_congr fun i => ?_
  have hd : ∀ L : Lanes m, Differentiable ℝ fun s => ((L.pos i s).1, (L.pos i s).2, s) :=
    fun L => ((L.contDiff_pos i).fst.prodMk
      ((L.contDiff_pos i).snd.prodMk contDiff_id)).differentiable (by simp)
  have htop : ∀ s ∈ Icc (0 : ℝ) 1, 45 / 100 ≤ (level true + s) / 2 := fun s hs => by
    simp only [level]
    norm_num
    linarith [hs.1]
  have hW : ∀ s ∈ Icc (0 : ℝ) 1, columnWidth r ρ (Z ((level true + s) / 2)) = 49 / 50 :=
    fun s hs' => by
    rw [hZ.eq_self _ (htop s hs'), columnWidth, smoothStep_of_ge (by norm_num)
      (le_trans (by norm_num) (htop s hs'))]
    ring
  refine (curveFigureOn_congr zero_lt_one (hm'.comp (hd L')) ((hc.comp hs).comp (hd L))
    (fun s hs' => ?_) (fun s _ => (hm _).fderiv ▸ rfl) _ _).trans
    ((curveFigureOn_reparam (p := id) (l := fun _ => 49 / 50)
      (ν := fun s => fderiv ℝ (column r ρ Z ∘ squeeze true) ((L.pos i s).1, (L.pos i s).2, s)
        (1, 0, 0))
      (ν' := fun s => fderiv ℝ middleTop ((L'.pos i s).1, (L'.pos i s).2, s) (1, 0, 0))
      differentiable_id (fun s => by simp) zero_le_one ((hc.comp hs).comp (hd L))
      (fun s hs' => ⟨by norm_num, ?_⟩) _ _).symm)
  · have hz : (level true + s) / 2 = (1 + s) / 2 := by simp [level]
    have ht := htop s hs'
    simp only [Function.comp_apply, middleTop, column, squeeze, hZ.eq_self _ ht, columnMid,
      columnDepth, columnShare,
      smoothStep_of_ge (show (3 / 10 : ℝ) < 35 / 100 by norm_num)
        (by linarith : 35 / 100 ≤ (level true + s) / 2)]
    have hw := hW s hs'
    rw [hZ.eq_self _ ht] at hw
    rw [hz] at hw ⊢
    simp only [L']
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · rw [hw]
    · ring
  · rw [fderiv_column_squeeze hZ.contDiff, hW s hs', (hm _).fderiv]
    simp

end Skein.SLnCounit

end
