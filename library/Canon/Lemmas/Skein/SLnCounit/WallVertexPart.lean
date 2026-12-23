/-
The picture of a vertex next to the wall as a diagram in the column.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorSinkSource
import Canon.Lemmas.Skein.SLnCounit.WallPictureFrames
import Canon.Lemmas.Skein.SLnCounit.WallStraightening
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# A vertex next to the wall in the column

The legs of a vertex next to the wall, straightened near the vertex and cut where they meet a
small square below it, descend to the far side of the box.  In the coordinates of the column they
form with the square a diagram, whose entries are the weights of the vertex.

## Main definitions

* `Skein.SLnCounit.legProfile`: the straightened profile of the legs.
* `Skein.SLnCounit.vertexLegs`: the legs and the square in the coordinates of the column.

## Main results

* `Skein.SLnCounit.image_wallFrame_vertexNearWall`: the picture as straightened legs.
* `Skein.SLnCounit.exists_vertexPart`: the diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Skein.WebPicture (ModelVec modelCurve modelPoint coe_modelPoint strandPos fan)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} {r η ρ : ℝ} {Z : ℝ → ℝ}

/-- The straightened profile of the legs at the distance `x` from the wall. -/
def legProfile (n : ℕ) (x : ℝ) : ℝ :=
  legFactor (n / (4 * (n + 1))) x * fan (x - 1)

/-- The distance from the wall along the legs, from the far side of the box to the square. -/
def vertexDist (r η s : ℝ) : ℝ :=
  11 / 4 - (11 / 4 - (1 + 2 * η ^ 2 / r)) * s

/-- The legs and the square of a vertex next to the wall in the coordinates of the column. -/
def vertexLegs (n : ℕ) (b : Bool) (r η : ℝ) : PlanarCurves (descGraph n (!b)) where
  curve i s := (1 / 2 + 5 / 12 * (strandPos n i * legProfile n (vertexDist r η s)),
    (7 / 4 * r - 2 * η ^ 2) * s)
  across _ q := 1 / 2 + 5 / 12 * (η ^ 2 / r) * (q.1 - 1 / 2)
  low _ := 7 / 4 * r - 2 * η ^ 2
  high _ := η ^ 2

/-- The straightened leg in the box of the cube, by its distance from the wall. -/
def vertexCurve (n : ℕ) (r : ℝ) (i : Fin n) (x : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + r * (strandPos n i * legProfile n x), 1 / 2 - r * x)

/-- The slope of the straightened legs is between zero and a quarter. -/
theorem legSlope_mem (i : Fin n) :
    (n : ℝ) / (4 * (n + 1)) ∈ Ioo (0 : ℝ) (1 / 4) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩

/-- The profile is smooth. -/
theorem contDiff_legProfile (n : ℕ) : ContDiff ℝ ∞ (legProfile n) :=
  (contDiff_legFactor _).mul (WebPicture.contDiff_fan.comp (contDiff_id.sub contDiff_const))

/-- Behind the vertex the profile is positive and at most one. -/
theorem legProfile_mem (i : Fin n) {x : ℝ} (hx : 1 < x) : legProfile n x ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := legSlope_mem i
  obtain ⟨l0, l1⟩ := legFactor_mem h0 (by linarith) x
  obtain ⟨-, f1⟩ := WebPicture.fan_mem (show 0 ≤ x - 1 by linarith)
  have f0 : 0 < fan (x - 1) := by
    rw [← mul_fanQuot]
    exact mul_pos (by linarith) (fanQuot_pos _)
  exact ⟨mul_pos l0 f0, mul_le_one₀ l1 f0.le f1⟩

/-- Far from the vertex the profile is one. -/
theorem legProfile_of_ge (n : ℕ) {x : ℝ} (hx : 2 ≤ x) : legProfile n x = 1 := by
  rw [legProfile, legFactor_eq_one _ (Or.inr hx), fan,
    Real.smoothTransition.zero_of_nonpos (show 1 - (x - 1) ≤ 0 by linarith)]
  ring

/-- The distances along the legs are those in the box behind the square. -/
theorem vertexDist_mem (hr : 0 < r) (hη : 16 * η ^ 2 ≤ r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    vertexDist r η s ∈ Icc (1 + 2 * η ^ 2 / r) (11 / 4) := by
  have h1 : 2 * η ^ 2 / r ≤ 1 / 8 := (div_le_iff₀ hr).2 (by linarith)
  constructor <;> simp only [vertexDist] <;>
    nlinarith [hs.1, hs.2, show 0 ≤ 2 * η ^ 2 / r by positivity]

/-- **The legs descend.** -/
theorem isDescending_vertexLegs (b : Bool) (hr : 0 < r) (hr' : r ≤ 1 / 32) (hη : 0 < η)
    (hη' : 16 * η ^ 2 ≤ r) :
    IsDescending (vertexLegs n b r η) fun i => 1 / 2 + 5 / 12 * strandPos n i := by
  have hlow : 0 < 7 / 4 * r - 2 * η ^ 2 := by linarith
  have he : 0 < η ^ 2 / r ∧ η ^ 2 / r ≤ 1 / 16 :=
    ⟨by positivity, (div_le_iff₀ hr).2 (by linarith)⟩
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, 1 < vertexDist r η s := fun s hs => by
    linarith [(vertexDist_mem hr hη' hs).1, show 0 < 2 * η ^ 2 / r by positivity]
  have h2 : vertexDist r η 1 = 1 + 2 * (η ^ 2 / r) := by
    rw [vertexDist]
    ring
  have hnear : legProfile n (vertexDist r η 1) = n / (4 * (n + 1)) * (2 * (η ^ 2 / r)) := by
    rw [legProfile, legFactor_mul_fan _ ⟨by linarith [hdist 1 (right_mem_Icc.2 zero_le_one)],
      by rw [h2]; linarith⟩, h2]
    ring
  constructor
  · exact fun i => (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
      ((contDiff_legProfile n).comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))))).prodMk
        (contDiff_const.mul contDiff_id)
  · intro i s hs
    have hd : DifferentiableAt ℝ
        (fun s => 1 / 2 + 5 / 12 * (strandPos n i * legProfile n (vertexDist r η s))) s :=
      ((contDiff_const.add (contDiff_const.mul (contDiff_const.mul ((contDiff_legProfile n).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id))))) : ContDiff ℝ ∞ _).differentiable
          (by simp)) s
    show 0 < (deriv (fun s : ℝ => ((1 / 2 + 5 / 12 * (strandPos n i *
      legProfile n (vertexDist r η s))), (7 / 4 * r - 2 * η ^ 2) * s)) s).2
    rw [(hd.hasDerivAt.prodMk (hasDerivAt_const_mul _)).deriv]
    exact hlow
  · intro i
    simp [vertexLegs, vertexDist, legProfile_of_ge n (show (2 : ℝ) ≤ 11 / 4 by norm_num)]
  · intro i
    have hc : Continuous (vertexDist r η) :=
      (contDiff_const.sub (contDiff_const.mul contDiff_id) : ContDiff ℝ ∞ _).continuous
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually_const_le
      (show (2 : ℝ) < vertexDist r η 0 by norm_num [vertexDist]))] with s hs
    simp [vertexLegs, legProfile_of_ge n hs]
  · intro i
    simp [vertexLegs]
  · intro i
    obtain ⟨k0, k1⟩ := legSlope_mem i
    obtain ⟨a0, a1⟩ := abs_lt.1 (WebPicture.abs_strandPos_lt_one i)
    simp only [vertexLegs, hnear, mem_Ioo]
    generalize (n : ℝ) / (4 * (n + 1)) = k at k0 k1
    have hk : strandPos n i * k < 1 / 4 ∧ -(1 / 4) < strandPos n i * k :=
      ⟨by nlinarith, by nlinarith⟩
    constructor <;> nlinarith [mul_lt_mul_of_pos_right hk.1 he.1,
      mul_lt_mul_of_pos_right hk.2 he.1]
  · intro i l hil s hs s' hs' e
    have es : s = s' := mul_left_cancel₀ hlow.ne' e
    subst es
    have := mul_lt_mul_of_pos_right (strictMono_strandPos hil)
      (legProfile_mem i (hdist s hs)).1
    simp only [vertexLegs]
    linarith
  · intro i s hs
    obtain ⟨p0, p1⟩ := legProfile_mem i (hdist s hs)
    obtain ⟨a0, a1⟩ := abs_lt.1 (WebPicture.abs_strandPos_lt_one i)
    constructor <;> simp only [vertexLegs] <;> nlinarith
  · exact contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  · intro q _
    have h : HasFDerivAt (fun q : ℝ × ℝ => 1 / 2 + 5 / 12 * (η ^ 2 / r) * (q.1 - 1 / 2))
        ((5 / 12 * (η ^ 2 / r)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      ((hasFDerivAt_fst.sub_const (1 / 2)).const_mul _).const_add _
    show 0 < fderiv ℝ (fun q : ℝ × ℝ => 1 / 2 + 5 / 12 * (η ^ 2 / r) * (q.1 - 1 / 2)) q (1, 0)
    rw [h.fderiv]
    simpa using mul_pos (show (0 : ℝ) < 5 / 12 by norm_num) he.1
  · intro q hq
    constructor <;> simp only [vertexLegs] <;> nlinarith [hq.1.1, hq.1.2, he.1, he.2]
  · exact hlow
  · exact pow_pos hη 2
  · show 7 / 4 * r - 2 * η ^ 2 + η ^ 2 < 1
    nlinarith

/-- The low part of the column on the plane of the centres is the box of the picture. -/
theorem column_squeeze_of_le (hr : 0 < r) (hZ : IsColumnLevel r Z) (y : ℝ) {z : ℝ}
    (hz : z ≤ 1 / 10) :
    column r ρ Z (squeeze false (1 / 2, y, z)) =
      squeeze false (1 / 2, 1 / 2 + 12 / 5 * r * (y - 1 / 2), z + 1 / 2 - 11 / 4 * r) := by
  have hZz : Z (z / 2) = z / 2 + (1 / 4 - 11 / 8 * r) := hZ.eq_add _ (by linarith)
  have hs : columnShare (z / 2 + (1 / 4 - 11 / 8 * r)) = 0 :=
    smoothStep_of_le (by norm_num) (by linarith)
  simp only [column, squeeze, level, Bool.false_eq_true, if_false, zero_add, hZz, sub_self,
    mul_zero, add_zero, columnMid, columnDepth, hs]
  exact Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- **The picture of the straightened vertex** consists of the straightened legs. -/
theorem image_wallFrame_vertexNearWall (b : Bool) (hr : 0 < r) (hρ : 0 ≤ ρ)
    {φ : ModelVec → ModelVec}
    (hφ : ∀ z : ModelVec, |z.1 1| < 1 → z.2 = 0 →
      φ z = (!₂[z.1 0, legFactor (n / (4 * (n + 1))) (z.1 0) * z.1 1], 0) ∧
      ∀ w : ModelVec, fderiv ℝ φ z w =
        (!₂[w.1 0, deriv (legFactor (n / (4 * (n + 1)))) (z.1 0) * z.1 1 * w.1 0 +
          legFactor (n / (4 * (n + 1))) (z.1 0) * w.1 1], w.2)) :
    wallFrame r φ '' (WebPicture.vertexNearWall n b ∩ pairsOver (standardWallBox ρ)) =
      ⋃ i, framedSet (Icc 1 (11 / 4)) (vertexCurve n r i)
        (fun t => outward b • deriv (vertexCurve n r i) t) fun _ => (1, 0, 0) := by
  set g : Fin n → ℝ → ModelVec := fun i t => (!₂[t, strandPos n i * fan (t - 1)], 0) with hg
  set g' : Fin n → ℝ → ModelVec := fun i t => (!₂[1, strandPos n i * deriv fan (t - 1)], 0)
    with hg'
  have hfan : ∀ u, HasDerivAt fan (deriv fan u) u := fun u =>
    (WebPicture.contDiff_fan.differentiable (by simp) u).hasDerivAt
  have hd : ∀ i t, HasDerivAt (g i) (g' i t) t := fun i t => by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const t (0 : ℝ))
    rw [Knot.hasDerivAt_euclidean_iff]
    intro l
    fin_cases l
    · exact hasDerivAt_id t
    · exact ((hfan (t - 1)).comp_sub_const t 1).const_mul (strandPos n i)
  have h := image_wallFrame_iUnion r φ (g := g) (g' := g') (K := Ici 1)
    (fun i t _ => (hd i t).hasDerivWithinAt)
    (fun i t ht => le_trans zero_le_one ht) (uniqueDiffOn_Ici 1) b (standardWallBox ρ)
  rw [show wallFrame r φ '' (WebPicture.vertexNearWall n b ∩ pairsOver (standardWallBox ρ)) =
    _ from h]
  have hsmall : ∀ i, ∀ t : ℝ, 1 ≤ t → |strandPos n i * fan (t - 1)| < 1 := fun i t ht => by
    obtain ⟨f0, f1⟩ := WebPicture.fan_mem (sub_nonneg.2 ht)
    rw [abs_mul, abs_of_nonneg f0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) f1)
      (WebPicture.abs_strandPos_lt_one i)
  have hbox : ∀ i, {t ∈ Ici 1 | modelPoint (g i t) ∈ standardWallBox ρ} = Icc 1 (11 / 4) := by
    intro i
    refine Set.ext fun t => and_congr_right fun ht => ?_
    have e1 : (modelPoint (g i t)).1.1 = (g i t).1 :=
      congrArg Prod.fst (coe_modelPoint (x := g i t) (le_trans zero_le_one ht))
    refine ⟨fun h => ?_, fun h => ⟨?_, ?_, ?_⟩⟩
    · have h' := h.2.2
      rw [e1] at h'
      simpa [g] using h'
    · show |(g i t).2| ≤ ρ
      simpa [g] using hρ
    · rw [e1]
      simpa [g] using (hsmall i t ht).le.trans (by norm_num)
    · rw [e1]
      simpa [g] using h
  refine iUnion_congr fun i => ?_
  rw [hbox i]
  refine framedSet_congr (fun t ht => ?_) fun t ht => ?_
  · rw [(hφ (g i t) (by simpa [g] using hsmall i t ht.1) rfl).1]
    simp [wallMap, vertexCurve, legProfile, g]
    exact Or.inl (by ring)
  obtain ⟨-, hφd⟩ := hφ (g i t) (by simpa [g] using hsmall i t ht.1) rfl
  have hL : HasDerivAt (legFactor (n / (4 * (n + 1))))
      (deriv (legFactor (n / (4 * (n + 1)))) t) t :=
    ((contDiff_legFactor _).differentiable (by simp) t).hasDerivAt
  have hc : deriv (vertexCurve n r i) t = (0, r * (strandPos n i *
      (deriv (legFactor (n / (4 * (n + 1)))) t * fan (t - 1) +
        legFactor (n / (4 * (n + 1))) t * deriv fan (t - 1))), -r) :=
    ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((((hL.mul
      ((hfan (t - 1)).comp_sub_const t 1)).const_mul (strandPos n i)).const_mul r |>.const_add
        (1 / 2)).prodMk ((hasDerivAt_const_mul r).const_sub (1 / 2)))).deriv
  have e1 : wallLin r (fderiv ℝ φ (g i t) (g' i t)) = deriv (vertexCurve n r i) t := by
    rw [hc, hφd]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [wallLin, g, g']
    exact Or.inl (by ring)
  have e2 : wallLin r (fderiv ℝ φ (g i t) (0, 1)) = r • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    rw [hφd]
    simp [wallLin]
  rw [e1, e2]
  exact ⟨1, r⁻¹, 0, one_pos, inv_pos.2 hr, by simp, by
    rw [zero_smul, add_zero, inv_smul_smul₀ hr.ne']⟩

/-- **The picture of the straightened vertex up to the square.** -/
theorem wallFrame_vertexNearWall (b : Bool) (hr : 0 < r) (hρ : 0 ≤ ρ) {φ : ModelVec → ModelVec}
    (hφ : ∀ z : ModelVec, |z.1 1| < 1 → z.2 = 0 →
      φ z = (!₂[z.1 0, legFactor (n / (4 * (n + 1))) (z.1 0) * z.1 1], 0) ∧
      ∀ w : ModelVec, fderiv ℝ φ z w =
        (!₂[w.1 0, deriv (legFactor (n / (4 * (n + 1)))) (z.1 0) * z.1 1 * w.1 0 +
          legFactor (n / (4 * (n + 1))) (z.1 0) * w.1 1], w.2)) :
    {z ∈ wallFrame r φ '' (WebPicture.vertexNearWall n b ∩ pairsOver (standardWallBox ρ)) |
        z.1.2.2 ≤ 1 / 2 - r - 2 * η ^ 2} =
      ⋃ i, framedSet (Icc (1 + 2 * η ^ 2 / r) (11 / 4)) (vertexCurve n r i)
        (fun t => outward b • deriv (vertexCurve n r i) t) fun _ => (1, 0, 0) := by
  rw [image_wallFrame_vertexNearWall b hr hρ hφ]
  have hlev : ∀ t : ℝ, 1 / 2 - r * t ≤ 1 / 2 - r - 2 * η ^ 2 ↔ 1 + 2 * η ^ 2 / r ≤ t := fun t => by
    rw [← le_sub_iff_add_le', div_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun ⟨⟨i, t, ht, hp, hs⟩, hz⟩ => ?_, fun ⟨i, t, ht, hp, hs⟩ => ?_⟩
  · rw [hp] at hz
    exact ⟨i, t, ⟨(hlev t).1 hz, ht.2⟩, hp, hs⟩
  · refine ⟨⟨i, t, ⟨le_trans (le_add_of_nonneg_right (by positivity)) ht.1, ht.2⟩, hp, hs⟩, ?_⟩
    rw [hp]
    exact (hlev t).2 ht.1

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **The vertex next to the wall in the column.**  A diagram from the row at the places of the
strands to nothing gives in the column the straightened picture below the square and the square
coloured by the vertex; on the plane of the centres it is the middle of a row of three, and its
entries are the weights of the vertex. -/
theorem exists_vertexPart (b : Bool) (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) (hη : 0 < η) (hη' : 16 * η ^ 2 ≤ r) {φ : ModelVec → ModelVec}
    (hφ : ∀ z : ModelVec, |z.1 1| < 1 → z.2 = 0 →
      φ z = (!₂[z.1 0, legFactor (n / (4 * (n + 1))) (z.1 0) * z.1 1], 0) ∧
      ∀ w : ModelVec, fderiv ℝ φ z w =
        (!₂[w.1 0, deriv (legFactor (n / (4 * (n + 1)))) (z.1 0) * z.1 1 * w.1 0 +
          legFactor (n / (4 * (n + 1))) (z.1 0) * w.1 1], w.2))
    (hq : ∀ i : Fin n, 1 / 2 + 5 / 12 * strandPos n i ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono fun i : Fin n => 1 / 2 + 5 / 12 * strandPos n i) :
    ∃ D : Diagram (endRow (R := R) (n := n) v (fun _ => !b)
        (fun i => 1 / 2 + 5 / 12 * strandPos n i) hq hmono) Boundary.empty,
      ((D.figure.map (squeeze false)).map (column r ρ Z)).1 = (lowFigure v
        {z ∈ wallFrame r φ '' (WebPicture.vertexNearWall n b ∩ pairsOver (standardWallBox ρ)) |
          z.1.2.2 ≤ 1 / 2 - r - 2 * η ^ 2}).1 ∧
      ((D.figure.map (squeeze false)).map (column r ρ Z)).2 =
        {(unitSquare.domRestrict (fun q => squeeze false
            (1 / 2, 1 / 2 + η ^ 2 * (q.1 - 1 / 2), 1 / 2 - r + η ^ 2 * (q.2 - 2))),
          Arrow.mk ((listPowIso n v b n).hom ≫ vertexColour (R := R) v b))} ∧
      D.figure.map middleTop = (D.figure.map (squeeze true)).map (column r ρ Z) ∧
      ∀ w, entry (D.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow
        Boundary.isCentred_empty) (List.ofFn w) [] = vertexOut v w := by
  have hP := isDescending_vertexLegs (n := n) b hr hr' hη hη'
  obtain ⟨D, hD⟩ := hP.exists_diagram (R := R) (v := v)
    (A := endRow v (fun _ => !b) (fun i => 1 / 2 + 5 / 12 * strandPos n i) hq hmono)
    (B := Boundary.empty) rfl rfl
  obtain ⟨hD1, hD2⟩ := figure_descending v hD
  have hlow : 0 < 7 / 4 * r - 2 * η ^ 2 := by linarith
  have hdiff : ∀ i, Differentiable ℝ fun s => ((1 : ℝ) / 2, (vertexLegs n b r η).curve i s) :=
    fun i => (contDiff_const.prodMk (hP.contDiff i)).differentiable (by simp)
  have hc : ∀ i, ContDiff ℝ ∞ (vertexCurve n r i) := fun i => contDiff_const.prodMk
    ((contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_legProfile n)))).prodMk
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  refine ⟨D, ?_, ?_, map_middleTop_of_planar hr hr' hρ hZ hD1 hdiff (fun i s hs => ⟨rfl, ?_⟩) ?_,
    fun w => hP.entry_presentedVal rfl rfl isCentred_endRow Boundary.isCentred_empty hD w⟩
  · rw [wallFrame_vertexNearWall b hr hρ.1.le hφ]
    refine Eq.trans (b := ⋃ i,
      (((curveFigure (fun s => ((1 : ℝ) / 2, (vertexLegs n b r η).curve i s))
      (fun _ => (1, 0, 0)) (outward (!b)) (colour (R := R) (n := n) v)).map (squeeze false)).map
        (column r ρ Z)).1) ?_ (Eq.trans (iUnion_congr fun i => ?_) (b := ⋃ i,
          (lowFigure (R := R) (n := n) v (framedSet (Icc (1 + 2 * η ^ 2 / r) (11 / 4))
            (vertexCurve n r i) (fun t => outward b • deriv (vertexCurve n r i) t)
              fun _ => (1, 0, 0))).1) ?_)
    · simp only [Figure.map, hD1, image_iUnion]
    · rw [lowFigure_framedSet v _ _ _ (by cases b <;> norm_num [outward]), curveFigure,
        map_column_curveFigureOn hr hr' hρ hZ false (hdiff i),
        curveFigureOn_map_squeeze false ((hc i).differentiable (by simp))]
      simp only [zero_div]
      have hs2 : Differentiable ℝ (squeeze false ∘ vertexCurve n r i) :=
        ((contDiff_squeeze false).comp (hc i)).differentiable (by simp)
      have hab : 1 + 2 * η ^ 2 / r < (11 / 4 : ℝ) := by
        linarith [(div_le_iff₀ hr).2 (show 2 * η ^ 2 ≤ 1 / 8 * r by linarith)]
      have hrev := curveFigure_comp_affine_rev hab (squeeze false ∘ vertexCurve n r i)
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (!b)) (colour (R := R) (n := n) v)
      rw [show -outward (!b) = outward b by cases b <;> simp [outward]] at hrev
      refine congrArg Prod.fst (Eq.trans ?_ hrev)
      refine curveFigureOn_congr zero_lt_one
        (((contDiff_column hZ.contDiff).differentiable (by simp)).comp
          (((contDiff_squeeze false).differentiable (by simp)).comp (hdiff i)))
        (hs2.comp ((differentiable_id.const_mul _).const_sub _)) (fun s hs => ?_)
        (fun _ _ => rfl) _ _
      have hz : (7 / 4 * r - 2 * η ^ 2) * s ≤ 1 / 10 := by
        nlinarith [mul_le_of_le_one_right hlow.le hs.2]
      show column r ρ Z (squeeze false ((1 : ℝ) / 2, _, _)) = squeeze false (vertexCurve n r i _)
      rw [column_squeeze_of_le hr hZ _ hz]
      refine congrArg (squeeze false) (Prod.ext rfl (Prod.ext ?_ ?_))
      · simp only [vertexCurve, vertexDist]
        ring
      · simp only [vertexCurve]
        field_simp
        ring
    · simp only [lowFigure, Figure.map, image_iUnion]
  · simp only [Figure.map, hD2, image_singleton]
    refine congrArg singleton (Prod.ext (funext fun q => ?_) (by cases b <;> rfl))
    show column r ρ Z (squeeze false ((1 : ℝ) / 2, 1 / 2 + 5 / 12 * (η ^ 2 / r) * (q.1.1 - 1 / 2),
      7 / 4 * r - 2 * η ^ 2 + η ^ 2 * q.1.2)) = _
    have hq2 := q.2.2
    rw [column_squeeze_of_le hr hZ _ (show 7 / 4 * r - 2 * η ^ 2 + η ^ 2 * q.1.2 ≤ 1 / 10 by
      nlinarith [mul_le_of_le_one_right (sq_nonneg η) hq2.2])]
    refine congrArg (squeeze false) (Prod.ext rfl (Prod.ext ?_ ?_))
    · field_simp
      ring
    · ring
  · exact mul_nonneg hlow.le hs.1
  · rw [hD2]
    rintro w rfl q
    exact ⟨rfl, add_nonneg hlow.le (mul_nonneg (sq_nonneg η) q.2.2.1)⟩

end Skein.SLnCounit

end
