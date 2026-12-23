/-
A curve off a non-separating circle of a surface of genus two that does not shrink when the
circle is filled.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.GenusTwoUnroll
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Topology.DiscCone
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A curve off a filled circle

Off the right hole the standard surface of genus two is the torus less two points, and a disc
filling the circle of the hole extends it to a map of the torus. So a curve off the hole that
does not shrink after the filling is not null homotopic on the torus, does not separate it, and
does not separate the surface together with the circle.

## Main results

* `Manifold3.SeifertIsotopy.isConnected_compl_union_holeLoop`
-/

open Set Function Topology Metric
open Surface Surface.GenusTwo
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace GenusTwoUnroll

/-- The plane over the torus. -/
def torusMap (x : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (π * x.1), Circle.exp (2 * π * x.2))

theorem continuous_torusMap : Continuous torusMap := by
  unfold torusMap
  fun_prop

theorem surjective_torusMap : Surjective torusMap := by
  rintro ⟨a, b⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  exact ⟨(s / π, t / (2 * π)), by
    simp only [torusMap]; congr 2 <;> field_simp⟩

theorem isOpenMap_torusMap : IsOpenMap torusMap := by
  have h : ∀ c : ℝ, c ≠ 0 → IsOpenMap fun s : ℝ => Circle.exp (c * s) := fun c hc =>
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ c hc).isOpenMap
  exact (h π Real.pi_ne_zero).prodMap (h (2 * π) Real.two_pi_pos.ne')

theorem torusMap_eq_iff {x y : ℝ × ℝ} :
    torusMap x = torusMap y ↔ ∃ i j : ℤ, y = x + (2 * (i : ℝ), (j : ℝ)) := by
  simp only [torusMap, Prod.ext_iff, Circle.exp_eq_exp, Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨-m, -n, ?_, ?_⟩ <;> push_cast
    · have h : (y.1 - (x.1 + 2 * -(m : ℝ))) * π = 0 := by linear_combination -hm
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right Real.pi_ne_zero)
    · have h : (y.2 - (x.2 + -(n : ℝ))) * (2 * π) = 0 := by linear_combination -hn
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right Real.two_pi_pos.ne')
  · rintro ⟨i, j, h1, h2⟩
    exact ⟨⟨-i, by rw [h1]; push_cast; ring⟩, ⟨-j, by rw [h2]; push_cast; ring⟩⟩

theorem unroll_eq_iff_torusMap {x y : ℝ × ℝ} (hx : x ∉ squareCentres) (hy : y ∉ squareCentres) :
    unroll x = unroll y ↔ torusMap x = torusMap y :=
  (unroll_eq_iff hx hy).trans torusMap_eq_iff.symm

theorem squareCentres_of_torusMap {x y : ℝ × ℝ} (h : torusMap x = torusMap y)
    (hy : y ∈ squareCentres) : x ∈ squareCentres := by
  obtain ⟨i, j, rfl⟩ := torusMap_eq_iff.1 h
  exact (squareCentres_add_iff x i j).1 hy

theorem finite_image_squareCentres : (torusMap '' squareCentres).Finite := by
  refine ((Set.toFinite ({(-1 / 2, 1 / 2), (1 / 2, 1 / 2)} : Set (ℝ × ℝ))).image torusMap).subset ?_
  rintro _ ⟨_, ⟨k, n, rfl⟩, rfl⟩
  rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · refine ⟨_, Or.inr rfl, torusMap_eq_iff.2 ⟨l, n, ?_⟩⟩
    ext <;> simp <;> ring
  · refine ⟨_, Or.inl rfl, torusMap_eq_iff.2 ⟨l + 1, n, ?_⟩⟩
    ext <;> simp <;> ring

/-- The complement of the right hole on the torus. -/
def torusProj (q : Surface.standard 2) : Circle × Circle :=
  haveI := Classical.propDecidable (q ∈ unroll '' squareCentresᶜ)
  if h : q ∈ unroll '' squareCentresᶜ then torusMap h.choose else 1

theorem torusProj_unroll {x : ℝ × ℝ} (hx : x ∉ squareCentres) :
    torusProj (unroll x) = torusMap x := by
  have h : unroll x ∈ unroll '' squareCentresᶜ := mem_image_of_mem _ hx
  rw [torusProj, dif_pos h]
  exact (unroll_eq_iff_torusMap h.choose_spec.1 hx).1 h.choose_spec.2

theorem isOpen_compl_squareCentres : IsOpen squareCentresᶜ := by
  have h : squareCentres = torusMap ⁻¹' (torusMap '' squareCentres) :=
    (subset_preimage_image _ _).antisymm fun x ⟨y, hy, h⟩ => squareCentres_of_torusMap h.symm hy
  rw [h]
  exact (finite_image_squareCentres.isClosed.preimage continuous_torusMap).isOpen_compl

theorem isOpen_image_unroll_compl : IsOpen (unroll '' squareCentresᶜ) :=
  isOpen_image_unroll subset_rfl isOpen_compl_squareCentres

theorem continuousOn_torusProj : ContinuousOn torusProj (unroll '' squareCentresᶜ) := by
  rw [continuousOn_open_iff isOpen_image_unroll_compl]
  intro W hW
  convert isOpen_image_unroll (U := squareCentresᶜ ∩ torusMap ⁻¹' W) inter_subset_left
    (isOpen_compl_squareCentres.inter (hW.preimage continuous_torusMap)) using 1
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hq⟩
    exact ⟨x, ⟨hx, by rwa [mem_preimage, torusProj_unroll hx] at hq⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hx, by rwa [mem_preimage, torusProj_unroll hx]⟩

/-- The complement of the right hole is the torus less two points. -/
theorem isOpenEmbedding_torusProj :
    IsOpenEmbedding ((unroll '' squareCentresᶜ).domRestrict torusProj) ∧
      range ((unroll '' squareCentresᶜ).domRestrict torusProj) =
        (torusMap '' squareCentres)ᶜ := by
  refine ⟨.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_torusProj) ?_ ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ h
    simp only [domRestrict_apply, torusProj_unroll hx, torusProj_unroll hy] at h
    exact Subtype.ext ((unroll_eq_iff_torusMap hx hy).2 h)
  · intro O hO
    obtain ⟨V, hV, rfl⟩ := hO
    convert isOpenMap_torusMap _
      (continuousOn_unroll.isOpen_inter_preimage isOpen_compl_squareCentres hV) using 1
    ext t
    constructor
    · rintro ⟨⟨_, x, hx, rfl⟩, hxV, rfl⟩
      exact ⟨x, ⟨hx, hxV⟩, (torusProj_unroll hx).symm⟩
    · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
      exact ⟨⟨unroll x, mem_image_of_mem _ hx⟩, hxV, torusProj_unroll hx⟩
  · ext t
    constructor
    · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩ ⟨y, hy, h⟩
      rw [domRestrict_apply, torusProj_unroll hx] at h
      exact hx (squareCentres_of_torusMap h.symm hy)
    · intro ht
      obtain ⟨x, rfl⟩ := surjective_torusMap t
      have hx : x ∉ squareCentres := fun h => ht (mem_image_of_mem _ h)
      exact ⟨⟨unroll x, mem_image_of_mem _ hx⟩, torusProj_unroll hx⟩

section Filling

variable {Z : Type*} [TopologicalSpace Z]

/-- The distance narrowed to a circle of half the radius. -/
def narrow (δ t : ℝ) : ℝ :=
  min t (2 * t - δ)

/-- The point of the plane in the narrowed collar. -/
def collarPoint (δ : ℝ) (x : ℝ × ℝ) : ℂ :=
  1 / 2 + ((widen (narrow δ ‖annulusPoint x - 1 / 2‖) / ‖annulusPoint x - 1 / 2‖ : ℝ) : ℂ) *
    (annulusPoint x - 1 / 2)

/-- Its coordinates on the surface. -/
def collarHeightPoint (δ : ℝ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(collarPoint δ x).re, (collarPoint δ x).im,
    Real.sign (Real.sin (π * x.1)) * Real.sqrt (prof (collarPoint δ x))]

/-- The point of the surface in the narrowed collar. -/
def collarUnroll (δ : ℝ) (x : ℝ × ℝ) : Surface.standard 2 :=
  haveI := Classical.propDecidable (collarHeightPoint δ x ∈ Surface.standard 2)
  if h : collarHeightPoint δ x ∈ Surface.standard 2 then ⟨_, h⟩ else outerLoop 1

variable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)

/-- The annulus points of the collar of the right hole. -/
def collarSet (δ : ℝ) : Set (ℝ × ℝ) :=
  {x | δ / 2 ≤ ‖annulusPoint x - 1 / 2‖ ∧ ‖annulusPoint x - 1 / 2‖ ≤ δ}

include hδ hδ' in
theorem collar_spec {x : ℝ × ℝ} (hx : x ∈ collarSet δ) :
    0 ≤ prof (collarPoint δ x) ∧ Real.sin (π * x.1) ≠ 0 := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, fun h0 => by linarith [(seam_of_sin h0).1]⟩
  have hn : narrow δ ‖annulusPoint x - 1 / 2‖ = 2 * ‖annulusPoint x - 1 / 2‖ - δ :=
    min_eq_right (by linarith)
  have hw : ‖collarPoint δ x - 1 / 2‖ = widen (narrow δ ‖annulusPoint x - 1 / 2‖) := by
    have h0 : 0 ≤ widen (narrow δ ‖annulusPoint x - 1 / 2‖) := by
      rw [hn]; exact le_trans (by linarith) (le_max_right _ _)
    rw [collarPoint, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg h0 (norm_nonneg _)), div_mul_cancel₀ _ (by linarith)]
  have hlt : ‖collarPoint δ x - 1 / 2‖ < 1 / 4 := hw ▸ widen_lt (by rw [hn]; linarith)
  have hge : 1 / 6 ≤ ‖collarPoint δ x - 1 / 2‖ := by
    rw [hw, hn]; exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨hb1, hb2, -⟩ := bounds_of_near hlt
  refine prof_nonneg_of (x := (collarPoint δ x).re) (y := (collarPoint δ x).im) (by linarith)
    hb2.le ?_
  rw [← sq_norm_sub_half]
  nlinarith

include hδ hδ' in
theorem continuousOn_collarUnroll : ContinuousOn (collarUnroll δ) (collarSet δ) := by
  have hne : ∀ x ∈ collarSet δ, ‖annulusPoint x - 1 / 2‖ ≠ 0 := fun x hx => by
    have := hx.1; linarith
  have hA := continuous_annulusPoint
  have hP : ContinuousOn (collarPoint δ) (collarSet δ) := by
    unfold collarPoint widen narrow
    refine continuousOn_const.add (ContinuousOn.mul ?_ (by fun_prop))
    exact Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne)
  have hmem : ∀ x ∈ collarSet δ, collarHeightPoint δ x ∈ Surface.standard 2 := fun x hx => by
    rw [mem_iff]
    show (Real.sign (Real.sin (π * x.1)) * Real.sqrt (prof (collarPoint δ x))) ^ 2 =
      prof (collarPoint δ x)
    obtain ⟨hp, hs⟩ := collar_spec hδ hδ' hx
    rw [mul_pow, Real.sq_sqrt hp]
    rcases Real.sign_apply_eq_of_ne_zero _ hs with h | h <;> rw [h] <;> norm_num
  have hS : ContinuousOn (fun x : ℝ × ℝ => Real.sign (Real.sin (π * x.1))) (collarSet δ) := by
    intro x hx
    have hc : Continuous fun y : ℝ × ℝ => Real.sin (π * y.1) := by fun_prop
    rcases lt_or_gt_of_ne (collar_spec hδ hδ' hx).2 with h | h
    · exact ((continuousAt_const (y := (-1 : ℝ))).congr
        ((hc.continuousAt.eventually_lt continuousAt_const h).mono fun y hy =>
          (Real.sign_of_neg hy).symm)).continuousWithinAt
    · exact ((continuousAt_const (y := (1 : ℝ))).congr
        ((continuousAt_const.eventually_lt hc.continuousAt h).mono fun y hy =>
          (Real.sign_of_pos hy).symm)).continuousWithinAt
  have hpt : ContinuousOn (collarHeightPoint δ) (collarSet δ) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · simpa [Function.comp_def] using Complex.continuous_re.comp_continuousOn hP
    · simpa [Function.comp_def] using Complex.continuous_im.comp_continuousOn hP
    · simpa [Function.comp_def, Pi.mul_def] using
        hS.mul ((Real.continuous_sqrt.comp continuous_prof).comp_continuousOn hP)
  rw [continuousOn_iff_continuous_domRestrict]
  have : (collarSet δ).domRestrict (collarUnroll δ) =
      fun x : collarSet δ => (⟨_, hmem x x.2⟩ : Surface.standard 2) := by
    funext x
    rw [domRestrict_apply, collarUnroll, dif_pos (hmem x x.2)]
  rw [this]
  exact (continuousOn_iff_continuous_domRestrict.1 hpt).subtype_mk _

include hδ in
theorem collarUnroll_of_eq {x : ℝ × ℝ} (h : ‖annulusPoint x - 1 / 2‖ = δ) :
    collarUnroll δ x = unroll x := by
  have hx : annulusPoint x ≠ 1 / 2 := fun e => by simp [e] at h; linarith
  have hp : collarHeightPoint δ x = point x := by
    have hc : collarPoint δ x = planePoint x := by
      rw [collarPoint, planePoint, openHole, h, narrow, min_eq_left (by linarith)]
    rw [collarHeightPoint, point, hc]
  refine Subtype.ext ?_
  rw [collarUnroll, dif_pos (hp ▸ mem_standard_point hx), coe_unroll hx]
  exact hp

include hδ in
theorem collarUnroll_of_half {x : ℝ × ℝ} (h : ‖annulusPoint x - 1 / 2‖ = δ / 2)
    {u : Circle} (hu : (u : ℂ) = ((2 / δ : ℝ) : ℂ) * (annulusPoint x - 1 / 2)) :
    collarUnroll δ x = holeLoop 2 1 u := by
  have hw : collarPoint δ x = 1 / 2 + ((1 / 6 : ℝ) : ℂ) * (u : ℂ) := by
    rw [collarPoint, h, narrow, min_eq_right (by linarith), hu, ← mul_assoc, ← Complex.ofReal_mul,
      widen, max_eq_right (by linarith)]
    congr 3
    field_simp
    ring
  have hre : (collarPoint δ x).re = 1 / 2 + 1 / 6 * (u : ℂ).re := by rw [hw]; simp
  have him : (collarPoint δ x).im = 1 / 6 * (u : ℂ).im := by rw [hw]; simp
  have hp : prof (collarPoint δ x) = 0 := by
    unfold prof
    rw [hre, him]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    linear_combination (1 / 36) * re_sq_add_im_sq u
  have he : collarHeightPoint δ x = (holeLoop 2 1 u : EuclideanSpace ℝ (Fin 3)) := by
    refine vec3_ext ?_ ?_ ?_
    · rw [holeLoop_coord_zero, holeCentre_one]
      simpa [collarHeightPoint] using hre
    · rw [holeLoop_coord_one]
      simpa [collarHeightPoint] using him
    · rw [((mem_range_holeLoop_iff 1 _).1 (mem_range_self u)).1]
      simp [collarHeightPoint, hp]
  refine Subtype.ext ?_
  rw [collarUnroll, dif_pos (by rw [he]; exact (holeLoop 2 1 u).2)]
  exact he

/-- The unit disc read near the right hole. -/
def discCoord (δ : ℝ) (x : ℝ × ℝ) : closedBall (0 : ℂ) 1 :=
  if h : ‖((2 / δ : ℝ) : ℂ) * (annulusPoint x - 1 / 2)‖ ≤ 1 then ⟨_, mem_closedBall_zero_iff.2 h⟩
    else ⟨0, by simp⟩

/-- The filled map of the plane. -/
def fill (δ : ℝ) (f : C(Surface.standard 2, Z)) (F : C(closedBall (0 : ℂ) 1, Z)) (x : ℝ × ℝ) : Z :=
  if ‖annulusPoint x - 1 / 2‖ ≤ δ / 2 then F (discCoord δ x)
  else if ‖annulusPoint x - 1 / 2‖ ≤ δ then f (collarUnroll δ x) else f (unroll x)

include hδ hδ' in
theorem continuous_fill (f : C(Surface.standard 2, Z)) (F : C(closedBall (0 : ℂ) 1, Z))
    (hF : ∀ u, F (Circle.toClosedBall u) = f (holeLoop 2 1 u)) : Continuous (fill δ f F) := by
  set t : ℝ × ℝ → ℝ := fun x => ‖annulusPoint x - 1 / 2‖
  have ht : Continuous t := (continuous_annulusPoint.sub continuous_const).norm
  set A := {x : ℝ × ℝ | t x ≤ δ / 2}
  set C := {x : ℝ × ℝ | δ ≤ t x}
  have hdisc : ∀ x ∈ A, ‖((2 / δ : ℝ) : ℂ) * (annulusPoint x - 1 / 2)‖ ≤ 1 := fun x hx => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_one hδ]
    linarith [show t x ≤ δ / 2 from hx]
  have hA : ContinuousOn (fill δ f F) A := by
    have hg : ContinuousOn (discCoord δ) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : A.domRestrict (discCoord δ) = fun x : A =>
          (⟨_, mem_closedBall_zero_iff.2 (hdisc x x.2)⟩ : closedBall (0 : ℂ) 1) := by
        funext x
        rw [domRestrict_apply, discCoord, dif_pos (hdisc x x.2)]
      rw [he]
      exact (continuous_const.mul ((continuous_annulusPoint.comp continuous_subtype_val).sub
        continuous_const)).subtype_mk _
    exact (F.continuous.comp_continuousOn hg).congr fun x hx => if_pos hx
  have hB : ContinuousOn (fill δ f F) (collarSet δ) := by
    refine (f.continuous.comp_continuousOn (continuousOn_collarUnroll hδ hδ')).congr fun x hx => ?_
    rcases hx.1.lt_or_eq with h | h
    · rw [fill, if_neg (not_le.2 h), if_pos hx.2]
      rfl
    · have hd := hdisc x h.ge
      rw [fill, if_pos h.ge, discCoord, dif_pos hd]
      have hnorm : ‖((2 / δ : ℝ) : ℂ) * (annulusPoint x - 1 / 2)‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← h]
        field_simp
      let u : Circle := ⟨_, mem_sphere_zero_iff_norm.2 hnorm⟩
      show F (Circle.toClosedBall u) = f (collarUnroll δ x)
      rw [hF, collarUnroll_of_half hδ h.symm (u := u) rfl]
  have hC : ContinuousOn (fill δ f F) C := by
    refine (f.continuous.comp_continuousOn (continuousOn_unroll.mono fun x hx h => ?_)).congr
      fun x hx => ?_
    · have := show δ ≤ t x from hx
      simp only [t, (annulusPoint_eq_half_iff x).2 h, sub_self, norm_zero] at this
      linarith
    · have h : δ ≤ t x := hx
      rw [fill, if_neg (by simp only [t] at h; linarith)]
      rcases h.lt_or_eq with h' | h'
      · rw [if_neg (not_le.2 h')]
        rfl
      · rw [if_pos h'.ge, collarUnroll_of_eq hδ h'.symm]
        rfl
  have hcl : IsClosed (collarSet δ) :=
    (isClosed_le continuous_const ht).inter (isClosed_le ht continuous_const)
  refine continuousOn_univ.1 (((hA.union_of_isClosed hB (isClosed_le ht continuous_const)
    hcl).union_of_isClosed hC ((isClosed_le ht continuous_const).union hcl)
    (isClosed_le continuous_const ht)).mono fun x _ => ?_)
  rcases le_total (t x) (δ / 2) with h | h
  · exact Or.inl (Or.inl h)
  rcases le_total (t x) δ with h' | h'
  exacts [Or.inl (Or.inr ⟨h, h'⟩), Or.inr h']

/-- The filled map has the periods of the torus. -/
theorem fill_eq_of_torusMap (f : C(Surface.standard 2, Z)) (F : C(closedBall (0 : ℂ) 1, Z))
    {x y : ℝ × ℝ} (h : torusMap x = torusMap y) : fill δ f F x = fill δ f F y := by
  obtain ⟨i, j, rfl⟩ := torusMap_eq_iff.1 h
  have hu : π * (x + (2 * (i : ℝ), (j : ℝ))).1 = π * x.1 + i * (2 * π) := by
    simp only [Prod.fst_add]; ring
  have hd : direction (x + (2 * (i : ℝ), (j : ℝ))).2 = direction x.2 :=
    Circle.exp_eq_exp.2 ⟨j, by simp only [Prod.snd_add]; ring⟩
  have hl : level (x + (2 * (i : ℝ), (j : ℝ))).1 = level x.1 :=
    level_eq_of_cos (by rw [hu, Real.cos_add_int_mul_two_pi])
  have ha : annulusPoint (x + (2 * (i : ℝ), (j : ℝ))) = annulusPoint x := by
    simp only [annulusPoint, rayPoint, radius, hd, hl, hu, Real.sin_add_int_mul_two_pi]
  have hs : Real.sin (π * (x + (2 * (i : ℝ), (j : ℝ))).1) = Real.sin (π * x.1) := by
    rw [hu, Real.sin_add_int_mul_two_pi]
  have hp : point (x + (2 * (i : ℝ), (j : ℝ))) = point x := by
    simp only [point, planePoint, ha, hs]
  have hcp : collarHeightPoint δ (x + (2 * (i : ℝ), (j : ℝ))) = collarHeightPoint δ x := by
    simp only [collarHeightPoint, collarPoint, ha, hs]
  have hk : ∀ g g' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ∀ a b : ℝ × ℝ, g a = g' b →
      (haveI := Classical.propDecidable (g a ∈ Surface.standard 2)
       if h : g a ∈ Surface.standard 2 then (⟨g a, h⟩ : Surface.standard 2) else outerLoop 1) =
      (haveI := Classical.propDecidable (g' b ∈ Surface.standard 2)
       if h : g' b ∈ Surface.standard 2 then (⟨g' b, h⟩ : Surface.standard 2) else outerLoop 1) := by
    intro g g' a b hab
    generalize g a = p at hab ⊢
    subst hab
    rfl
  have hun : unroll (x + (2 * (i : ℝ), (j : ℝ))) = unroll x := hk point point _ _ hp
  have hcu : collarUnroll δ (x + (2 * (i : ℝ), (j : ℝ))) = collarUnroll δ x :=
    hk (collarHeightPoint δ) (collarHeightPoint δ) _ _ hcp
  simp only [fill, discCoord, ha, hun, hcu]

include hδ hδ' in
/-- The torus maps to the filled surface. -/
theorem exists_torus_fill (f : C(Surface.standard 2, Z)) (F : C(closedBall (0 : ℂ) 1, Z))
    (hF : ∀ u, F (Circle.toClosedBall u) = f (holeLoop 2 1 u)) :
    ∃ G : C(Circle × Circle, Z), ∀ x, δ < ‖annulusPoint x - 1 / 2‖ →
      G (torusMap x) = f (unroll x) := by
  obtain ⟨s, hs⟩ := surjective_torusMap.hasRightInverse
  have hcomp : (fun t => fill δ f F (s t)) ∘ torusMap = fill δ f F :=
    funext fun x => fill_eq_of_torusMap f F (hs _)
  refine ⟨⟨fun t => fill δ f F (s t),
    (isOpenMap_torusMap.isQuotientMap continuous_torusMap surjective_torusMap).continuous_iff.2
      (by rw [hcomp]; exact continuous_fill hδ hδ' f F hF)⟩, fun x hx => ?_⟩
  show ((fun t => fill δ f F (s t)) ∘ torusMap) x = _
  rw [hcomp, fill, if_neg (by linarith), if_neg (not_le.2 hx)]

end Filling

/-- A torus less a circle that does not bound and less finitely many points is connected. -/
theorem isConnected_compl_union_finite {C P : Set (Circle × Circle)}
    (hC : IsSimpleClosedCurve C) (hne : ¬ BoundsDisk C) (hP : P.Finite) :
    IsConnected (C ∪ P)ᶜ := by
  obtain ⟨e, rfl⟩ := hC.exists_homeomorph_image_torus hne
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : Set (Circle × Circle), Q.Finite ∧ e '' Q = P :=
    ⟨e.symm '' P, hP.image _, by rw [e.image_symm, e.image_preimage]⟩
  rw [← image_union, ← e.image_compl]
  refine IsConnected.image ?_ _ e.continuous.continuousOn
  let ψ : ℝ → ℝ := fun s => π + 2 * Real.arctan s
  have hψ : ∀ s, ψ s ∈ Ioo 0 (2 * π) := fun s => by
    have := Real.neg_pi_div_two_lt_arctan s
    have := Real.arctan_lt_pi_div_two s
    simp only [ψ, mem_Ioo]
    constructor <;> linarith
  have hψinj : Injective ψ := fun a b h => Real.arctan_injective (by simp only [ψ] at h; linarith)
  let Φ : ℝ × ℝ → Circle × Circle := fun z => (Circle.exp z.1, Circle.exp (ψ z.2))
  have hΦ : Continuous Φ := by
    have := Real.continuous_arctan
    simp only [Φ, ψ]
    fun_prop
  have hne1 : ∀ s, Circle.exp (ψ s) ≠ 1 := fun s h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    obtain ⟨h0, h1⟩ := hψ s
    rw [hn] at h0 h1
    have h0' : (0 : ℝ) < n := by nlinarith [Real.two_pi_pos]
    have h1' : (n : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have h0'' : (0 : ℤ) < n := by exact_mod_cast h0'
    have h1'' : n < 1 := by exact_mod_cast h1'
    omega
  have hcount : (Φ ⁻¹' Q).Countable := by
    have he : ∀ a : Circle, {s : ℝ | Circle.exp s = a}.Countable := fun a => by
      obtain ⟨s₀, rfl⟩ := Circle.exp_surjective a
      refine (countable_range fun n : ℤ => s₀ + n * (2 * π)).mono fun s hs => ?_
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hs
      exact ⟨n, hn.symm⟩
    refine (hQ.countable.biUnion fun q _ => (he q.1).prod ((he q.2).preimage hψinj)).mono ?_
    intro z hz
    exact mem_iUnion₂.2 ⟨_, hz, rfl, rfl⟩
  have hconn : IsConnected (Φ ⁻¹' Q)ᶜ :=
    hcount.isConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank]; norm_num [Module.finrank_prod])
  convert hconn.image Φ hΦ.continuousOn using 1
  ext ⟨a, b⟩
  constructor
  · intro h
    simp only [mem_compl_iff, mem_union, not_or] at h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective a
    have hb : b ∈ {u : Circle | u ≠ 1} := fun hb => h.1 hb
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioo 0 (2 * π), Circle.exp r = b := by
      obtain ⟨r, rfl⟩ := Circle.exp_surjective b
      refine ⟨toIcoMod Real.two_pi_pos 0 r, ?_, ?_⟩
      · have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 r
        refine ⟨hm.1.lt_of_ne fun h0 => hb ?_, by simpa using hm.2⟩
        rw [show Circle.exp r = Circle.exp (toIcoMod Real.two_pi_pos 0 r) from
          Circle.exp_eq_exp.2 ⟨toIcoDiv Real.two_pi_pos 0 r, by
            rw [toIcoMod, zsmul_eq_mul]; ring⟩, ← h0, Circle.exp_zero]
      · exact Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 r, by
          rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
    have hψr : ψ (Real.tan ((r - π) / 2)) = r := by
      simp only [ψ]
      rw [Real.arctan_tan (by linarith [hr.1]) (by linarith [hr.2])]
      ring
    refine ⟨(s, Real.tan ((r - π) / 2)), fun hq => h.2 ?_, ?_⟩
    · simpa [Φ, hψr] using hq
    · simp [Φ, hψr]
  · rintro ⟨z, hz, hzab⟩ h
    rcases h with h | h
    · exact hne1 z.2 ((congrArg Prod.snd hzab).trans h)
    · exact hz (show Φ z ∈ Q from hzab.symm ▸ h)

end GenusTwoUnroll

open GenusTwoUnroll in
/-- **A curve off the hole that survives filling it does not separate with the hole.** -/
theorem isConnected_compl_union_holeLoop {Z : Type*} [TopologicalSpace Z]
    (f : C(Surface.standard 2, Z)) (hfill : (f.comp (holeLoop 2 1)).Nullhomotopic)
    (c : C(Circle, Surface.standard 2)) (hc : Injective c)
    (hd : Disjoint (range c) (range (holeLoop 2 1))) (hess : ¬ (f.comp c).Nullhomotopic) :
    IsConnected (range c ∪ range (holeLoop 2 1))ᶜ := by
  obtain ⟨F, hF⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hfill
  have hO : ∀ z, c z ∈ unroll '' squareCentresᶜ := fun z => by
    rw [image_unroll]; exact disjoint_left.1 hd (mem_range_self z)
  have hpos : ∀ z, 0 < holeDistance (c z) := fun z => by
    obtain ⟨x, hx, he⟩ := hO z
    rw [← he, holeDistance_unroll hx]
    exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hx ((annulusPoint_eq_half_iff x).1 h))
  have hdc : Continuous holeDistance := by
    have := continuous_proj
    unfold holeDistance
    fun_prop
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_univ (X := Circle)).exists_isMinOn univ_nonempty
    (hdc.comp c.continuous).continuousOn
  set δ := min (holeDistance (c z₀) / 2) (1 / 8)
  have hδ : 0 < δ := lt_min (half_pos (hpos z₀)) (by norm_num)
  have hδ' : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨G, hG⟩ := exists_torus_fill hδ hδ' f F fun u => hF u
  obtain ⟨hemb, hrange⟩ := isOpenEmbedding_torusProj
  let c' : C(Circle, Circle × Circle) :=
    ⟨fun z => torusProj (c z), continuousOn_torusProj.comp_continuous c.continuous hO⟩
  have hc' : Injective c' := fun z w h =>
    hc (congrArg Subtype.val (hemb.injective (a₁ := ⟨c z, hO z⟩) (a₂ := ⟨c w, hO w⟩) h))
  have hce : IsEmbedding c' := (c'.continuous.isClosedEmbedding hc').isEmbedding
  have hGc : G.comp c' = f.comp c := by
    refine ContinuousMap.ext fun z => ?_
    show G (torusProj (c z)) = f (c z)
    obtain ⟨x, hx, he⟩ := hO z
    rw [← he, torusProj_unroll hx, hG x]
    rw [← holeDistance_unroll hx, he]
    calc δ ≤ holeDistance (c z₀) / 2 := min_le_left _ _
      _ < holeDistance (c z₀) := half_lt_self (hpos z₀)
      _ ≤ holeDistance (c z) := hz₀ (mem_univ z)
  have hnb : ¬ BoundsDisk (range c') := fun h => hess (by
    rw [← hGc]
    have hn : c'.Nullhomotopic :=
      ((isContractibleCurve_iff_forall_parametrisation _).1 h.isContractibleCurve).2 c' hce rfl
    exact hn.comp_right G)
  obtain ⟨⟨t, ht⟩, hpre⟩ := isConnected_compl_union_finite ⟨c', hce, rfl⟩ hnb
    finite_image_squareCentres
  have hsub : (range c' ∪ GenusTwoUnroll.torusMap '' squareCentres)ᶜ ⊆
      range ((unroll '' squareCentresᶜ).domRestrict torusProj) := by
    rw [hrange]; exact compl_subset_compl.2 subset_union_right
  obtain ⟨q₀, rfl⟩ := hsub ht
  have hpre := hpre.preimage_of_isOpenMap hemb.injective hemb.isOpenMap hsub
  have himg : Subtype.val '' ((unroll '' squareCentresᶜ).domRestrict torusProj ⁻¹'
      (range c' ∪ GenusTwoUnroll.torusMap '' squareCentres)ᶜ) = (range c ∪ range (holeLoop 2 1))ᶜ := by
    ext q
    constructor
    · rintro ⟨⟨q, hq⟩, hqn, rfl⟩ (⟨z, rfl⟩ | h)
      · exact hqn (Or.inl ⟨z, rfl⟩)
      · rw [image_unroll] at hq
        exact hq h
    · intro h
      have hq : q ∈ unroll '' squareCentresᶜ := by
        rw [image_unroll]; exact fun h' => h (Or.inr h')
      refine ⟨⟨q, hq⟩, ?_, rfl⟩
      rintro (⟨z, hz⟩ | hm)
      · exact h (Or.inl ⟨z, congrArg Subtype.val (hemb.injective (a₁ := ⟨c z, hO z⟩)
          (a₂ := ⟨q, hq⟩) hz)⟩)
      · have := mem_range_self (f := (unroll '' squareCentresᶜ).domRestrict torusProj) ⟨q, hq⟩
        rw [hrange] at this
        exact this hm
  rw [← himg]
  exact ⟨⟨_, q₀, ht, rfl⟩, hpre.image _ continuous_subtype_val.continuousOn⟩

end Manifold3.SeifertIsotopy

end
