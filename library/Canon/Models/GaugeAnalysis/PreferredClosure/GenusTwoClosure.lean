/-
A closure of the exterior of the great circle of genus two that keeps the meridian.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Discs
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.GenusTwo.Band
import Canon.Manifold.Orientation.ModelChange
import Canon.Sutured.KnotClosure
import Canon.Sutured.KnotExterior.Sanity
import Canon.Sutured.Models.ClosureTransport

/-!
# A closure of genus two that keeps the meridian

The exterior of the great circle is the product of its height with the band that width and
longitude make, and the band embeds round a hole of the standard surface of genus two.  With the
rest of that surface, of type `(1, 2, 0)`, as auxiliary surface it closes up to `S¹ × Σ₂`.  The
two edges of each meridional annulus go to one curve and the collapsed angle caps the hemisphere.
So of the conditions of a preferred closure it lacks only the one on the genus of the auxiliary
surface.

## Main results

* `GaugeAnalysis.GenusTwoModel.exists_genusT_ne_zero`: such a closure exists.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured Module Manifold
open Sutured.Test (CircleTimes circleTimesMk circleTimesCoord ballDual circleSphereCoord
  circleSphereCoord_inr_zero)
open Surface (standard)

noncomputable section

namespace GaugeAnalysis.GenusTwoModel

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The surface of genus two charted over the half-plane. -/
abbrev Level : Type := Manifold.OverHalfSpace 2 (standard 2)

/-- The identity, as a diffeomorphism. -/
def toLevel : standard 2 ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ Level :=
  Manifold.OverHalfSpace.diffeomorph 2 (standard 2) ∞

/-- The circle times the surface, charted over the half-space. -/
abbrev Times : Type := CircleTimes Level

/-- The point with two coordinates. -/
def mk (p : Circle × standard 2) : Times := circleTimesMk (p.1, toLevel p.2)

/-- The two coordinates. -/
def coord (y : Times) : Circle × standard 2 :=
  ((circleTimesCoord y).1, toLevel.symm (circleTimesCoord y).2)

@[simp] theorem coord_mk (p : Circle × standard 2) : coord (mk p) = p := by
  simp [coord, mk]

/-- The coordinates give back the point. -/
theorem mk_coord (y : Times) : mk (coord y) = y := by
  simp [coord, mk]

/-- Different coordinates give different points. -/
theorem mk_injective : Injective mk :=
  LeftInverse.injective coord_mk

/-- The point depends smoothly on the coordinates. -/
theorem contMDiff_mk : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡∂ 3) ∞ mk :=
  Test.contMDiff_circleTimesMk.comp
    (contMDiff_fst.prodMk (toLevel.contMDiff.comp contMDiff_snd))

/-- The coordinates are smooth. -/
theorem contMDiff_coord : ContMDiff (𝓡∂ 3) ((𝓡 1).prod (𝓡 2)) ∞ coord :=
  (contMDiff_fst.comp Test.contMDiff_circleTimesCoord).prodMk
    (toLevel.symm.contMDiff.comp (contMDiff_snd.comp Test.contMDiff_circleTimesCoord))

/-- The map of the solid torus. -/
def inclM (p : Sutured.SolidTorus) : Times :=
  mk (Circle.exp (Real.pi * SolidTorus.height p),
    bandPoint (SolidTorus.width p, SolidTorus.longitude p))

/-- The map of the thickened auxiliary surface. -/
def inclT (p : Icc (-1 : ℝ) 1 × Outside) : Times :=
  mk (Circle.exp (Real.pi * (p.1 : ℝ)), p.2.1)

/-- The map of the solid torus is continuous. -/
theorem continuous_inclM : Continuous inclM :=
  contMDiff_mk.continuous.comp
    ((Circle.exp.continuous.comp (continuous_const.mul SolidTorus.continuous_height)).prodMk
      (contMDiff_bandPoint.continuous.comp
        (SolidTorus.continuous_width.prodMk SolidTorus.contMDiff_longitude.continuous)))

/-- The map of the thickened surface is continuous. -/
theorem continuous_inclT : Continuous inclT :=
  contMDiff_mk.continuous.comp
    ((Circle.exp.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- A width of square one is that of a side. -/
theorem exists_side {X : ℝ} (hX : X ^ 2 = 1) : ∃ i : Fin 2, X = SolidTorus.side i := by
  rcases sq_eq_one_iff.1 hX with rfl | rfl
  exacts [⟨0, by simp [SolidTorus.side]⟩, ⟨1, by simp [SolidTorus.side]⟩]

/-- The width of a side has square one. -/
theorem sq_side (i : Fin 2) : SolidTorus.side i ^ 2 = 1 := by
  unfold SolidTorus.side
  split_ifs <;> norm_num

/-- The edge at a suture. -/
def edge (i : Fin 2) : C(Circle, Outside) :=
  ⟨fun z => ⟨bandPoint (SolidTorus.side i, SolidTorus.turn i z),
    bandPoint_mem_outside (sq_side i) _⟩, by
    have ht : Continuous fun z => SolidTorus.turn i z := by
      unfold SolidTorus.turn
      split_ifs
      exacts [continuous_inv, continuous_id]
    exact (contMDiff_bandPoint.continuous.comp (continuous_const.prodMk ht)).subtype_mk _⟩

/-- The two maps agree on the annuli. -/
theorem glue_eq (i : Fin 2) (z : Circle) (t : Icc (-1 : ℝ) 1) :
    inclT (t, edge i z) = inclM (SolidTorus.collar i (z, (t : ℝ))) := by
  obtain ⟨h1, h2⟩ := SolidTorus.coords_collar i z (t := (t : ℝ)) (abs_le.2 t.2)
  simp only [inclT, inclM, h1, h2, SolidTorus.longitude_collar]
  rfl

/-- A point of the surface is in the band or outside it. -/
theorem exists_band_or_outside (q : standard 2) :
    (∃ X c, |X| ≤ 1 ∧ bandPoint (X, c) = q) ∨ ∃ x : Outside, x.1 = q := by
  rcases le_or_gt (holeForm (base q)) (1 / 128) with h | h
  · obtain ⟨X, c, hX, e⟩ := exists_bandPoint h
    exact Or.inl ⟨X, c, (sq_le_one_iff_abs_le_one X).1 hX, e⟩
  · exact Or.inr ⟨⟨q, h.le⟩, rfl⟩

/-- Both closed surfaces go onto the surface of height `±1`. -/
theorem image_union_eq {s : ℝ} (hs : s ^ 2 = 1) :
    inclM '' {p | SolidTorus.height p = s} ∪ inclT '' {p | (p.1 : ℝ) = s} =
      {y | (coord y).1 = Circle.exp Real.pi} := by
  have habs : |s| ≤ 1 := (sq_le_one_iff_abs_le_one s).1 hs.le
  have he := Test.exp_pi_mul_eq_exp_pi hs
  ext y
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
    · simp [inclM, show SolidTorus.height x = s from hx, he]
    · simp [inclT, show (p.1 : ℝ) = s from hp, he]
  · intro hy
    obtain ⟨⟨a, q⟩, rfl⟩ : ∃ r, mk r = y := ⟨_, mk_coord y⟩
    simp only [mem_ofPred_eq, coord_mk] at hy
    subst hy
    rcases exists_band_or_outside q with ⟨X, c, hX, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨p, e1, e2, e3⟩ := SolidTorus.exists_coords habs hX c
      exact Or.inl ⟨p, e1, by simp [inclM, e1, e2, e3, he]⟩
    · exact Or.inr ⟨(⟨s, abs_le.1 habs⟩, x), rfl, by simp [inclT, he]⟩

/-- The two maps fill the product. -/
theorem cover_univ : range inclM ∪ range inclT = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨⟨a, q⟩, rfl⟩ : ∃ r, mk r = y := ⟨_, mk_coord y⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ Circle.exp (Real.pi * t) = a := by
    refine ⟨Complex.arg (a : ℂ) / Real.pi, ?_, ?_⟩
    · rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact Complex.abs_arg_le_pi _
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  rcases exists_band_or_outside q with ⟨X, c, hX, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨p, e1, e2, e3⟩ := SolidTorus.exists_coords ht hX c
    exact Or.inl ⟨p, by simp [inclM, e1, e2, e3]⟩
  · exact Or.inr ⟨(⟨t, abs_le.1 ht⟩, x), rfl⟩

/-- The solid torus is embedded away from one end. -/
theorem injOn_inclM {s : ℝ} (hs : s ^ 2 = 1) :
    InjOn inclM {p | SolidTorus.height p ≠ s} := by
  intro x hx x' hx' h
  have h' := mk_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hb, hc⟩ := Prod.ext_iff.1 (bandPoint_injective h'.2)
  exact SolidTorus.ext_coords (Test.exp_pi_mul_injOn hs (SolidTorus.abs_height_le x)
    (SolidTorus.abs_height_le x') hx hx' h'.1) hb hc

/-- The thickened surface is embedded away from one end. -/
theorem injOn_inclT {s : ℝ} (hs : s ^ 2 = 1) :
    InjOn inclT {p : Icc (-1 : ℝ) 1 × Outside | (p.1 : ℝ) ≠ s} := by
  intro p hp p' hp' h
  have h' := mk_injective h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext (Subtype.ext (Test.exp_pi_mul_injOn hs (abs_le.2 p.1.2) (abs_le.2 p'.1.2)
    hp hp' h'.1)) (Subtype.ext h'.2)

/-- Away from one end the two pieces meet only in the annuli. -/
theorem meet_annulus {s : ℝ} (hs : s ^ 2 = 1) {x : Sutured.SolidTorus}
    (hx : SolidTorus.height x ≠ s)
    {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) ≠ s) {y : Outside} (h : inclM x = inclT (t, y)) :
    ∃ (i : Fin 2) (z : Circle), y = edge i z ∧ x = SolidTorus.collar i (z, (t : ℝ)) := by
  have h' := mk_injective h
  simp only [Prod.mk.injEq] at h'
  have hh := Test.exp_pi_mul_injOn hs (SolidTorus.abs_height_le x) (abs_le.2 t.2) hx ht h'.1
  have hy : 1 / 128 ≤ holeForm (base y.1) := y.2
  rw [← h'.2, holeForm_bandPoint] at hy
  obtain ⟨i, hi⟩ := exists_side (le_antisymm
    ((sq_le_one_iff_abs_le_one _).2 (SolidTorus.abs_width_le x))
    ((bandHeight_sq_le_iff _).2.2.1 hy))
  refine ⟨i, SolidTorus.turn i (SolidTorus.longitude x), Subtype.ext ?_, ?_⟩
  · show y.1 = bandPoint (_, _)
    rw [SolidTorus.turn_turn, ← hi]
    exact h'.2.symm
  · conv_lhs => rw [SolidTorus.eq_collar_of_width hi, hh]

/-! ### The differential of the map of the solid torus -/

/-- The map of the solid torus is smooth off the corners. -/
theorem contMDiffAt_inclM {p : Sutured.SolidTorus} (hp : p ∈ SolidTorus.sutures.cornersᶜ) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ inclM p := by
  have he : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (Real.pi * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  exact contMDiff_mk.contMDiffAt.comp p
    ((he.contMDiffAt.comp p (SolidTorus.contMDiffAt_height hp)).prodMk
      (contMDiff_bandPoint.contMDiffAt.comp p
        ((SolidTorus.contMDiffAt_width hp).prodMk (SolidTorus.contMDiff_longitude p))))

/-- Off the corners the map of the solid torus has bijective differential: the coordinates, and
with them the point, can be read smoothly from its image. -/
theorem bijective_mfderiv_inclM {p : Sutured.SolidTorus} (hp : p ∈ SolidTorus.sutures.cornersᶜ) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM p) := by
  set h₀ := SolidTorus.height p with hh₀
  let e₀ : ℂ := (Circle.exp (Real.pi * h₀) : ℂ)
  let K : ℂ × ℝ × ℂ → ℝ × ℝ × ℂ := fun q =>
    (h₀ + (Complex.log (q.1 * starRingEnd ℂ e₀)).im / Real.pi, q.2)
  let amb : Times → ℂ × ℝ × ℂ := fun y =>
    (((coord y).1 : ℂ), bandCoord ((coord y).2 : EuclideanSpace ℝ (Fin 3)))
  let G : Times → SolidTorus.Space := fun y => SolidTorus.recover (K (amb y))
  have hval : ∀ q, amb (inclM q) = ((Circle.exp (Real.pi * SolidTorus.height q) : ℂ),
      SolidTorus.width q, (SolidTorus.longitude q : ℂ)) := fun q => by
    simp only [amb, inclM, coord_mk]
    exact congrArg (Prod.mk _) (bandCoord_bandVec _ (Circle.norm_coe _))
  have hamb : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ × ℂ) ∞ amb (inclM p) := by
    refine ((contMDiff_circle_coe.comp (contMDiff_fst.comp contMDiff_coord)) _).prodMk_space ?_
    refine ContMDiffAt.comp (g := bandCoord)
      (f := fun y => ((coord y).2 : EuclideanSpace ℝ (Fin 3))) _ ?_
      (((Surface.contMDiff_standard_val 2).comp (contMDiff_snd.comp contMDiff_coord)) _)
    simp only [inclM, coord_mk]
    exact (contDiffAt_bandCoord _ (Circle.norm_coe _)).contMDiffAt
  have hone : e₀ * starRingEnd ℂ e₀ = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hK : ContDiffAt ℝ ∞ K (e₀, SolidTorus.width p, (SolidTorus.longitude p : ℂ)) := by
    refine (contDiffAt_const.add (ContDiffAt.div_const ?_ _)).prodMk contDiff_snd.contDiffAt
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      (ContDiffAt.comp (g := Complex.log) _
        ((Complex.contDiffAt_log (by rw [hone]; exact Complex.one_mem_slitPlane)).restrict_scalars
          ℝ)
        (contDiff_fst.mul contDiff_const).contDiffAt)
  have hKp : K (e₀, SolidTorus.width p, (SolidTorus.longitude p : ℂ)) =
      (h₀, SolidTorus.width p, (SolidTorus.longitude p : ℂ)) := by
    simp [K, hone]
  have hG : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SolidTorus.Space) ∞ G (inclM p) := by
    refine ContMDiffAt.comp (g := fun q => SolidTorus.recover (K q)) (inclM p) ?_ hamb
    rw [hval, ← hh₀]
    refine (ContDiffAt.comp (g := SolidTorus.recover) _ ?_ hK).contMDiffAt
    rw [hKp]
    exact SolidTorus.contDiffAt_recover (SolidTorus.abs_height_le p) (SolidTorus.abs_width_le p)
  have hGi : G ∘ inclM =ᶠ[𝓝 p] SolidTorus.ambient := by
    have h1 : ∀ᶠ q in 𝓝 p, |Real.pi * (SolidTorus.height q - h₀)| < Real.pi := by
      refine (continuous_const.mul (SolidTorus.continuous_height.sub
        continuous_const)).abs.continuousAt.eventually_lt continuousAt_const ?_
      simp [← hh₀, Real.pi_pos]
    filter_upwards [h1] with q hq
    show SolidTorus.recover (K (amb (inclM q))) = q.ambient
    rw [← SolidTorus.recover_coords q, hval]
    refine congrArg SolidTorus.recover ?_
    simp only [K, e₀]
    rw [SolidTorus.log_im_exp_mul_conj hq]
    refine Prod.ext ?_ rfl
    field_simp
    ring
  have hI : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) inclM p :=
    (contMDiffAt_inclM hp).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p (hG.mdifferentiableAt (by simp)) hI
  rw [hGi.mfderiv_eq] at hc
  have hinj : Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, SolidTorus.Space) SolidTorus.ambient p) :=
    fun v w h => by
      refine (SolidTorus.bijective_mfderiv_val p).1 ?_
      refine injective_mvfderiv_subtypeVal_sphere (n := 3) p.val ?_
      exact (SolidTorus.mvfderiv_ambient p v).symm.trans
        (h.trans (SolidTorus.mvfderiv_ambient p w))
  have hi : Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM p) := fun v w h => hinj
    ((DFunLike.congr_fun hc v).trans
      ((congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, SolidTorus.Space) G (inclM p)) h).trans
        (DFunLike.congr_fun hc w).symm))
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM p).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩

/-- Some orientation of the product is that of the solid torus. -/
theorem exists_orientation :
    ∃ oY : Manifold.Orientation (𝓡∂ 3) Times,
      ∀ x ∈ SolidTorus.sutures.cornersᶜ, SolidTorus.orientation.PreservesAt oY inclM x := by
  let oY : Manifold.Orientation (𝓡∂ 3) Times :=
    EuclideanProdOverHalfSpace.orientation circleSphereCoord circleSphereCoord_inr_zero
      (Surface.circleOrientation.prod
        (OverHalfSpace.orientation 2 (Surface.standardOrientation 2)))
  obtain ⟨p₀, h0, -, -⟩ := SolidTorus.exists_coords (h := 0) (X := 0) (by simp) (by simp) 1
  have hp₀ : p₀ ∈ SolidTorus.sutures.cornersᶜ := by
    intro h
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    rcases hq with hq | hq <;>
      · have := (SolidTorus.coords_collar i q.1 (t := q.2) (by simp [hq])).1
        change SolidTorus.height (SolidTorus.collar i q) = q.2 at this
        change SolidTorus.height (SolidTorus.collar i q) = 0 at h0
        linarith
  have hf : ∀ x ∈ SolidTorus.sutures.cornersᶜ, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) 1 inclM x :=
    fun x hx => (contMDiffAt_inclM hx).of_le (by simp)
  have hb := fun x (hx : x ∈ SolidTorus.sutures.cornersᶜ) => bijective_mfderiv_inclM hx
  rcases Orientation.preservesAt_or_neg SolidTorus.orientation oY (hb _ hp₀) with h | h
  · exact ⟨oY, fun x hx => h.of_isPreconnected SolidTorus.isPreconnected_compl_corners hf hb hp₀ hx⟩
  · exact ⟨-oY,
      fun x hx => h.of_isPreconnected SolidTorus.isPreconnected_compl_corners hf hb hp₀ hx⟩

/-- The closure on the circle times the surface of genus two, over the half-space. -/
def closure : SolidTorus.sutures.Closure exists_orientation.choose where
  T := Outside
  genusT := 1
  isOfType := isOfType_outside
  edge := edge
  edge_isEmbedding i := ((edge i).continuous.isClosedEmbedding fun z z' h => by
    have e : SolidTorus.turn i z = SolidTorus.turn i z' :=
      (Prod.ext_iff.1 (bandPoint_injective (congrArg (fun x : Outside => x.1) h))).2
    exact (SolidTorus.turn_turn i z).symm.trans
      ((congrArg (SolidTorus.turn i) e).trans (SolidTorus.turn_turn i z'))).isEmbedding
  edge_disjoint := by
    intro i j hij
    change Fin 2 at i j
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    have e : SolidTorus.side j = SolidTorus.side i :=
      (Prod.ext_iff.1 (bandPoint_injective (congrArg (fun x : Outside => x.1) h))).1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      first | exact hij rfl | (norm_num [SolidTorus.side] at e)
  boundary_eq := by
    ext x
    rw [mem_boundary_outside_iff]
    constructor
    · intro h
      obtain ⟨X, c, -, e⟩ := exists_bandPoint h.le
      rw [← e, holeForm_bandPoint] at h
      obtain ⟨i, rfl⟩ := exists_side ((bandHeight_sq_le_iff X).2.1.1 h)
      refine mem_iUnion.2 ⟨i, SolidTorus.turn i c, Subtype.ext ?_⟩
      show bandPoint (_, _) = _
      rw [SolidTorus.turn_turn, e]
    · intro h
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
      change holeForm (base (bandPoint (SolidTorus.side i, _))) = _
      rw [holeForm_bandPoint]
      exact (bandHeight_sq_le_iff _).2.1.2 (sq_side i)
  inclM := ⟨inclM, continuous_inclM⟩
  inclT := ⟨inclT, continuous_inclT⟩
  glue := glue_eq
  cover := cover_univ
  injOn_inclM_plus := (injOn_inclM (by norm_num : (-1 : ℝ) ^ 2 = 1)).mono fun x hx h =>
    hx ((SolidTorus.height_eq_neg_one_iff x).1 h)
  injOn_inclM_minus := (injOn_inclM (one_pow 2)).mono fun x hx h =>
    hx ((SolidTorus.height_eq_one_iff x).1 h)
  injOn_inclT_plus := injOn_inclT (by norm_num)
  injOn_inclT_minus := injOn_inclT (one_pow 2)
  meet_plus _ hx _ ht _ h :=
    meet_annulus (s := -1) (by norm_num)
      (fun e => hx ((SolidTorus.height_eq_neg_one_iff _).1 e)) ht h
  meet_minus _ hx _ ht _ h :=
    meet_annulus (s := 1) (one_pow 2)
      (fun e => hx ((SolidTorus.height_eq_one_iff _).1 e)) ht h
  top_eq_bottom := by
    show inclM '' SolidTorus.sutures.rPlus ∪ inclT '' _ =
      inclM '' SolidTorus.sutures.rMinus ∪ inclT '' _
    rw [show SolidTorus.sutures.rPlus = {p | SolidTorus.height p = 1} from
        Set.ext fun p => (SolidTorus.height_eq_one_iff p).symm,
      show SolidTorus.sutures.rMinus = {p | SolidTorus.height p = -1} from
        Set.ext fun p => (SolidTorus.height_eq_neg_one_iff p).symm]
    exact (image_union_eq (one_pow 2)).trans (image_union_eq (by norm_num)).symm
  contMDiffOn_inclM := fun x hx => (contMDiffAt_inclM hx).contMDiffWithinAt
  positive x hx := by
    obtain ⟨A, hA, hAo⟩ := exists_orientation.choose_spec x hx
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x) :=
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).adjustToOrientation
        (SolidTorus.orientation.toFun x)
    have hb : b.orientation = SolidTorus.orientation.toFun x :=
      Basis.orientation_adjustToOrientation _ _
    refine ⟨b, b.map A, hb, ?_, fun j => hA _⟩
    rw [Basis.orientation_map, hb]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  dual := ballDual
  contMDiff_dual := Test.contMDiff_ballDual
  norm_dual _ := (norm_neg _).trans (Circle.norm_coe _)
  dual_eq_one y := by
    show _ ↔ y ∈ inclM '' SolidTorus.sutures.rPlus ∪ inclT '' _
    rw [show SolidTorus.sutures.rPlus = {p | SolidTorus.height p = 1} from
        Set.ext fun p => (SolidTorus.height_eq_one_iff p).symm,
      image_union_eq (one_pow 2)]
    simp only [ballDual, mem_ofPred_eq, coord, ← Circle.coe_inj, Circle.coe_exp,
      Complex.exp_pi_mul_I]
    exact neg_eq_iff_eq_neg
  dual_regular y _ := Test.ballDual_regular y
  dual_outward := fun x hx ν hν => by
    have hc : x ∈ SolidTorus.sutures.cornersᶜ := fun h => hx.2 <| by
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, q, ?_, rfl⟩
      rcases hq with h | h <;> simp [h]
    show 0 < Manifold.angularForm (𝓡∂ 3) ballDual (inclM x)
      (fun _ => mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM x ν)
    rw [Test.angularForm_comp ((contMDiffAt_inclM hc).mdifferentiableAt (by simp)) ν,
      show ballDual ∘ inclM = fun y : Sutured.SolidTorus =>
        -Complex.exp ((Real.pi * SolidTorus.height y : ℝ) * Complex.I) from
        funext fun y => by simp [ballDual, inclM, mk, Circle.coe_exp],
      Test.angularForm_neg_exp (h := SolidTorus.height)
        ((SolidTorus.contMDiffAt_height hc).mdifferentiableAt (by simp)) ν]
    exact half_pos (SolidTorus.mvfderiv_height_pos hx.1 hc ν hν)

/-- The surface of the closure is a level. -/
theorem surface_closure : closure.surface = {y | (coord y).1 = Circle.exp Real.pi} := by
  show inclM '' SolidTorus.sutures.rPlus ∪ inclT '' _ = _
  rw [show SolidTorus.sutures.rPlus = {p | SolidTorus.height p = 1} from
    Set.ext fun p => (SolidTorus.height_eq_one_iff p).symm]
  exact image_union_eq (one_pow 2)

/-- The circle times the surface, charted over Euclidean space. -/
abbrev Flat : Type := Manifold.OverEuclidean 3 Times

/-- The identity, as a diffeomorphism. -/
def toFlat : Times ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ Flat :=
  Manifold.OverEuclidean.diffeomorph 3 Times ∞

/-- The closure over Euclidean space. -/
def flatClosure :
    SolidTorus.sutures.Closure
      (Manifold.OverEuclidean.orientation 3 exists_orientation.choose) :=
  closure.transport toFlat (Manifold.ModelChange.preserves_equiv _ _ _)

/-- The surface over Euclidean space. -/
theorem surface_flatClosure : flatClosure.surface = toFlat '' closure.surface :=
  closure.surface_transport toFlat (Manifold.ModelChange.preserves_equiv _ _ _)

/-- It has genus two. -/
theorem genus_flatClosure : flatClosure.genus = 2 := by
  unfold SuturedManifold.Closure.genus
  rw [show flatClosure.surface = toFlat.toHomeomorph '' closure.surface from surface_flatClosure,
    ← AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (toFlat.toHomeomorph.image _), surface_closure]
  have e := Test.eulerCharacteristic_level
    ((GaugeAnalysis.Closure.isOfType_standard 2).of_homeomorph toLevel.toHomeomorph)
  show 1 - AlgebraicTopology.eulerCharacteristic
    {y : CircleTimes Level | (circleTimesCoord y).1 = Circle.exp Real.pi} / 2 = 2
  rw [e]
  norm_num

/-- The circle round the other hole does not separate. -/
theorem hasNonseparatingCurve_flatClosure : flatClosure.HasNonseparatingCurve := by
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → IsConnected (flatClosure.surface \
      flatClosure.inclT '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ range otherHole}) := fun σ hσ => by
    have habs : |σ| ≤ 1 := (sq_le_one_iff_abs_le_one σ).1 hσ.le
    have he := Test.exp_pi_mul_eq_exp_pi hσ
    let f : standard 2 → Flat := fun q => toFlat (mk (Circle.exp Real.pi, q))
    have hf : Injective f := fun q q' h => (Prod.ext_iff.1 (mk_injective (toFlat.injective h))).2
    have h1 : flatClosure.surface = range f := by
      rw [surface_flatClosure, surface_closure]
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(coord y).2, congrArg toFlat (by rw [← mem_ofPred_eq.mp hy, mk_coord])⟩
      · rintro ⟨q, rfl⟩
        exact ⟨_, by simp, rfl⟩
    have h2 : flatClosure.inclT '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ range otherHole} =
        f '' range (Surface.holeLoop 2 0) := by
      ext z
      constructor
      · rintro ⟨⟨t, x⟩, ⟨ht, w, rfl⟩, rfl⟩
        refine ⟨_, ⟨w, rfl⟩, congrArg toFlat ?_⟩
        show _ = mk (Circle.exp (Real.pi * (t : ℝ)), _)
        rw [show (t : ℝ) = σ from ht, he]
        rfl
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        refine ⟨(⟨σ, abs_le.1 habs⟩, otherHole w), ⟨rfl, w, rfl⟩, congrArg toFlat ?_⟩
        show mk (Circle.exp (Real.pi * σ), _) = _
        rw [he]
        rfl
    rw [h1, h2, ← image_univ, ← image_sdiff hf, ← compl_eq_univ_sdiff]
    exact (Surface.isConnected_compl_range_holeLoop 2 0).image _
      (toFlat.continuous.comp (contMDiff_mk.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn
  exact ⟨otherHole, isEmbedding_otherHole, disjoint_otherHole, key 1 (one_pow 2),
    key (-1) (by norm_num)⟩

/-- The collapsed angle on the circle times the surface. -/
def angleDual (y : Times) : ℂ := bandDual (coord y).2

/-- The collapsed angle is smooth on the product. -/
theorem contMDiff_angleDual : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ angleDual :=
  contMDiff_bandDual.comp (contMDiff_snd.comp contMDiff_coord)

/-- Its fibre over one is regular. -/
theorem angularForm_angleDual_ne_zero {y : Times} (h : angleDual y = 1) :
    Manifold.angularForm (𝓡∂ 3) angleDual y ≠ 0 := by
  intro h0
  obtain ⟨⟨a, q⟩, rfl⟩ : ∃ r, mk r = y := ⟨_, mk_coord y⟩
  have hq : bandDual q = 1 := by simpa [angleDual] using h
  refine angularForm_bandDual_ne_zero hq ?_
  ext v
  have hv : v = fun _ => v 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have e := SuturedManifold.Closure.angularForm_comp (J := 𝓡 2) (J' := 𝓡∂ 3)
    (g := fun p : standard 2 => mk (a, p)) (θ := angleDual) (x := q)
    ((contMDiff_angleDual _).mdifferentiableAt (by simp))
    (((contMDiff_mk.comp (contMDiff_const.prodMk contMDiff_id)) q).mdifferentiableAt (by simp))
    (v 0)
  rw [show angleDual ∘ (fun p : standard 2 => mk (a, p)) = bandDual from
    funext fun p => by simp [angleDual], h0] at e
  rw [hv]
  exact e

/-- The collapsed angle is dual to the capped hemisphere in the closure. -/
theorem isSeifertCapping_angleDual :
    flatClosure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val
      KnotExteriorSanity.hemisphere (angleDual ∘ toFlat.symm) := by
  obtain ⟨_, _, -, ⟨hF, -⟩, -⟩ := KnotExteriorSanity.isSeifertCapping_hemisphere
  refine ⟨Knot.SphereTube.tube 0, bandArc, ⟨SolidTorus.range_val_eq_exterior,
      Knot.SphereTube.preservesOrientation_tube 0⟩,
    ⟨hF, KnotExteriorSanity.meetsTubeInRadii_hemisphere.1⟩,
    ⟨isEmbedding_bandArc, bandArc_mem_boundary_iff, (0 : Fin 2), (1 : Fin 2),
      (show (0 : Fin 2) ≠ 1 by decide), ?_, ?_⟩,
    ⟨contMDiff_angleDual.comp toFlat.symm.contMDiff, fun _ => norm_bandDual _, fun y => ?_,
      fun y hy => ?_⟩, ?_⟩
  · refine ⟨1, Subtype.ext ?_⟩
    show bandPoint (_, _) = (bandArc 0).1
    rw [bandArc_ends (σ := 1) (one_pow 2) (by norm_num)]
    simp [SolidTorus.side, SolidTorus.turn]
  · refine ⟨1, Subtype.ext ?_⟩
    show bandPoint (_, _) = (bandArc 1).1
    rw [bandArc_ends (σ := -1) (by norm_num) (by norm_num)]
    simp [SolidTorus.side, SolidTorus.turn]
  · obtain ⟨z, rfl⟩ := toFlat.toEquiv.surjective y
    show angleDual (toFlat.symm (toFlat z)) = 1 ↔ toFlat z ∈
      (toFlat ∘ inclM) '' _ ∪ (toFlat ∘ inclT) '' _
    have hd : ∀ x, angleDual (inclM x) =
        collapse (1 / 200) (SolidTorus.longitude x : ℂ) := fun x => by
      simp [angleDual, inclM, bandDual_bandPoint]
    have hM : ∀ x, angleDual (inclM x) = 1 ↔ x.val ∈ KnotExteriorSanity.hemisphere := fun x => by
      rw [hd, collapse_eq_one_iff (by norm_num) (by norm_num) (Circle.norm_coe _),
        Circle.coe_eq_one, KnotExteriorSanity.longitude_eq_one_iff]
    rw [toFlat.symm_apply_apply]
    constructor
    · intro hz
      rcases cover_univ.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨⟨t, x⟩, rfl⟩
      · exact Or.inl ⟨x, (hM x).1 hz, rfl⟩
      · exact Or.inr ⟨(t, x), exists_bandArc_of_bandDual (by simpa [angleDual, inclT] using hz),
          rfl⟩
    · rintro (⟨x, hx, e⟩ | ⟨⟨t, x⟩, ⟨s, hs⟩, e⟩) <;> rw [← toFlat.injective e]
      · exact (hM x).2 hx
      · show angleDual (inclT (t, x)) = 1
        rw [← show bandArc s = x from hs]
        simpa [angleDual, inclT] using bandDual_bandArc s
  · obtain ⟨z, rfl⟩ := toFlat.toEquiv.surjective y
    exact SuturedManifold.Closure.angularForm_ne_zero toFlat contMDiff_angleDual
      (angularForm_angleDual_ne_zero (by simpa using hy))
  · intro t₀ c φ hφ hc hθ
    refine add_one_of_collapse_eq_exp (δ := 1 / 200) (by norm_num) (by norm_num) hφ fun s => ?_
    set w := Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) with hw
    have hl : (SolidTorus.longitude (c s) : ℂ) = w := by
      have hp := inv_pos.2 (Knot.SphereTube.rho_pos (t₀, w))
      have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [hw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
      have e2 : (c s).ambient 2 = (Knot.SphereTube.rho (t₀, w))⁻¹ * w.re := by
        show ((c s).val : EuclideanSpace ℝ (Fin 4)) 2 = _
        rw [hc s]
        show Knot.SphereTube.tubeFun 0 (t₀, w) 2 = _
        simp [Knot.SphereTube.tubeFun_apply_two, Knot.SphereTube.twist]
      have e3 : (c s).ambient 3 = (Knot.SphereTube.rho (t₀, w))⁻¹ * w.im := by
        show ((c s).val : EuclideanSpace ℝ (Fin 4)) 3 = _
        rw [hc s]
        show Knot.SphereTube.tubeFun 0 (t₀, w) 3 = _
        simp [Knot.SphereTube.tubeFun_apply_three, Knot.SphereTube.twist]
      have hr : Real.sqrt ((c s).ambient 2 ^ 2 + (c s).ambient 3 ^ 2) =
          (Knot.SphereTube.rho (t₀, w))⁻¹ := by
        rw [e2, e3, mul_pow, mul_pow, ← mul_add, hw1, mul_one, Real.sqrt_sq hp.le]
      refine Complex.ext ?_ ?_
      · show (c s).ambient 2 / _ = _
        rw [hr, e2, mul_div_cancel_left₀ _ hp.ne']
      · show -(SolidTorus.side 1 * (c s).ambient 3) / _ = _
        rw [hr, show -(SolidTorus.side 1 * (c s).ambient 3) = (c s).ambient 3 by
          simp [SolidTorus.side], e3, mul_div_cancel_left₀ _ hp.ne']
    have h := hθ s
    change (angleDual ∘ toFlat.symm) (flatClosure.inclM (c s)) = _ at h
    rw [show (angleDual ∘ toFlat.symm) (flatClosure.inclM (c s)) =
      collapse (1 / 200) (SolidTorus.longitude (c s) : ℂ) by
        show angleDual (toFlat.symm (toFlat (inclM (c s)))) = _
        simp [angleDual, inclM, bandDual_bandPoint], hl] at h
    exact h

/-- The great circle with the closure of genus two. -/
def genusTwo : KnotClosure Knot.SphereTube.greatCircle where
  M := Sutured.SolidTorus
  orientationM := _
  sutures := SolidTorus.sutures
  inclusion := SolidTorus.val
  isKnotExterior := KnotExteriorSanity.isKnotExterior_solidTorus
  Y := Flat
  compactY :=
    have : CompactSpace (standard 2) :=
      isCompact_iff_compactSpace.1 (Surface.isCompact_standard 2)
    inferInstance
  orientation := _
  closure := flatClosure
  genus_pos := genus_flatClosure.symm ▸ two_pos
  hasNonseparatingCurve := hasNonseparatingCurve_flatClosure
  seifertSurface := KnotExteriorSanity.hemisphere
  cappedDual := angleDual ∘ toFlat.symm
  isSeifertCapping := isSeifertCapping_angleDual

/-- The two edges of each meridional annulus are homotopic in the surface. -/
theorem loopsHomotopicIn_edges (i : Fin genusTwo.sutures.numAnnuli) :
    ∃ F : C(unitInterval × Circle, genusTwo.Y), range F ⊆ genusTwo.closure.surface ∧
      (∀ z, F (0, z) = genusTwo.closure.inclM (genusTwo.sutures.collar i (z, 1))) ∧
      ∀ z, F (1, z) = genusTwo.closure.inclM (genusTwo.sutures.collar i (z, -1)) := by
  have heq : ∀ (i : Fin 2) (z : Circle), flatClosure.inclM (SolidTorus.collar i (z, 1)) =
      flatClosure.inclM (SolidTorus.collar i (z, -1)) := fun i z => by
    obtain ⟨a1, a2⟩ := SolidTorus.coords_collar i z (t := 1) (by norm_num)
    obtain ⟨b1, b2⟩ := SolidTorus.coords_collar i z (t := -1) (by norm_num)
    show toFlat (inclM _) = toFlat (inclM _)
    refine congrArg toFlat ?_
    simp only [inclM, a1, a2, b1, b2, SolidTorus.longitude_collar]
    rw [Test.exp_pi_mul_eq_exp_pi (one_pow 2), Test.exp_pi_mul_eq_exp_pi (by norm_num)]
  refine ⟨⟨fun p => genusTwo.closure.inclM (genusTwo.sutures.collar i (p.2, 1)),
    genusTwo.closure.inclM.continuous.comp ((genusTwo.sutures.collar i).contMDiff.continuous.comp
      (continuous_snd.prodMk continuous_const))⟩, ?_, fun z => rfl, heq i⟩
  rintro _ ⟨p, rfl⟩
  exact Or.inl ⟨_, (genusTwo.sutures.mem_rPlus_iff _ _).2 le_rfl, rfl⟩

/-- A closure of genus two has all the properties of a preferred one except the genus of the
auxiliary surface: its meridian edges are homotopic in the surface and the Seifert surface is
capped. -/
theorem exists_genusT_ne_zero :
    ∃ G : KnotClosure Knot.SphereTube.greatCircle,
      G.closure.genusT ≠ 0 ∧ G.closure.genus = 2 ∧
      (∀ i, ∃ F : C(unitInterval × Circle, G.Y), range F ⊆ G.closure.surface ∧
        (∀ z, F (0, z) = G.closure.inclM (G.sutures.collar i (z, 1))) ∧
        ∀ z, F (1, z) = G.closure.inclM (G.sutures.collar i (z, -1))) ∧
      G.closure.IsSeifertCapping Knot.SphereTube.greatCircle G.inclusion G.seifertSurface
        G.cappedDual :=
  ⟨genusTwo, one_ne_zero, genus_flatClosure, loopsHomotopicIn_edges, isSeifertCapping_angleDual⟩

end GaugeAnalysis.GenusTwoModel

end
