import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Model
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.StraightMeridian
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Framed curves over the tori about the inner circle

A curve given by its two angles and its distance from the inner circle, whose angles move at all
times, is framed by the derivative in the distance: on one torus this is the framing of the torus.
Such a curve off the model knot is a framed link of the complement, and a smooth family of them
moves beside every link it avoids by an isotopy.

## Main definitions

* `Canon.PretzelTwoThree.torusPoint`
* `Canon.PretzelTwoThree.IsTorusKnot`
* `Canon.PretzelTwoThree.IsTorusBand`

## Main results

* `Canon.Knot.IsSpaceBand.mk_union_isFramingMultiple`
* `Canon.PretzelTwoThree.exists_isTorusBand`
* `Canon.PretzelTwoThree.isIsotopic_union_torusFamily`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Knot

variable {K : Knot}

/-- A link of the complement is the framed knot in space given by a curve and a field. -/
def IsSpaceBand (K : Knot) (ν : FramedLink (𝓡 3) K.sphereComplement) (P W : ℝ → E) : Prop :=
  ν.numComponents = 1 ∧ ∀ i t, tangentMap (𝓡 3) (𝓡 3) Subtype.val (ν.band i t) =
    tangentMap (𝓡 3) (𝓡 3) toSphereThree (Skein.spaceFramedPoint (P t) (W t))

/-- A framed knot in space off a knot is a framed link in the complement. -/
theorem exists_isSpaceBand {P W : ℝ → E} (hP : Skein.IsSpaceKnot P W)
    (hK : ∀ t, P t ∉ K.1.image) : ∃ ν, K.IsSpaceBand ν P W :=
  exists_complementKnot K.1.isCompact_image.isClosed.isOpen_compl disjoint_compl_left hP hK

variable {ν ν' : FramedLink (𝓡 3) K.sphereComplement} {P P' W W' : ℝ → E}

lemma IsSpaceBand.coe_curve (h : K.IsSpaceBand ν P W) (i : Fin ν.numComponents) (t : ℝ) :
    (ν.curve i t).1 = toSphereThree (P t) :=
  congrArg Bundle.TotalSpace.proj (h.2 i t)

lemma IsSpaceBand.image_support (h : K.IsSpaceBand ν P W) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ν.support = range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (Skein.spaceFramedPoint (P t) (W t)) := by
  ext x
  simp only [FramedLink.support, image_iUnion, ← range_comp, mem_iUnion, mem_range, comp_apply, h.2]
  exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨⟨0, by have := h.1; omega⟩, h'⟩⟩

lemma IsSpaceBand.image_val (h : K.IsSpaceBand ν P W) :
    Subtype.val '' ν.image = range fun t => toSphereThree (P t) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact ⟨t, (h.coe_curve i t).symm⟩
  · rintro ⟨t, rfl⟩
    have i : Fin ν.numComponents := ⟨0, by have := h.1; omega⟩
    exact ⟨_, ν.proj_band_mem_image i t, h.coe_curve i t⟩

lemma IsSpaceBand.disjoint (h : K.IsSpaceBand ν P W) {L : FramedLink (𝓡 3) K.sphereComplement}
    (hL : ∀ t, ∀ p ∈ L.image, toSphereThree (P t) ≠ p.1) : Disjoint L.image ν.image :=
  disjoint_left.2 fun p hp hp' => by
    obtain ⟨t, ht⟩ := h.image_val.le (mem_image_of_mem _ hp')
    exact hL t p hp ht

/-- Beside a link, two knots on one curve have classes that differ by a power of `-A³`. -/
theorem IsSpaceBand.mk_union_isFramingMultiple (h : K.IsSpaceBand ν P W)
    (h' : K.IsSpaceBand ν' P W') {L : FramedLink (𝓡 3) K.sphereComplement}
    (hd : Disjoint L.image ν.image) (hd' : Disjoint L.image ν'.image) {R : Type*} [CommRing R]
    (A : Rˣ) :
    Skein.IsFramingMultiple K.complementOrientation R A
      (SkeinModule.mk K.complementOrientation R A (L.union ν hd))
      (SkeinModule.mk K.complementOrientation R A (L.union ν' hd')) := by
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  have hn : ν.numComponents = ν'.numComponents := h.1.trans h'.1.symm
  refine Skein.mk_isFramingMultiple_of_turn hE (Skein.turnScalesClass _ _ (hE := hE)) _ _
    (finCongr (congrArg (L.numComponents + ·) hn)) fun (j : Fin (L.numComponents + _)) t => ?_
  show (Fin.append L.band ν'.band _ t).proj = (Fin.append L.band ν.band j t).proj
  induction j using Fin.addCases with
  | left j =>
    refine (congrArg (fun k => (Fin.append L.band ν'.band k t).proj) (Fin.ext rfl :
      _ = Fin.castAdd ν'.numComponents j)).trans ?_
    simp only [Fin.append_left]
  | right j =>
    refine (congrArg (fun k => (Fin.append L.band ν'.band k t).proj) (Fin.ext rfl :
      _ = Fin.natAdd L.numComponents (finCongr hn j))).trans ?_
    simp only [Fin.append_right]
    exact Subtype.ext ((h'.coe_curve _ t).trans (h.coe_curve j t).symm)

/-- A smooth family of framed knots in space off a knot, which avoids a link of the complement,
gives isotopic unions with that link. -/
theorem isIsotopic_union_of_family {L μ μ' : FramedLink (𝓡 3) K.sphereComplement}
    (P W : ℝ × ℝ → E) (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∉ K.1.image)
    (hL : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image, toSphereThree (P (u, t)) ≠ p.1)
    (hμ : K.IsSpaceBand μ (fun t => P (0, t)) fun t => W (0, t))
    (hμ' : K.IsSpaceBand μ' (fun t => P (1, t)) fun t => W (1, t))
    (hd : Disjoint L.image μ.image) (hd' : Disjoint L.image μ'.image) :
    (L.union μ hd).IsIsotopic (L.union μ' hd') := by
  set S : Set SphereThree := Subtype.val '' L.image
  have hS : IsClosed S :=
    ((FramedLink.isCompact_image L).image continuous_subtype_val).isClosed
  refine isIsotopic_union_of_spaceFamily
    (U := (K.1.image ∪ toSphereThree ⁻¹' S)ᶜ)
    (K.1.isCompact_image.isClosed.union (hS.preimage continuous_toSphereThree)).isOpen_compl
    (disjoint_compl_left.mono_right subset_union_left) (fun p hp q hq e => hq (.inr ?_))
    P W hP hW hknot (fun u hu t => ?_) hμ.image_support hμ'.image_support hd hd'
  · exact ⟨p, hp, e.symm⟩
  · rintro (h | ⟨p, hp, e⟩)
    exacts [hK u hu t h, hL u hu t p hp e.symm]

end Knot

namespace PretzelTwoThree

/-- The point of space at the angles `u`, `w` and the distance `r`. -/
def torusPoint (x : ℝ × ℝ × ℝ) : E :=
  stereographicExtension (torusVector x.1 x.2.1 x.2.2)

/-- The derivative of the point in the distance. -/
def radialVector (x : ℝ × ℝ × ℝ) : E := fderiv ℝ torusPoint x (0, 0, 1)

lemma isOpen_sq_lt_one : IsOpen {x : ℝ × ℝ × ℝ | x.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

lemma torusVector_three_ne_one {u w r : ℝ} (hr : r ^ 2 < 1) : torusVector u w r 3 ≠ 1 :=
    fun h => by
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val] at h
  have h1 := mul_le_mul_of_nonneg_left (sin_sq_le_one (2 * π * w)) (sq_nonneg r)
  have h2 := congrArg (· ^ 2) h
  simp only [mul_pow, one_pow] at h2
  linarith

lemma contDiffAt_torusVector {x : ℝ × ℝ × ℝ} (hx : x.2.2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => torusVector y.1 y.2.1 y.2.2) x := by
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => √(1 - y.2.2 ^ 2)) x :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => 1 - y.2.2 ^ 2) x).sqrt
      (sub_pos.2 hx).ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [torusVector] <;> fun_prop

lemma contDiffAt_torusPoint {x : ℝ × ℝ × ℝ} (hx : x.2.2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ torusPoint x :=
  (contDiffAt_stereographicExtension (torusVector_three_ne_one hx)).comp x
    (contDiffAt_torusVector hx)

lemma contDiffOn_radialVector :
    ContDiffOn ℝ ∞ radialVector {x : ℝ × ℝ × ℝ | x.2.2 ^ 2 < 1} :=
  ((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_torusPoint hx).contDiffWithinAt)
    isOpen_sq_lt_one le_rfl).clm_apply contDiffOn_const)

/-- In the sphere the point has the coordinates of the torus. -/
theorem coe_toSphereThree_torusPoint {x : ℝ × ℝ × ℝ} (hx : x.2.2 ^ 2 < 1) :
    (toSphereThree (torusPoint x)).1 = torusVector x.1 x.2.1 x.2.2 :=
  congrArg Subtype.val (toSphereThree_ofSphereThree
    (q := SphereThree.mk' _ (torusVector_sq hx.le)) fun h =>
      torusVector_three_ne_one hx ((SphereThree.eq_northPole_iff _).1 h))

lemma radius_eq_of_torusPoint_eq {x y : ℝ × ℝ × ℝ} (hx : x.2.2 ^ 2 < 1) (hy : y.2.2 ^ 2 < 1)
    (h : torusPoint x = torusPoint y) : x.2.2 ^ 2 = y.2.2 ^ 2 := by
  have e : torusVector x.1 x.2.1 x.2.2 = torusVector y.1 y.2.1 y.2.2 := by
    rw [← coe_toSphereThree_torusPoint hx, ← coe_toSphereThree_torusPoint hy, h]
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2 ^ 2 + v 3 ^ 2) e
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at e2
  linear_combination e2 - x.2.2 ^ 2 * cos_sq_add_sin_sq (2 * π * x.2.1) +
    y.2.2 ^ 2 * cos_sq_add_sin_sq (2 * π * y.2.1)

/-- Equal points off the circles have equal angles modulo one and equal distances. -/
theorem eq_of_torusPoint_eq {x y : ℝ × ℝ × ℝ} (hx0 : 0 < x.2.2) (hx : x.2.2 < 1) (hy0 : 0 < y.2.2)
    (hy : y.2.2 < 1) (h : torusPoint x = torusPoint y) :
    x.2.2 = y.2.2 ∧ (∃ k : ℤ, x.1 = y.1 + k) ∧ ∃ l : ℤ, x.2.1 = y.2.1 + l := by
  have hx2 : x.2.2 ^ 2 < 1 := by nlinarith
  have hy2 : y.2.2 ^ 2 < 1 := by nlinarith
  have hr := (sq_eq_sq₀ hx0.le hy0.le).1 (radius_eq_of_torusPoint_eq hx2 hy2 h)
  have e : torusVector x.1 x.2.1 x.2.2 = torusVector y.1 y.2.1 y.2.2 := by
    rw [← coe_toSphereThree_torusPoint hx2, ← coe_toSphereThree_torusPoint hy2, h]
  have hs : √(1 - y.2.2 ^ 2) ≠ 0 := (sqrt_pos.2 (sub_pos.2 hy2)).ne'
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) e
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) e
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) e
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, hr] at e0 e1 e2 e3
  exact ⟨hr, exists_int_of_cos_sin (mul_left_cancel₀ hs e0) (mul_left_cancel₀ hs e1),
    exists_int_of_cos_sin (mul_left_cancel₀ hy0.ne' e2) (mul_left_cancel₀ hy0.ne' e3)⟩

lemma torusPoint_add_int (x : ℝ × ℝ × ℝ) (k l : ℤ) :
    torusPoint (x + ((k : ℝ), (l : ℝ), 0)) = torusPoint x := by
  have h : ∀ (a : ℝ) (m : ℤ), 2 * π * (a + m) = 2 * π * a + m * (2 * π) := fun a m => by ring
  simp only [torusPoint, Prod.fst_add, Prod.snd_add, add_zero, torusVector, h,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma radialVector_add_int (x : ℝ × ℝ × ℝ) (k l : ℤ) :
    radialVector (x + ((k : ℝ), (l : ℝ), 0)) = radialVector x := by
  show fderiv ℝ torusPoint _ _ = fderiv ℝ torusPoint x _
  rw [← fderiv_comp_add_right ((k : ℝ), (l : ℝ), (0 : ℝ))]
  simp only [torusPoint_add_int]

/-- A point over the tori lies on the model knot only at the angles and the distance of a time. -/
theorem exists_of_torusPoint_mem {n : ℤ} {x : ℝ × ℝ × ℝ} (hx0 : 0 < x.2.2) (hx : x.2.2 < 1)
    (h : torusPoint x ∈ (modelKnot n).1.image) :
    ∃ θ ∈ Ico (0 : ℝ) 1, knotRadius θ = x.2.2 ∧ (∃ k : ℤ, x.1 = longAngle n θ + k) ∧
      ∃ l : ℤ, x.2.1 = shortAngle θ + l := by
  rw [image_modelKnot] at h
  obtain ⟨t, ht⟩ := h
  have hθ : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have e : torusPoint (longAngle n (Int.fract t), shortAngle (Int.fract t),
      knotRadius (Int.fract t)) = torusPoint x := ht
  have h0 : 0 ≤ knotRadius (Int.fract t) :=
    mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hθ.1)
      (mul_le_of_le_one_right pi_pos.le hθ.2.le))
  have h1 : knotRadius (Int.fract t) < 1 :=
    (le_abs_self _).trans_lt ((abs_knotRadius_le _).trans_lt (by norm_num))
  have hr2 := radius_eq_of_torusPoint_eq (knotRadius_sq_lt_one _) (by nlinarith) e
  have hr : knotRadius (Int.fract t) = x.2.2 := (sq_eq_sq₀ h0 hx0.le).1 hr2
  obtain ⟨-, ⟨k, hk⟩, l, hl⟩ := eq_of_torusPoint_eq hx0 hx (hr ▸ hx0) (hr ▸ hx) e.symm
  exact ⟨_, hθ, hr, ⟨k, hk⟩, l, hl⟩

/-- A closed curve over the tori: it stays off both circles, is injective modulo the periods and
its angles move at all times. -/
structure IsTorusKnot (c : ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  radius_mem : ∀ t, 0 < (c t).2.2 ∧ (c t).2.2 < 1
  periodic : ∀ t, ∃ k l : ℤ, c (t + 1) = c t + ((k : ℝ), (l : ℝ), 0)
  injective : ∀ s t, (c s).2.2 = (c t).2.2 → (∃ k : ℤ, (c s).1 = (c t).1 + k) →
    (∃ l : ℤ, (c s).2.1 = (c t).2.1 + l) → ∃ m : ℤ, t = s + m
  moving : ∀ t, (deriv c t).1 ≠ 0 ∨ (deriv c t).2.1 ≠ 0

lemma IsTorusKnot.sq_lt_one {c : ℝ → ℝ × ℝ × ℝ} (h : IsTorusKnot c) (t : ℝ) :
    (c t).2.2 ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := h.radius_mem t
  nlinarith

/-- The derivative of the point kills no vector off the circles. -/
lemma fderiv_torusPoint_eq_zero {x v : ℝ × ℝ × ℝ} (hx0 : 0 < x.2.2) (hx : x.2.2 < 1)
    (h : fderiv ℝ torusPoint x v = 0) : v = 0 := by
  have hx2 : x.2.2 ^ 2 < 1 := by nlinarith
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hT := ((contDiffAt_torusPoint hx2).differentiableAt (by simp)).hasFDerivAt
  have h0 : HasDerivAt (fun s : ℝ => torusPoint (x + s • v)) 0 0 :=
    (hT.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).congr_deriv h
  have hev : ∀ᶠ s : ℝ in 𝓝 0, (x + s • v).2.2 ^ 2 < 1 :=
    (isOpen_sq_lt_one.preimage (by fun_prop : Continuous fun s : ℝ => x + s • v)).mem_nhds
      (by simpa using hx2)
  have hval : ∀ i, HasDerivAt (fun s : ℝ => torusVector (x.1 + s * v.1) (x.2.1 + s * v.2.1)
      (x.2.2 + s * v.2.2) i) 0 0 := fun i => by
    have hφ : ContDiff ℝ ∞ fun p : E => (toSphereThree p).1 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_coe_toSphereThree
    have := ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 h0
    rw [map_zero] at this
    refine this.congr_of_eventuallyEq (hev.mono fun s hs => ?_)
    simp only [comp_apply, coe_toSphereThree_torusPoint hs]
    rfl
  have hr : HasDerivAt (fun s : ℝ => x.2.2 + s * v.2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add x.2.2
  have hu : HasDerivAt (fun s : ℝ => 2 * π * (x.1 + s * v.1)) (2 * π * v.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1).const_mul (2 * π)
  have hw : HasDerivAt (fun s : ℝ => 2 * π * (x.2.1 + s * v.2.1)) (2 * π * v.2.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add x.2.1).const_mul (2 * π)
  have hq : HasDerivAt (fun s : ℝ => (x.2.2 + s * v.2.2) ^ 2) 0 0 := by
    refine ((((hval 2).pow 2).add ((hval 3).pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (by simp)
    simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, Pi.add_apply, Pi.pow_apply]
    linear_combination -(x.2.2 + s * v.2.2) ^ 2 *
      sin_sq_add_cos_sq (2 * π * (x.2.1 + s * v.2.1))
  have v2 : v.2.2 = 0 := by
    have := (hr.pow 2).unique hq
    simpa [hx0.ne'] using this
  have hs : √(1 - x.2.2 ^ 2) ≠ 0 := (sqrt_pos.2 (sub_pos.2 hx2)).ne'
  have d0 := hval 0
  have d1 := hval 1
  have d2 := hval 2
  have d3 := hval 3
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, v2, mul_zero, add_zero] at d0 d1 d2 d3
  have a0 := d0.unique (hu.cos.const_mul _)
  have a1 := d1.unique (hu.sin.const_mul _)
  have a2 := d2.unique (hw.cos.const_mul _)
  have a3 := d3.unique (hw.sin.const_mul _)
  simp only [zero_mul, add_zero] at a0 a1 a2 a3
  have key : ∀ {S a θ : ℝ}, S ≠ 0 → 0 = S * (-sin θ * (2 * π * a)) →
      0 = S * (cos θ * (2 * π * a)) → a = 0 := fun {S a θ} hS e f => by
    have e' := (mul_eq_zero.1 e.symm).resolve_left hS
    have f' := (mul_eq_zero.1 f.symm).resolve_left hS
    have : 2 * π * a = 0 := by
      linear_combination (-sin θ) * e' + cos θ * f' - (2 * π * a) * sin_sq_add_cos_sq θ
    simpa [pi_ne_zero] using this
  exact Prod.ext (key hs a0 a1) (Prod.ext (key hx0.ne' a2 a3) v2)

/-- Framed by the derivative in the distance, a curve over the tori is a framed knot in space. -/
theorem IsTorusKnot.isSpaceKnot {c : ℝ → ℝ × ℝ × ℝ} (h : IsTorusKnot c) :
    Skein.IsSpaceKnot (fun t => torusPoint (c t)) fun t => radialVector (c t) where
  smooth := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_torusPoint (h.sq_lt_one t)).comp t h.smooth.contDiffAt
  smooth_framing := contDiffOn_radialVector.comp_contDiff h.smooth h.sq_lt_one
  periodic t := by
    obtain ⟨k, l, e⟩ := h.periodic t
    exact ⟨by rw [e, torusPoint_add_int], by rw [e, radialVector_add_int]⟩
  injective s t e := by
    obtain ⟨hr, hk, hl⟩ := eq_of_torusPoint_eq (h.radius_mem s).1 (h.radius_mem s).2
      (h.radius_mem t).1 (h.radius_mem t).2 e
    exact h.injective s t hr hk hl
  independent t := by
    have hd : deriv (fun t => torusPoint (c t)) t = fderiv ℝ torusPoint (c t) (deriv c t) :=
      (((contDiffAt_torusPoint (h.sq_lt_one t)).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt t ((h.smooth.differentiable (by simp)) t).hasDerivAt).deriv
    rw [hd, radialVector, LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have hv := fderiv_torusPoint_eq_zero (h.radius_mem t).1 (h.radius_mem t).2 hab
    have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) hv
    have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hv
    have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
    simp at h1 h2 h3
    have ha : a = 0 := by
      rcases h.moving t with e | e
      exacts [h1.resolve_right e, h2.resolve_right e]
    exact ⟨ha, by simpa [ha] using h3⟩

/-- A link of the complement of the model knot is the framed curve over the tori. -/
def IsTorusBand (n : ℤ) (ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement)
    (c : ℝ → ℝ × ℝ × ℝ) : Prop :=
  (modelKnot n).IsSpaceBand ν (fun t => torusPoint (c t)) fun t => radialVector (c t)

/-- A curve over the tori off the model knot is a framed link of its complement. -/
theorem exists_isTorusBand {n : ℤ} {c : ℝ → ℝ × ℝ × ℝ} (h : IsTorusKnot c)
    (hK : ∀ t, torusPoint (c t) ∉ (modelKnot n).1.image) : ∃ ν, IsTorusBand n ν c :=
  (modelKnot n).exists_isSpaceBand h.isSpaceKnot hK

/-- A smooth family of curves over the tori off the model knot gives isotopic unions with every
link that it avoids. -/
theorem isIsotopic_union_torusFamily {n : ℤ}
    {L μ μ' : FramedLink (𝓡 3) (modelKnot n).sphereComplement} (c : ℝ × ℝ → ℝ × ℝ × ℝ)
    (hc : ContDiff ℝ ∞ c) (hr : ∀ x, (c x).2.2 ^ 2 < 1)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsTorusKnot fun t => c (u, t))
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, torusPoint (c (u, t)) ∉ (modelKnot n).1.image)
    (hL : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image, toSphereThree (torusPoint (c (u, t))) ≠ p.1)
    (hμ : IsTorusBand n μ fun t => c (0, t)) (hμ' : IsTorusBand n μ' fun t => c (1, t))
    (hd : Disjoint L.image μ.image) (hd' : Disjoint L.image μ'.image) :
    (L.union μ hd).IsIsotopic (L.union μ' hd') :=
  (modelKnot n).isIsotopic_union_of_family (fun x => torusPoint (c x))
    (fun x => radialVector (c x))
    (contDiff_iff_contDiffAt.2 fun x => (contDiffAt_torusPoint (hr x)).comp x hc.contDiffAt)
    (contDiffOn_radialVector.comp_contDiff hc hr) (fun u hu => (hknot u hu).isSpaceKnot)
    hK hL hμ hμ' hd hd'

end PretzelTwoThree

end Canon

end
