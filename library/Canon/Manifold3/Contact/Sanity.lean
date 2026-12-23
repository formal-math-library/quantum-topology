/-
Tests for contact forms, overtwisted discs and supporting open books.
-/
import Canon.Knot.Transverse
import Canon.Lemmas.FloerTheory.ContactIsotopy.RotatedForm
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold3.ContactPullback
import Canon.Lemmas.Manifold3.GrayStability
import Canon.Lemmas.Manifold3.IntegralDisc
import Canon.Lemmas.Manifold3.RadialFormRough
import Canon.Lemmas.Manifold3.RevolutionDisc
import Canon.Lemmas.Manifold3.RingContact
import Canon.Lemmas.Manifold3.SphereBook
import Canon.Lemmas.Manifold3.SphericalPages
import Canon.Manifold3.OrientedSurgery.Sanity
import Canon.Manifold3.Contact
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic
import Canon.Lemmas.Manifold.BentSphere
import Canon.Lemmas.Manifold.CubicLine
import Canon.Lemmas.Manifold3.BentPages

/-!
# Tests for contact structures on three-manifolds

* The forms `f dz + g (x dy - y dx)` with `f`, `g` functions of `s = x² + y²`: positive contact
  when `2 f g + 2 s (f g' - g f') > 0`.  With `f = g = 1` this is the standard form, positive for
  the standard orientation and not for the opposite one; `dz` is not contact.
* With `f = 1 - 2 s`, `g = 1 - s` the form is contact and the flat unit disc is an overtwisted
  disc: the structure is overtwisted.  The zero form is not.
* For the same contact form three discs with the same boundary circle are no overtwisted discs: a
  paraboloid, whose boundary is Legendrian only; a flat disc with a critical centre; an immersed
  disc with double points.  Nor is a flat disc beside it, tangent to the planes at two points of its
  boundary.  Being overtwisted depends on the kernel alone, and an overtwisted disc of a contact
  form is not tangent to the planes throughout.
* A contact form is nowhere zero and `dα` is nondegenerate on its planes, orienting them as the
  coorientation does; a form with `α ∧ dα > 0` that is not smooth is none.
* Isotopy, on closed manifolds only, is reflexive, symmetric and transitive, joins the forms of
  one structure, and joins the standard form of the three-sphere to its double, not to zero.  A form
  of the product of a circle and a two-sphere is not isotopic to its negative.
* Two structures are isotopic exactly when an isotopy of the manifold carries one to the other, and
  then they are overtwisted together; on the three-sphere an isotopy moves the planes.
* The great circle of the three-sphere with the angle of the other coordinate pair, whose pages
  are discs, supports the standard contact structure, and an isotopic one whose planes are tangent
  to the circle; no open book supports the zero form, and the opposite form is not adapted to it,
  nor is the standard form with an exact one added that makes it negative on part of the circle or
  zero at one point of it.
* The binding of a supporting open book is the boundary of each of its pages.
* The planes `z = const`, as the level sets of `exp (i arctan z)`, are no open book; nor is the
  great circle with the conjugate angle, which orients it against the boundary of the pages, or with
  the square of the angle, whose fibres are pairs of pages.
* The spheres about the origin are the pages of an open book of punctured space with empty
  binding, to which no smooth form is adapted; with an angle that is not smooth, or whose derivative
  vanishes on one of the spheres, they are no open book.
-/

namespace Manifold3

namespace ContactSanity

open scoped Manifold ContDiff
open Set Module Manifold RadialForm

/-- A radial form is positive contact where `2 f g + 2 s (f g' - g f')` is positive. -/
theorem isContactForm_radialForm {f g f' g' : ℝ → ℝ} (hfs : ContDiff ℝ ∞ f)
    (hgs : ContDiff ℝ ∞ g) (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hpos : ∀ s, 0 ≤ s → 0 < 2 * f s * g s + 2 * s * (f s * g' s - g s * f' s)) :
    IsContactForm (Orientation.euclidean 3) (radialForm f g) := by
  refine ⟨isSmoothForm_radialForm hfs hgs, fun x b hb => ?_⟩
  have hdet := (orientation_eq_euclidean_iff b x).1 hb
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply] at hdet
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  refine lt_of_lt_of_eq (mul_pos (hpos _ (by positivity)) ?_)
    (wedge_radialForm x _ _ _ (hf _) (hg _)).symm
  have key : ∀ u v w : E3, 0 < u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 +
      v 0 * w 1 * u 2 + w 0 * u 1 * v 2 - w 0 * v 1 * u 2 →
      0 < u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := fun u v w h => lt_of_lt_of_eq h (by ring)
  exact key _ _ _ hdet

/-- Example: the standard contact form, positive for the standard orientation. -/
theorem isContactForm_standard :
    IsContactForm (Orientation.euclidean 3) (radialForm (fun _ => 1) fun _ => 1) ∧
      ∀ p v : E3, radialForm (fun _ => 1) (fun _ => 1) p ![v] = Knot.standardContactForm p v := by
  refine ⟨isContactForm_radialForm (f' := fun _ => 0) (g' := fun _ => 0) contDiff_const
    contDiff_const (fun s => hasDerivAt_const s 1) (fun s => hasDerivAt_const s 1)
    (fun s _ => by norm_num), fun p v => ?_⟩
  rw [radialForm, form_apply]
  simp [radialCoeff, Knot.standardContactForm]
  ring

/-- Non-example: `dz` is not a contact form. -/
theorem not_isContactForm_dz :
    ¬ IsContactForm (Orientation.euclidean 3) (radialForm (fun _ => 1) fun _ => 0) := by
  intro h
  have := h.2 0 stdBasis (stdBasis_orientation 0)
  have hv : (fun i => stdBasis (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] := by
    funext i; fin_cases i <;> exact stdBasis_apply _
  replace this := lt_of_lt_of_eq this (congrArg (DFunLike.coe _) hv)
  exact (lt_irrefl (0 : ℝ)) (lt_of_lt_of_eq this ((wedge_radialForm (f := fun _ => (1 : ℝ))
    (g := fun _ => (0 : ℝ)) (0 : E3) _ _ _ (hasDerivAt_const _ _) (hasDerivAt_const _ _)).trans
      (by simp)))

/-- The radial form with `f = 1 - 2 s`, `g = 1 - s`. -/
noncomputable def overtwistedForm : E3 → E3 [⋀^Fin 1]→L[ℝ] ℝ :=
  radialForm (fun s => 1 - 2 * s) fun s => 1 - s

/-- The form `(1 - 2 s) dz + (1 - s) (x dy - y dx)` is positive contact. -/
theorem isContactForm_overtwistedForm :
    IsContactForm (Orientation.euclidean 3) overtwistedForm := by
  refine isContactForm_radialForm (f' := fun _ => -2) (g' := fun _ => -1) (by fun_prop)
    (by fun_prop) (fun s => ?_) (fun s => ?_) fun s _ => ?_
  · simpa using ((hasDerivAt_id s).const_mul 2).const_sub 1
  · simpa using (hasDerivAt_id s).const_sub 1
  · nlinarith [sq_nonneg (2 * s - 1)]

/-- The inclusion of the plane in three-space as `z = 0`. -/
noncomputable def flatDisc : ℂ →L[ℝ] E3 :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The coordinates of the flat disc. -/
theorem flatDisc_apply (z : ℂ) :
    flatDisc z 0 = z.re ∧ flatDisc z 1 = z.im ∧ flatDisc z 2 = 0 := by
  simp [flatDisc]

/-- The flat inclusion is injective. -/
theorem flatDisc_injective : Function.Injective flatDisc := fun z w h =>
  Complex.ext (by rw [← (flatDisc_apply z).1, h, (flatDisc_apply w).1])
    (by rw [← (flatDisc_apply z).2.1, h, (flatDisc_apply w).2.1])

/-- Example: the flat unit disc is an overtwisted disc of that form. -/
theorem isDisc_flatDisc : IsOvertwisted.IsDisc (M := E3) overtwistedForm flatDisc := by
  refine ⟨flatDisc.contDiff.contMDiff, flatDisc_injective.injOn, fun z _ => ?_, fun z hz v => ?_⟩
  · rw [mfderiv_eq_fderiv, flatDisc.fderiv]
    exact flatDisc_injective
  · rw [mfderiv_eq_fderiv, flatDisc.fderiv]
    have hs : (flatDisc z) 0 ^ 2 + (flatDisc z) 1 ^ 2 = 1 := by
      rw [(flatDisc_apply z).1, (flatDisc_apply z).2.1]
      have h := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at h
      linarith
    have hfun : (fun _ : Fin 1 => v) = ![v] := by funext i; fin_cases i; rfl
    have hval : ∀ y : E3, overtwistedForm (flatDisc z) ![y] = -y 2 := fun y =>
      (form_apply _ _ y).trans (by simp [radialCoeff, hs]; ring)
    rw [hfun]
    refine ((hval v).symm ▸ Iff.rfl : _ ↔ -(show E3 from v) 2 = 0).trans ?_
    constructor
    · intro h
      refine ⟨⟨(show E3 from v) 0, (show E3 from v) 1⟩, ?_⟩
      show flatDisc _ = (show E3 from v)
      ext i
      have h2 : (show E3 from v) 2 = 0 := neg_eq_zero.1 h
      fin_cases i <;> simp [flatDisc]
      exact h2.symm
    · rintro ⟨a, rfl⟩
      exact neg_eq_zero.2 (flatDisc_apply a).2.2

/-- Example: an overtwisted contact structure on three-space. -/
theorem exists_isOvertwisted :
    ∃ α, IsContactForm (Orientation.euclidean 3) α ∧ IsOvertwisted (M := E3) α :=
  ⟨_, isContactForm_overtwistedForm, _, isDisc_flatDisc⟩

/-- Non-example: the zero form is not overtwisted. -/
theorem not_isOvertwisted_zero :
    ¬ IsOvertwisted (M := E3) (radialForm (fun _ => 0) fun _ => 0) := by
  rintro ⟨F, -, -, -, h⟩
  have hall : ∀ v : E3, ∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F 1 a = v := fun v =>
    (h 1 (by simp) v).1 <| by
      have hfun : (fun _ : Fin 1 => v) = ![v] := by funext i; fin_cases i; rfl
      exact (congrArg (radialForm (fun _ => 0) (fun _ => 0) (F 1)) hfun).trans
        ((form_apply _ (F 1) v).trans (by simp [radialCoeff]))
  have := LinearMap.finrank_le_finrank_of_surjective
    (f := (show ℂ →L[ℝ] E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F 1).toLinearMap) hall
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at this
  omega

/-- Non-example: the paraboloid over the unit disc has Legendrian boundary for the overtwisted
contact form but is transverse to its planes there, so it is no overtwisted disc. -/
theorem not_isDisc_bowl :
    ¬ IsOvertwisted.IsDisc (M := E3) (radialForm (fun s => 1 - 2 * s) fun s => 1 - s)
      RevolutionDisc.bowl :=
  fun h => RevolutionDisc.radialForm_bowl_one ((h.2.2.2 1 (by simp) _).2 ⟨(1 : ℂ), rfl⟩)

/-- Non-example: the flat disc with a critical centre is no overtwisted disc, not being
embedded. -/
theorem not_isDisc_pinched :
    ¬ IsOvertwisted.IsDisc (M := E3) (radialForm (fun s => 1 - 2 * s) fun s => 1 - s)
      RevolutionDisc.pinched :=
  fun h => RevolutionDisc.pinched_spec.2.2.1 (h.2.2.1 0 (by simp))

/-- Non-example: an immersed disc with double points, tangent to the planes along its boundary,
is no overtwisted disc. -/
theorem not_isDisc_curl :
    ¬ IsOvertwisted.IsDisc (M := E3) (radialForm (fun s => 1 - 2 * s) fun s => 1 - s)
      RevolutionDisc.curl := fun h => by
  have h0 := h.2.1 (by simp; norm_num) (by simp; norm_num) RevolutionDisc.curl_spec.2.2.1
  norm_num at h0

/-- Non-example: the flat unit disc about `(-6/5, 0, 0)` is tangent to the planes of the overtwisted
contact form at two points of its boundary only, so it is no overtwisted disc. -/
theorem not_isDisc_shifted :
    ¬ IsOvertwisted.IsDisc (M := EuclideanSpace ℝ (Fin 3))
      (radialForm (fun s => 1 - 2 * s) fun s => 1 - s) fun z => !₂[z.re - 6 / 5, z.im, 0] := by
  intro h
  have e : (fun z : ℂ => (!₂[z.re - 6 / 5, z.im, 0] : EuclideanSpace ℝ (Fin 3))) =
      fun z => flatDisc z - EuclideanSpace.single 0 (6 / 5) := by
    funext z
    ext i
    fin_cases i <;> simp [flatDisc_apply]
  rw [e] at h
  have h1 := (h.2.2.2 (-1) (by simp) (flatDisc Complex.I)).2 ⟨Complex.I, by
    rw [mfderiv_eq_fderiv, fderiv_sub_const, flatDisc.fderiv]; rfl⟩
  have h2 : (fun _ : Fin 1 => flatDisc Complex.I) = ![flatDisc Complex.I] := by
    funext i; fin_cases i; rfl
  rw [h2] at h1
  replace h1 := (form_apply _ _ _).symm.trans h1
  norm_num [radialCoeff, flatDisc_apply] at h1

/-- A form isotopic to another is itself contact. -/
theorem IsContactIsotopic.isContactForm {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsContactIsotopic o α α') : IsContactForm o α ∧ IsContactForm o α' := by
  obtain ⟨-, -, A, -, hA, h0, h1⟩ := h
  exact ⟨h0 ▸ hA 0, h1 ▸ hA 1⟩

/-- Three-space is not closed, so none of its contact structures is isotopic to one. -/
theorem not_isContactIsotopic_euclidean (α α' : E3 → E3 [⋀^Fin 1]→L[ℝ] ℝ) :
    ¬ IsContactIsotopic (Orientation.euclidean 3) α α' :=
  fun h => not_compactSpace_iff.2 inferInstance h.1

/-- Non-example: the form `dz + g (x dy - y dx)` with `g = 2 + (s - 1) |s - 1|` has `α ∧ dα`
positive on every positive frame, but is not smooth, so it is no contact form. -/
theorem not_isContactForm_roughForm :
    ¬ IsContactForm (Orientation.euclidean 3)
      (radialForm (fun _ => 1) fun s => 2 + (s - 1) * |s - 1|) :=
  fun h => not_isSmoothForm_roughForm h.1

section Laws

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- `α ∧ dα` on a positive frame, written out. -/
theorem frame_pos (h : IsContactForm o α) {x : M}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)}
    (hb : b.orientation = o.toFun x) :
    let e := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
    0 < α x ![e 0] * extDeriv (𝓡 3) α x ![e 1, e 2] - α x ![e 1] * extDeriv (𝓡 3) α x ![e 0, e 2] +
      α x ![e 2] * extDeriv (𝓡 3) α x ![e 0, e 1] := by
  intro e
  have h2 := h.2 x b hb
  rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
    funext i; fin_cases i <;> rfl, wedgeOne_apply_two] at h2
  simpa using h2

/-- On a positive frame whose first two vectors lie in the plane of a contact form, `dα` is not zero
on them, and positive exactly when the third is on the positive side: `dα` orients the planes as
the coorientation and `o` do. -/
theorem extDeriv_pos_iff (h : IsContactForm o α) {x : M}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)}
    (hb : b.orientation = o.toFun x)
    (h0 : α x ![b (finCongr finrank_euclideanSpace_fin.symm 0)] = 0)
    (h1 : α x ![b (finCongr finrank_euclideanSpace_fin.symm 1)] = 0) :
    (0 < extDeriv (𝓡 3) α x ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1)] ↔
      0 < α x ![b (finCongr finrank_euclideanSpace_fin.symm 2)]) ∧
    extDeriv (𝓡 3) α x ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1)] ≠ 0 := by
  have hp : _ < _ := frame_pos h hb
  rw [h0, h1, zero_mul, zero_mul, sub_zero, zero_add] at hp
  exact ⟨(pos_iff_pos_of_mul_pos hp).symm, right_ne_zero_of_mul hp.ne'⟩

/-- A tangent space has a positive basis. -/
theorem exists_positive_basis (o : Manifold.Orientation (𝓡 3) M) (x : M) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x := by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := o.toFun x
  exact ⟨oE.someBasis (Fintype.card_fin _), oE.someBasis_orientation _⟩

/-- A contact form vanishes at no point: its kernel is a field of planes. -/
theorem ne_zero (h : IsContactForm o α) (x : M) :
    ∃ v, α x ![v] ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  by_contra! h0
  have hp : _ < _ := frame_pos h hb
  simp [h0] at hp

/-- The differential of a contact form is nondegenerate on the planes. -/
theorem exists_extDeriv_ne_zero (h : IsContactForm o α) {x : M}
    {u : TangentSpace (𝓡 3) x} (hu : α x ![u] = 0) (hu0 : u ≠ 0) :
    ∃ v, α x ![v] = 0 ∧ extDeriv (𝓡 3) α x ![u, v] ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  by_contra! hker
  let W : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (extDeriv (𝓡 3) α) x
  let D : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) α x
  let a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := α x
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k =>
    b (finCongr finrank_euclideanSpace_fin.symm k)
  have hz : ∀ i j, W ![u, e i, e j] = 0 := fun i j => by
    refine (wedgeOne_apply_two _ α (extDeriv (𝓡 3) α) x u (e i) (e j)).trans ?_
    simp only [ContinuousLinearMap.mul_apply', hu, zero_mul, zero_sub]
    set A := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      (0 : Fin 1)).symm a
    have hA : ∀ v, A v = a ![v] := fun v => congrArg a (funext fun k => by fin_cases k; rfl)
    let Du := D.toAlternatingMap.toMultilinearMap.toLinearMap ![u, e i] 1
    have hD : ∀ v, Du v = D ![u, v] := fun v => congrArg D (funext fun k => by fin_cases k <;> rfl)
    have hk := hker (a ![e j] • e i - a ![e i] • e j) (by
      show a ![_] = 0
      rw [← hA, map_sub, map_smul, map_smul, hA, hA]
      simp [mul_comm])
    change D ![u, _] = 0 at hk
    rw [← hD, map_sub, map_smul, map_smul, hD, hD] at hk
    simp at hk
    show -(a ![e i] * D ![u, e j]) + a ![e j] * D ![u, e i] = 0
    linarith
  refine hu0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun k => ?_))
  obtain ⟨k, rfl⟩ : ∃ k', finCongr finrank_euclideanSpace_fin.symm k' = k :=
    ⟨_, Equiv.apply_symm_apply _ k⟩
  let L := W.toAlternatingMap.toMultilinearMap.toLinearMap
  have hpos : 0 < W ![e 0, e 1, e 2] := by
    refine lt_of_lt_of_eq (h.2 x b hb) (congrArg W (funext fun i => ?_))
    fin_cases i <;> rfl
  have key : ∀ i j : Fin 3, W ![e k, e i, e j] ≠ 0 →
      (∀ l, l ≠ k → W ![e l, e i, e j] = 0) →
      b.repr u (finCongr finrank_euclideanSpace_fin.symm k) = 0 := by
    intro i j hne hzero
    have hl : ∀ v, L ![u, e i, e j] 0 v = W ![v, e i, e j] := fun v =>
      congrArg W (funext fun k => by fin_cases k <;> rfl)
    let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b
    let uE : EuclideanSpace ℝ (Fin 3) := u
    show bE.repr uE (finCongr finrank_euclideanSpace_fin.symm k) = 0
    have hs := congrArg (L ![u, e i, e j] 0) (bE.sum_repr uE)
    rw [map_sum, hl uE, hz] at hs
    rw [Finset.sum_eq_single (finCongr finrank_euclideanSpace_fin.symm k)] at hs
    · rw [map_smul, hl, smul_eq_mul, mul_eq_zero] at hs
      exact hs.resolve_right hne
    · intro l _ hl'
      obtain ⟨l, rfl⟩ : ∃ l', finCongr finrank_euclideanSpace_fin.symm l' = l :=
        ⟨_, Equiv.apply_symm_apply _ l⟩
      rw [map_smul, hl]
      exact smul_eq_zero_of_right _ (hzero l fun hlk => hl' (by rw [hlk]))
    · simp
  have rep : ∀ l i j : Fin 3, (l = i ∨ l = j) → W ![e l, e i, e j] = 0 := fun l i j hl => by
    rcases hl with rfl | rfl
    · exact W.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    · exact W.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have h10 : W ![e 1, e 0, e 2] ≠ 0 := by
    have := W.toAlternatingMap.map_swap ![e 0, e 1, e 2] (show (0 : Fin 3) ≠ 1 by decide)
    rw [show ![e 0, e 1, e 2] ∘ Equiv.swap (0 : Fin 3) 1 = ![e 1, e 0, e 2] by
      funext i; fin_cases i <;> rfl] at this
    exact fun h0 => hpos.ne' (neg_eq_zero.1 (this.symm.trans h0))
  have h21 : W ![e 2, e 1, e 0] ≠ 0 := by
    have := W.toAlternatingMap.map_swap ![e 0, e 1, e 2] (show (0 : Fin 3) ≠ 2 by decide)
    rw [show ![e 0, e 1, e 2] ∘ Equiv.swap (0 : Fin 3) 2 = ![e 2, e 1, e 0] by
      funext i; fin_cases i <;> rfl] at this
    exact fun h0 => hpos.ne' (neg_eq_zero.1 (this.symm.trans h0))
  fin_cases k
  · exact key 1 2 hpos.ne' fun l hl => rep l _ _ (by fin_cases l <;> simp_all)
  · exact key 0 2 h10 fun l hl => rep l _ _ (by fin_cases l <;> simp_all)
  · exact key 1 0 h21 fun l hl => rep l _ _ (by fin_cases l <;> simp_all)

/-- A positive multiple of a contact form is one: `α ∧ dα` is multiplied by the square. -/
theorem isContactForm_fun_smul {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (h : IsContactForm o α) : IsContactForm o (fun x => f x • α x) := by
  refine ⟨h.1.fun_smul hf, fun x b hb => ?_⟩
  have hp : _ < _ := frame_pos h hb
  let e := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
  rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
    funext i; fin_cases i <;> rfl, wedgeOne_apply_two]
  rw [extDeriv_fun_smul hf h.1]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    wedgeOne_apply_one, ContinuousLinearMap.mul_apply', smul_eq_mul]
  refine lt_of_lt_of_eq (mul_pos (mul_pos (hpos x) (hpos x)) hp) ?_
  ring

/-- A contact form of a closed manifold is isotopic to itself. -/
theorem isContactIsotopic_self [CompactSpace M] [T2Space M] (h : IsContactForm o α) :
    IsContactIsotopic o α α :=
  ⟨inferInstance, inferInstance, fun _ => α,
    fun x₀ => (h.1 x₀).comp contDiffOn_snd fun _ hp => hp.2, fun _ => h, rfl, rfl⟩

/-- Isotopy of contact structures is symmetric. -/
theorem isContactIsotopic_symm {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsContactIsotopic o α α') : IsContactIsotopic o α' α := by
  obtain ⟨hc, ht, A, hA, hcont, h0, h1⟩ := h
  refine ⟨hc, ht, fun t => A (1 - t), fun x₀ => ?_, fun t => hcont _, by simpa using h1,
    by simpa using h0⟩
  exact (hA x₀).comp ((contDiffOn_const.sub contDiffOn_fst).prodMk contDiffOn_snd)
    (fun p hp => ⟨trivial, hp.2⟩)

/-- Isotopy of contact structures is transitive. -/
theorem isContactIsotopic_trans {α' α'' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsContactIsotopic o α α') (h' : IsContactIsotopic o α' α'') :
    IsContactIsotopic o α α'' := by
  obtain ⟨hc, ht, A, hA, hAc, hA0, hA1⟩ := h
  obtain ⟨-, -, B, hB, hBc, hB0, hB1⟩ := h'
  set φ := fun t => Real.smoothTransition (3 * t) with hφ
  set ψ := fun t => Real.smoothTransition (3 * t - 2) with hψ
  let C := fun t : ℝ => if t ≤ 1 / 2 then A (φ t) else B (ψ t)
  have hlt : ∀ t : ℝ, t < 2 / 3 → C t = A (φ t) := fun t h => by
    by_cases h' : t ≤ 1 / 2
    · simp only [C, if_pos h']
    · simp only [C, if_neg h', hφ, hψ]
      rw [Real.smoothTransition.zero_of_nonpos (show 3 * t - 2 ≤ 0 by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith), hB0, hA1]
  have hgt : ∀ t : ℝ, 1 / 3 < t → C t = B (ψ t) := fun t h => by
    by_cases h' : t ≤ 1 / 2
    · simp only [C, if_pos h', hφ, hψ]
      rw [Real.smoothTransition.zero_of_nonpos (show 3 * t - 2 ≤ 0 by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith), hB0, hA1]
    · simp only [C, if_neg h']
  refine ⟨hc, ht, C, fun x₀ => ?_, fun t => ?_, ?_, ?_⟩
  · have hT := isOpen_extChartAt_target (I := 𝓡 3) x₀
    have h1 : ∀ (P : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (γ : ℝ → ℝ),
        ContDiff ℝ ∞ γ →
        ContDiffOn ℝ ∞
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => formInChartB (𝓡 3) x₀ (P p.1) p.2)
          (univ ×ˢ (extChartAt (𝓡 3) x₀).target) →
        ContDiffOn ℝ ∞
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => formInChartB (𝓡 3) x₀ (P (γ p.1)) p.2)
          (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := fun P γ hγ hP =>
      hP.comp ((hγ.comp contDiff_fst).contDiffOn.prodMk contDiffOn_snd)
        fun p hp => ⟨trivial, hp.2⟩
    have hAC := h1 A φ
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)) (hA x₀)
    have hBC := h1 B ψ (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)) (hB x₀)
    intro p hp
    rcases lt_or_ge p.1 (1 / 2) with hp1 | hp1
    · exact (hAC p hp).congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        ((continuous_fst.continuousAt.eventually
          (eventually_lt_nhds (show p.1 < 2 / 3 by linarith))).mono
          fun q hq => by simp only [hlt _ hq]))
        (by simp only [hlt _ (show p.1 < 2 / 3 by linarith)])
    · exact (hBC p hp).congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        ((continuous_fst.continuousAt.eventually
          (eventually_gt_nhds (show 1 / 3 < p.1 by linarith))).mono
          fun q hq => by simp only [hgt _ hq]))
        (by simp only [hgt _ (show 1 / 3 < p.1 by linarith)])
  · dsimp only [C]
    split_ifs
    · exact hAc _
    · exact hBc _
  · rw [hlt 0 (by norm_num)]; simp [hφ, hA0]
  · rw [hgt 1 (by norm_num)]
    simp only [hψ]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), hB1]

/-- Two forms of one cooriented structure of a closed manifold are isotopic. -/
theorem isContactIsotopic_fun_smul [CompactSpace M] [T2Space M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (h : IsContactForm o α) :
    IsContactIsotopic o α (fun x => f x • α x) := by
  refine ⟨inferInstance, inferInstance,
    fun t x => (1 - Real.smoothTransition t + Real.smoothTransition t * f x) • α x,
    fun x₀ => ?_, fun t => ?_, by funext x; simp, by funext x; simp⟩
  · have hfs : ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡 3) x₀).symm) (extChartAt (𝓡 3) x₀).target :=
      contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    have hf2 : ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => f ((extChartAt (𝓡 3) x₀).symm p.2))
        (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := hfs.comp contDiffOn_snd (fun p hp => hp.2)
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.smoothTransition p.1)
        (univ ×ˢ (extChartAt (𝓡 3) x₀).target) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    refine ((((contDiffOn_const (c := (1 : ℝ))).sub hs).add (hs.mul hf2)).smul
      ((h.1 x₀).comp contDiffOn_snd fun p hp => hp.2)).congr fun p _ => ?_
    ext v
    rfl
  · refine isContactForm_fun_smul ((contMDiff_const.add (contMDiff_const.mul hf))) (fun x => ?_) h
    nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t, hpos x,
      mul_nonneg (Real.smoothTransition.nonneg t) (hpos x).le]

/-- **Gray's theorem.**  Two contact structures of a closed manifold are isotopic exactly when an
isotopy of the manifold carries one to the other. -/
theorem isContactIsotopic_iff_exists_isotopy [CompactSpace M] [T2Space M]
    {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsContactForm o α)
    (h' : IsContactForm o α') :
    IsContactIsotopic o α α' ↔ ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
        Manifold.pullback (𝓡 3) (𝓡 3) (ψ 1) α' = fun x => f x • α x := by
  refine ⟨exists_isotopy_pullback_eq_smul, fun ⟨ψ, hψ, f, hf, hpos, he⟩ => ?_⟩
  have hψ' := isContactIsotopic_pullback hψ h'
  rw [he] at hψ'
  exact isContactIsotopic_trans (isContactIsotopic_fun_smul hf hpos h) (isContactIsotopic_symm hψ')

/-- Isotopic structures are overtwisted together. -/
theorem isOvertwisted_iff_of_isotopic {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsContactIsotopic o α α') : IsOvertwisted α ↔ IsOvertwisted α' :=
  isOvertwisted_iff_of_isContactIsotopic h

/-- An overtwisted disc of a contact form is not tangent to the planes throughout. -/
theorem not_tangent_everywhere (h : IsContactForm o α) {F : ℂ → M}
    (hF : IsOvertwisted.IsDisc α F) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ a : ℂ,
      α (F z) (fun _ => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z a) = 0 := by
  intro hker
  have hW := IntegralDisc.wedge_eq_zero_of_tangent h.1 hF.1 (hF.2.2.1 0 (by simp))
    (Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) hker)
  obtain ⟨b, hb⟩ := exists_positive_basis o (F 0)
  have hpos := h.2 (F 0) b hb
  rw [hW] at hpos
  exact lt_irrefl _ hpos

omit [IsManifold (𝓡 3) ∞ M] in
/-- Being overtwisted depends on the field of planes alone: forms with the same kernels are
overtwisted together. -/
theorem isOvertwisted_congr {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : ∀ x v, α x (fun _ => v) = 0 ↔ β x (fun _ => v) = 0) :
    IsOvertwisted α ↔ IsOvertwisted β :=
  exists_congr fun F => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun z _ => forall_congr' fun v => iff_congr (h (F z) v) Iff.rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A nowhere vanishing multiple of a form is overtwisted when the form is. -/
theorem isOvertwisted_fun_smul {f : M → ℝ} (hf : ∀ x, f x ≠ 0) :
    IsOvertwisted (fun x => f x • α x) ↔ IsOvertwisted α :=
  isOvertwisted_congr fun x v => by simp [hf x]

end Laws

/-- The standard form is negative for the opposite orientation. -/
theorem not_isContactForm_neg :
    ¬ IsContactForm (-Orientation.euclidean 3) (radialForm (fun _ => 1) fun _ => 1) := by
  intro h
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 :=
    stdBasis.unitsSMul fun i => if i = finCongr finrank_euclideanSpace_fin.symm 2 then -1 else 1
  have hb : b.orientation = -(Orientation.euclidean 3).toFun 0 := by
    suffices e : b.orientation = -stdBasis.orientation from
      e.trans (congrArg Neg.neg (stdBasis_orientation 0))
    refine (Basis.orientation_ne_iff_eq_neg stdBasis b.orientation).1 fun e => ?_
    have hd := (Basis.orientation_eq_iff_det_pos stdBasis b).1 e.symm
    rw [Basis.det_unitsSMul_self] at hd
    simp [Finset.prod_ite_eq', apply_ite] at hd
    norm_num at hd
  have h2 := h.2 0 b hb
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, -EuclideanSpace.single 2 1] := by
    funext i; fin_cases i <;> simp [b, Basis.unitsSMul_apply] <;> simp [stdBasis]
  replace h2 := lt_of_lt_of_eq h2 (congrArg (DFunLike.coe _) hv)
  exact absurd (lt_of_lt_of_eq h2 ((wedge_radialForm (f := fun _ => (1 : ℝ))
    (g := fun _ => (1 : ℝ)) (0 : E3) _ _ _ (hasDerivAt_const _ _) (hasDerivAt_const _ _)).trans
      (by simp : _ = (-2 : ℝ)))) (by norm_num)

/-! ### The disc open book of the three-sphere -/

/-- Example: the standard form of the sphere is a positive contact form. -/
theorem isContactForm_sphereForm :
    IsContactForm (Manifold.sphereOrientation 3) sphereForm :=
  ⟨isSmoothForm_sphereForm, wedge_sphereForm_pos⟩

/-- Example: on the three-sphere the standard form is isotopic to its double, another form. -/
theorem isContactIsotopic_sphereForm_and_ne :
    IsContactIsotopic (Manifold.sphereOrientation 3) sphereForm (fun x => (2 : ℝ) • sphereForm x) ∧
      (fun x => (2 : ℝ) • sphereForm x) ≠ sphereForm := by
  refine ⟨isContactIsotopic_fun_smul (f := fun _ => 2) contMDiff_const (fun _ => two_pos)
    isContactForm_sphereForm, fun h => ?_⟩
  obtain ⟨x⟩ : Nonempty S3 := ⟨Knot.SphereTube.greatCircle 0 0⟩
  obtain ⟨v, hv⟩ := ne_zero isContactForm_sphereForm x
  have h' := congrArg (fun η => η x ![v]) h
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h'
  exact hv (by linarith)

/-- Example: an isotopy of contact structures moves the planes.  On the three-sphere the standard
structure is isotopic to one with other planes. -/
theorem exists_isContactIsotopic_ker_ne :
    ∃ α α' : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsContactIsotopic (Manifold.sphereOrientation 3) α α' ∧
        ∃ x v, α' x (fun _ => v) = 0 ∧ α x (fun _ => v) ≠ 0 :=
  FloerTheory.ContactIsotopy.exists_isContactIsotopic_ker_ne

/-- Non-example: on the three-sphere the zero form is isotopic to none. -/
theorem not_isContactIsotopic_zero
    (α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    ¬ IsContactIsotopic (Manifold.sphereOrientation 3) (fun _ => 0) α := fun h => by
  obtain ⟨v, hv⟩ := ne_zero (IsContactIsotopic.isContactForm h).1 (Knot.SphereTube.greatCircle 0 0)
  exact hv rfl

/-- Non-example: on the product of a circle and a two-sphere there is a positive contact form whose
negative is a positive contact form too and is not isotopic to it. -/
theorem exists_not_isContactIsotopic_neg :
    ∃ (o : Manifold.Orientation (𝓡 3) ScalingQuotient.Space)
      (α : (x : ScalingQuotient.Space) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      IsContactForm o α ∧ IsContactForm o (-α) ∧ ¬ IsContactIsotopic o α (-α) :=
  ⟨RingContact.orientation, RingContact.form, RingContact.isContactForm_form,
    RingContact.isContactForm_neg RingContact.isContactForm_form,
    RingContact.not_isContactIsotopic_neg⟩

/-- The algebra of a positive basis whose first two vectors are tangent to a page. -/
theorem area_pos {y a b c : Fin 4 → ℝ} (hn : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1)
    (hr : 0 < y 2 ^ 2 + y 3 ^ 2)
    (ha : y 0 * a 0 + y 1 * a 1 + y 2 * a 2 + y 3 * a 3 = 0)
    (hb : y 0 * b 0 + y 1 * b 1 + y 2 * b 2 + y 3 * b 3 = 0)
    (hat : y 2 * a 3 - y 3 * a 2 = 0) (hbt : y 2 * b 3 - y 3 * b 2 = 0)
    (hct : 0 < y 2 * c 3 - y 3 * c 2) (hdet : 0 <
      y 0 * (a 1 * (b 2 * c 3 - b 3 * c 2) - b 1 * (a 2 * c 3 - a 3 * c 2) +
          c 1 * (a 2 * b 3 - a 3 * b 2)) -
        a 0 * (y 1 * (b 2 * c 3 - b 3 * c 2) - b 1 * (y 2 * c 3 - y 3 * c 2) +
          c 1 * (y 2 * b 3 - y 3 * b 2)) +
        b 0 * (y 1 * (a 2 * c 3 - a 3 * c 2) - a 1 * (y 2 * c 3 - y 3 * c 2) +
          c 1 * (y 2 * a 3 - y 3 * a 2)) -
        c 0 * (y 1 * (a 2 * b 3 - a 3 * b 2) - a 1 * (y 2 * b 3 - y 3 * b 2) +
          b 1 * (y 2 * a 3 - y 3 * a 2))) :
    0 < a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2 := by
  obtain ⟨A, ha2, ha3⟩ : ∃ A, a 2 = A * y 2 ∧ a 3 = A * y 3 := by
    refine ⟨(y 2 * a 2 + y 3 * a 3) / (y 2 ^ 2 + y 3 ^ 2), ?_, ?_⟩ <;> field_simp
    · linear_combination -(y 3) * hat
    · linear_combination y 2 * hat
  obtain ⟨B, hb2, hb3⟩ : ∃ B, b 2 = B * y 2 ∧ b 3 = B * y 3 := by
    refine ⟨(y 2 * b 2 + y 3 * b 3) / (y 2 ^ 2 + y 3 ^ 2), ?_, ?_⟩ <;> field_simp
    · linear_combination -(y 3) * hbt
    · linear_combination y 2 * hbt
  rw [ha2, ha3, hb2, hb3] at hdet ⊢
  rw [ha2, ha3] at ha
  rw [hb2, hb3] at hb
  have hA : A * (y 2 ^ 2 + y 3 ^ 2) = -(y 0 * a 0 + y 1 * a 1) := by linear_combination ha
  have hB : B * (y 2 ^ 2 + y 3 ^ 2) = -(y 0 * b 0 + y 1 * b 1) := by linear_combination hb
  have hpos : 0 < (y 2 * c 3 - y 3 * c 2) * (a 0 * b 1 - a 1 * b 0) := by
    refine lt_of_lt_of_eq (mul_pos hr hdet) ?_
    linear_combination (y 2 * c 3 - y 3 * c 2) * (y 1 * b 0 - y 0 * b 1) * hA +
      (y 2 * c 3 - y 3 * c 2) * (y 0 * a 1 - y 1 * a 0) * hB +
      (y 2 * c 3 - y 3 * c 2) * (a 0 * b 1 - a 1 * b 0) * hn
  have := (pos_iff_pos_of_mul_pos hpos).1 hct
  linarith [show A * y 2 * (B * y 3) = A * y 3 * (B * y 2) by ring]

/-- Example: the great circle and the angle of the other coordinates, the open book with disc
pages, supports the standard contact structure of the three-sphere. -/
theorem isSupportingOpenBook_sphere :
    IsSupportingOpenBook (Manifold.sphereOrientation 3) sphereForm Knot.SphereTube.greatCircle
      pageAngle := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ⟨Nat.one_pos, ⟨fun x hx => ?_, exists_isFiberBundle_pageAngle, Knot.SphereTube.tube 0,
    OrientedSurgerySanity.tube_preservesOrientation_sphere 0, fun i t w hw => ?_⟩,
    sphereForm, isContactIsotopic_self isContactForm_sphereForm, fun i t => ?_,
    fun x hx b hb h01 h2 => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := pageAngle_spec hx
    refine ⟨h1, h2, fun h0 => ?_⟩
    have h := h3 (quatFrame x (EuclideanSpace.single 0 1))
    rw [show img x (quatFrame x (EuclideanSpace.single 0 1)) = _ from mvfderiv_coe_quatFrame x _,
      quatMul_apply_two, quatMul_apply_three,
      show (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) pageAngle x
        (quatFrame x (EuclideanSpace.single 0 1))) = (0 : ℂ) by rw [h0]; rfl, mul_zero,
      Complex.zero_im, eq_comm, div_eq_zero_iff] at h
    simp at h
    rcases h with h | h <;> nlinarith [sq_add_sq_pos hx]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    show pageAngle (Knot.SphereTube.tubeMap 0 (t, w)) = _
    unfold pageAngle
    rw [Knot.SphereTube.coe_tubeMap]
    have hρ := (Knot.SphereTube.rho_pos (t, w)).ne'
    have e : ∀ j, Knot.SphereTube.tubeFun 0 (t, w) j = (Knot.SphereTube.rho (t, w))⁻¹ *
        ![Real.cos t, Real.sin t, w.re, w.im] j := fun j => by
      fin_cases j <;> simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist]
    rw [e 2, e 3]
    have hsq : Real.sqrt
        (((Knot.SphereTube.rho (t, w))⁻¹ * ![Real.cos t, Real.sin t, w.re, w.im] 2) ^ 2 +
        ((Knot.SphereTube.rho (t, w))⁻¹ * ![Real.cos t, Real.sin t, w.re, w.im] 3) ^ 2) =
        (Knot.SphereTube.rho (t, w))⁻¹ * ‖w‖ := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity)
        (mul_nonneg (inv_nonneg.2 (Knot.SphereTube.rho_pos _).le) (norm_nonneg _)),
        mul_pow _ ‖w‖, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [hsq]
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp
  · exact sphereForm_greatCircle_pos i t
  · obtain ⟨-, hang⟩ := pageAngle_spec hx
    have hr := sq_add_sq_pos hx
    have hdet := frameDet_pos hb
    rw [frameDet, Manifold3.det_basisFun_fin_four] at hdet
    have h0 := h01 0 (by decide)
    have h1 := h01 1 (by decide)
    rw [hang] at h0 h1 h2
    rw [extDeriv_sphereForm]
    refine mul_pos two_pos (area_pos (y := fun j => (x : E4) j) (sum_sq_of_mem_sphere_fin_four x) hr
      (inner_img x _) (inner_img x _) ((div_eq_zero_iff.1 h0).resolve_right hr.ne')
      ((div_eq_zero_iff.1 h1).resolve_right hr.ne')
      ((div_pos_iff_of_pos_right hr).1 h2) hdet)

/-- Which structures an open book supports depends on their isotopy classes alone. -/
theorem isSupportingOpenBook_iff_of_isotopic {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {π : M → ℂ} (h : IsContactIsotopic o α α') :
    IsSupportingOpenBook o α L π ↔ IsSupportingOpenBook o α' L π :=
  and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_congr_left fun _ =>
    ⟨isContactIsotopic_trans (isContactIsotopic_symm h), isContactIsotopic_trans h⟩

/-- Example: the disc open book also supports a structure whose planes are tangent to the binding,
so that no form of it is positive there: the standard one after a quarter turn. -/
theorem exists_isSupportingOpenBook_tangent :
    ∃ α, IsSupportingOpenBook (Manifold.sphereOrientation 3) α Knot.SphereTube.greatCircle
        pageAngle ∧
      ∀ i t, α (Knot.SphereTube.greatCircle i t)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle i) t (1 : ℝ)) = 0 := by
  refine ⟨_, (isSupportingOpenBook_iff_of_isotopic
    FloerTheory.ContactIsotopy.isContactIsotopic_sphereForm_quarterTurn).1
      isSupportingOpenBook_sphere, fun i t => ?_⟩
  obtain ⟨hs, hd⟩ := greatCircle_apply i t
  rw [FloerTheory.ContactIsotopy.turnedForm_apply _ _ _ _ _ rfl, hd]
  simp [hs]

/-- Non-example: an open book with a binding supports no structure whose form vanishes on the
binding; in particular an open book supports only contact structures. -/
theorem isContactForm_of_isSupportingOpenBook {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {π : M → ℂ} (h : IsSupportingOpenBook o α L π) : IsContactForm o α := by
  obtain ⟨-, -, α', h', -⟩ := h
  exact (IsContactIsotopic.isContactForm h').1

/-- An open book supports structures of closed manifolds only. -/
theorem compactSpace_of_isSupportingOpenBook {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {π : M → ℂ} (h : IsSupportingOpenBook o α L π) : CompactSpace M ∧ T2Space M := by
  obtain ⟨-, -, α', h', -⟩ := h
  exact ⟨h'.1, h'.2.1⟩

/-- An open book that supports a structure has a binding, so the manifold is not empty. -/
theorem nonempty_of_isSupportingOpenBook {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {π : M → ℂ} (h : IsSupportingOpenBook o α L π) : Nonempty M :=
  ⟨L ⟨0, h.1⟩ 0⟩

/-- The binding of a supporting open book is the boundary of every page: each of its points is a
limit of points of the page with the angle `u`, for every `u`. -/
theorem mem_closure_page {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {π : M → ℂ} (h : IsSupportingOpenBook o α L π) (i : Fin n) (t : ℝ) (u : Circle) :
    L i t ∈ closure {x | x ∉ ⋃ j, range (L j) ∧ π x = u} := by
  obtain ⟨-, ⟨-, -, T, -, hT⟩, -⟩ := h
  have hc : Continuous fun s : ℝ => T i (t, s * (u : ℂ)) :=
    (T.contMDiff i).continuous.comp (by fun_prop)
  have h0 := hc.tendsto 0
  rw [Complex.ofReal_zero, zero_mul, T.core'] at h0
  refine mem_closure_of_tendsto (h0.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun s hs => ?_)
  have hu : (s : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt hs)) u.coe_ne_zero
  refine ⟨fun hx => ?_, (hT i t _ hu).trans ?_⟩
  · obtain ⟨j, r, hr⟩ := mem_iUnion.1 hx
    exact hu (T.injective (hr.symm.trans (T.core' j r).symm)).2.1
  · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs)]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (ne_of_gt hs))

/-- Non-example: no open book of the three-sphere supports the zero form. -/
theorem not_isSupportingOpenBook_zero {n : ℕ} (L : Knot.Link (𝓡 3) S3 n) (π : S3 → ℂ) :
    ¬ IsSupportingOpenBook (Manifold.sphereOrientation 3) (fun _ => 0) L π := by
  rintro ⟨-, -, α', h, -⟩
  exact not_isContactIsotopic_zero α' h

/-- Non-example: the standard form with the opposite sign is not adapted to the disc open book,
being negative on the binding. -/
theorem not_isAdapted_neg_sphereForm :
    ¬ IsSupportingOpenBook.IsAdapted (Manifold.sphereOrientation 3) Knot.SphereTube.greatCircle
      pageAngle (fun x => -sphereForm x) := fun h =>
  lt_asymm (sphereForm_greatCircle_pos 0 0) (neg_pos.1 (h.1 0 0))

/-- Non-example: with twice the differential of the first coordinate added, the standard form keeps
its differential, an area form on the pages; it is not adapted, being negative at a point of the
binding. -/
theorem not_isAdapted_sphereForm_add :
    ¬ IsSupportingOpenBook.IsAdapted (Manifold.sphereOrientation 3) Knot.SphereTube.greatCircle
      pageAngle (sphereForm + pullback (𝓡 3) 𝓘(ℝ, E4) Subtype.val fun _ => (2 : ℝ) • dy 0) := by
  intro h
  obtain ⟨hs, hd⟩ := greatCircle_apply 0 (Real.pi / 2)
  have h1 := h.1 0 (Real.pi / 2)
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, sphereForm_apply _ _ _ rfl, hd] at h1
  have h2 : pullback (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (fun _ => (2 : ℝ) • dy 0)
      (Knot.SphereTube.greatCircle 0 (Real.pi / 2)) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (Knot.SphereTube.greatCircle 0) (Real.pi / 2) (1 : ℝ)) = -2 := by
    refine (congrArg (fun v : E4 => 2 * v 0) hd).trans ?_
    simp
  rw [h2] at h1
  simp [hs] at h1

/-- Non-example: with the differential of the first coordinate added, the standard form keeps its
differential and is not negative along the binding; it vanishes at a point there, so it is not
adapted. -/
theorem not_isAdapted_sphereForm_add_dy :
    ¬ IsSupportingOpenBook.IsAdapted (Manifold.sphereOrientation 3) Knot.SphereTube.greatCircle
      pageAngle (sphereForm + pullback (𝓡 3) 𝓘(ℝ, E4) Subtype.val fun _ => dy 0) := by
  intro h
  obtain ⟨hs, hd⟩ := greatCircle_apply 0 (Real.pi / 2)
  have h1 := h.1 0 (Real.pi / 2)
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, sphereForm_apply _ _ _ rfl, hd] at h1
  have h2 : pullback (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (fun _ => dy 0)
      (Knot.SphereTube.greatCircle 0 (Real.pi / 2)) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (Knot.SphereTube.greatCircle 0) (Real.pi / 2) (1 : ℝ)) = -1 := by
    refine (congrArg (fun v : E4 => v 0) hd).trans ?_
    simp
  rw [h2] at h1
  simp [hs] at h1

/-- Non-example: `exp (i arctan z)` is a submersion of three-space to the circle with planes as
level sets; its image being an arc it is no fibration, so this is no open book. -/
theorem not_isOpenBook_arctanPages (L : Knot.Link (𝓡 3) E3 0) :
    ¬ IsSupportingOpenBook.IsOpenBook (Orientation.euclidean 3) L
      fun x => Complex.exp (Real.arctan (x 2) * Complex.I) := by
  rintro ⟨-, ⟨p, hp, hb⟩, -⟩
  obtain ⟨e, he⟩ := hb (Circle.exp Real.pi)
  have h0 : (⟨(0 : E3), by simp⟩ : ↥((⋃ i, range (L i))ᶜ)) ∈ p ⁻¹' {1} :=
    Subtype.ext ((hp _).trans (by simp))
  have hq : (Circle.exp Real.pi, ⟨_, h0⟩) ∈ e.target := e.mem_target.2 he
  have h := congrArg Complex.re ((hp _).symm.trans
    (congrArg Subtype.val (e.proj_symm_apply hq)))
  rw [Complex.exp_ofReal_mul_I_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi] at h
  exact absurd h (ne_of_gt ((neg_lt_zero.2 one_pos).trans (Real.cos_arctan_pos _)))

/-- The angle of the pages in terms of the last two coordinates. -/
theorem pageAngle_mul_norm (x : S3) :
    pageAngle x * ‖Knot.SphereTube.lastCoords (x : E4)‖ = Knot.SphereTube.lastCoords (x : E4) := by
  have hn : ‖Knot.SphereTube.lastCoords (x : E4)‖ = √((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    rfl
  rcases eq_or_ne (Knot.SphereTube.lastCoords (x : E4)) 0 with h | h
  · rw [h, norm_zero, Complex.ofReal_zero, mul_zero]
  have h' : √((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) ≠ 0 := hn ▸ norm_ne_zero_iff.2 h
  rw [hn]
  apply Complex.ext <;> simp [pageAngle, Knot.SphereTube.lastCoords_apply, h']

/-- Non-example: the great circle with the conjugate angle is no open book, since the tubes that fit
this angle reverse orientation: the binding would be the boundary of the pages with the opposite
direction. -/
theorem not_isOpenBook_conj_pageAngle :
    ¬ IsSupportingOpenBook.IsOpenBook (Manifold.sphereOrientation 3) Knot.SphereTube.greatCircle
      fun x => starRingEnd ℂ (pageAngle x) := by
  rintro ⟨-, -, T, hT, h⟩
  obtain ⟨-, h0, -, hD⟩ := Knot.SphereTube.disc_hasFDerivAt T
  set F : ℂ → ℂ := fun w => Knot.SphereTube.lastCoords (T 0 (0, w) : E4) with hF
  set L := Knot.SphereTube.lastCoords.comp
    ((fderiv ℝ (fun p => (T 0 p : E4)) (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) with hL
  have hdet := (Knot.Tube.preserves_sphereOrientation_iff T 0).1 (hT 0) (0, 0)
  rw [Knot.SphereTube.frameDet_zero] at hdet
  have hw : ∀ w : ℂ, F w * w = ((‖F w‖ * ‖w‖ : ℝ) : ℂ) := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have h1 := congrArg (starRingEnd ℂ) (h 0 0 w hw)
    rw [Complex.conj_conj] at h1
    have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    have h2 : F w * w = _ := congrArg (· * w) (pageAngle_mul_norm (T 0 (0, w))).symm
    rw [h2, h1, map_div₀, Complex.conj_ofReal]
    field_simp
    have h3 : starRingEnd ℂ w * w = (‖w‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    linear_combination (‖F w‖ : ℂ) * h3
  have hb : ∀ b : ℂ, (L b * b).im = 0 ∧ 0 ≤ (L b * b).re := fun b => by
    have hd : HasDerivAt (fun s : ℝ => F (s • b)) (L b) 0 := by
      have hs : HasDerivAt (fun s : ℝ => s • b) b 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
      exact (show HasFDerivAt F L ((0 : ℝ) • b) by rwa [zero_smul]).comp_hasDerivAt 0 hs
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mul_const b
    have he : ∀ t : ℝ, t⁻¹ • (F ((0 + t) • b) - F ((0 : ℝ) • b)) * b =
        ((t⁻¹ ^ 2 * (‖F (t • b)‖ * ‖t • b‖) : ℝ) : ℂ) := fun t => by
      rw [zero_add, zero_smul, show F 0 = 0 from h0, sub_zero, Complex.ofReal_mul, ← hw]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
      simp only [Complex.real_smul]
      push_cast
      field_simp
    simp only [he] at ht
    refine ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht) ?_,
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (.of_forall fun t => ?_)⟩
    · simp only [Function.comp_def, Complex.ofReal_im]
      exact tendsto_const_nhds
    · simp only [Function.comp_apply, Complex.ofReal_re]
      positivity
  have h1 := hb 1
  have h2 := hb Complex.I
  have e1 : L 1 = ⟨fderiv ℝ (fun p => (T 0 p : E4)) (0, 0) (0, 1) 2,
    fderiv ℝ (fun p => (T 0 p : E4)) (0, 0) (0, 1) 3⟩ := rfl
  have e2 : L Complex.I = ⟨fderiv ℝ (fun p => (T 0 p : E4)) (0, 0) (0, Complex.I) 2,
    fderiv ℝ (fun p => (T 0 p : E4)) (0, 0) (0, Complex.I) 3⟩ := rfl
  rw [e1] at h1
  rw [e2] at h2
  simp at h1 h2
  nlinarith [mul_nonneg h1.2 (neg_nonneg.2 h2.2)]

/-- Non-example: the great circle with the square of the angle, whose fibres are pairs of pages: on
a circle around the binding the angle itself would be a continuous square root. -/
theorem not_isOpenBook_sq_pageAngle :
    ¬ IsSupportingOpenBook.IsOpenBook (Manifold.sphereOrientation 3) Knot.SphereTube.greatCircle
      fun x => pageAngle x ^ 2 := by
  rintro ⟨-, -, T, -, h⟩
  let x : ℝ → S3 := fun s => T 0 (0, Complex.exp (s * Complex.I))
  have hx : ∀ s, pageAngle (x s) ^ 2 = Complex.exp (s * Complex.I) := fun s =>
    (h 0 0 _ (Complex.exp_ne_zero _)).trans (by
      rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one])
  have hL : ∀ s, x s ∉ ⋃ i, range (Knot.SphereTube.greatCircle i) := fun s hs => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hs
    have h0 := (greatCircle_apply i t).1
    refine Complex.exp_ne_zero _ ((hx s).symm.trans ?_)
    simp [← ht, pageAngle, h0]
  have hc : Continuous fun s => pageAngle (x s) := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (g := pageAngle) (f := x) (pageAngle_spec (hL s)).1.1.continuousAt
      ((T.contMDiff 0).continuous.comp (by fun_prop)).continuousAt
  let F : ℝ → ℝ := fun s => (pageAngle (x (s + Real.pi)) * starRingEnd ℂ (pageAngle (x s))).im
  have hF : Continuous F := Complex.continuous_im.comp
    ((hc.comp (continuous_id.add continuous_const)).mul (Complex.continuous_conj.comp hc))
  have hF1 : ∀ s, F s ≠ 0 := fun s hs => by
    have h2 : (pageAngle (x (s + Real.pi)) * starRingEnd ℂ (pageAngle (x s))) ^ 2 = -1 := by
      rw [mul_pow, ← map_pow, hx, hx]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_right_comm, Complex.mul_conj']
      simp
    have h3 := congrArg Complex.re h2
    simp only [F] at hs
    rw [sq, Complex.mul_re, hs, mul_zero, sub_zero] at h3
    exact (mul_self_nonneg _).not_gt (lt_of_eq_of_lt h3 (by simp))
  have hF2 : F (0 + Real.pi) = -F 0 := by
    have h0 : x (0 + Real.pi + Real.pi) = x 0 := by
      simp only [x]
      rw [zero_add, ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    simp only [F, h0, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  obtain ⟨s, hs⟩ : 0 ∈ range F := by
    rcases le_total (F 0) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge hF ⟨0, h0⟩ ⟨0 + Real.pi, by rw [hF2]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hF ⟨0 + Real.pi, by rw [hF2]; linarith⟩ ⟨0, h0⟩
  exact hF1 s hs

/-- Non-example: the spheres about the origin are the pages of an open book of punctured space
with empty binding; there are contact forms there, and by Stokes no smooth form is adapted to the
book. -/
theorem isOpenBook_sphericalPages_and_adapts_none :
    IsSupportingOpenBook.IsOpenBook ((Orientation.euclidean 3).restrictOpens
        SphericalPages.puncturedSpace) SphericalPages.noBinding SphericalPages.sphericalPages ∧
      IsContactForm ((Orientation.euclidean 3).restrictOpens SphericalPages.puncturedSpace)
        SphericalPages.puncturedForm ∧
      ∀ α, IsSmoothForm (𝓡 3) α → ¬ IsSupportingOpenBook.IsAdapted
        ((Orientation.euclidean 3).restrictOpens SphericalPages.puncturedSpace)
        SphericalPages.noBinding SphericalPages.sphericalPages α := by
  refine ⟨⟨fun x _ => ?_, SphericalPages.exists_isFiberBundle_sphericalPages,
    SphericalPages.noTube, fun i => i.elim0, fun i => i.elim0⟩,
    ⟨SphericalPages.isSmoothForm_puncturedForm, SphericalPages.wedge_puncturedForm_pos⟩, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := SphericalPages.sphericalPages_spec x
    refine ⟨h1, h2, fun h0 => ?_⟩
    have h := h3 (x : E3)
    rw [show (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) SphericalPages.sphericalPages x (x : E3)) = 0 by
      rw [h0]; rfl, mul_zero, Complex.zero_im, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · exact x.2 (inner_self_eq_zero.1 h)
    · exact x.2 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
  · rintro α hα ⟨-, hpage⟩
    obtain ⟨x, b, hb, h01, h2, hle⟩ := SphericalPages.exists_frame_extDeriv_nonpos hα
    obtain ⟨-, h⟩ := SphericalPages.sphericalPages_spec x
    refine not_lt.2 hle (hpage x (by simp) b hb (fun k hk => ?_) ?_)
    · rw [h, h01 k hk, zero_div]
    · rw [h]
      exact div_pos h2 (pow_pos (norm_pos_iff.2 x.2) 2)

/-- Non-example: the spheres about the origin with the angle `(log ‖x‖) ^ 3`, whose derivative
vanishes on the unit sphere. -/
theorem not_isOpenBook_cubedPages :
    ¬ IsSupportingOpenBook.IsOpenBook ((Orientation.euclidean 3).restrictOpens
      SphericalPages.puncturedSpace) SphericalPages.noBinding
        (SphericalPages.bentPages cubing) := by
  rintro ⟨h, -, -⟩
  let x : SphericalPages.puncturedSpace := ⟨EuclideanSpace.single 0 1, by
    simp [SphericalPages.puncturedSpace]⟩
  have hx : Real.log ‖(x : Space3)‖ = 0 := by simp [x]
  refine (h x (by simp)).2.2 (ContinuousLinearMap.ext fun v => ?_)
  refine (SphericalPages.mfderiv_bentPages (x := x) (hasDerivAt_pow 3 _) v).trans ?_
  rw [hx]
  simp
  rfl

/-- Non-example: the spheres about the origin with the angle `s + s |s|`, `s = log ‖x‖`, which has
a nonzero derivative everywhere and is not smooth. -/
theorem not_isOpenBook_roughPages :
    ¬ IsSupportingOpenBook.IsOpenBook ((Orientation.euclidean 3).restrictOpens
      SphericalPages.puncturedSpace) SphericalPages.noBinding
        (SphericalPages.bentPages BentSphere.bend) := by
  rintro ⟨h, -, -⟩
  let c : ℝ → SphericalPages.puncturedSpace := fun s => ⟨Real.exp s • EuclideanSpace.single 0 1, by
    simp [SphericalPages.puncturedSpace]⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := fun s =>
    (ContMDiffAt.subtypeVal_comp_iff SphericalPages.puncturedSpace c s).1
      (Real.contDiff_exp.smul contDiff_const).contMDiff.contMDiffAt
  have he : (fun s => SphericalPages.bentPages BentSphere.bend (c s)) =
      fun s : ℝ => Complex.exp (Complex.I * BentSphere.bend s) := by
    funext s
    simp [SphericalPages.bentPages, c, norm_smul]
  have hg : ContDiff ℝ 2 fun s : ℝ => Complex.exp (Complex.I * BentSphere.bend s) := by
    rw [← he]
    exact contDiff_iff_contDiffAt.2 fun s =>
      ((h (c s) (by simp)).1.comp s hc.contMDiffAt).contDiffAt.of_le ENat.LEInfty.out
  have hD : ∀ s, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * BentSphere.bend s))
      (Complex.exp (Complex.I * BentSphere.bend s) * (Complex.I * ((1 + 2 * |s| : ℝ) : ℂ))) s :=
    fun s => ((BentSphere.hasDerivAt_bend s).ofReal_comp.const_mul Complex.I).cexp
  rw [← one_add_one_eq_two, contDiff_succ_iff_deriv, funext fun s => (hD s).deriv] at hg
  refine BentSphere.not_contDiff_bend ?_
  rw [← one_add_one_eq_two, contDiff_succ_iff_deriv]
  refine ⟨fun s => (BentSphere.hasDerivAt_bend s).differentiableAt, by simp, ?_⟩
  have h1 : ContDiff ℝ 1 fun s : ℝ => Complex.exp (-(Complex.I * BentSphere.bend s)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp BentSphere.contDiff_bend)).neg
  refine Eq.subst (motive := ContDiff ℝ 1) (funext fun s => ?_)
    (Complex.imCLM.contDiff.comp (h1.mul hg.2.2))
  rw [(BentSphere.hasDerivAt_bend s).deriv]
  simp [← mul_assoc, ← Complex.exp_add]

end ContactSanity

end Manifold3
