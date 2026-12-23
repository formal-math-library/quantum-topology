/-
Charts of the open tetrahedra and of the open faces of a glued space.
-/
import Canon.Lemmas.NormalSurfaces.Orientation.AffineClass
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Charts of a gluing at its open cells

A tetrahedron is read from an order of its corners: the coordinates at the last three corners,
the first one receiving the rest.  A face with the order starting at the opposite corner is read
in the union of the two half open tetrahedra at it, the far one being reflected in the plane of
the face, which reverses the orientation.

## Main results

* `NormalSurfaces.det_cornerLinear`: a change of order has the sign of the permutation as its
  determinant.
* `NormalSurfaces.continuousOn_faceChart`, `NormalSurfaces.injOn_faceChart`: the charts.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Equiv Module
open scoped Topology

noncomputable section

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The space in which tetrahedra are read. -/
abbrev Coords : Type := Fin 3 → ℝ

/-- The barycentric coordinates, in the order `π`, of a point read as `u`. -/
def cornerCoords (π : Perm (Fin 4)) (u : Coords) (i : Fin 4) : ℝ :=
  (Fin.cons (1 - ∑ j, u j) u : Fin 4 → ℝ) (π⁻¹ i)

/-- The coordinate at the first corner. -/
theorem cornerCoords_zero (π : Perm (Fin 4)) (u : Coords) :
    cornerCoords π u (π 0) = 1 - ∑ j, u j := by
  simp [cornerCoords]

/-- The coordinates at the other corners. -/
theorem cornerCoords_succ (π : Perm (Fin 4)) (u : Coords) (j : Fin 3) :
    cornerCoords π u (π j.succ) = u j := by
  simp [cornerCoords]

/-- The coordinates add up to one. -/
theorem sum_cornerCoords (π : Perm (Fin 4)) (u : Coords) : ∑ i, cornerCoords π u i = 1 := by
  unfold cornerCoords
  rw [Equiv.sum_comp π⁻¹ (Fin.cons (1 - ∑ j, u j) u : Fin 4 → ℝ)]
  simp [Fin.sum_univ_succ]

/-- The coordinates depend continuously on the point. -/
theorem continuous_cornerCoords (π : Perm (Fin 4)) : Continuous (cornerCoords π) := by
  refine continuous_pi fun i => ?_
  obtain ⟨k, rfl⟩ := π.surjective i
  induction k using Fin.cases with
  | zero => simp only [cornerCoords_zero]; fun_prop
  | succ j => simp only [cornerCoords_succ]; fun_prop

/-- The closed simplex in the coordinates. -/
def cornerSimplex : Set Coords := {u | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ 1}

/-- The point of the tetrahedron read as `u`. -/
def cornerPointOf (π : Perm (Fin 4)) {u : Coords} (hu : u ∈ cornerSimplex) :
    stdSimplex ℝ (Fin 4) :=
  ⟨cornerCoords π u, fun i => by
    obtain ⟨k, rfl⟩ := π.surjective i
    induction k using Fin.cases with
    | zero => rw [cornerCoords_zero]; linarith [hu.2]
    | succ j => rw [cornerCoords_succ]; exact hu.1 j, sum_cornerCoords π u⟩

open scoped Classical in
/-- The tetrahedron `t` read in the order `π`, anything outside the simplex. -/
def cornerChart (t : τ) (π : Perm (Fin 4)) (u : Coords) : g.space :=
  Quot.mk g.Glued ⟨t, if hu : u ∈ cornerSimplex then cornerPointOf π hu
    else ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩

/-- The chart at a point of the simplex. -/
theorem cornerChart_eq (t : τ) (π : Perm (Fin 4)) {u : Coords} (hu : u ∈ cornerSimplex) :
    cornerChart g t π u = Quot.mk g.Glued ⟨t, cornerPointOf π hu⟩ := by
  rw [cornerChart, dif_pos hu]

/-- The chart is continuous on the simplex. -/
theorem continuousOn_cornerChart (t : τ) (π : Perm (Fin 4)) :
    ContinuousOn (cornerChart g t π) cornerSimplex := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : cornerSimplex.domRestrict (cornerChart g t π) =
      fun u : cornerSimplex => Quot.mk g.Glued ⟨t, cornerPointOf π u.2⟩ := by
    funext u; exact cornerChart_eq g t π u.2
  rw [h]
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (((continuous_cornerCoords π).comp continuous_subtype_val).subtype_mk _))

/-- The reading of a point of a tetrahedron in the order `π`. -/
def cornerRead (π : Perm (Fin 4)) (x : Fin 4 → ℝ) : Coords := fun j => x (π j.succ)

/-- A point is the point that is read from it. -/
theorem cornerCoords_cornerRead (π : Perm (Fin 4)) {x : Fin 4 → ℝ} (hx : ∑ i, x i = 1) :
    cornerCoords π (cornerRead π x) = x := by
  funext i
  obtain ⟨k, rfl⟩ := π.surjective i
  induction k using Fin.cases with
  | zero =>
    rw [cornerCoords_zero, ← hx, ← Equiv.sum_comp π x]
    simp [Fin.sum_univ_succ, cornerRead]
  | succ j => rw [cornerCoords_succ]; rfl

/-- Reading from a point of the coordinates gives it back. -/
theorem cornerRead_cornerCoords (π : Perm (Fin 4)) (u : Coords) :
    cornerRead π (cornerCoords π u) = u := funext fun j => cornerCoords_succ π u j

/-- The linear part of the change from the order `π` to the order `π'`, at `ρ = π⁻¹ π'`. -/
def cornerMatrix (ρ : Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if ρ i.succ = j.succ then 1 else if ρ i.succ = 0 then -1 else 0

/-- The determinant of a change of order is the sign of the permutation. -/
theorem det_cornerMatrix : ∀ ρ : Perm (Fin 4), (cornerMatrix ρ).det = Perm.sign ρ := by
  simp only [Matrix.det_fin_three, cornerMatrix, Matrix.of_apply]
  decide +kernel

/-- The change of order as a linear map. -/
def cornerLinear (ρ : Perm (Fin 4)) : Coords →ₗ[ℝ] Coords :=
  Matrix.toLin' ((cornerMatrix ρ).map (Int.cast : ℤ → ℝ))

/-- The determinant of the change of order. -/
theorem det_cornerLinear (ρ : Perm (Fin 4)) :
    LinearMap.det (cornerLinear ρ) = ((Perm.sign ρ : ℤ) : ℝ) := by
  rw [cornerLinear, LinearMap.det_toLin', ← det_cornerMatrix]
  exact (RingHom.map_det (Int.castRingHom ℝ) (cornerMatrix ρ)).symm

/-- The change of order is affine. -/
theorem cornerRead_cornerCoords_eq (π π' : Perm (Fin 4)) (u : Coords) :
    cornerRead π' (cornerCoords π u) =
      cornerLinear (π⁻¹ * π') u + cornerRead π' (cornerCoords π 0) := by
  funext i
  simp only [cornerRead, cornerCoords, cornerLinear, Matrix.toLin'_apply, Pi.add_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, cornerMatrix, Matrix.of_apply, Perm.mul_apply]
  rcases Fin.eq_zero_or_eq_succ (π⁻¹ (π' i.succ)) with h | ⟨k, h⟩
  · simp [h, Finset.sum_neg_distrib, (Fin.succ_ne_zero _).symm]
    ring
  · simp [h, Fin.succ_ne_zero, Fin.succ_inj]

section Faces

/-- The reflection in the plane of the face. -/
def faceFlip (u : Coords) : Coords := fun j => u j - 2 / 3 * (∑ i, u i - 1)

/-- The reflection changes the excess of the sum into its negative. -/
theorem sum_faceFlip (u : Coords) : ∑ j, faceFlip u j = 2 - ∑ j, u j := by
  simp [faceFlip, Fin.sum_univ_three]
  ring

/-- The reflection is an involution. -/
theorem faceFlip_faceFlip (u : Coords) : faceFlip (faceFlip u) = u := by
  funext j
  have h := sum_faceFlip u
  simp only [faceFlip] at h ⊢
  rw [h]; ring

/-- The reflection is continuous. -/
theorem continuous_faceFlip : Continuous faceFlip := by
  unfold faceFlip; fun_prop

/-- The linear part of the reflection. -/
def faceFlipLinear : Coords →ₗ[ℝ] Coords :=
  Matrix.toLin' (Matrix.of fun i j : Fin 3 => if i = j then (1 / 3 : ℝ) else -(2 / 3))

/-- The reflection is affine. -/
theorem faceFlip_eq (u : Coords) : faceFlip u = faceFlipLinear u + faceFlip 0 := by
  funext i
  fin_cases i <;>
    simp [faceFlip, faceFlipLinear, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- The reflection reverses orientations. -/
theorem det_faceFlipLinear : LinearMap.det faceFlipLinear = -1 := by
  rw [faceFlipLinear, LinearMap.det_toLin', Matrix.det_fin_three]
  simp [Fin.ext_iff]
  norm_num

/-- The points of the two tetrahedra at a face which are nearer to it than to their other faces. -/
def bipyramid : Set Coords :=
  {u | ∀ j, 1 - ∑ i, u i < u j ∧ 5 / 3 * (∑ i, u i - 1) < u j}

/-- The domain is open. -/
theorem isOpen_bipyramid : IsOpen bipyramid := by
  simp only [bipyramid, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt (f := fun u : Coords => 1 - ∑ i, u i) (g := fun u => u j) (by fun_prop)
      (by fun_prop)).inter (isOpen_lt (f := fun u : Coords => 5 / 3 * (∑ i, u i - 1))
        (g := fun u => u j) (by fun_prop) (by fun_prop))

/-- The domain is convex. -/
theorem convex_bipyramid : Convex ℝ bipyramid := by
  intro u hu v hv a b ha hb hab j
  have key : ∀ p q r s : ℝ, p < q → r < s → a * p + b * r < a * q + b * s := fun p q r s h h' => by
    rcases ha.lt_or_eq with h0 | h0
    · nlinarith
    · subst h0
      obtain rfl : b = 1 := by linarith
      simpa using h'
  have h1 := key _ _ _ _ (hu j).1 (hv j).1
  have h2 := key _ _ _ _ (hu j).2 (hv j).2
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  constructor <;> nlinarith

/-- Inside the domain every coordinate is positive. -/
theorem pos_of_mem_bipyramid {u : Coords} (hu : u ∈ bipyramid) (j : Fin 3) : 0 < u j := by
  rcases le_or_gt (∑ i, u i) 1 with h | h
  · linarith [(hu j).1]
  · linarith [(hu j).2]

/-- The near half lies in the simplex. -/
theorem mem_cornerSimplex_of_le {u : Coords} (hu : u ∈ bipyramid) (h : ∑ j, u j ≤ 1) :
    u ∈ cornerSimplex := ⟨fun j => (pos_of_mem_bipyramid hu j).le, h⟩

/-- The reflected far half lies in the simplex. -/
theorem faceFlip_mem_cornerSimplex {u : Coords} (hu : u ∈ bipyramid) (h : 1 ≤ ∑ j, u j) :
    faceFlip u ∈ cornerSimplex :=
  ⟨fun j => by have := (hu j).2; simp only [faceFlip]; linarith,
    by rw [sum_faceFlip]; linarith⟩

/-- The face `(t, π 0)` with the two half open tetrahedra at it. -/
def faceChart (t : τ) (π : Perm (Fin 4)) (u : Coords) : g.space :=
  if ∑ j, u j ≤ 1 then cornerChart g t π u
  else cornerChart g (g.partner (t, π 0)).1 (g.vertexMap (t, π 0) * π) (faceFlip u)

/-- On the face the two readings agree. -/
theorem cornerChart_partner (t : τ) (π : Perm (Fin 4)) {u : Coords} (hu : u ∈ cornerSimplex)
    (h : ∑ j, u j = 1) :
    cornerChart g t π u =
      cornerChart g (g.partner (t, π 0)).1 (g.vertexMap (t, π 0) * π) u := by
  rw [cornerChart_eq g t π hu, cornerChart_eq g _ _ hu]
  refine Quot.sound ⟨π 0, ?_, rfl, fun c => ?_⟩
  · show cornerCoords π u (π 0) = 0
    rw [cornerCoords_zero, h, sub_self]
  · show cornerCoords _ u _ = cornerCoords π u c
    simp [cornerCoords, mul_inv_rev]

/-- On the plane of the face the reflection is the identity. -/
theorem faceFlip_of_sum_eq {u : Coords} (h : ∑ j, u j = 1) : faceFlip u = u := by
  funext j; simp [faceFlip, h]

/-- The chart at a face is continuous. -/
theorem continuousOn_faceChart (t : τ) (π : Perm (Fin 4)) :
    ContinuousOn (faceChart g t π) bipyramid := by
  have hs : Continuous fun u : Coords => ∑ j, u j := by fun_prop
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro u ⟨hu, hf⟩
    have h : ∑ j, u j = 1 := (frontier_le_subset_eq hs continuous_const hf : _)
    rw [faceFlip_of_sum_eq h]
    exact cornerChart_partner g t π (mem_cornerSimplex_of_le hu h.le) h
  · refine (continuousOn_cornerChart g t π).mono fun u ⟨hu, hc⟩ => ?_
    rw [(isClosed_le hs continuous_const).closure_eq] at hc
    exact mem_cornerSimplex_of_le hu hc
  · refine (continuousOn_cornerChart g _ _).comp continuous_faceFlip.continuousOn
      fun u ⟨hu, hc⟩ => faceFlip_mem_cornerSimplex hu ?_
    have hcl : closure {u : Coords | ¬∑ j, u j ≤ 1} ⊆ {u | 1 ≤ ∑ j, u j} :=
      closure_minimal (fun v hv => (not_le.1 hv).le) (isClosed_le continuous_const hs)
    exact hcl hc

/-- A point of the domain lies over a point of one of the two tetrahedra with no other coordinate
zero. -/
theorem exists_rep_faceChart (t : τ) (π : Perm (Fin 4)) {u : Coords} (hu : u ∈ bipyramid) :
    ∃ x : stdSimplex ℝ (Fin 4),
      (∑ j, u j ≤ 1 ∧ faceChart g t π u = Quot.mk g.Glued ⟨t, x⟩ ∧
        (x : Fin 4 → ℝ) = cornerCoords π u ∧ ∀ c, (x : Fin 4 → ℝ) c = 0 → c = π 0) ∨
      (1 < ∑ j, u j ∧ faceChart g t π u = Quot.mk g.Glued ⟨(g.partner (t, π 0)).1, x⟩ ∧
        (x : Fin 4 → ℝ) = cornerCoords (g.vertexMap (t, π 0) * π) (faceFlip u) ∧
        ∀ c, (x : Fin 4 → ℝ) c ≠ 0) := by
  rcases le_or_gt (∑ j, u j) 1 with h | h
  · refine ⟨cornerPointOf π (mem_cornerSimplex_of_le hu h), Or.inl ⟨h, ?_, rfl, fun c hc => ?_⟩⟩
    · rw [faceChart, if_pos h, cornerChart_eq]
    · obtain ⟨k, rfl⟩ := π.surjective c
      induction k using Fin.cases with
      | zero => rfl
      | succ j =>
        have : u j = 0 := (cornerCoords_succ π u j).symm.trans hc
        linarith [pos_of_mem_bipyramid hu j]
  · refine ⟨cornerPointOf _ (faceFlip_mem_cornerSimplex hu h.le),
      Or.inr ⟨h, ?_, rfl, fun c => ?_⟩⟩
    · rw [faceChart, if_neg h.not_ge, cornerChart_eq]
    · obtain ⟨k, rfl⟩ := (g.vertexMap (t, π 0) * π).surjective c
      show cornerCoords _ (faceFlip u) _ ≠ 0
      induction k using Fin.cases with
      | zero => rw [cornerCoords_zero, sum_faceFlip]; linarith
      | succ j =>
        rw [cornerCoords_succ]
        have := (hu j).2
        simp only [faceFlip]
        linarith

/-- A point of the near half and one of the far half have different images: in one tetrahedron
they would be nearest to two different faces. -/
theorem ne_of_near_far {t : τ} {π : Perm (Fin 4)} {u v : Coords} (hu : u ∈ bipyramid)
    (hv : v ∈ bipyramid)
    {x y : stdSimplex ℝ (Fin 4)} (hx : (x : Fin 4 → ℝ) = cornerCoords π u)
    (hy : (y : Fin 4 → ℝ) = cornerCoords (g.vertexMap (t, π 0) * π) (faceFlip v))
    (hy0 : ∀ c, (y : Fin 4 → ℝ) c ≠ 0) :
    Quot.mk g.Glued ⟨t, x⟩ ≠ Quot.mk g.Glued ⟨(g.partner (t, π 0)).1, y⟩ := by
  intro he
  obtain ⟨ht, hh⟩ := Sigma.mk.inj_iff.1 (TetrahedralGluing.eq_of_mk_eq_of_interior hy0 he.symm)
  have hxy : y = x := eq_of_heq hh
  set ρ := g.vertexMap (t, π 0) * π
  have hne : ρ 0 ≠ π 0 := fun e =>
    g.partner_ne (t, π 0) (Prod.ext ht ((g.vertexMap_self (t, π 0)).symm.trans e))
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2
      (fun e : π⁻¹ (ρ 0) = 0 => hne (by simpa using congrArg π e))
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2
      (fun e : ρ⁻¹ (π 0) = 0 => hne (by simpa using (congrArg ρ e).symm))
  have h1 : (x : Fin 4 → ℝ) (π 0) < (x : Fin 4 → ℝ) (ρ 0) := by
    rw [hx, cornerCoords_zero, show ρ 0 = π j.succ by rw [hj]; simp, cornerCoords_succ]
    exact (hu j).1
  have h2 : (x : Fin 4 → ℝ) (ρ 0) < (x : Fin 4 → ℝ) (π 0) := by
    rw [← hxy, hy, cornerCoords_zero, show π 0 = ρ k.succ by rw [hk]; simp, cornerCoords_succ,
      sum_faceFlip]
    have := (hv k).2
    simp only [faceFlip]
    linarith
  exact lt_asymm h1 h2

/-- The chart at a face is injective. -/
theorem injOn_faceChart (t : τ) (π : Perm (Fin 4)) : InjOn (faceChart g t π) bipyramid := by
  intro u hu v hv he
  obtain ⟨x, hx⟩ := exists_rep_faceChart g t π hu
  obtain ⟨y, hy⟩ := exists_rep_faceChart g t π hv
  rcases hx with ⟨hsu, hgu, hxu, hx0⟩ | ⟨hsu, hgu, hxu, hx0⟩ <;>
    rcases hy with ⟨hsv, hgv, hyv, hy0⟩ | ⟨hsv, hgv, hyv, hy0⟩ <;>
      rw [hgu, hgv] at he
  · have hxy : x = y := by
      by_cases hx1 : ∀ c, (x : Fin 4 → ℝ) c ≠ 0
      · exact eq_of_heq (Sigma.mk.inj_iff.1 (TetrahedralGluing.eq_of_mk_eq_of_interior hx1 he)).2
      by_cases hy1 : ∀ c, (y : Fin 4 → ℝ) c ≠ 0
      · exact (eq_of_heq
          (Sigma.mk.inj_iff.1 (TetrahedralGluing.eq_of_mk_eq_of_interior hy1 he.symm)).2).symm
      push Not at hx1 hy1
      obtain ⟨c, hc⟩ := hx1
      obtain ⟨d, hd⟩ := hy1
      exact TetrahedralGluing.eq_of_mk_eq_of_face
        (fun e => ⟨hx0 e, fun h => h ▸ hx0 c hc ▸ hc⟩) (hy0 d hd ▸ hd) he
    rw [← cornerRead_cornerCoords π u, ← hxu, hxy, hyv, cornerRead_cornerCoords]
  · exact absurd he (ne_of_near_far g hu hv hxu hyv hy0)
  · exact absurd he.symm (ne_of_near_far g hv hu hyv hxu hx0)
  · have hxy := TetrahedralGluing.eq_of_mk_eq_of_interior hx0 he
    have : x = y := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
    rw [← faceFlip_faceFlip u, ← cornerRead_cornerCoords (g.vertexMap (t, π 0) * π) (faceFlip u),
      ← hxu, this, hyv, cornerRead_cornerCoords, faceFlip_faceFlip]

end Faces

end NormalSurfaces
