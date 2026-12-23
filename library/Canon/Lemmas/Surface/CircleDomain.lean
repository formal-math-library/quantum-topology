/-
Domains of the plane bounded by finitely many circles, as smooth oriented surfaces with boundary.
-/
import Canon.Lemmas.Manifold.HalfPlaneAtlas
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Domains of the plane bounded by circles

A circle domain is cut out of the plane by finitely many inequalities, each saying that a point
is inside, or outside, a circle, such that each circle lies strictly on the good side of all the
others.  It is a smooth surface with boundary, flattened near a point of a circle by a Möbius
map, and the inclusion in the plane pulls the usual orientation back to it.

## Main results

* `Surface.CircleDomain.chartedSpace`, `Surface.CircleDomain.isManifold`: the surface.
* `Surface.CircleDomain.boundary_eq`: the boundary consists of the circles.
* `Surface.CircleDomain.connectedComponentIn_boundary`: each circle is a boundary component.
* `Surface.CircleDomain.orientation`, `Surface.CircleDomain.orientation_toFun`.
* `Surface.CircleDomain.interior_chart`: near an interior point the preferred chart is a
  translation.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Surface

/-- A system of circles in the plane, each with a preferred side, the sign `1` meaning the
inside; each circle lies strictly on the preferred side of every other one. -/
structure CircleDomain (n : ℕ) where
  /-- The centres. -/
  centre : Fin n → ℂ
  /-- The radii. -/
  radius : Fin n → ℝ
  /-- The preferred sides. -/
  side : Fin n → ℝ
  /-- The radii are positive. -/
  radius_pos : ∀ k, 0 < radius k
  /-- The sides are signs. -/
  side_eq : ∀ k, side k = 1 ∨ side k = -1
  /-- Each circle is on the preferred side of the others. -/
  separated : ∀ k j, k ≠ j → ∀ z, ‖z - centre k‖ = radius k →
    0 < side j * (radius j ^ 2 - ‖z - centre j‖ ^ 2)

namespace CircleDomain

variable {n : ℕ} (P : CircleDomain n)

/-- The function that is positive on the preferred side of the circle `k` and zero on it. -/
def defining (k : Fin n) (z : ℂ) : ℝ :=
  P.side k * (P.radius k ^ 2 - ‖z - P.centre k‖ ^ 2)

/-- The domain. -/
def carrier : Set ℂ :=
  {z | ∀ k, 0 ≤ P.defining k z}

/-- The interior of the domain. -/
def inner : Set ℂ :=
  {z | ∀ k, 0 < P.defining k z}

theorem continuous_defining (k : Fin n) : Continuous (P.defining k) := by
  unfold defining; fun_prop

theorem isOpen_inner : IsOpen P.inner := by
  simp only [inner, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (P.continuous_defining k)

theorem isClosed_carrier : IsClosed P.carrier := by
  simp only [carrier, ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le continuous_const (P.continuous_defining k)

theorem inner_subset_carrier : P.inner ⊆ P.carrier := fun _ hz k => (hz k).le

theorem defining_eq_zero_iff {k : Fin n} {z : ℂ} :
    P.defining k z = 0 ↔ ‖z - P.centre k‖ = P.radius k := by
  have hs : P.side k ≠ 0 := by rcases P.side_eq k with h | h <;> simp [h]
  rw [defining, mul_eq_zero, or_iff_right hs, sub_eq_zero,
    sq_eq_sq₀ (P.radius_pos k).le (norm_nonneg _)]
  exact eq_comm

theorem defining_pos_of_ne {k j : Fin n} (hkj : k ≠ j) {z : ℂ}
    (hz : ‖z - P.centre k‖ = P.radius k) : 0 < P.defining j z :=
  P.separated k j hkj z hz

theorem sphere_subset_carrier (k : Fin n) : sphere (P.centre k) (P.radius k) ⊆ P.carrier := by
  intro z hz j
  rw [mem_sphere, dist_eq_norm] at hz
  by_cases hjk : k = j
  · subst hjk; exact ((P.defining_eq_zero_iff).2 hz).ge
  · exact (P.defining_pos_of_ne hjk hz).le

theorem mem_sdiff_inner {z : ℂ} :
    z ∈ P.carrier \ P.inner ↔ ∃ k, z ∈ sphere (P.centre k) (P.radius k) := by
  constructor
  · rintro ⟨h, h'⟩
    simp only [inner, mem_ofPred_eq, not_forall, not_lt] at h'
    obtain ⟨k, hk⟩ := h'
    exact ⟨k, by rw [mem_sphere, dist_eq_norm]; exact P.defining_eq_zero_iff.1 (hk.antisymm (h k))⟩
  · rintro ⟨k, hk⟩
    refine ⟨P.sphere_subset_carrier k hk, fun h => ?_⟩
    rw [mem_sphere, dist_eq_norm] at hk
    exact (h k).ne' (P.defining_eq_zero_iff.2 hk)

/-- The identification of `ℂ` with the plane of the charts. -/
def planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

theorem planeEquiv_zero (z : ℂ) : planeEquiv z 0 = z.re := by
  simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The Möbius map which sends the circle `|v| = |q|` to the imaginary axis, `q` to `0` and `0`
to `s`. -/
def mobius (q : ℂ) (s : ℝ) (v : ℂ) : ℂ :=
  s * ((q - v) / (q + v))

theorem re_mobius {q v : ℂ} (s : ℝ) :
    (mobius q s v).re = s * (‖q‖ ^ 2 - ‖v‖ ^ 2) / Complex.normSq (q + v) := by
  simp only [mobius, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The flattening near a point `a + q` of the circle about `a` through it, with side `s`. -/
def flattening (a q : ℂ) (hq : q ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    OpenPartialHomeomorph ℂ ℂ where
  toFun z := mobius q s (z - a)
  invFun w := a + q * (1 - s * w) / (1 + s * w)
  source := {z | q + (z - a) ≠ 0}
  target := {w | (1 : ℂ) + s * w ≠ 0}
  map_source' z hz := by
    have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> simp [h]
    simp only [mem_ofPred_eq, mobius] at hz ⊢
    rw [← mul_assoc, hss, one_mul]
    intro h
    field_simp at h
    apply hq
    linear_combination h / 2
  map_target' w hw := by
    simp only [mem_ofPred_eq] at hw ⊢
    intro h
    field_simp at h
    apply hq
    linear_combination h / 2
  left_inv' z hz := by
    have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> simp [h]
    simp only [mem_ofPred_eq] at hz
    simp only [mobius, ← mul_assoc, hss, one_mul]
    have e1 : 1 + (q - (z - a)) / (q + (z - a)) = 2 * q / (q + (z - a)) := by
      rw [one_add_div hz]; ring
    have e2 : 1 - (q - (z - a)) / (q + (z - a)) = 2 * (z - a) / (q + (z - a)) := by
      rw [one_sub_div hz]; ring
    rw [mul_div_assoc, e1, e2, div_div_div_cancel_right₀ hz]
    field_simp
    ring
  right_inv' w hw := by
    have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> simp [h]
    simp only [mem_ofPred_eq] at hw
    simp only [mobius, add_sub_cancel_left]
    field_simp
    linear_combination (2 * w : ℂ) * hss
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun := by
    unfold mobius
    fun_prop (disch := exact fun x hx => hx)
  continuousOn_invFun := by
    fun_prop (disch := exact fun x hx => hx)

/-- The flattening maps are smooth. -/
theorem contDiffOn_flattening (a q : ℂ) (hq : q ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ContDiffOn ℝ ∞ (flattening a q hq s hs) (flattening a q hq s hs).source := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  change ContDiffAt ℝ ∞ (fun z => mobius q s (z - a)) z
  unfold mobius
  exact contDiffAt_const.mul ((contDiffAt_const.sub (contDiffAt_id.sub contDiffAt_const)).mul
    ((contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)).inv hz))

/-- The inverses of the flattening maps are smooth. -/
theorem contDiffOn_flattening_symm (a q : ℂ) (hq : q ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ContDiffOn ℝ ∞ (flattening a q hq s hs).symm (flattening a q hq s hs).target := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  change ContDiffAt ℝ ∞ (fun w : ℂ => a + q * (1 - s * w) / (1 + s * w)) w
  exact contDiffAt_const.add ((contDiffAt_const.mul
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).mul
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).inv hw))

/-- The flattening chart at a point of the circle `k`. -/
def boundaryChart (x : P.carrier) (k : Fin n) (hk : ‖(x : ℂ) - P.centre k‖ = P.radius k) :
    Manifold.HalfPlaneChart (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) P.carrier x :=
  have hq : (x : ℂ) - P.centre k ≠ 0 :=
    norm_ne_zero_iff.1 (hk.trans_ne (P.radius_pos k).ne')
  let U : Set ℂ := {z | ∀ j, j ≠ k → 0 < P.defining j z}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (P.continuous_defining j)
  let Φ := ((flattening (P.centre k) ((x : ℂ) - P.centre k) hq (P.side k)
    (P.side_eq k)).restrOpen U hU).transHomeomorph planeEquiv.toHomeomorph
  { toFlat := Φ
    mem_source := ⟨by
      simpa [flattening, ← two_mul] using hq, fun j hj => P.defining_pos_of_ne hj.symm hk⟩
    contDiffOn := planeEquiv.contDiff.comp_contDiffOn
      ((contDiffOn_flattening _ _ hq _ (P.side_eq k)).mono inter_subset_left)
    contDiffOn_symm := ((contDiffOn_flattening_symm _ _ hq _ (P.side_eq k)).comp
      planeEquiv.symm.contDiff.contDiffOn fun y hy => hy.1)
    proj_incl := fun _ => rfl
    image_eq := by
      have key : ∀ z ∈ Φ.source, (z ∈ P.carrier ↔ 0 ≤ Φ z 0) := by
        intro z hz
        have hne : (x : ℂ) - P.centre k + (z - P.centre k) ≠ 0 := hz.1
        have h0 : Φ z 0 =
            (mobius ((x : ℂ) - P.centre k) (P.side k) (z - P.centre k)).re := planeEquiv_zero _
        have hpos := Complex.normSq_pos.2 hne
        rw [h0, re_mobius, hk, le_div_iff₀ hpos, zero_mul]
        refine ⟨fun h => h k, fun h j => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact h
        · exact (hz.2 j hjk).le
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
        exact ⟨Φ.map_source hz, rfl, (key z hz).1 hzc⟩
      · rintro ⟨hy, -, hy0⟩
        refine ⟨Φ.symm y, ⟨Φ.map_target hy, (key _ (Φ.map_target hy)).2 ?_⟩, Φ.right_inv hy⟩
        rw [Φ.right_inv hy]
        exact hy0 }

/-- The flattening chart at an interior point: a translation. -/
def innerChart (x : P.carrier) (hx : (x : ℂ) ∈ P.inner) :
    Manifold.HalfPlaneChart (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) P.carrier x :=
  let U : Set ℂ := P.inner ∩ ball (x : ℂ) 1
  let Φ := ((Homeomorph.addRight (1 - (x : ℂ))).toOpenPartialHomeomorph.restrOpen U
    (P.isOpen_inner.inter isOpen_ball)).transHomeomorph planeEquiv.toHomeomorph
  { toFlat := Φ
    mem_source := ⟨trivial, hx, mem_ball_self one_pos⟩
    contDiffOn := planeEquiv.contDiff.comp_contDiffOn
      (contDiff_id.add contDiff_const).contDiffOn
    contDiffOn_symm := ((contDiff_id.add contDiff_const).comp
      planeEquiv.symm.contDiff).contDiffOn
    proj_incl := fun _ => rfl
    image_eq := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, -⟩, rfl⟩
        refine ⟨Φ.map_source hz, rfl, ?_⟩
        have h0 : Φ z 0 = (z + (1 - (x : ℂ))).re := planeEquiv_zero _
        have h1 : |(z - x : ℂ).re| < 1 :=
          (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz.2.2)
        change 0 ≤ Φ z 0
        rw [h0, Complex.add_re, Complex.sub_re, Complex.one_re]
        rw [Complex.sub_re, abs_lt] at h1
        linarith
      · rintro ⟨hy, -, -⟩
        exact ⟨Φ.symm y, ⟨Φ.map_target hy, P.inner_subset_carrier (Φ.map_target hy).2.1⟩,
          Φ.right_inv hy⟩ }

open Classical in
/-- A flattening chart at each point. -/
def charts (x : P.carrier) :
    Manifold.HalfPlaneChart (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) P.carrier x :=
  if hx : (x : ℂ) ∈ P.inner then P.innerChart x hx else
    P.boundaryChart x (P.mem_sdiff_inner.1 ⟨x.2, hx⟩).choose
      (by
        have h := (P.mem_sdiff_inner.1 ⟨x.2, hx⟩).choose_spec
        rwa [mem_sphere, dist_eq_norm] at h)

/-- A circle domain is charted over the half-plane. -/
instance chartedSpace : ChartedSpace (EuclideanHalfSpace 2) P.carrier :=
  Manifold.halfPlaneChartedSpace P.charts

/-- A circle domain is a smooth surface with boundary. -/
instance isManifold : IsManifold (𝓡∂ 2) ∞ P.carrier :=
  Manifold.isManifold_halfPlaneChartedSpace P.charts

theorem compactSpace [NeZero n] (h : P.side 0 = 1) : CompactSpace P.carrier :=
  isCompact_iff_compactSpace.1 <| (isCompact_closedBall (P.centre 0) (P.radius 0)).of_isClosed_subset
    P.isClosed_carrier fun z hz => by
      have hz0 := hz 0
      rw [defining, h, one_mul, sub_nonneg] at hz0
      rw [mem_closedBall, dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (P.radius_pos 0).le).1 hz0

/-- The boundary of a circle domain consists of its circles. -/
theorem boundary_eq :
    (𝓡∂ 2).boundary P.carrier = Subtype.val ⁻¹' (P.carrier \ P.inner) := by
  refine Manifold.boundary_halfPlaneChartedSpace P.charts fun x => ?_
  by_cases hx : (x : ℂ) ∈ P.inner
  · rw [charts, dif_pos hx]
    refine iff_of_false ?_ fun h => h.2 hx
    change planeEquiv ((x : ℂ) + (1 - (x : ℂ))) 0 ≠ 0
    rw [planeEquiv_zero]
    simp
  · rw [charts, dif_neg hx]
    refine iff_of_true ?_ ⟨x.2, hx⟩
    change planeEquiv (mobius _ _ _) 0 = 0
    rw [planeEquiv_zero, re_mobius, sub_self, mul_zero, zero_div]

/-- Membership in the boundary. -/
theorem mem_boundary {x : P.carrier} :
    x ∈ (𝓡∂ 2).boundary P.carrier ↔ ∃ k, (x : ℂ) ∈ sphere (P.centre k) (P.radius k) := by
  rw [P.boundary_eq, mem_preimage, P.mem_sdiff_inner]

/-- Each circle is one component of the boundary. -/
theorem connectedComponentIn_boundary {x : P.carrier} {k : Fin n}
    (hx : (x : ℂ) ∈ sphere (P.centre k) (P.radius k)) :
    connectedComponentIn ((𝓡∂ 2).boundary P.carrier) x =
      Subtype.val ⁻¹' sphere (P.centre k) (P.radius k) := by
  set B := (𝓡∂ 2).boundary P.carrier with hB
  have hxB : x ∈ B := P.mem_boundary.2 ⟨k, hx⟩
  refine subset_antisymm (fun y hy => ?_) ?_
  · have hclosed : ∀ j, IsClosed (Subtype.val ⁻¹' sphere (P.centre j) (P.radius j) :
        Set P.carrier) := fun j => isClosed_sphere.preimage continuous_subtype_val
    obtain ⟨j, hj⟩ := P.mem_boundary.1 (connectedComponentIn_subset B x hy)
    by_contra hcon
    have hne : j ≠ k := fun e => hcon (e ▸ hj)
    have hpre := isPreconnected_connectedComponentIn (F := B) (x := x)
    rw [isPreconnected_closed_iff] at hpre
    have hcl : IsClosed (⋃ i ∈ ({i | i ≠ k} : Set (Fin n)),
        (Subtype.val ⁻¹' sphere (P.centre i) (P.radius i) : Set P.carrier)) :=
      Set.Finite.isClosed_biUnion (toFinite _) fun i _ => hclosed i
    have hcov : connectedComponentIn B x ⊆ Subtype.val ⁻¹' sphere (P.centre k) (P.radius k) ∪
        ⋃ i ∈ ({i | i ≠ k} : Set (Fin n)), Subtype.val ⁻¹' sphere (P.centre i) (P.radius i) := by
      intro w hw
      obtain ⟨i, hi⟩ := P.mem_boundary.1 (connectedComponentIn_subset B x hw)
      by_cases hik : i = k
      · exact Or.inl (hik ▸ hi)
      · exact Or.inr (mem_biUnion (show i ∈ {i | i ≠ k} from hik) hi)
    obtain ⟨w, -, hwk, hwi⟩ := hpre _ _ (hclosed k) hcl hcov
      ⟨x, mem_connectedComponentIn hxB, hx⟩
      ⟨y, hy, mem_biUnion (show j ∈ {i | i ≠ k} from hne) hj⟩
    simp only [mem_iUnion] at hwi
    obtain ⟨i, hik, hwi⟩ := hwi
    rw [mem_preimage, mem_sphere, dist_eq_norm] at hwi hwk
    exact (P.defining_pos_of_ne hik hwi).ne' (P.defining_eq_zero_iff.2 hwk)
  · refine IsPreconnected.subset_connectedComponentIn ?_ hx fun y hy => P.mem_boundary.2 ⟨k, hy⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, inter_eq_right.2 (P.sphere_subset_carrier k)]
    exact isPreconnected_sphere (Complex.rank_real_complex.symm ▸ Cardinal.one_lt_two) _ _

/-- The usual orientation of `ℂ` as a manifold. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (_root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
      Complex.orientation)

/-- The inclusion in the plane is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : P.carrier → ℂ) :=
  Manifold.contMDiff_val_halfPlaneChartedSpace P.charts

/-- The differential of the inclusion is bijective. -/
theorem bijective_mfderiv_val (x : P.carrier) :
    Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : P.carrier → ℂ) x) := by
  have h := Manifold.injective_mfderiv_val_halfPlaneChartedSpace P.charts x
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ :=
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : P.carrier → ℂ) x).toLinearMap
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) ?_).1 h⟩
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ
  simp

/-- The orientation pulled back from the plane. -/
def orientation : Manifold.Orientation (𝓡∂ 2) P.carrier :=
  planeOrientation.comap Subtype.val (P.contMDiff_val.of_le (by simp)) P.bijective_mfderiv_val

/-- At an interior point `p` the preferred chart, read through a map of the plane which is the
identity on the domain, is the translation by `1 - p` followed by the identification with the
plane of the charts. -/
theorem interior_chart (p : P.carrier) (hp : (p : ℂ) ∈ P.inner) (y : P.carrier) (hy : y.1 ∈ ball (p : ℂ) 1)
    (hy' : (y : ℂ) ∈ P.inner) :
    extChartAt (𝓡∂ 2) p y = planeEquiv ((y : ℂ) + (1 - (p : ℂ))) := by
  have hsrc : (y : ℂ) ∈ (P.charts p).toFlat.source := by
    rw [charts, dif_pos hp]
    exact ⟨trivial, hy', hy⟩
  change ((P.charts p).chart y).1 = _
  rw [(P.charts p).chart_apply_val hsrc, charts, dif_pos hp]
  rfl

end CircleDomain

end Surface
