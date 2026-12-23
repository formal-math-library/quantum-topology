/-
Tests for Dehn surgery.
-/
import Canon.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Surgery.UnknotTwistedTube
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Surgery.Witnesses.UnknotTwist
import Canon.Surgery.Witnesses.UnknotLensSpace
import Canon.Lemmas.Knot.TubeExistence
import Canon.Knot.Standard

/-!
# Tests for `Manifold3.IsDehnSurgery`

* The surgery curves: the curve of coefficient `p/q` at `e^{iθ}` is `T i (q θ, e^{i p θ})`; for
  `1/0` it is the meridian and for `0/1` the parallel of the tube; it is a simple closed curve
  exactly for coprime `p`, `q`.
* First properties: the coefficients of a surgery are coprime, and in a second countable
  Hausdorff manifold the surgery exists for coprime coefficients; the result is determined up to
  homeomorphism; the coefficient `1/0` gives the manifold back; the pairs `(p, q)` and `(-p, -q)`
  give the same surgery; the relation in terms of Dehn filling and in terms of gluing maps; where
  a surgery exists, the exterior of the link is a 3-manifold with boundary and the boundary tori
  of the tube lie in its boundary.
* Changes of the tube: twisting the tube `k` times turns the coefficient `p/q` into
  `(p + k q)/q`, the change of the longitude; conjugating the disc coordinate turns it into
  `-p/q`; reversing the direction of the components does not change it; the surgery is invariant
  under homeomorphisms of the manifold.
* The notion of the source: for a knot, the results of the surgery are the spaces homeomorphic
  to the quotient of the disjoint union of the exterior and a solid torus by a homeomorphism of
  the boundary tori that carries the meridian to the surgery curve; such a homeomorphism exists
  for coprime coefficients.
* The result is again a 3-manifold: a result of a surgery on a link is a topological 3-manifold,
  and its boundary is empty if the ambient manifold is Hausdorff; a result of a surgery on a knot
  in a Hausdorff 3-manifold is locally homeomorphic to the Euclidean 3-space, and it is compact
  and Hausdorff if the manifold is.
* The unknot of the three-sphere is the great circle `t ↦ (cos t, sin t, 0, 0)`; its tubes
  `unknotTube k` are written out, and the surgery curves in them are computed.
* Examples and values for the unknot of the three-sphere, with its standard tube: the surgeries
  with coefficients `1/q` give the three-sphere, the surgery with coefficient `0/1` gives
  `S¹ × S²`, and neither space is the other; the surgery with coefficient `p/q` gives the lens
  space `L(p, q)`, its fundamental group is cyclic of order `|p|`, and it gives the three-sphere
  only for `p = ± 1`.
* The coefficient is measured in the tube: in the `k` times twisted tube of the unknot the
  coefficient `p/q` stands for the coefficient `(p + k q)/q` of the standard tube, and the
  coefficient `0/1` gives `S¹ × S²` exactly for the zero-framed tube.
* Non-examples: coefficients that are not coprime, and spaces that are not obtained.
-/

namespace Manifold3

open Set Metric

section Properties

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M n} (T : Knot.Tube L)

/-- Value. The surgery curve of coefficient `p/q` passes through the point
`T i (q θ, e^{i p θ})` at the parameter `e^{iθ}`, for every real `θ`. -/
theorem tubeCurve_apply_exp (i : Fin n) (p q : ℤ) (θ : ℝ) :
    tubeCurve T i p q (Circle.exp θ) = T i (q * θ, Complex.exp ((p * θ : ℝ) * Complex.I)) :=
  tubeCurve_exp T i p q θ

/-- Value. The surgery curve of coefficient `1/0` is the meridian of the tube. -/
theorem tubeCurve_one_zero_eq_meridian (i : Fin n) (θ : ℝ) :
    tubeCurve T i 1 0 (Circle.exp θ) = T.meridian i 0 θ :=
  tubeCurve_one_zero_exp T i θ

/-- Value. The surgery curve of coefficient `0/1` is the parallel of the tube. -/
theorem tubeCurve_zero_one_eq_parallel (i : Fin n) (θ : ℝ) :
    tubeCurve T i 0 1 (Circle.exp θ) = T.parallel i 0 θ :=
  tubeCurve_zero_one_exp T i θ

/-- Property. The surgery curve lies on the boundary torus of its component, and is continuous. -/
theorem tubeCurve_mem_and_continuous (i : Fin n) (p q : ℤ) :
    (∀ u, tubeCurve T i p q u ∈ T.boundaryTorus i) ∧ Continuous (tubeCurve T i p q) :=
  ⟨tubeCurve_mem_boundaryTorus T i p q, continuous_tubeCurve T i p q⟩

/-- Property. The surgery curve is a simple closed curve exactly if `p` and `q` are coprime. -/
theorem tubeCurve_injective_iff_isCoprime (i : Fin n) (p q : ℤ) :
    Function.Injective (tubeCurve T i p q) ↔ IsCoprime p q :=
  injective_tubeCurve_iff T i p q

variable {T}

/-- Property. The coefficients of a Dehn surgery are pairs of coprime integers. -/
theorem IsDehnSurgery.isCoprime_coefficients {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W]
    (h : IsDehnSurgery T p q W) : ∀ i, IsCoprime (p i) (q i) :=
  h.isCoprime

/-- Uniqueness. The result of a Dehn surgery is determined up to homeomorphism: if `W` is
obtained by the surgery, then the spaces obtained by the same surgery are exactly the spaces
homeomorphic to `W`. -/
theorem IsDehnSurgery.iff_nonempty_homeomorph {p q : Fin n → ℤ} {W W' : Type*}
    [TopologicalSpace W] [TopologicalSpace W'] (h : IsDehnSurgery T p q W) :
    IsDehnSurgery T p q W' ↔ Nonempty (W ≃ₜ W') :=
  ⟨fun h' => h.nonempty_homeomorph h', fun ⟨e⟩ => IsDehnSurgery.of_homeomorph e h⟩

/-- Property. The pairs `(p i, q i)` and `(-p i, -q i)` stand for the same slope: they give the
same surgery. -/
theorem isDehnSurgery_neg_iff {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W] :
    IsDehnSurgery T (fun i => -p i) (fun i => -q i) W ↔ IsDehnSurgery T p q W :=
  ⟨fun h => h.of_neg fun _ => Or.inr ⟨(neg_neg _).symm, (neg_neg _).symm⟩,
    fun h => h.of_neg fun _ => Or.inr ⟨rfl, rfl⟩⟩

/-- Change of longitude. Let the tube `T'` be the tube `T` twisted `k i` times around the `i`-th
component: `T' i (t, w) = T i (t, e^{i k_i t} w)`. It has the same meridians, and its parallel is
the parallel of `T` plus `k i` meridians. So the surgery with coefficients `p i / q i` measured in
`T'` is the surgery with coefficients `(p i + k i q i) / q i` measured in `T`. -/
theorem isDehnSurgery_twist_iff {T' : Knot.Tube L} (k : Fin n → ℤ)
    (hT : ∀ i t w, T' i (t, w) = T i (t, Complex.exp (k i * t * Complex.I) * w))
    (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T (fun i => p i + k i * q i) q W :=
  isDehnSurgery_iff_of_twist k hT p q W

/-- Sign of the coefficient. Let the tube `T'` be the tube `T` with the disc coordinate
conjugated: `T' i (t, w) = T i (t, conj w)`, the tube of the opposite orientation. The surgery
with coefficients `p i / q i` measured in `T'` is the surgery with coefficients `-p i / q i`
measured in `T`. -/
theorem isDehnSurgery_conj_iff {T' : Knot.Tube L}
    (hT : ∀ i t w, T' i (t, w) = T i (t, (starRingEnd ℂ) w))
    (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T (fun i => -p i) q W :=
  isDehnSurgery_iff_of_conj hT p q W

/-- Property. The surgery does not depend on the direction of the components: if the tube `T'`,
around a link `L'`, is the tube `T` run backwards, `T' i (t, w) = T i (-t, conj w)`, then the
surgeries measured in `T'` and in `T` with the same coefficients agree. -/
theorem isDehnSurgery_reverse_iff
    {L' : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M n} {T' : Knot.Tube L'}
    (hT : ∀ i t w, T' i (t, w) = T i (-t, (starRingEnd ℂ) w))
    (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T p q W :=
  isDehnSurgery_iff_of_reverse hT p q W

/-- Property. The surgery is invariant under homeomorphisms: if a homeomorphism `h` from `M` onto
a 3-manifold `M'` carries the tube `T` to a tube `T'` in `M'`, then the surgeries along `T` and
along `T'` with the same coefficients have the same results. -/
theorem isDehnSurgery_homeomorph_iff {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    {L' : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M' n} {T' : Knot.Tube L'}
    (h : M ≃ₜ M') (hT : ∀ i x, T' i x = h (T i x)) (p q : Fin n → ℤ)
    (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T p q W :=
  isDehnSurgery_iff_of_homeomorph h hT p q W

variable (T)

/-- Link with Dehn filling. A Dehn surgery is a Dehn filling of the exterior of the link along
the boundary tori of the tube, the slopes being the surgery curves. -/
theorem isDehnSurgery_iff_isDehnFilling (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T p q W ↔
      IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i)
        (fun i u => ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩) W :=
  isDehnSurgery_iff T p q W

/-- Property. A space obtained by a Dehn surgery comes with gluing maps of the surgery: maps of
the exterior and of solid tori into it that exhibit it as the exterior with the solid tori
attached. -/
theorem IsDehnSurgery.exists_isDehnSurgeryVia {T : Knot.Tube L} {p q : Fin n → ℤ} {W : Type*}
    [TopologicalSpace W] (h : IsDehnSurgery T p q W) :
    ∃ j g, IsDehnSurgeryVia T p q (W := W) j g :=
  h.exists_via

/-- Property. Where a Dehn surgery exists, the exterior of the link is a 3-manifold with
boundary, and each boundary torus of the tube lies in its boundary. -/
theorem IsDehnSurgery.isTopologicalManifold_exterior_and_subset_boundary {T : Knot.Tube L}
    {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W] (h : IsDehnSurgery T p q W) :
    TopManifold.IsTopologicalManifold 3 T.exterior ∧
      ∀ i, Subtype.val ⁻¹' T.boundaryTorus i ⊆ TopManifold.boundary 3 T.exterior :=
  ⟨h.isTopologicalManifold_exterior, fun i => ((isDehnSurgery_iff T p q W).1 h).subset_boundary i⟩

/-- Property. A result of a Dehn surgery on a link is a topological 3-manifold, possibly with
boundary: a Hausdorff, second countable space in which every point has a neighbourhood
homeomorphic to an open subset of the closed half-space of `ℝ³`.  Nothing is assumed of the
ambient manifold: a surgery exists only where the exterior of the link is a 3-manifold. -/
theorem IsDehnSurgery.isTopologicalManifold {T : Knot.Tube L} {p q : Fin n → ℤ} {W : Type*}
    [TopologicalSpace W] (h : IsDehnSurgery T p q W) : TopManifold.IsTopologicalManifold 3 W := by
  obtain ⟨c, -, h⟩ := h
  exact h.isTopologicalManifold_filling

variable [T2Space M]

/-- Property. A result of a Dehn surgery on a link in a Hausdorff 3-manifold has empty boundary:
the boundary of the exterior consists of the boundary tori of the tube, and each of them is
filled by a solid torus. -/
theorem IsDehnSurgery.boundary_eq_empty {T : Knot.Tube L} {p q : Fin n → ℤ} {W : Type*}
    [TopologicalSpace W] (h : IsDehnSurgery T p q W) : TopManifold.boundary 3 W = ∅ := by
  obtain ⟨c, -, h⟩ := h
  refine h.boundary_eq_empty ?_
  rw [T.boundary_exterior, Set.preimage_iUnion]

/-- Property. A result of a Dehn surgery on a knot in a Hausdorff 3-manifold is again a
3-manifold: every point of it has an open neighbourhood homeomorphic to an open subset of the
Euclidean 3-space, that is, the space has an atlas of charts with values in `ℝ³`. -/
theorem IsDehnSurgery.exists_chartedSpace
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} {T : Knot.Tube K}
    {p q : Fin 1 → ℤ} {W : Type*} [TopologicalSpace W] (h : IsDehnSurgery T p q W) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) :=
  h.nonempty_chartedSpace

/-- Property. A result of a Dehn surgery on a knot in a closed 3-manifold, that is, a compact
Hausdorff one, is compact and Hausdorff: with its charts it is again a closed 3-manifold. -/
theorem IsDehnSurgery.compactSpace_t2Space [CompactSpace M]
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} {T : Knot.Tube K}
    {p q : Fin 1 → ℤ} {W : Type*} [TopologicalSpace W] (h : IsDehnSurgery T p q W) :
    CompactSpace W ∧ T2Space W :=
  h.compactSpace_and_t2Space

variable [SecondCountableTopology M]

/-- Link with the gluing maps. In a second countable Hausdorff manifold, a space is obtained by a
Dehn surgery exactly if some maps of the exterior and of solid tori into it are gluing maps of
the surgery. -/
theorem isDehnSurgery_iff_exists_isDehnSurgeryVia (p q : Fin n → ℤ) (W : Type*)
    [TopologicalSpace W] :
    IsDehnSurgery T p q W ↔ ∃ j g, IsDehnSurgeryVia T p q (W := W) j g :=
  isDehnSurgery_iff_exists_via T p q W

/-- Existence. In a second countable Hausdorff manifold, the Dehn surgery with coefficients
`p i / q i` exists exactly if each `p i` is coprime to `q i`. -/
theorem exists_isDehnSurgery_iff_isCoprime (p q : Fin n → ℤ) :
    (∃ (W : Type u) (_ : TopologicalSpace W), IsDehnSurgery T p q W) ↔
      ∀ i, IsCoprime (p i) (q i) :=
  exists_isDehnSurgery_iff T p q

/-- Value. The trivial surgery: in a second countable Hausdorff manifold, the surgery with all
coefficients `1/0` gives exactly the spaces homeomorphic to the manifold itself. -/
theorem isDehnSurgery_one_zero_iff (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T (fun _ => 1) (fun _ => 0) W ↔ Nonempty (M ≃ₜ W) :=
  (isDehnSurgery_one_zero T).iff_nonempty_homeomorph

/-- The seam relation on the disjoint union of a space `N` and the solid torus `D² × S¹`, for a
map `φ` of the torus `S¹ × S¹` into `N`: the point `φ (u, v)` of `N` is related to the boundary
point `(u, v)` of the solid torus. The quotient `Quot (solidTorusSeam φ)` of the disjoint union,
by the equivalence relation that this relation generates and with the quotient topology, is the
space obtained by gluing the solid torus to `N` along `φ`. -/
def solidTorusSeam {N : Type*} (φ : Circle × Circle → N)
    (x y : N ⊕ closedBall (0 : ℂ) 1 × Circle) : Prop :=
  ∃ z : Circle × Circle, x = Sum.inl (φ z) ∧
    y = Sum.inr (⟨(z.1 : ℂ), mem_closedBall_zero_iff.2 z.1.norm_coe.le⟩, z.2)

/-- The notion of the source. Let `T` be a tube of a knot in a second countable Hausdorff
3-manifold, and let `φ` be a homeomorphism from the torus `∂D² × S¹` onto the boundary torus of
`T` that carries the meridian `∂D² × {1}` of the solid torus to the surgery curve of coefficient
`p/q`. Then the results of the surgery with coefficient `p/q` are exactly the spaces homeomorphic
to the quotient of the disjoint union of the exterior of the knot and the solid torus `D² × S¹`
in which each boundary point `(u, v)` of the solid torus is identified with `φ (u, v)`. -/
theorem isDehnSurgery_iff_nonempty_homeomorph_quot
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} (T : Knot.Tube K)
    (p q : ℤ) (φ : Circle × Circle → T.exterior) (hφ : Topology.IsEmbedding φ)
    (hrange : range φ = Subtype.val ⁻¹' T.boundaryTorus 0)
    (hcurve : ∀ u, (φ (u, 1) : M) = tubeCurve T 0 p q u) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T (fun _ => p) (fun _ => q) W ↔ Nonempty (Quot (solidTorusSeam φ) ≃ₜ W) :=
  isDehnSurgery_iff_nonempty_homeomorph_gluedSpace T p q φ hφ hrange hcurve W

/-- Existence of the gluing homeomorphism. For coprime `p` and `q` there is a homeomorphism `φ`
from the torus `∂D² × S¹` onto the boundary torus of the tube that carries the meridian
`∂D² × {1}` to the surgery curve of coefficient `p/q`, and the solid torus glued to the exterior
of the knot along `φ` is a result of the surgery with coefficient `p/q`. -/
theorem exists_isDehnSurgery_quot
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} (T : Knot.Tube K)
    {p q : ℤ} (h : IsCoprime p q) :
    ∃ φ : Circle × Circle → T.exterior, Topology.IsEmbedding φ ∧
      range φ = Subtype.val ⁻¹' T.boundaryTorus 0 ∧
      (∀ u, (φ (u, 1) : M) = tubeCurve T 0 p q u) ∧
      IsDehnSurgery T (fun _ => p) (fun _ => q) (Quot (solidTorusSeam φ)) := by
  obtain ⟨φ, hφ, hrange, hcurve⟩ := T.exists_isClosedEmbedding_torus 0 h
  exact ⟨φ, hφ.isEmbedding, hrange, hcurve,
    (isDehnSurgery_iff_nonempty_homeomorph_quot T p q φ hφ.isEmbedding hrange hcurve _).2
      ⟨Homeomorph.refl _⟩⟩

end Properties

section Unknot

universe u

/-- The `k` times twisted tube of the unknot of the three-sphere: the map
`(t, w) ↦ (e^{it}, e^{ikt} w)/√(1 + |w|²)` of `ℝ × ℂ` into the unit sphere of `ℝ⁴`, a tubular
neighbourhood of the great circle `t ↦ (cos t, sin t, 0, 0)`. For `k = 0` it is the standard
tube of the great circle; in general its parallel `t ↦ (e^{it}, e^{ikt})/√2` winds `k` times
around the great circle. -/
noncomputable def unknotTube (k : ℤ) : Knot.Tube Knot.SphereTube.greatCircle where
  toFun _ x := ⟨(Real.sqrt (1 + ‖x.2‖ ^ 2))⁻¹ • !₂[Real.cos x.1, Real.sin x.1,
    (Complex.exp (k * x.1 * Complex.I) * x.2).re, (Complex.exp (k * x.1 * Complex.I) * x.2).im],
    Knot.SphereTube.tubeFun_mem_sphere k x⟩
  contMDiff' _ := Knot.SphereTube.contMDiff_tubeMap k
  periodic' _ t w := Knot.SphereTube.tubeMap_add_two_pi k t w
  mfderiv_injective' _ x := Knot.SphereTube.mfderiv_tubeMap_injective k x
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, Knot.SphereTube.tubeMap_injective k h⟩
  core' _ t := Knot.SphereTube.tubeMap_zero k t

/-- The tube `Knot.SphereTube.tube k` of the lemma files is the `k` times twisted tube written
out above: the surgeries along the two are the same. -/
theorem isDehnSurgery_unknotTube_iff (k : ℤ) (p q : Fin 1 → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery (unknotTube k) p q W ↔ IsDehnSurgery (Knot.SphereTube.tube k) p q W :=
  Iff.rfl

/-- Value. The surgery curve of coefficient `p/q` in the `k` times twisted tube of the unknot is
the curve `θ ↦ (e^{iqθ}, e^{i(p + kq)θ})/√2` on the torus `|z| = |w|` of the three-sphere, in real
coordinates: it runs `q` times along the great circle and `p + k q` times around it. -/
theorem tubeCurve_unknotTube_exp (k p q : ℤ) (θ : ℝ) :
    ((tubeCurve (unknotTube k) 0 p q (Circle.exp θ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
      (Real.sqrt 2)⁻¹ • !₂[Real.cos (q * θ), Real.sin (q * θ), Real.cos ((p + k * q) * θ),
        Real.sin ((p + k * q) * θ)] := by
  rw [tubeCurve_exp]
  show (Real.sqrt (1 + ‖Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I)‖ ^ 2))⁻¹ •
    !₂[Real.cos (q * θ), Real.sin (q * θ),
      (Complex.exp (k * ((q * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I)).re,
      (Complex.exp (k * ((q * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I)).im] = _
  have h1 : ‖Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 : Complex.exp (k * ((q * θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((p + k * q) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  norm_num

/-- Example. The trivial surgery on the unknot of `ℝ³`: for every tubular neighbourhood, the
surgery with coefficient `1/0` gives `ℝ³` back. -/
theorem isDehnSurgery_unknot_one_zero :
    ∀ T : Knot.Tube Knot.unknot,
      IsDehnSurgery T (fun _ => 1) (fun _ => 0) (EuclideanSpace ℝ (Fin 3)) :=
  fun T => isDehnSurgery_one_zero T

/-- Example. The surgeries on the unknot of the three-sphere, the great circle with its standard
tube, with coefficients `1/q` for an integer `q`: they all give the three-sphere. -/
theorem isDehnSurgery_greatCircle_one_int (q : ℤ) :
    IsDehnSurgery (unknotTube 0) (fun _ => 1) (fun _ => q)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Surgery.Unknot.isDehnSurgery_tube_one_int q

/-- Example. The surgery on the unknot of the three-sphere, the great circle with its standard
tube, with coefficient `0/1`: it gives `S¹ × S²`. -/
theorem isDehnSurgery_greatCircle_zero_one :
    IsDehnSurgery (unknotTube 0) (fun _ => 0) (fun _ => 1)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Surgery.Unknot.isDehnSurgery_tube_zero

/-- Value. The spaces obtained by the surgery with coefficient `1/q` on the unknot of the
three-sphere are exactly the spaces homeomorphic to the three-sphere. -/
theorem isDehnSurgery_greatCircle_one_int_iff (q : ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery (unknotTube 0) (fun _ => 1) (fun _ => q) W ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ W) :=
  (isDehnSurgery_greatCircle_one_int q).iff_nonempty_homeomorph

/-- Value. The spaces obtained by the surgery with coefficient `0/1` on the unknot of the
three-sphere are exactly the spaces homeomorphic to `S¹ × S²`. -/
theorem isDehnSurgery_greatCircle_zero_one_iff (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery (unknotTube 0) (fun _ => 0) (fun _ => 1) W ↔
      Nonempty (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W) :=
  isDehnSurgery_greatCircle_zero_one.iff_nonempty_homeomorph

/-- Non-example. The three-sphere is not obtained by the surgery with coefficient `0/1` on the
unknot: that surgery gives `S¹ × S²`, which is not simply connected. -/
theorem not_isDehnSurgery_greatCircle_zero_one_sphere :
    ¬ IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => 0) (fun _ => 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Surgery.Unknot.not_isDehnSurgery_tube_zero_sphere

/-- Non-example. The space `S¹ × S²` is not obtained by the trivial surgery, of coefficient
`1/0`, on the unknot of the three-sphere. -/
theorem not_isDehnSurgery_greatCircle_one_zero_circle_prod_sphere :
    ¬ IsDehnSurgery (unknotTube 0) (fun _ => 1) (fun _ => 0)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
  ((isDehnSurgery_greatCircle_one_int_iff 0 _).1 h).elim fun e =>
    Surgery.Unknot.isEmpty_homeomorph_sphere_circle_prod_sphere.false e

/-- Non-example. A pair of coefficients with a common factor is not a surgery coefficient: no
surgery on the unknot has the coefficients `2`, `0`; the three-sphere is not obtained. -/
theorem not_isDehnSurgery_greatCircle_two_zero_sphere :
    ¬ IsDehnSurgery (unknotTube 0) (fun _ => 2) (fun _ => 0)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h => by
  have h2 := h.isCoprime 0
  rw [Int.isCoprime_iff_gcd_eq_one] at h2
  norm_num at h2

/-- Non-example. The pair `0`, `0` is not a surgery coefficient: the space `S¹ × S²` is not
obtained from the unknot with these coefficients. -/
theorem not_isDehnSurgery_greatCircle_zero_zero_circle_prod_sphere :
    ¬ IsDehnSurgery (unknotTube 0) (fun _ => 0) (fun _ => 0)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
  not_isCoprime_zero_zero (h.isCoprime 0)

/-- Value. The surgery with coefficient `p/q` on the unknot of the three-sphere gives the
three-sphere exactly if `p = ± 1`. -/
theorem isDehnSurgery_greatCircle_sphere_iff (p q : ℤ) :
    IsDehnSurgery (unknotTube 0) (fun _ => p) (fun _ => q)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ p = 1 ∨ p = -1 :=
  Surgery.Unknot.isDehnSurgery_tube_zero_sphere_iff p q

/-- Value. The fundamental group of a space obtained by the surgery with coefficient `p/q` on the
unknot of the three-sphere is cyclic of order `|p|`, and infinite cyclic for `p = 0`. -/
theorem IsDehnSurgery.nonempty_fundamentalGroup_mulEquiv_zmod {p q : ℤ} {W : Type*}
    [TopologicalSpace W]
    (h : IsDehnSurgery (unknotTube 0) (fun _ => p) (fun _ => q) W) (x : W) :
    Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod p.natAbs)) :=
  Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery h x

/-- Value. For `p ≥ 1` and `q` coprime to `p`, the spaces obtained by the surgery with
coefficient `p/q` on the unknot of the three-sphere are exactly the spaces homeomorphic to the
lens space `L(p, q)`. -/
theorem isDehnSurgery_greatCircle_iff_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery (unknotTube 0) (fun _ => (p : ℤ)) (fun _ => q) W ↔
      Nonempty (LensSpace p q ≃ₜ W) :=
  Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_iff p hp q hpq

/-- Value. The first integral homology group of a space obtained by the surgery with coefficient
`p/q` on the unknot of the three-sphere is cyclic of order `|p|`, and infinite cyclic for `p = 0`.
The homology is the singular homology of Mathlib, with coefficients in a module isomorphic to
`ℤ`. -/
theorem IsDehnSurgery.nonempty_homologyOne_linearEquiv_zmod {p q : ℤ} {W : Type u}
    [TopologicalSpace W]
    (h : IsDehnSurgery (unknotTube 0) (fun _ => p) (fun _ => q) W)
    {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of W)) ≃ₗ[ℤ] ZMod p.natAbs) :=
  Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnSurgery h ψ

/-- Link with the solid torus. The exterior of the unknot is a solid torus `D² × S¹`, and the
spaces obtained by the surgery with coefficient `p/q` on the unknot of the three-sphere are the
Dehn fillings of the solid torus along the curve `u ↦ (uᵠ, uᵖ)` of its boundary torus. -/
theorem isDehnSurgery_greatCircle_iff_isDehnFilling_solidTorus (p q : ℤ) (W : Type*)
    [TopologicalSpace W] :
    IsDehnSurgery (unknotTube 0) (fun _ => p) (fun _ => q) W ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ q : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ p)) W :=
  Surgery.Unknot.isDehnSurgery_tube_zero_iff p q W

/-- Non-example. The three-sphere is not obtained by the surgery with coefficient `2/1` on the
unknot: that surgery gives a space with fundamental group of order two. -/
theorem not_isDehnSurgery_greatCircle_two_one_sphere :
    ¬ IsDehnSurgery (unknotTube 0) (fun _ => 2) (fun _ => 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h => by
  have h2 := (isDehnSurgery_greatCircle_sphere_iff 2 1).1 h
  omega

/-- Change of tube. The coefficient is measured in the tube: the surgery on the unknot with
coefficient `p/q` in the `k` times twisted tube, whose parallel winds `k` times around the knot,
is the surgery with coefficient `(p + k q)/q` in the standard tube. -/
theorem isDehnSurgery_twistedTube_iff (k p q : ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery (unknotTube k) (fun _ => p) (fun _ => q) W ↔
      IsDehnSurgery (unknotTube 0) (fun _ => p + k * q) (fun _ => q) W :=
  Surgery.Unknot.isDehnSurgery_tube_iff k p q

/-- Value. The surgery on the unknot with coefficient `p/q` in the `k` times twisted tube gives
the three-sphere exactly if `p + k q = ± 1`. -/
theorem isDehnSurgery_twistedTube_sphere_iff (k p q : ℤ) :
    IsDehnSurgery (unknotTube k) (fun _ => p) (fun _ => q)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ p + k * q = 1 ∨ p + k * q = -1 :=
  Surgery.Unknot.isDehnSurgery_tube_sphere_iff k p q

/-- Value. The surgery on the unknot with coefficient `p/q` in the `k` times twisted tube gives
`S¹ × S²` exactly if `p + k q = 0` and `q = ± 1`. -/
theorem isDehnSurgery_twistedTube_circle_prod_sphere_iff (k p q : ℤ) :
    IsDehnSurgery (unknotTube k) (fun _ => p) (fun _ => q)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      p + k * q = 0 ∧ (q = 1 ∨ q = -1) :=
  Surgery.Unknot.isDehnSurgery_tube_circle_prod_sphere_iff k p q

/-- Link with the framing. Among the twisted tubes of the unknot, the surgery with coefficient
`0/1` gives `S¹ × S²` exactly for the zero-framed tube, the one whose parallel is null-homologous
in the complement of the knot. -/
theorem isDehnSurgery_twistedTube_zero_one_iff_isZeroFramed (k : ℤ) :
    IsDehnSurgery (unknotTube k) (fun _ => 0) (fun _ => 1)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      (unknotTube k).IsZeroFramed := by
  rw [isDehnSurgery_twistedTube_circle_prod_sphere_iff,
    show (unknotTube k).IsZeroFramed ↔ k = 0 from Knot.SphereTube.tube_isZeroFramed_iff k]
  constructor
  · rintro ⟨h, -⟩
    simpa using h
  · rintro rfl
    exact ⟨by simp, Or.inl rfl⟩

/-- Example. In the once twisted tube of the unknot the coefficient `2/(-1)` stands for the
coefficient `1/(-1)` of the standard tube: the surgery gives the three-sphere. -/
theorem isDehnSurgery_twistedTube_two_neg_one_sphere :
    IsDehnSurgery (Knot.SphereTube.tube 1) (fun _ => 2) (fun _ => -1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (isDehnSurgery_twistedTube_sphere_iff 1 2 (-1)).2 (Or.inl (by norm_num))

/-- Example. In the once twisted tube of the unknot the parallel is not null-homologous in the
complement, and the coefficient `0/1` does not give `S¹ × S²`: it stands for the coefficient
`1/1` of the standard tube, and the surgery gives the three-sphere. -/
theorem isDehnSurgery_twistedTube_zero_one_sphere :
    IsDehnSurgery (unknotTube 1) (fun _ => 0) (fun _ => 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (isDehnSurgery_twistedTube_sphere_iff 1 0 1).2 (Or.inl (by norm_num))

/-- Non-example. In the once twisted tube of the unknot the coefficient `1/1` stands for the
coefficient `2/1` of the standard tube: the three-sphere is not obtained. -/
theorem not_isDehnSurgery_twistedTube_one_one_sphere :
    ¬ IsDehnSurgery (unknotTube 1) (fun _ => 1) (fun _ => 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h => by
  have h2 := (isDehnSurgery_twistedTube_sphere_iff 1 1 1).1 h
  omega

end Unknot

end Manifold3
