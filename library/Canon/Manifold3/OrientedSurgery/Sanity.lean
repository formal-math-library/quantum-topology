/-
Tests for oriented Dehn surgery and for orientation-preserving tubes.
-/
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold3.DehnSurgery
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeShell
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryCompose
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.OrientedSurgeryExists
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SolidTorusExchange
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.Manifold3.UnknotZeroSurgery
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Surgery.UnknotTwistedTube

/-!
# Tests for `Knot.Tube.PreservesOrientation` and `Manifold3.IsOrientedDehnSurgery`
-/

namespace Manifold3.OrientedSurgerySanity

universe u

open scoped Manifold ContDiff

variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

omit [T2Space Y] in
/-- Property. A tube of a knot either preserves the orientation of the ambient manifold or
preserves the opposite orientation: the solid torus is connected. -/
theorem preservesOrientation_or_neg (oY : Manifold.Orientation (𝓡 3) Y)
    {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) :
    T.PreservesOrientation oY ∨ T.PreservesOrientation (-oY) := by
  rcases T.preserves_or_preserves_neg 0 oY stdOrientationRealComplex with h | h
  · exact Or.inl fun i => by rw [Subsingleton.elim i 0]; exact h
  · exact Or.inr fun i => by rw [Subsingleton.elim i 0]; exact h

omit [T2Space Y] in
/-- Non-example. A tube of a link with at least one component never preserves both an orientation
and its opposite. -/
theorem not_preservesOrientation_neg {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y (n + 1)} {T : Knot.Tube L} (h : T.PreservesOrientation oY) :
    ¬ T.PreservesOrientation (-oY) := fun h' => T.not_preserves_neg 0 (h 0) (h' 0)

omit [T2Space Y] in
/-- Property. Whether a tube preserves orientation can be tested at one point of the core of each
solid torus. -/
theorem preservesOrientation_iff_preservesAt_core (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) :
    T.PreservesOrientation oY ↔
      ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oY
        (T i) (0, 0) :=
  ⟨fun h i => h i _, fun h i => T.preserves_of_preservesAt i (h i)⟩

/-- Example. The standard tubes of the great circle of the 3-sphere, with any number of twists,
preserve the standard orientation of the sphere. -/
theorem tube_preservesOrientation_sphere (k : ℤ) :
    (Knot.SphereTube.tube k).PreservesOrientation (Manifold.sphereOrientation 3) :=
  fun i => Knot.SphereTube.preserves_sphereOrientation k i

/-- Non-example. The conjugates `(t, w) ↦ T (t, conj w)` of the standard tubes of the great
circle do not preserve the standard orientation of the 3-sphere. -/
theorem conj_tube_not_preservesOrientation_sphere (k : ℤ) :
    ¬ (Knot.SphereTube.tube k).conj.PreservesOrientation (Manifold.sphereOrientation 3) :=
  fun h => (Knot.SphereTube.tube k).conj.not_preserves_neg 0 (h 0)
    (Knot.Tube.conj_preserves_neg (Knot.SphereTube.preserves_sphereOrientation k 0))

omit [T2Space Y] in
/-- Property. Conjugating the disc coordinate of a tube reverses its orientation: the conjugate
tube preserves the opposite orientation exactly when the tube preserves the orientation. -/
theorem conj_preservesOrientation_neg_iff (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) :
    T.conj.PreservesOrientation (-oY) ↔ T.PreservesOrientation oY := by
  constructor
  · intro h i
    have h1 := Knot.Tube.conj_preserves_neg (h i)
    rw [Manifold.Orientation.neg_neg] at h1
    have h2 : T.conj.conj i = T i := funext fun p => T.conj_conj_apply i p
    rwa [h2] at h1
  · exact fun h i => Knot.Tube.conj_preserves_neg (h i)

omit [T2Space Y] in
/-- Property. Reversing the direction of the link, with the tube `(t, w) ↦ T (-t, conj w)`, does
not change whether the tube preserves orientation. -/
theorem rev_preservesOrientation (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (h : T.PreservesOrientation oY) :
    T.rev.PreservesOrientation oY :=
  fun i => Knot.Tube.rev_preserves (h i)

omit [T2Space Y] in
/-- Property. Twisting a tube, `(t, w) ↦ T (t, e^{ikt} w)`, does not change whether it preserves
orientation. -/
theorem twist_preservesOrientation_iff (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (k : Fin n → ℤ) :
    (T.twist k).PreservesOrientation oY ↔ T.PreservesOrientation oY :=
  forall_congr' fun _ => Knot.Tube.twist_preserves_iff k

/-- Value. In the 3-sphere with its standard orientation, a tube `T` preserves orientation exactly
when, for every component `i` and at every point `x` of `ℝ × ℂ`, the determinant of the four
vectors of `ℝ⁴` formed by the point `T i x` and the derivatives of `T i` at `x` in the directions
`(1, 0)`, `(0, 1)` and `(0, i)` is positive. -/
theorem preservesOrientation_sphere_iff_det_pos
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ (i : Fin n) (x : ℝ × ℂ),
        0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
          (![(T i x : EuclideanSpace ℝ (Fin 4)),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (1, 0),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (0, 1),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (0, Complex.I)] a) b).det :=
  forall_congr' fun i => T.preserves_sphereOrientation_iff i

/-- Value. The positive meridian: a tube of a link in the 3-sphere preserves the standard
orientation exactly when, for every component, the meridian `θ ↦ T i (0, e^{iθ})` of the tube has
linking number `+1` with the component which it encircles. The linking number is that of the
two-component link in the 3-sphere formed by the component and the meridian, in this order. -/
theorem preservesOrientation_sphere_iff_sphereLinkingNumber_meridian
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ (i : Fin n) (P : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        (∀ t, P 0 t = L i t) → (∀ t, P 1 t = T i (0, Complex.exp (t * Complex.I))) →
          P.sphereLinkingNumber 0 1 = 1 := by
  rw [T.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
  constructor
  · intro h i P h0 h1
    have hP : P = T.meridianPair i := by
      refine Knot.Link.ext fun j t => ?_
      revert j
      exact Fin.forall_fin_two.2 ⟨h0 t, h1 t⟩
    rw [hP]
    exact h i
  · intro h i
    exact h i (T.meridianPair i) (fun _ => rfl) (fun _ => rfl)

/-- Value. For a tube of a link in the 3-sphere which preserves the standard orientation, the
meridian run in the other direction, `θ ↦ T i (0, e^{-iθ})`, has linking number `-1` with the
component which it encircles. -/
theorem sphereLinkingNumber_reversed_meridian_of_preservesOrientation
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n)
    (P : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, P 0 t = L i t) (h1 : ∀ t, P 1 t = T i (0, Complex.exp (-(t * Complex.I)))) :
    P.sphereLinkingNumber 0 1 = -1 := by
  have hP : P = T.conj.meridianPair i := by
    refine Knot.Link.ext fun j t => ?_
    revert j
    refine Fin.forall_fin_two.2 ⟨h0 t, ?_⟩
    rw [h1 t, Knot.Tube.meridianPair_one]
    simp [Knot.Tube.conj_apply, ← Complex.exp_conj]
  rw [hP]
  refine T.conj.sphereLinkingNumber_meridianPair_of_frameDet_neg i ?_
  have hpos := (Knot.Tube.preservesOrientation_sphere_iff T).1 hT i (0, 0)
  have hc := T.frameDet_conj i (0, 0)
  have h00 : Knot.Tube.discConj ((0 : ℝ), (0 : ℂ)) = (0, 0) := by simp
  rw [h00] at hc
  rw [hc]
  exact neg_neg_of_pos hpos

omit [T2Space Y] in
/-- Property. The meridian followed by the parallel is the positive orientation of the tori
around each component, oriented as boundaries of the solid tori with the outward normal first: a
tube preserves orientation exactly when, around each component, the logarithm `x 0` of the
radius, the angle `x 1` along the meridians and the parameter `x 2` along the parallels are, in
this order, positively oriented coordinates, `ℝ³` carrying its standard orientation. -/
theorem preservesOrientation_iff_outward_meridian_parallel
    (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) :
    T.PreservesOrientation oY ↔
      ∀ i, (Manifold.Orientation.euclidean 3).Preserves oY
        fun x : EuclideanSpace ℝ (Fin 3) =>
          T i (x 2, Complex.exp ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) :=
  forall_congr' fun i => T.preserves_iff_preserves_shell i oY

omit [T2Space Y] in
/-- Property. Every tube of a link in an oriented 3-manifold can be made to preserve orientation
without changing its solid tori or its parallels: it is enough to conjugate the disc coordinate
on some components. -/
theorem exists_tube_preservesOrientation (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) :
    ∃ T' : Knot.Tube L, T'.closedTube = T.closedTube ∧ (∀ i t, T' i (t, 1) = T i (t, 1)) ∧
      T'.PreservesOrientation oY := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves oY
  exact ⟨T.conjOn c, T.closedTube_conjOn c, fun i t => T.conjOn_apply_one c i t, hc⟩

/-- Example. Every link in the 3-sphere, oriented as the boundary of the unit ball, has inside
any given neighbourhood a tube which preserves orientation and whose parallels are preferred
longitudes: each parallel is null-homologous in the complement of its component. -/
theorem exists_tube_preservesOrientation_sphere
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hLU : L.carrier ⊆ U) :
    ∃ T : Knot.Tube L, T.closedTube ⊆ U ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ (i : Fin n) (b : ↥(Set.range (L i))ᶜ) (l : Path b b),
        (∀ s : unitInterval, (l s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T i (2 * Real.pi * s, 1)) →
          Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 :=
  Knot.Tube.exists_preserves_abelianization_parallel_eq_one_sphere L hU hLU

/-- Example. Surgery with coefficient `1 / 0` along every component gives the oriented manifold back,
for every link and every tube that preserves orientation. -/
theorem trivial_surgery (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n}
    (T : Knot.Tube L) (hT : T.PreservesOrientation oY) :
    IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 0) oY :=
  isOrientedDehnSurgery_one_zero oY T hT

/-- Example. For every integer `k`, surgery with coefficient `1 / k` on the great circle of the
3-sphere, along its standard tube, gives the 3-sphere back with the same orientation: the
complement of the circle is put back by a twist. -/
theorem unknot_surgery (k : ℤ)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ho : (Knot.SphereTube.tube 0).PreservesOrientation o) :
    IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => 1) (fun _ => k) o := by
  refine ⟨inferInstance, ho, UnknotSurgery.twistMap k, fun _ => Knot.SphereTube.tubeMap 0,
    fun _ => 0, fun _ => 1, UnknotSurgery.isOpenEmbedding_twistMap k, UnknotSurgery.contMDiff_twistMap k,
    ⟨o.restrictOpens Knot.SphereTube.greatCircle.complement,
      Manifold.Orientation.restrictOpens_preserves o _, UnknotSurgery.twistMap_preserves k o⟩,
    ?_, ho, ?_, ?_, ?_⟩
  · exact fun i => (Knot.SphereTube.tube 0).contMDiff_self i
  · rw [Set.iUnion_const]
    exact UnknotSurgery.range_twistMap_union_range_tubeMap k
  · intro i
    simp
  · intro i y t u θ hy
    simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hy
    exact UnknotSurgery.twistMap_eq_tubeMap k y t u θ hy

/-- Example. For every integer `k`, surgery with coefficient `1 / k` on the great circle of the
3-sphere with its standard orientation, along its standard tube, is again the 3-sphere with its
standard orientation. -/
theorem unknot_surgery_sphere (k : ℤ) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) (fun _ => 1)
      (fun _ => k) (Manifold.sphereOrientation 3) :=
  unknot_surgery k _ (tube_preservesOrientation_sphere 0)

/-- Limit case. Surgery on the empty link does nothing: the relation holds exactly when some
homeomorphism of `Y` onto `M` is smooth and preserves orientation. -/
theorem isOrientedDehnSurgery_empty_link_iff (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y 0} (T : Knot.Tube L) (p q : Fin 0 → ℤ)
    (oM : Manifold.Orientation I' M) :
    IsOrientedDehnSurgery oY T p q oM ↔
      ∃ φ : Y ≃ₜ M, ContMDiff (𝓡 3) I' ∞ φ ∧ oY.Preserves oM φ := by
  have hmem : ∀ y : Y, y ∈ L.complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun i => i.elim0
  constructor
  · rintro ⟨-, -, e, h, r, s, he, hes, ⟨oU, hU, heo⟩, -, -, hcov, -, -⟩
    have hsurj : Function.Surjective fun y : Y => e ⟨y, hmem y⟩ := by
      intro m
      have hm : m ∈ Set.range e ∪ ⋃ i, Set.range (h i) := by
        rw [hcov]
        trivial
      rcases hm with ⟨y, rfl⟩ | hm
      · exact ⟨y, rfl⟩
      · simp at hm
    have hemb : Topology.IsEmbedding fun y : Y => e ⟨y, hmem y⟩ :=
      he.isEmbedding.comp (Topology.IsEmbedding.id.codRestrict _ hmem)
    refine ⟨hemb.toHomeomorphOfSurjective hsurj, fun y => ?_, fun y => ?_⟩
    · exact Manifold.contMDiffAt_of_eq_on_opens hes (fun z => rfl) ⟨y, hmem y⟩
    · exact Manifold.Orientation.preservesAt_of_eq_on_opens hU heo (hes.of_le (by simp))
        (fun z => rfl) ⟨y, hmem y⟩
  · rintro ⟨φ, hφs, hφo⟩
    refine ⟨φ.t2Space, fun i => i.elim0, fun y => φ y, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_, ?_, ⟨oY.restrictOpens L.complement,
        Manifold.Orientation.restrictOpens_preserves oY _, fun y => ?_⟩, fun i => i.elim0,
      fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    · exact φ.isOpenEmbedding.comp L.complement.isOpen.isOpenEmbedding_subtypeVal
    · exact hφs.comp contMDiff_subtype_val
    · exact Manifold.Orientation.PreservesAt.comp (hφo _)
        (Manifold.Orientation.restrictOpens_preserves oY _ y) (hφs.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    · ext m
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      exact Or.inl ⟨⟨φ.symm m, hmem _⟩, by simp⟩

/-- Property. Surgery coefficients are pairs of coprime integers: the relation fails for every other pair,
for instance for `0 / 0` or `2 / 4`. -/
theorem isCoprime_of_isOrientedDehnSurgery {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
    {oM : Manifold.Orientation I' M} (h : IsOrientedDehnSurgery oY T p q oM) (i : Fin n) :
    IsCoprime (p i) (q i) := by
  obtain ⟨-, -, e, h, r, s, -, -, -, -, -, -, hdet, -⟩ := h
  exact ⟨s i, -r i, by linarith [hdet i]⟩

/-- Property. A surgery coefficient is a slope without direction: the pairs `(p, q)` and
`(-p, -q)` give the same oriented surgeries. -/
theorem isOrientedDehnSurgery_neg {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
    {oM : Manifold.Orientation I' M} (h : IsOrientedDehnSurgery oY T p q oM) :
    IsOrientedDehnSurgery oY T (-p) (-q) oM := by
  obtain ⟨hM, hT, e, h, r, s, he, hes, hor, hhs, hho, hcov, hdet, hcompat⟩ := h
  refine ⟨hM, hT, e, fun i x => h i (angleChange (-1) 0 0 (-1) x), -r, -s, he, hes, hor,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hhs i).comp (angleChange (-1) 0 0 (-1)).contDiff.contMDiff
  · intro i x
    exact Manifold.Orientation.PreservesAt.comp (hho i _)
      (preservesAt_angleChange (by norm_num) x) ((hhs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 (-1)).differentiableAt.mdifferentiableAt
  · rw [← hcov]
    congr 1
    ext m
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, x, rfl⟩
      exact ⟨i, _, rfl⟩
    · rintro ⟨i, x, rfl⟩
      exact ⟨i, angleChange (-1) 0 0 (-1) x, by rw [angleChange_neg_one_neg_one_involutive]⟩
  · intro i
    simp only [Pi.neg_apply]
    linarith [hdet i]
  · intro i y t u θ hy
    have h1 := hcompat i y (-t) u (-θ) (by
      rw [hy]
      simp only [Pi.neg_apply, Int.cast_neg]
      congr 3 <;> push_cast <;> ring)
    rw [h1]
    change h i _ = h i (angleChange (-1) 0 0 (-1) _)
    rw [angleChange_neg_one_neg_one, ← Complex.exp_conj]
    simp

/-- Property. Mirror images: if `M` is the surgery on the link `L` of `Y` with coefficients
`p / q`, then `M` with the opposite orientation is the surgery on the same link of `Y` with the
opposite orientation, along the conjugate tube, with the opposite coefficients `-p / q`. -/
theorem isOrientedDehnSurgery_mirror {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
    {oM : Manifold.Orientation I' M} (h : IsOrientedDehnSurgery oY T p q oM) :
    IsOrientedDehnSurgery (-oY) T.conj (-p) q (-oM) := by
  obtain ⟨hM, hT, e, h, r, s, he, hes, ⟨oU, hU, heo⟩, hhs, hho, hcov, hdet, hcompat⟩ := h
  refine ⟨hM, fun i => Knot.Tube.conj_preserves_neg (hT i), e,
    fun i x => h i (angleChange (-1) 0 0 1 x), r, -s, he, hes,
    ⟨-oU, Manifold.Orientation.preserves_neg_neg_iff.2 hU,
      Manifold.Orientation.preserves_neg_neg_iff.2 heo⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hhs i).comp (angleChange (-1) 0 0 1).contDiff.contMDiff
  · intro i x
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hho i _))
      (preservesAt_neg_angleChange (by norm_num) x) ((hhs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 1).differentiableAt.mdifferentiableAt
  · rw [← hcov]
    congr 1
    ext m
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, x, rfl⟩
      exact ⟨i, _, rfl⟩
    · rintro ⟨i, x, rfl⟩
      exact ⟨i, angleChange (-1) 0 0 1 x, by
        rw [angleChange_neg_one_one, angleChange_neg_one_one]; simp⟩
  · intro i
    simp only [Pi.neg_apply]
    linarith [hdet i]
  · intro i y t u θ hy
    have h1 := hcompat i y (-t) u θ (by
      rw [hy, Knot.Tube.conj_apply, ← Complex.exp_conj]
      simp only [Pi.neg_apply, Int.cast_neg]
      congr 3
      · ring
      · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring)
    rw [h1]
    change h i _ = h i (angleChange (-1) 0 0 1 _)
    rw [angleChange_neg_one_one]

/-- Property. Change of parallel: the coefficients are measured against the parallels of the
tube.  For the tube twisted `k i` times around the `i`-th component, whose parallels wind `k i`
more times around the components, the surgery with coefficients `p i / q i` is the surgery with
coefficients `(p i + k i * q i) / q i` for the tube itself. -/
theorem isOrientedDehnSurgery_twist_iff (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (k p q : Fin n → ℤ)
    (oM : Manifold.Orientation I' M) :
    IsOrientedDehnSurgery oY (T.twist k) p q oM ↔
      IsOrientedDehnSurgery oY T (fun i => p i + k i * q i) q oM := by
  have key : ∀ (i : Fin n) (r s : ℤ) (t u θ : ℝ),
      T.twist k i ((q i : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      T i ((q i : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + ((((p i + k i * q i : ℤ) : ℝ) * θ +
          ((r + k i * s : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    intro i r s t u θ
    rw [Knot.Tube.twist_apply, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  constructor
  · rintro ⟨hM, hT, e, h, r, s, he, hes, hor, hhs, hho, hcov, hdet, hcompat⟩
    refine ⟨hM, (twist_preservesOrientation_iff oY T k).1 hT, e, h, fun i => r i + k i * s i, s,
      he, hes, hor, hhs, hho, hcov, fun i => ?_, fun i y t u θ hy => ?_⟩
    · have := hdet i
      simp only
      linarith
    · exact hcompat i y t u θ (by rw [hy, key])
  · rintro ⟨hM, hT, e, h, r, s, he, hes, hor, hhs, hho, hcov, hdet, hcompat⟩
    refine ⟨hM, (twist_preservesOrientation_iff oY T k).2 hT, e, h, fun i => r i - k i * s i, s,
      he, hes, hor, hhs, hho, hcov, fun i => ?_, fun i y t u θ hy => ?_⟩
    · have := hdet i
      simp only at this ⊢
      linarith
    · refine hcompat i y t u θ ?_
      rw [hy, key]
      simp

/-- Property. Surgery along a framing. In a surgery with all coefficients `0 / 1` the meridian
circles of the new solid tori are glued to the parallels of the tube: the parallel
`θ ↦ T i (θ, exp u)` of the `i`-th component is carried to the circle
`θ ↦ h i (0, exp (u + θ * I))` of radius `exp u` in a meridian disc of the `i`-th new solid
torus. -/
theorem exists_meridian_eq_parallel_of_zero_surgery {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {oM : Manifold.Orientation I' M}
    (h : IsOrientedDehnSurgery oY T 0 1 oM) :
    ∃ (e : L.complement → M) (h' : Fin n → ℝ × ℂ → M), Topology.IsOpenEmbedding e ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) I' ∞ (h' i)) ∧
      (Set.range e ∪ ⋃ i, Set.range (h' i)) = Set.univ ∧
      ∀ (i : Fin n) (y : L.complement) (u θ : ℝ), (y : Y) = T i (θ, Complex.exp u) →
        e y = h' i (0, Complex.exp (u + θ * Complex.I)) := by
  obtain ⟨-, -, e, h, r, s, he, -, -, hhs, -, hcov, -, hglue⟩ := h
  refine ⟨e, h, he, hhs, hcov, fun i y u θ hy => ?_⟩
  refine hglue i y 0 u θ ?_
  rw [hy]
  simp

/-- Property. Integral surgery is surgery along a framing: the surgery with integral
coefficients `k i / 1` along the tube `T` is the surgery with coefficients `0 / 1` along the
tube twisted `k i` times around the `i`-th component, in which the new meridians are glued to
the parallels of the twisted tube. -/
theorem isOrientedDehnSurgery_integral_iff (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (k : Fin n → ℤ)
    (oM : Manifold.Orientation I' M) :
    IsOrientedDehnSurgery oY T k 1 oM ↔ IsOrientedDehnSurgery oY (T.twist k) 0 1 oM := by
  rw [isOrientedDehnSurgery_twist_iff]
  have hk : (fun i => (0 : Fin n → ℤ) i + k i * (1 : Fin n → ℤ) i) = k := by
    funext i
    simp
  rw [hk]

/-- Example. Surgery with coefficient `p / q` on the great circle of the 3-sphere, along its
standard tube with `k` twists, gives the 3-sphere back whenever `p + k * q = 1`: for instance the
coefficient `0 / 1` along the tube with one twist, or `3 / -1` along the tube with two twists. -/
theorem unknot_surgery_twisted (k p q : ℤ) (h : p + k * q = 1) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube k) (fun _ => p)
      (fun _ => q) (Manifold.sphereOrientation 3) := by
  rw [Knot.SphereTube.tube_eq_twist, isOrientedDehnSurgery_twist_iff]
  simp only [h]
  exact unknot_surgery_sphere q

/-- Property. The relation does not see the result beyond orientation-preserving diffeomorphism:
a manifold that receives an orientation-preserving diffeomorphism from the result of a surgery is
a result of the same surgery. -/
theorem isOrientedDehnSurgery_of_diffeomorph {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} {oM : Manifold.Orientation I' M} {oM'' : Manifold.Orientation I'' M''}
    (h : IsOrientedDehnSurgery oY T p q oM) (φ : M ≃ₘ⟮I', I''⟯ M'') (hφ : oM.Preserves oM'' φ) :
    IsOrientedDehnSurgery oY T p q oM'' := by
  obtain ⟨hM, hT, e, h, r, s, he, hes, ⟨oU, hU, heo⟩, hhs, hho, hcov, hdet, hcompat⟩ := h
  have hφd : ∀ m, MDifferentiableAt I' I'' φ m := fun m =>
    φ.contMDiff.mdifferentiableAt (by simp)
  refine ⟨φ.toHomeomorph.t2Space, hT, φ ∘ e, fun i => φ ∘ h i, r, s,
    φ.toHomeomorph.isOpenEmbedding.comp he, φ.contMDiff.comp hes,
    ⟨oU, hU, fun y => Manifold.Orientation.PreservesAt.comp (hφ _) (heo y) (hφd _)
      (hes.mdifferentiableAt (by simp))⟩,
    fun i => φ.contMDiff.comp (hhs i),
    fun i x => Manifold.Orientation.PreservesAt.comp (hφ _) (hho i x) (hφd _)
      ((hhs i).mdifferentiableAt (by simp)), ?_, hdet,
    fun i y t u θ hy => congrArg φ (hcompat i y t u θ hy)⟩
  ext m
  simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_univ, iff_true,
    Function.comp_apply]
  have hm : φ.symm m ∈ Set.range e ∪ ⋃ i, Set.range (h i) := by
    rw [hcov]
    trivial
  rcases hm with ⟨y, hy⟩ | hm
  · exact Or.inl ⟨y, by rw [hy]; simp⟩
  · obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 hm
    exact Or.inr ⟨i, x, by rw [hx]; simp⟩

section ThreeManifolds

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']

/-- Property. The result of an oriented surgery is unique up to orientation-preserving
diffeomorphism: two oriented 3-manifolds obtained from `(Y, oY)` by the surgery with the same
coefficients along the same tube are related by a diffeomorphism that preserves orientation.
So the choices of the embedding, of the solid tori and of the integers `r i`, `s i` in the
relation do not matter. -/
theorem exists_diffeomorph_of_isOrientedDehnSurgery {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
    {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}
    (h : IsOrientedDehnSurgery oY T p q oN) (h' : IsOrientedDehnSurgery oY T p q oN') :
    ∃ φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' φ := by
  obtain ⟨hN, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h
  obtain ⟨hN', -, e', h', r', s', he', hes', heo', hhs', hho', hcov', hdet', hglue'⟩ := h'
  obtain ⟨φ, hφ, -⟩ := SurgeryData.exists_diffeomorph he hes heo hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
    he' hes' heo' hhs' (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho' i x))
    hcov' hdet' hglue'
  exact ⟨φ, hφ⟩

/-- Link with `Manifold3.IsDehnSurgery`. An oriented Dehn surgery on a second countable manifold
is a Dehn surgery of the underlying spaces: a manifold obtained from `Y` by oriented surgery with
coefficients `p i / q i` along the tube `T` is obtained from the exterior of the link, a
topological 3-manifold with boundary, by Dehn filling along the curves of slope `p i / q i` on
the boundary tori of `T`. -/
theorem isDehnSurgery_of_isOrientedDehnSurgery [SecondCountableTopology Y]
    {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsOrientedDehnSurgery oY T p q oN) :
    IsDehnSurgery T p q N := by
  obtain ⟨hN, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h
  exact SurgeryData.isDehnSurgery he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Property. The new solid tori are embedded and disjoint: the result of a surgery contains a
link with as many components, the cores of the new solid tori, with a tube that preserves
orientation, and the complement of this dual link is homeomorphic to the complement of the
link on which the surgery was done. -/
theorem exists_dual_tube_of_isOrientedDehnSurgery {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsOrientedDehnSurgery oY T p q oN) :
    ∃ (K : Knot.Link (𝓡 3) N n) (T' : Knot.Tube K),
      T'.PreservesOrientation oN ∧ Nonempty (L.complement ≃ₜ ↥(K.carrierᶜ)) := by
  obtain ⟨hN, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h
  obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hfun : ∀ i, T' i = h i := fun i => funext (hT' i)
  refine ⟨K, T', fun i => by rw [hfun i]; exact hho i, ?_⟩
  have hrange : Set.range e = K.carrierᶜ := by
    ext m
    have hmem : m ∈ K.carrierᶜ ↔ ∀ i t, K i t ≠ m := by
      simp [Knot.Link.carrier]
    rw [hmem]
    constructor
    · rintro ⟨y, rfl⟩ i t hK
      refine SurgeryData.core_notMem_range he.isInducing (fun i => (hhs i).continuous) hglue i t
        ⟨y, ?_⟩
      rw [← hK, ← T'.core, hT']
    · intro hm
      have hm' : m ∈ Set.range e ∪ ⋃ i, Set.range (h i) := by
        rw [hcov]
        trivial
      rcases hm' with hm' | hm'
      · exact hm'
      · obtain ⟨i, ⟨t, w⟩, rfl⟩ := Set.mem_iUnion.1 hm'
        by_cases hw : w = 0
        · subst hw
          exact absurd (by rw [← T'.core, hT']) (hm i t)
        · exact SurgeryData.apply_mem_range hglue i t hw
  exact ⟨he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

/-- Property. The relation in embedded form: nothing is lost by not asking the maps `h i` of the
relation to be periodic, injective or to have disjoint images, because the other conditions
force it.  `(N, oN)` is obtained from `(Y, oY)` by the surgery exactly when `N` contains a link
`K` with a tube `T'` that preserves orientation (the new solid tori, embedded and pairwise
disjoint, with cores the components of `K`) and an open embedding of the complement of `L` onto
the complement of `K`, smooth and orientation preserving, which carries the punctured tube of
`T` around the `i`-th component of `L` to the punctured tube of `T'` around the `i`-th component
of `K` by the change of angular coordinates of the relation. -/
theorem isOrientedDehnSurgery_iff_exists_dual_tube (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (p q : Fin n → ℤ)
    (oN : Manifold.Orientation (𝓡 3) N) :
    IsOrientedDehnSurgery oY T p q oN ↔
      T2Space N ∧ T.PreservesOrientation oY ∧
      ∃ (K : Knot.Link (𝓡 3) N n) (T' : Knot.Tube K) (e : L.complement → N)
        (r s : Fin n → ℤ),
        T'.PreservesOrientation oN ∧ Topology.IsOpenEmbedding e ∧
        ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
        (∃ oU : Manifold.Orientation (𝓡 3) L.complement,
          oU.Preserves oY Subtype.val ∧ oU.Preserves oN e) ∧
        Set.range e = K.carrierᶜ ∧
        (∀ i, s i * p i - q i * r i = 1) ∧
        ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
          (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
            Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
          e y = T' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  constructor
  · rintro ⟨hN, hT, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩
    obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
    have hfun : ∀ i, T' i = h i := fun i => funext (hT' i)
    refine ⟨hN, hT, K, T', e, r, s, fun i => by rw [hfun i]; exact hho i, he, hes, heo, ?_, hdet,
      fun i y t u θ hy => by rw [hT']; exact hglue i y t u θ hy⟩
    ext m
    have hmem : m ∈ K.carrierᶜ ↔ ∀ i t, K i t ≠ m := by
      simp [Knot.Link.carrier]
    rw [hmem]
    constructor
    · rintro ⟨y, rfl⟩ i t hK
      refine SurgeryData.core_notMem_range he.isInducing (fun i => (hhs i).continuous) hglue i t
        ⟨y, ?_⟩
      rw [← hK, ← T'.core, hT']
    · intro hm
      have hm' : m ∈ Set.range e ∪ ⋃ i, Set.range (h i) := by
        rw [hcov]
        trivial
      rcases hm' with hm' | hm'
      · exact hm'
      · obtain ⟨i, ⟨t, w⟩, rfl⟩ := Set.mem_iUnion.1 hm'
        by_cases hw : w = 0
        · subst hw
          exact absurd (by rw [← T'.core, hT']) (hm i t)
        · exact SurgeryData.apply_mem_range hglue i t hw
  · rintro ⟨hN, hT, K, T', e, r, s, hT', he, hes, heo, hrange, hdet, hglue⟩
    refine ⟨hN, hT, e, fun i => T' i, r, s, he, hes, heo, fun i => T'.contMDiff_self i, hT', ?_,
      hdet, hglue⟩
    refine Set.eq_univ_of_forall fun m => ?_
    by_cases hm : m ∈ K.carrier
    · obtain ⟨i, t, rfl⟩ : ∃ i t, K i t = m := by
        simpa [Knot.Link.carrier] using hm
      exact Or.inr (Set.mem_iUnion.2 ⟨i, (t, 0), T'.core i t⟩)
    · exact Or.inl (hrange ▸ hm)

/-- Property. Oriented surgery on a compact manifold gives a compact manifold. -/
theorem compactSpace_of_isOrientedDehnSurgery [CompactSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsOrientedDehnSurgery oY T p q oN) : CompactSpace N := by
  obtain ⟨hN, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h
  exact SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Non-example. Euclidean 3-space is not the result of an oriented surgery on a compact
manifold, whatever the link, the tube, the coefficients and the orientations. -/
theorem not_isOrientedDehnSurgery_euclideanSpace [CompactSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} (oM : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsOrientedDehnSurgery oY T p q oM := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3))
    (isCompact_univ_iff.2 (compactSpace_of_isOrientedDehnSurgery h))

/-- Value. The oriented 3-manifolds obtained from the 3-sphere by the surgery with coefficient
`1 / k` on the great circle, along its standard tube, are exactly those which receive an
orientation-preserving diffeomorphism from the 3-sphere. -/
theorem unknot_surgery_sphere_iff (k : ℤ) (oN : Manifold.Orientation (𝓡 3) N) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) (fun _ => 1)
        (fun _ => k) oN ↔
      ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        (Manifold.sphereOrientation 3).Preserves oN φ :=
  ⟨fun h => exists_diffeomorph_of_isOrientedDehnSurgery (unknot_surgery_sphere k) h,
    fun ⟨φ, hφ⟩ => isOrientedDehnSurgery_of_diffeomorph (unknot_surgery_sphere k) φ hφ⟩

/-- Value. A manifold obtained from the 3-sphere by the surgery with coefficient `0 / 1` on the
great circle, along its standard tube, is homeomorphic to `S¹ × S²`. -/
theorem nonempty_homeomorph_of_zero_surgery_unknot {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (fun _ => 0) (fun _ => 1) oN) :
    Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ N) :=
  Surgery.Unknot.isDehnSurgery_tube_zero.nonempty_homeomorph
    (isDehnSurgery_of_isOrientedDehnSurgery h)

/-- Non-example. The surgery with coefficient `0 / 1` on the great circle of the 3-sphere, along
its untwisted standard tube, does not give the 3-sphere back, whatever the orientations: the
coefficients `1 / 0` and `0 / 1` are not interchangeable.  Along the tube with one twist the
same coefficient does give the 3-sphere, by `unknot_surgery_twisted`. -/
theorem not_zero_surgery_unknot_sphere
    (o o' : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => 0) (fun _ => 1) o' := fun h =>
  Surgery.Unknot.not_isDehnSurgery_tube_zero_sphere (isDehnSurgery_of_isOrientedDehnSurgery h)

/-- Value. Surgery on the great circle of the 3-sphere along its untwisted standard tube, with a
coefficient `0 / q`, never gives an integral homology sphere: the angular coordinate around the
great circle extends to a map of the new manifold to the circle under which the new core winds
once, so the first homology of the new manifold is not trivial. -/
theorem not_isIntegralHomologySphere_of_zero_surgery
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N} {q : ℤ}
    (h : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => 0) (fun _ => q) oN) :
    ¬ IsIntegralHomologySphere (𝓡 3) N := by
  obtain ⟨-, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := h
  exact SurgeryData.not_isIntegralHomologySphere_unknot rfl he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Value. More generally, surgery with coefficient `p / q` on the great circle along its
standard tube with `k` twists never gives an integral homology sphere when `p + k * q = 0`,
while it gives the 3-sphere when `p + k * q = 1`. -/
theorem not_isIntegralHomologySphere_of_surgery_twisted
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N} {k p q : ℤ} (hpq : p + k * q = 0)
    (h : IsOrientedDehnSurgery o (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) oN) :
    ¬ IsIntegralHomologySphere (𝓡 3) N := by
  rw [Knot.SphereTube.tube_eq_twist, isOrientedDehnSurgery_twist_iff] at h
  simp only [hpq] at h
  exact not_isIntegralHomologySphere_of_zero_surgery h

/-- Value. The surgery with coefficient `p / q` on the great circle of the 3-sphere, along its
standard tube with `k` twists, gives the 3-sphere back, with its standard orientation, exactly
when `p + k * q` is `1` or `-1`. -/
theorem unknot_surgery_twisted_sphere_iff (k p q : ℤ) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube k) (fun _ => p)
        (fun _ => q) (Manifold.sphereOrientation 3) ↔ p + k * q = 1 ∨ p + k * q = -1 := by
  constructor
  · intro h
    exact (Surgery.Unknot.isDehnSurgery_tube_sphere_iff k p q).1
      (isDehnSurgery_of_isOrientedDehnSurgery h)
  · rintro (h | h)
    · exact unknot_surgery_twisted k p q h
    · have h1 := isOrientedDehnSurgery_neg
        (unknot_surgery_twisted k (-p) (-q) (by linarith))
      have h2 : (-fun _ : Fin 1 => -p) = fun _ => p := by
        funext i
        simp
      have h3 : (-fun _ : Fin 1 => -q) = fun _ => q := by
        funext i
        simp
      rwa [h2, h3] at h1

/-- Value. The fundamental group of a manifold obtained from the 3-sphere by the surgery with
coefficient `p / q` on the great circle, along its standard tube with `k` twists, is cyclic of
order `|p + k * q|`, and infinite cyclic when `p + k * q = 0`. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_surgery_unknot
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N} {k p q : ℤ}
    (h : IsOrientedDehnSurgery o (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) oN) (x : N) :
    Nonempty (FundamentalGroup N x ≃* Multiplicative (ZMod (p + k * q).natAbs)) :=
  Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube
    (isDehnSurgery_of_isOrientedDehnSurgery h) x

/-- Value. A manifold obtained from the 3-sphere by the surgery with coefficient `p / q`,
`p ≥ 1`, on the great circle along its untwisted standard tube is homeomorphic to the lens
space `L(p, q)`. -/
theorem nonempty_homeomorph_lensSpace_of_surgery_unknot (p : ℕ) (hp : 0 < p) (q : ℤ)
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q) oN) :
    Nonempty (Manifold3.LensSpace p q ≃ₜ N) := by
  have hpq : IsCoprime (p : ℤ) q := isCoprime_of_isOrientedDehnSurgery h 0
  have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling 0 (p : ℤ) q).1
    (isDehnSurgery_of_isOrientedDehnSurgery h)
  simp only [zero_mul, add_zero] at h1
  exact (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p hp q hpq).1 h1

/-- Example. The surgeries with coefficients `-5/2` and `-5/3` on the great circle, along its
untwisted standard tube, give the lens spaces `L(5, 2)` and `L(5, 3)`, and these are
homeomorphic: two different coefficients on one knot can give the same manifold. -/
theorem nonempty_homeomorph_of_surgery_unknot_five
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}
    (h : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => -5) (fun _ => 2) oN)
    (h' : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => -5) (fun _ => 3) oN') :
    Nonempty (Manifold3.LensSpace 5 2 ≃ₜ N) ∧ Nonempty (Manifold3.LensSpace 5 3 ≃ₜ N') ∧
      Nonempty (N ≃ₜ N') := by
  have key : ∀ a b : ℤ, a ≡ -b [ZMOD ((5 : ℕ) : ℤ)] →
      Nonempty (Manifold3.LensSpace 5 a ≃ₜ Manifold3.LensSpace 5 b) := fun a b hab =>
    (ComplexSphere.exists_homeomorph_of_modEq_neg (f := Manifold3.LensSpace.mk 5 b)
      (g := Manifold3.LensSpace.mk 5 a) isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
      (Circle.exp_two_pi_div_pow_self 5) (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid 5 b))
      (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid 5 a)) hab).elim fun e _ => ⟨e.symm⟩
  have h1 : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => ((5 : ℕ) : ℤ))
      (fun _ => -2) oN := by
    have h2 := isOrientedDehnSurgery_neg h
    have e1 : (-fun _ : Fin 1 => (-5 : ℤ)) = fun _ => ((5 : ℕ) : ℤ) := by funext i; simp
    have e2 : (-fun _ : Fin 1 => (2 : ℤ)) = fun _ => -2 := by funext i; simp
    rwa [e1, e2] at h2
  have h1' : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => ((5 : ℕ) : ℤ))
      (fun _ => -3) oN' := by
    have h2 := isOrientedDehnSurgery_neg h'
    have e1 : (-fun _ : Fin 1 => (-5 : ℤ)) = fun _ => ((5 : ℕ) : ℤ) := by funext i; simp
    have e2 : (-fun _ : Fin 1 => (3 : ℤ)) = fun _ => -3 := by funext i; simp
    rwa [e1, e2] at h2
  obtain ⟨e⟩ := nonempty_homeomorph_lensSpace_of_surgery_unknot 5 (by norm_num) (-2) h1
  obtain ⟨e'⟩ := nonempty_homeomorph_lensSpace_of_surgery_unknot 5 (by norm_num) (-3) h1'
  obtain ⟨a⟩ := key 2 (-2) (by decide)
  obtain ⟨a'⟩ := key 3 (-3) (by decide)
  obtain ⟨b⟩ : Nonempty (Manifold3.LensSpace 5 (-2) ≃ₜ Manifold3.LensSpace 5 (-3)) :=
    (ComplexSphere.exists_homeomorph_of_mul_modEq_one (f := Manifold3.LensSpace.mk 5 (-2))
      (g := Manifold3.LensSpace.mk 5 (-3)) isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
      (Circle.exp_two_pi_div_pow_self 5) (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid 5 (-2)))
      (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid 5 (-3))) (by decide)).elim fun e _ => ⟨e⟩
  exact ⟨⟨a.trans e⟩, ⟨a'.trans e'⟩, ⟨(e.symm.trans b).trans e'⟩⟩

/-- Property. Exchange of the two solid tori of the 3-sphere. The complement of the great circle
is a solid torus as well, so a manifold obtained by surgery on the great circle is a union of
two solid tori, either of which can be taken for the new one. Hence, along the untwisted
standard tube, the surgeries with coefficients `p / q` and `p / q'` give the same oriented
manifolds whenever `q q' ≡ 1` modulo `p`. -/
theorem isOrientedDehnSurgery_unknot_iff_of_mul_modEq_one
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N} {p q q' : ℤ} (hqq : q * q' ≡ 1 [ZMOD p]) :
    IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q) oN ↔
      IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q') oN := by
  have key : ∀ {a b : ℤ}, a * b ≡ 1 [ZMOD p] →
      IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => a) oN →
      IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => b) oN := by
    intro a b hab h
    obtain ⟨hN, hT, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h
    have hd : s 0 * p - a * r 0 = 1 := hdet 0
    obtain ⟨k, hk⟩ : ∃ k : ℤ, b = -(r 0 + k * p) := by
      have h1 : p ∣ a * (b + r 0) := by
        have h2 : p ∣ a * b - 1 := Int.modEq_iff_dvd.1 hab.symm
        have h3 : a * (b + r 0) = (a * b - 1) + s 0 * p := by linear_combination -hd
        rw [h3]
        exact dvd_add h2 (dvd_mul_left _ _)
      have hcop : IsCoprime p a := ⟨s 0, -r 0, by linear_combination hd⟩
      obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left h1
      exact ⟨-c, by linear_combination hc⟩
    have := hN
    obtain ⟨h₁, hhs₁, hho₁, hcov₁, hglue₁⟩ :=
      SurgeryData.exists_add_mul (fun _ => k) hhs hho hcov hglue
    have hdet₁ : ∀ i : Fin 1, (s i + k * a) * p - a * (r i + k * p) = 1 := fun i => by
      linear_combination hdet i
    obtain ⟨e', h', he', hes', heo', hhs', hho', hcov', hglue'⟩ :=
      SurgeryData.exists_exchange (p := fun _ => p) (q := fun _ => a)
        (r := fun i => r i + k * p) (s := fun i => s i + k * a) UnknotSurgery.range_complTube
        UnknotSurgery.tube_eq_complTube (hT 0) he hes heo hhs₁ hho₁ hcov₁ hdet₁ hglue₁
    have hb : (fun _ : Fin 1 => b) = -fun i => r i + k * p := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simpa using hk
    rw [hb]
    refine ⟨hN, hT, e', h', -fun _ => a, fun i => s i + k * a, he', hes', heo', hhs', hho',
      hcov', fun i => ?_, hglue'⟩
    simp only [Pi.neg_apply]
    linear_combination hdet i
  exact ⟨key hqq, key (by rwa [mul_comm] at hqq)⟩

/-- Example. The surgeries with coefficients `-5/2` and `-5/3` on the great circle, along its
untwisted standard tube, give the same oriented manifold: two manifolds obtained by them are
related by a diffeomorphism that preserves orientation. They are the lens spaces `L(5, 2)` and
`L(5, 3)` of `nonempty_homeomorph_of_surgery_unknot_five`, and the diffeomorphism exchanges
the two solid tori. -/
theorem exists_diffeomorph_of_surgery_unknot_five
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}
    (h : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => -5) (fun _ => 2) oN)
    (h' : IsOrientedDehnSurgery o (Knot.SphereTube.tube 0) (fun _ => -5) (fun _ => 3) oN') :
    ∃ φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' φ :=
  exists_diffeomorph_of_isOrientedDehnSurgery
    ((isOrientedDehnSurgery_unknot_iff_of_mul_modEq_one (by decide)).1 h) h'

end ThreeManifolds

section Dual

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Property. Surgery can be undone. If `N` is the surgery on the link `L` of `Y` along the tube
`T` with coefficients `p i / q i`, then the cores of the new solid tori form a link `K` in `N`
with a tube `T'`, and `Y` is the surgery on `K` along `T'` with coefficients `p' i / -q i`, where
`p' i * p i` is congruent to one modulo `q i`: the old solid tori are glued back by the inverse
matrices. -/
theorem exists_dual_surgery {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {p q : Fin n → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsOrientedDehnSurgery oY T p q oN) :
    ∃ (K : Knot.Link (𝓡 3) N n) (T' : Knot.Tube K) (p' : Fin n → ℤ),
      (∀ i, q i ∣ p' i * p i - 1) ∧ IsOrientedDehnSurgery oN T' p' (-q) oY := by
  obtain ⟨-, hT, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h
  obtain ⟨K, T', e', hT', he', hes', heo', hcov', -, hglue'⟩ :=
    SurgeryData.exists_dual he hes heo hhs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have hfun : ∀ i, T' i = h i := fun i => funext (hT' i)
  refine ⟨K, T', s, fun i => ⟨r i, by linear_combination hdet i⟩, inferInstance,
    fun i => by rw [hfun]; exact hho i, e', fun i => T i, -r, p, he', hes', heo',
    fun i => T.contMDiff_self i, hT, hcov', fun i => ?_, hglue'⟩
  simp only [Pi.neg_apply]
  linear_combination hdet i

end Dual

section Compose

variable {N : Type u} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Property. Surgeries compose. If `N` is the surgery on the link `L` of `Y` along the tube `T`
with coefficients `p i / q i`, then the cores of the new solid tori form a link `K` in `N` with a
tube `T'` which preserves orientation, and for suitable integers with
`s i * p i - q i * r i = 1` the surgeries on `K` along `T'` with coefficients `a i / b i` are
exactly the surgeries on `L` along `T` with coefficients
`(p i * a i + r i * b i) / (q i * a i + s i * b i)`: the matrices of the two gluings are
multiplied. -/
theorem exists_dual_tube_surgery_iff {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsOrientedDehnSurgery oY T p q oN) :
    ∃ (K : Knot.Link (𝓡 3) N n) (T' : Knot.Tube K) (r s : Fin n → ℤ),
      (∀ i, s i * p i - q i * r i = 1) ∧ T'.PreservesOrientation oN ∧
      ∀ (P : Type u) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
        [IsManifold (𝓡 3) ∞ P] (oP : Manifold.Orientation (𝓡 3) P) (a b : Fin n → ℤ),
        IsOrientedDehnSurgery oN T' a b oP ↔
          IsOrientedDehnSurgery oY T (fun i => p i * a i + r i * b i)
            (fun i => q i * a i + s i * b i) oP := by
  obtain ⟨-, hT, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h
  obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hK : ∀ i t, K i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov
    hglue hK
  have hfun : ∀ i, T' i = h i := fun i => funext (hT' i)
  have hTo : T'.PreservesOrientation oN := fun i => by rw [hfun]; exact hho i
  have key : ∀ (P : Type u) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
      [IsManifold (𝓡 3) ∞ P] (oP : Manifold.Orientation (𝓡 3) P) (a b : Fin n → ℤ),
      IsOrientedDehnSurgery oN T' a b oP →
        IsOrientedDehnSurgery oY T (fun i => p i * a i + r i * b i)
          (fun i => q i * a i + s i * b i) oP := by
    intro P _ _ _ oP a b hP
    obtain ⟨hP2, -, e', h', r', s', he', hes', heo', hhs', hho', hcov', hdet', hglue'⟩ := hP
    obtain ⟨e'', he'', hes'', heo'', hcov'', hglue''⟩ :=
      SurgeryData.exists_compose he hes heo hglue hr hT' he' hes' heo' hcov' hglue'
    refine ⟨hP2, hT, e'', h', fun i => p i * r' i + r i * s' i,
      fun i => q i * r' i + s i * s' i, he'', hes'', heo'', hhs', hho', hcov'', fun i => ?_,
      hglue''⟩
    linear_combination (s' i * a i - b i * r' i) * hdet i + hdet' i
  refine ⟨K, T', r, s, hdet, hTo, fun P _ _ _ oP a b => ⟨key P oP a b, fun hP => ?_⟩⟩
  have hcop : ∀ i, IsCoprime (a i) (b i) := fun i => by
    obtain ⟨x, y, hxy⟩ := isCoprime_of_isOrientedDehnSurgery hP i
    exact ⟨x * p i + y * q i, x * r i + y * s i, by linear_combination hxy⟩
  obtain ⟨r₂, s₂, hdet₂⟩ := exists_det_eq_one_of_isCoprime hcop
  obtain ⟨oQ, hQ⟩ := exists_isOrientedDehnSurgery oN T' hTo hdet₂
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_isOrientedDehnSurgery (key _ oQ a b hQ) hP
  exact isOrientedDehnSurgery_of_diffeomorph hQ φ hφ

/-- Example. In a general manifold a non-trivial surgery need not change the manifold. The lens
space `L(5, 2)`, with a suitable orientation, contains a knot with a tube along which a surgery
with a coefficient `a / -5`, which is not the trivial coefficient `1 / 0`, gives the oriented
lens space itself. The knot is the core of the new solid torus of the surgery with coefficient
`-5/2` on the great circle of the 3-sphere, and the surgery along it is the surgery with
coefficient `-5/3` on the great circle, which gives the same oriented manifold. -/
theorem exists_nontrivial_surgery_same_manifold :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (K : Knot.Link (𝓡 3) N 1) (T : Knot.Tube K) (a : ℤ),
      Nonempty (Manifold3.LensSpace 5 2 ≃ₜ N) ∧
        IsOrientedDehnSurgery oN T (fun _ => a) (fun _ => -5) oN := by
  obtain ⟨r₀, s₀, hdet₀⟩ := exists_det_eq_one_of_isCoprime
    (p := fun _ : Fin 1 => (-5 : ℤ)) (q := fun _ => 2) fun _ => ⟨1, 3, by norm_num⟩
  obtain ⟨oN, hN⟩ := exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3)
    (Knot.SphereTube.tube 0) (tube_preservesOrientation_sphere 0) hdet₀
  have : T2Space (surgeryRegluing (Knot.SphereTube.tube 0) (fun _ : Fin 1 => (-5 : ℤ))
      (fun _ => 2) r₀ s₀ hdet₀).Space := hN.1
  obtain ⟨K, T', r, s, hdet, hTo, hiff⟩ := exists_dual_tube_surgery_iff hN
  have hd : s 0 * (-5) - 2 * r 0 = 1 := hdet 0
  have hcop : ∀ i : Fin 1, IsCoprime ((fun _ => 1 - r 0) i) ((fun _ => (-5 : ℤ)) i) :=
    fun _ => ⟨4, 1 + 2 * s 0, by linear_combination 2 * hd⟩
  obtain ⟨r₂, s₂, hdet₂⟩ := exists_det_eq_one_of_isCoprime hcop
  obtain ⟨oQ, hQ⟩ := exists_isOrientedDehnSurgery oN T' hTo hdet₂
  have hQ' := (hiff _ oQ (fun _ => 1 - r 0) (fun _ => -5)).1 hQ
  have e1 : (fun i : Fin 1 => (-5 : ℤ) * (1 - r 0) + r i * -5) = fun _ => -5 := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    ring
  have e2 : (fun i : Fin 1 => (2 : ℤ) * (1 - r 0) + s i * -5) = fun _ => 3 := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    linear_combination hd
  rw [e1, e2] at hQ'
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_isOrientedDehnSurgery
    ((isOrientedDehnSurgery_unknot_iff_of_mul_modEq_one (by decide)).1 hQ') hN
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, oN, K, T', 1 - r 0,
    (nonempty_homeomorph_of_surgery_unknot_five hN hQ').1,
    isOrientedDehnSurgery_of_diffeomorph hQ φ hφ⟩

end Compose

/-- Property. The surgery exists exactly when it should: there is an oriented smooth 3-manifold
obtained from `(Y, oY)` by the surgery with coefficients `p i / q i` along the tube `T` if and
only if the tube preserves orientation and `p i`, `q i` are coprime for every component. -/
theorem exists_isOrientedDehnSurgery_iff (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (p q : Fin n → ℤ) :
    (∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
        IsOrientedDehnSurgery oY T p q oN) ↔
      T.PreservesOrientation oY ∧ ∀ i, IsCoprime (p i) (q i) := by
  constructor
  · rintro ⟨N, _, _, _, oN, h⟩
    exact ⟨h.2.1, isCoprime_of_isOrientedDehnSurgery h⟩
  · rintro ⟨hT, hpq⟩
    obtain ⟨r, s, hdet⟩ := exists_det_eq_one_of_isCoprime hpq
    obtain ⟨oM, h⟩ := exists_isOrientedDehnSurgery oY T hT hdet
    exact ⟨(surgeryRegluing T p q r s hdet).Space, inferInstance, inferInstance, inferInstance,
      oM, h⟩

/-- Property. Surgery on a closed oriented 3-manifold gives a closed oriented 3-manifold: for a
tube which preserves orientation and coprime coefficients, some closed oriented 3-manifold is
obtained by the surgery. -/
theorem exists_closed_isOrientedDehnSurgery (Y : BordismB.ClosedOrientedManifold 3)
    {L : Knot.Link (𝓡 3) Y.carrier n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation Y.orientation) {p q : Fin n → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T p q N.orientation :=
  Manifold3.exists_closed_isOrientedDehnSurgery Y T hT hpq

/-- Example. Surgery on an arbitrary link in the 3-sphere, with coefficients referred to the
preferred longitudes: for coprime `p i`, `q i` there are a tube which preserves orientation and
whose parallels are null-homologous in the complements of the components, and a compact oriented
smooth 3-manifold obtained from the 3-sphere by the surgery with coefficients `p i / q i` along
this tube. -/
theorem exists_isOrientedDehnSurgery_sphere_preferred_longitude
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (p q : Fin n → ℤ)
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    ∃ (T : Knot.Tube L) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      (∀ (i : Fin n) (b : ↥(Set.range (L i))ᶜ) (l : Path b b),
        (∀ s : unitInterval, (l s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T i (2 * Real.pi * s, 1)) →
          Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1) ∧
      CompactSpace N ∧ IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oN := by
  obtain ⟨T, -, hT, hl⟩ :=
    exists_tube_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  obtain ⟨N, _, _, _, oN, h⟩ :=
    (exists_isOrientedDehnSurgery_iff (Manifold.sphereOrientation 3) T p q).2 ⟨hT, hpq⟩
  exact ⟨T, N, inferInstance, inferInstance, inferInstance, oN, hl,
    compactSpace_of_isOrientedDehnSurgery h, h⟩

section Homology

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Value. The first integral homology group of a manifold obtained from the 3-sphere by the
surgery with coefficient `p / q` on the great circle, along its standard tube with `k` twists,
is cyclic of order `|p + k * q|`, and infinite cyclic when `p + k * q = 0`. For the untwisted
tube this is `H₁ = ℤ / p`. The homology is Mathlib's singular homology. -/
theorem nonempty_homologyOne_linearEquiv_of_surgery_unknot
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N} {k p q : ℤ}
    (h : IsOrientedDehnSurgery o (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) oN) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)) ≃ₗ[ℤ] ZMod (p + k * q).natAbs) := by
  obtain ⟨hN, hπ⟩ :=
    Surgery.Unknot.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
      ((Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling k p q).1
        (isDehnSurgery_of_isOrientedDehnSurgery h))
  obtain ⟨x⟩ : Nonempty N := inferInstance
  obtain ⟨e⟩ := hπ x
  exact ⟨(Hurewicz.homologyOneEquivOfMulEquiv ULift.moduleEquiv x e).trans
    (TensorProduct.lid ℤ (ZMod (p + k * q).natAbs))⟩

end Homology

/-- Example. Surgery on a knotted circle: the torus knot `T(2, 3)` of the 3-sphere, the trefoil,
has a zero-framed tube which preserves orientation, and the surgery with coefficient `1 / 1`
along this tube exists as an oriented smooth 3-manifold. It is an integral homology sphere which
is not simply connected, so it is not homeomorphic to the 3-sphere; the same surgery on the great
circle gives the 3-sphere back. -/
theorem exists_surgery_trefoil_isIntegralHomologySphere_not_sphere (h : Int.gcd 2 3 = 1) :
    ∃ (T : Knot.Tube (Knot.torusKnot 2 3 h)) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1) (fun _ => 1) oN ∧
        IsIntegralHomologySphere (𝓡 3) N ∧ ¬ SimplyConnectedSpace N ∧
        IsEmpty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨N, _, _, _, _, oN, hs, hH, hsc, hne⟩ :=
    exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h
  exact ⟨_, N, inferInstance, inferInstance, inferInstance, oN,
    Knot.TorusKnotTube.isZeroFramed_tube 2 3 h, hs.2.1, hs, hH, hsc, hne⟩

section KnotsOfTheSphere

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {p q : Fin 1 → ℤ} {oN : Manifold.Orientation (𝓡 3) N}

/-- Value. The first homology of a surgery on any knot of the 3-sphere: for a tube whose parallel
is homologous to `k` times its meridian in the knot complement and for the coefficient `p / q`,
the first singular homology group of the result is cyclic of order `|p + q k|`, and infinite
cyclic when `p + q k = 0`. -/
theorem nonempty_homologyOne_addEquiv_of_surgery_hasFraming
    (h : IsOrientedDehnSurgery o T p q oN) {k : ℤ} (hk : T.HasFraming 0 k) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)) ≃+ ZMod (p 0 + q 0 * k).natAbs) :=
  h.nonempty_homologyOne_addEquiv_zmod hk

/-- Value. For a zero-framed tube of a knot of the 3-sphere, the first homology of the surgery
with coefficient `p / q` is cyclic of order `|p|`: the numerator of the coefficient alone
decides, whatever the knot is. -/
theorem nonempty_homologyOne_addEquiv_of_surgery_zeroFramed
    (h : IsOrientedDehnSurgery o T p q oN) (hT : T.IsZeroFramed) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)) ≃+ ZMod (p 0).natAbs) := by
  have h1 := h.nonempty_homologyOne_addEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0)
  rwa [mul_zero, add_zero] at h1

/-- Property. A surgery on a knot of the 3-sphere along a zero-framed tube is an integral
homology sphere exactly when the coefficient is `± 1 / q`. -/
theorem isIntegralHomologySphere_iff_of_surgery_zeroFramed
    (h : IsOrientedDehnSurgery o T p q oN) (hT : T.IsZeroFramed) :
    IsIntegralHomologySphere (𝓡 3) N ↔ p 0 = 1 ∨ p 0 = -1 :=
  h.isIntegralHomologySphere_iff_of_isZeroFramed hT

end KnotsOfTheSphere

/-- Property. The fundamental group of a surgery on a knot: if `N` is obtained by surgery with
coefficient `p / q` along a tube `T` of a knot `K` with path-connected complement, and `c` is a
loop of the knot complement which runs along the slope, `c t = T (2π q t, e^{2π i p t})`, then
the fundamental group of `N`, at some base point, is the group of the knot modulo the normal
closure of the class of `c`. -/
theorem exists_fundamentalGroup_mulEquiv_quotient_slope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    [PathConnectedSpace K.complement] {p q : Fin 1 → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsOrientedDehnSurgery oY T p q oN) {y : K.complement} (c : Path y y)
    (hc : ∀ t : unitInterval, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I))) :
    ∃ x : N, Nonempty (FundamentalGroup N x ≃* FundamentalGroup K.complement y ⧸
      Subgroup.normalClosure {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)}) :=
  h.exists_mulEquiv_quotient_normalClosure c hc

end Manifold3.OrientedSurgerySanity
