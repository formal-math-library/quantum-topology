/-
Examples for mapping classes: translations of the plane with marked points, the action of the
modular group on the torus, twists and spins of the annulus, and essential and inessential
simple closed curves in the open part of a manifold with marked points.
-/
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.AnnulusRotation
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Lemmas.Surface.TorusMappingClass
import Canon.Lemmas.Torus.Puncture
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Lemmas
import Canon.Surface.Curve
import Canon.Surface.Peripheral
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Surface.Disc
import Canon.Lemmas.Surface.PuncturedDisc
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.Contractible

/-!
# Examples of mapping classes and of essential curves

Explicit diffeomorphisms in the groups `Surface.diffeoGroup o P`, with the isotopies and the
obstructions to isotopy that decide their mapping classes, and explicit simple closed curves
with the reasons why they are essential or not.  Nothing here depends on the Nielsen–Thurston
types of mapping classes.

## Translations of the plane with marked points

The translation `z ↦ z + a` of the complex plane is an orientation-preserving diffeomorphism,
and it is smoothly isotopic to the identity through translations.  When the integers are marked
the translation by `1` preserves the marked points, but no isotopy preserving them joins any of
its non-trivial powers to the identity: along such an isotopy each marked point stays put.

* `Surface.PlaneTranslation.addRight_mem_diffeoGroup`: translations preserving the marked
  points belong to the diffeomorphism group.
* `Surface.PlaneTranslation.smoothIsotopicThrough_addRight`: the isotopy through translations.
* `Surface.PlaneTranslation.apply_eq_of_smoothIsotopicThrough`: an isotopy preserving a totally
  disconnected set of marked points does not move them.
* `Surface.PlaneTranslation.not_smoothIsotopicThrough_addRight_pow`: with the integers marked,
  no non-trivial power of the translation by `1` is isotopic to the identity.

## The modular group and the torus

An integer matrix `A` of determinant `1` acts on the torus `Circle × Circle` by the
diffeomorphism `(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)`, which preserves every
orientation `o` of the torus.  This gives homomorphisms from `SL(2, ℤ)` to the diffeomorphism
group and to the mapping class group of the torus, and the second one is injective.

* `Torus.slDiffeo o`: the homomorphism `SL(2, ℤ) →* Surface.diffeoGroup o ∅`.
* `Torus.modHom o`: the homomorphism `SL(2, ℤ) →* Surface.Mod o ∅`.
* `Torus.homotopic_of_mk_eq_modHom`: every diffeomorphism in the class of `A` is homotopic to the
  linear map of `A`.
* `Torus.modHom_injective`: different matrices give different mapping classes.
* `Torus.catMatrix`, `Torus.twistMatrix`, `Torus.quarterTurnMatrix`: the matrices with rows
  `(2, 1), (1, 1)`, then `(1, 1), (0, 1)`, then `(0, -1), (1, 0)`, with the formulas of their
  diffeomorphisms; the powers of the second are not trivial.

## The boundary twist of the annulus

On the closed annulus `Circle × [0, 1]` the twist by `s` turns rotates the circle at height `t`
by the angle `2π s ρ(t)`, where the smooth profile `ρ` vanishes near `0` and is `1` near `1`
(`Surface.AnnulusTwist.twist s`, in `Canon.Lemmas.Surface.AnnulusTwist`).
For a whole number of turns it fixes the boundary pointwise.  Untwisting is an isotopy to the
identity which rotates the top circle; no isotopy fixing the boundary pointwise exists.

* `Surface.AnnulusTwist.twist_intCast_mem_diffeoGroup`: twists by whole numbers of turns belong
  to the diffeomorphism group, for every orientation.
* `Surface.AnnulusTwist.smoothIsotopicThrough_twist`: every twist is isotopic to the identity
  through orientation-preserving diffeomorphisms.
* `Surface.AnnulusTwist.not_smoothIsotopicThrough_twist`: a twist by a non-zero whole number of
  turns is not isotopic to the identity relative to the boundary.
* `Surface.AnnulusTwist.not_isOfFinOrder_mk_twist`: the class of the twist by one turn has
  infinite order in the mapping class group.

## Fibrewise rotations of the annulus and the spin of its middle band

For a continuous angle function `φ` the fibrewise rotation `Surface.AnnulusSpin.rotation φ`
turns the circle at height `t` of the annulus by the angle `φ t`.  The spin by `s` turns rotates
a band around the middle circle by `s` full turns and fixes both boundary circles.  With the
`n`-th roots of unity marked on the middle circle, the spin by one `n`-th of a turn permutes the
marked points cyclically, as the braid `σ₁ ⋯ σₙ₋₁` rotates the punctures of the disc; its
`n`-th power is a product of twists along the two boundary circles.

* `Surface.AnnulusSpin.rotation_mem_orientationPreserving`: fibrewise rotations with smooth
  angles are orientation-preserving diffeomorphisms.
* `Surface.AnnulusSpin.angle_eq_of_isotopy`: the winding argument for an arc whose two end
  points are fixed along an isotopy.
* `Surface.AnnulusSpin.spin`, `Surface.AnnulusSpin.marked`: the spin and the marked points.
* `Surface.AnnulusSpin.smoothIsotopicThrough_spin_one_div_pow`: the `n`-th power of the spin by
  one `n`-th of a turn is isotopic to the identity, the boundary being free to rotate.
* `Surface.AnnulusSpin.not_isOfFinOrder_mk_spin`: its class has infinite order in the mapping
  class group.

## Essential curves in the open part of a manifold

The reduction curves of a mapping class of a manifold `S` with marked points `P` live in the
space `I.interior S \ P`, and there they are neither contractible nor peripheral.  The namespace
`Surface.EssentialCurve` collects what is needed to decide these conditions in examples.

* Simple closed curves correspond along embeddings, contractible curves and peripheral loops
  along homeomorphisms; when `I.interior S \ P` is all of `S` the three notions may be read in
  `S` itself.
* A compact space has no peripheral loops; in a contractible space every simple closed curve is
  contractible.
* In a compact Hausdorff space a loop which is peripheral in the complement of a point is
  contractible in the whole space.
* A connected set which is a finite union of pairwise disjoint simple closed curves is one
  simple closed curve.
* Torus `Circle × Circle`: the circles `Circle × {s}` and `{s} × Circle` are essential, a small
  round circle in a coordinate disc is contractible, and the union of a meridian and a longitude
  is not a simple closed curve; the quarter turn maps the last two sets onto themselves.
* Torus with the point `(1, 1)` marked: a simple closed curve off that point which is not
  contractible in the torus is essential, and the small round circle about the point is a
  peripheral loop.
* Punctured plane: the unit circle is a peripheral loop which is not contractible.
* Closed annulus `Circle × [0, 1]`: its open part consists of the heights strictly between `0`
  and `1`, and there the core circle is a peripheral loop, being parallel to the boundary.
-/

section MappingClasses

open scoped Manifold ContDiff

namespace Surface.PlaneTranslation

open Set Module

/-- The translation by `a` preserves every constant orientation of the plane, and is smooth with
smooth inverse. -/
theorem addRight_mem_orientationPreserving (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (a : ℂ) :
    Homeomorph.addRight a ∈
      orientationPreserving (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) := by
  have hs : ∀ b : ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => z + b := fun b =>
    (contDiff_id.add contDiff_const).contMDiff
  refine ⟨hs a, ?_, fun z => ?_⟩
  · have e : ((Homeomorph.addRight a).symm : ℂ → ℂ) = fun z : ℂ => z + -a := rfl
    rw [e]
    exact hs (-a)
  · apply Manifold.Orientation.preservesAt_ofModel_of_det_pos
    have hd : fderiv ℝ (Homeomorph.addRight a : ℂ → ℂ) z = ContinuousLinearMap.id ℝ ℂ := by
      have h1 : HasFDerivAt (fun z : ℂ => z + a) (ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).add_const a
      exact h1.fderiv
    rw [hd]
    change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id]
    exact one_pos

/-- A translation of the plane that maps the set of marked points onto itself belongs to the
diffeomorphism group of the plane with these marked points. -/
theorem addRight_mem_diffeoGroup (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (a : ℂ) {P : Set ℂ}
    (hP : (fun z : ℂ => z + a) '' P = P) :
    Homeomorph.addRight a ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) P := by
  refine ⟨⟨addRight_mem_orientationPreserving w a, fun z hz => ?_⟩, hP⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
  exact absurd hz (notMem_empty z)

/-- A translation of the plane is smoothly isotopic to the identity through translations, hence
through every group of homeomorphisms that contains the orientation-preserving
diffeomorphisms. -/
theorem smoothIsotopicThrough_addRight (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (a : ℂ)
    {G : Subgroup (ℂ ≃ₜ ℂ)}
    (hG : orientationPreserving (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ≤ G) :
    SmoothIsotopicThrough 𝓘(ℝ, ℂ) G (Homeomorph.addRight a) 1 := by
  refine ⟨fun t => Homeomorph.addRight ((1 - t) • a),
    fun t => hG (addRight_mem_orientationPreserving w _), ?_, ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 + (1 - p.1) • a :=
      contDiff_snd.add ((contDiff_const.sub contDiff_fst).smul contDiff_const)
    have h2 := h.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  · ext z
    simp
  · ext z
    simp

/-- Along a smooth isotopy through homeomorphisms preserving a totally disconnected set `P`, the
points of `P` do not move: the two ends of the isotopy agree on `P`. -/
theorem apply_eq_of_smoothIsotopicThrough {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {P : Set S}
    (hP : IsTotallyDisconnected P) {G : Subgroup (S ≃ₜ S)} (hG : G ≤ Homeomorph.preserving P)
    {f g : S ≃ₜ S} (h : SmoothIsotopicThrough I G f g) {x : S} (hx : x ∈ P) : f x = g x := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  have hc : Continuous fun t : ℝ => F t x :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hsub : range (fun t : ℝ => F t x) ⊆ P := by
    rintro _ ⟨t, rfl⟩
    have h1 : (F t : S → S) '' P = P := hG (hF t)
    rw [← h1]
    exact mem_image_of_mem _ hx
  exact hP _ hsub (isPreconnected_range hc) (mem_range_self 0) (mem_range_self 1)

/-- The integers form a totally disconnected subset of the plane. -/
theorem isTotallyDisconnected_range_intCast :
    IsTotallyDisconnected (range ((↑) : ℤ → ℂ)) :=
  (countable_range _).isTotallyDisconnected

/-- The translation by `1` maps the integers onto themselves. -/
theorem image_add_one_range_intCast :
    (fun z : ℂ => z + 1) '' range ((↑) : ℤ → ℂ) = range ((↑) : ℤ → ℂ) := by
  ext z
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, by push_cast; rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨((n - 1 : ℤ) : ℂ), ⟨n - 1, rfl⟩, by push_cast; exact sub_add_cancel _ _⟩

/-- With the integers marked, no non-trivial power of the translation by `1` is smoothly isotopic
to the identity through homeomorphisms preserving the marked points: the power moves `0` to
`k`. -/
theorem not_smoothIsotopicThrough_addRight_pow {G : Subgroup (ℂ ≃ₜ ℂ)}
    (hG : G ≤ Homeomorph.preserving (range ((↑) : ℤ → ℂ))) {k : ℕ} (hk : k ≠ 0) :
    ¬ SmoothIsotopicThrough 𝓘(ℝ, ℂ) G (Homeomorph.addRight (1 : ℂ) ^ k) 1 := by
  intro h
  have h0 := apply_eq_of_smoothIsotopicThrough isTotallyDisconnected_range_intCast hG h
    (x := 0) ⟨0, by simp⟩
  have hpow : ∀ (m : ℕ) (z : ℂ), (Homeomorph.addRight (1 : ℂ) ^ m) z = z + m := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [pow_succ]
      change (Homeomorph.addRight (1 : ℂ) ^ m) (z + 1) = _
      rw [ih]
      push_cast
      ring
  rw [hpow] at h0
  have h1 : ((k : ℕ) : ℂ) = 0 := by simpa using h0
  exact hk (by exact_mod_cast h1)

end Surface.PlaneTranslation

namespace Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- The homomorphism from `SL(2, ℤ)` to the group of orientation-preserving diffeomorphisms of
the torus: the matrix `A` goes to `(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)`. -/
noncomputable def slDiffeo :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Surface.diffeoGroup o (∅ : Set (Circle × Circle)) :=
  (monomialHomeo.comp Matrix.SpecialLinearGroup.toGL).codRestrict _
    fun A => monomialHomeo_mem_diffeoGroup o _ A.det_coe

/-- The diffeomorphism of the torus attached to a matrix, in coordinates. -/
theorem slDiffeo_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : Circle × Circle) :
    (slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ A.1 0 0 * x.2 ^ A.1 0 1, x.1 ^ A.1 1 0 * x.2 ^ A.1 1 1) :=
  rfl

/-- The continuous map underlying the diffeomorphism attached to a matrix is its monomial
map. -/
theorem coe_slDiffeo (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)) = monomialMap A.1 :=
  rfl

/-- The homomorphism from `SL(2, ℤ)` to the mapping class group of the torus: the matrix `A` goes
to the class of `(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)`. -/
noncomputable def modHom :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Surface.Mod o (∅ : Set (Circle × Circle)) :=
  (QuotientGroup.mk' _).comp (slDiffeo o)

/-- The mapping class of a matrix is the class of its diffeomorphism. -/
theorem modHom_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    modHom o A = QuotientGroup.mk (slDiffeo o A) :=
  rfl

/-- Every diffeomorphism in the mapping class of the matrix `A` is homotopic to the linear map
of `A`. -/
theorem homotopic_of_mk_eq_modHom {f : Surface.diffeoGroup o (∅ : Set (Circle × Circle))}
    {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h : (QuotientGroup.mk f : Surface.Mod o (∅ : Set (Circle × Circle))) = modHom o A) :
    ((f : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A.1) :=
  (Surface.Mod.mk_eq_mk_iff.1 h).homotopic

/-- Different matrices of `SL(2, ℤ)` give different mapping classes of the torus: the linear
maps of different matrices are not even homotopic. -/
theorem modHom_injective : Function.Injective (modHom o) := by
  refine (injective_iff_map_eq_one (modHom o)).2 fun A hA => ?_
  have h : (QuotientGroup.mk (1 : Surface.diffeoGroup o (∅ : Set (Circle × Circle))) :
      Surface.Mod o (∅ : Set (Circle × Circle))) = modHom o A := by
    rw [hA]
    rfl
  have h1 := homotopic_of_mk_eq_modHom o h
  have h2 : (((1 : Surface.diffeoGroup o (∅ : Set (Circle × Circle))) :
      Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)) =
      monomialMap 1 := by
    rw [monomialMap_one]
    rfl
  rw [h2] at h1
  exact Subtype.ext (monomialMap_homotopic_iff.1 h1).symm

/-- The matrix with rows `(2, 1)` and `(1, 1)`, whose diffeomorphism of the torus is Arnold's cat
map. -/
def catMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The cat map in coordinates: `(z, w) ↦ (z ^ 2 * w, z * w)`. -/
theorem slDiffeo_catMatrix_apply (x : Circle × Circle) :
    (slDiffeo o catMatrix : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ 2 * x.2, x.1 * x.2) := by
  rw [slDiffeo_apply]
  simp [catMatrix]

/-- The trace of the matrix of the cat map is `3`. -/
theorem trace_catMatrix : catMatrix.1.trace = 3 := by
  simp [catMatrix, Matrix.trace_fin_two]

/-- The matrix with rows `(1, 1)` and `(0, 1)`, whose diffeomorphism of the torus is the Dehn
twist along the circle `Circle × {1}`. -/
def twistMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The Dehn twist in coordinates: `(z, w) ↦ (z * w, w)`. -/
theorem slDiffeo_twistMatrix_apply (x : Circle × Circle) :
    (slDiffeo o twistMatrix : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2) := by
  rw [slDiffeo_apply]
  simp [twistMatrix]

/-- The trace of the matrix of the Dehn twist is `2`. -/
theorem trace_twistMatrix : twistMatrix.1.trace = 2 := by
  simp [twistMatrix, Matrix.trace_fin_two]

/-- The `k`-th power of the matrix of the Dehn twist has rows `(1, k)` and `(0, 1)`. -/
theorem twistMatrix_pow (k : ℕ) : (twistMatrix ^ k).1 = !![1, (k : ℤ); 0, 1] := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]
    simp
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    simp [twistMatrix, add_comm]

/-- No positive power of the matrix of the Dehn twist is the identity. -/
theorem twistMatrix_pow_ne_one {k : ℕ} (hk : k ≠ 0) : twistMatrix ^ k ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 1) h
  simp only [twistMatrix_pow, Matrix.SpecialLinearGroup.coe_one] at h1
  simp at h1
  exact hk h1

/-- The matrix with rows `(0, -1)` and `(1, 0)`, whose diffeomorphism of the torus is the quarter
turn. -/
def quarterTurnMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The quarter turn in coordinates: `(z, w) ↦ (w⁻¹, z)`. -/
theorem slDiffeo_quarterTurnMatrix_apply (x : Circle × Circle) :
    (slDiffeo o quarterTurnMatrix : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1) := by
  rw [slDiffeo_apply]
  simp [quarterTurnMatrix]

/-- The trace of the matrix of the quarter turn is `0`. -/
theorem trace_quarterTurnMatrix : quarterTurnMatrix.1.trace = 0 := by
  simp [quarterTurnMatrix, Matrix.trace_fin_two]

end Torus

namespace Surface.AnnulusTwist

open Set

/-- A twist is an orientation-preserving diffeomorphism, for every orientation of the
annulus. -/
theorem twist_mem_orientationPreserving
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) (s : ℝ) :
    twist s ∈ orientationPreserving o :=
  ⟨contMDiff_twist s, contMDiff_twist_symm s, twist_preserves o s⟩

/-- A twist by a whole number of turns belongs to the diffeomorphism group of the annulus
without marked points, for every orientation. -/
theorem twist_intCast_mem_diffeoGroup
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) (n : ℤ) :
    twist n ∈ diffeoGroup o ∅ :=
  ⟨⟨twist_mem_orientationPreserving o n, fun _ hp => twist_intCast_apply_of_mem_boundary n hp⟩,
    Set.image_empty _⟩

/-- Every twist is smoothly isotopic to the identity through orientation-preserving
diffeomorphisms, by untwisting; the stages rotate the top circle, so they do not fix the
boundary. -/
theorem smoothIsotopicThrough_twist
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) (s : ℝ) :
    SmoothIsotopicThrough ((𝓡 1).prod (𝓡∂ 1))
      (orientationPreserving o ⊓ Homeomorph.preserving ∅) (twist s) 1 := by
  refine ⟨fun r => twist ((1 - r) * s),
    fun r => ⟨twist_mem_orientationPreserving o _, Set.image_empty _⟩, ?_, by simp,
    by simp [twist_zero]⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => (1 - p.1) * s) :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).contMDiff.comp contMDiff_fst
  have h2 := contMDiff_twist_joint.comp (h1.prodMk contMDiff_snd)
  exact h2

/-- A twist by a non-zero whole number of turns is not isotopic to the identity through
homeomorphisms that fix the boundary pointwise, by the winding argument
`Surface.AnnulusTwist.eq_zero_of_isotopy_twist`. -/
theorem not_smoothIsotopicThrough_twist
    {G : Subgroup (Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1)}
    (hG : G ≤ Homeomorph.fixing (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)))
    {n : ℤ} (hn : n ≠ 0) :
    ¬ SmoothIsotopicThrough ((𝓡 1).prod (𝓡∂ 1)) G (twist n) 1 := by
  rintro ⟨F, hF, hs, h0, h1⟩
  exact hn (eq_zero_of_isotopy_twist hs.continuous (fun r p hp => hG (hF r) p hp) h0 h1)

/-- The twist by one turn belongs to the diffeomorphism group of the annulus. -/
theorem twist_one_mem_diffeoGroup
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :
    twist 1 ∈ diffeoGroup o ∅ := by
  have h := twist_intCast_mem_diffeoGroup o 1
  rwa [Int.cast_one] at h

/-- The class of the twist by one turn has infinite order in the mapping class group of the
annulus: the isotopies of the mapping class group fix the boundary pointwise, and no such
isotopy undoes a non-trivial power of the twist. -/
theorem not_isOfFinOrder_mk_twist
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :
    ¬ IsOfFinOrder (QuotientGroup.mk ⟨twist 1, twist_one_mem_diffeoGroup o⟩ : Mod o ∅) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_smoothIsotopicToOne] at h
  have e : ((⟨twist 1, twist_one_mem_diffeoGroup o⟩ ^ k : diffeoGroup o ∅) :
      Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) = twist ((k : ℤ) : ℝ) := by
    rw [SubgroupClass.coe_pow, twist_one_pow, Int.cast_natCast]
  rw [e] at h
  exact not_smoothIsotopicThrough_twist (inf_le_left.trans inf_le_right)
    (Int.natCast_ne_zero.2 hk.ne') h

end Surface.AnnulusTwist

namespace Surface.AnnulusSpin

open Set

/-- The powers of a fibrewise rotation are the rotations by the multiples of the angles. -/
theorem rotation_pow (φ : C(ℝ, ℝ)) (k : ℕ) : rotation φ ^ k = rotation (k • φ) := by
  induction k with
  | zero => simp [rotation_zero]
  | succ k ih => rw [pow_succ, ih, ← rotation_add, succ_nsmul]

/-- A smooth fibrewise rotation that is the identity near some point preserves every orientation
of the annulus: it is a diffeomorphism of a connected manifold. -/
theorem rotation_preserves_of_eventuallyEq
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    {φ : C(ℝ, ℝ)} (hφ : ContDiff ℝ ∞ φ) {x₀ : Circle × Icc (0 : ℝ) 1}
    (h : rotation φ =ᶠ[nhds x₀] id) : o.Preserves o (rotation φ) := by
  intro x
  have hd : ∀ {ψ : C(ℝ, ℝ)}, ContDiff ℝ ∞ ψ → ∀ y : Circle × Icc (0 : ℝ) 1,
      MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) (rotation ψ) y :=
    fun hψ y => (contMDiff_rotation hψ).mdifferentiableAt (by simp)
  have hinv : ∀ (ψ : C(ℝ, ℝ)) (y : Circle × Icc (0 : ℝ) 1), rotation (-ψ) (rotation ψ y) = y := by
    intro ψ y
    rw [← Homeomorph.mul_apply, ← rotation_add, neg_add_cancel, rotation_zero,
      Homeomorph.one_apply]
  have hbij : ∀ y, Function.Bijective
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) (rotation φ) y) := fun y =>
    Manifold.bijective_mfderiv_of_inverse (g := rotation (-φ)) (hd hφ y) (hd hφ.neg _)
      (Filter.Eventually.of_forall fun y => hinv φ y)
      (Filter.Eventually.of_forall fun y => by simpa using hinv (-φ) y)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := univ) isPreconnected_univ
    (fun y _ => (contMDiff_rotation hφ).contMDiffAt.of_le (by simp)) (fun y _ => hbij y)
    (mem_univ x₀) ?_ (mem_univ x)
  exact (Manifold.Orientation.preservesAt_id o _).congr_of_eventuallyEq h.symm

/-- A fibrewise rotation whose angle function vanishes near the bottom of the annulus is the
identity near the bottom circle. -/
theorem rotation_eventuallyEq_id_bot {φ : C(ℝ, ℝ)} (h : ∀ t : ℝ, t ≤ 1 / 3 → φ t = 0)
    (z : Circle) : rotation φ =ᶠ[nhds ((z, ⊥) : Circle × Icc (0 : ℝ) 1)] id := by
  have hopen : IsOpen {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) < 1 / 3} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hmem : ((z, ⊥) : Circle × Icc (0 : ℝ) 1) ∈
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) < 1 / 3} := by
    change ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 / 3
    rw [Set.Icc.coe_bot]
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with p hp
  rw [rotation_apply, h _ (le_of_lt hp)]
  simp

/-- A fibrewise rotation whose angle function vanishes near the top of the annulus is the
identity near the top circle. -/
theorem rotation_eventuallyEq_id_top {φ : C(ℝ, ℝ)} (h : ∀ t : ℝ, 2 / 3 ≤ t → φ t = 0)
    (z : Circle) : rotation φ =ᶠ[nhds ((z, ⊤) : Circle × Icc (0 : ℝ) 1)] id := by
  have hopen : IsOpen {p : Circle × Icc (0 : ℝ) 1 | 2 / 3 < (p.2 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hmem : ((z, ⊤) : Circle × Icc (0 : ℝ) 1) ∈
      {p : Circle × Icc (0 : ℝ) 1 | 2 / 3 < (p.2 : ℝ)} := by
    change 2 / 3 < ((⊤ : Icc (0 : ℝ) 1) : ℝ)
    rw [Set.Icc.coe_top]
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with p hp
  rw [rotation_apply, h _ (le_of_lt hp)]
  simp

/-- A smooth fibrewise rotation that is the identity near some point is an
orientation-preserving diffeomorphism, for every orientation of the annulus. -/
theorem rotation_mem_orientationPreserving_of_eventuallyEq
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    {φ : C(ℝ, ℝ)} (hφ : ContDiff ℝ ∞ φ) {x₀ : Circle × Icc (0 : ℝ) 1}
    (h : rotation φ =ᶠ[nhds x₀] id) : rotation φ ∈ orientationPreserving o :=
  ⟨contMDiff_rotation hφ, by
    change ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ((rotation φ)⁻¹ : _ ≃ₜ _)
    rw [rotation_inv]
    exact contMDiff_rotation hφ.neg, rotation_preserves_of_eventuallyEq o hφ h⟩

/-- A fibrewise rotation with a smooth angle function is an orientation-preserving
diffeomorphism, for every orientation of the annulus: it is the product of a rotation that is
the identity near the bottom circle and one that is the identity near the top circle. -/
theorem rotation_mem_orientationPreserving
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    {φ : C(ℝ, ℝ)} (hφ : ContDiff ℝ ∞ φ) : rotation φ ∈ orientationPreserving o := by
  let ρ : C(ℝ, ℝ) := ⟨AnnulusTwist.profile, AnnulusTwist.contDiff_profile.continuous⟩
  have hρ : ContDiff ℝ ∞ ρ := AnnulusTwist.contDiff_profile
  have e : φ = φ * ρ + φ * (1 - ρ) := by
    ext t
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply]
    ring
  rw [e, rotation_add]
  refine mul_mem ?_ ?_
  · refine rotation_mem_orientationPreserving_of_eventuallyEq o (hφ.mul hρ)
      (rotation_eventuallyEq_id_bot (fun t ht => ?_) 1)
    change φ t * AnnulusTwist.profile t = 0
    rw [AnnulusTwist.profile_of_le ht, mul_zero]
  · refine rotation_mem_orientationPreserving_of_eventuallyEq o
      (hφ.mul (contDiff_const.sub hρ)) (rotation_eventuallyEq_id_top (fun t ht => ?_) 1)
    change φ t * (1 - AnnulusTwist.profile t) = 0
    rw [AnnulusTwist.profile_of_ge ht, sub_self, mul_zero]

/-- A fibrewise rotation whose angles at heights `0` and `1` are multiples of a full turn fixes
every boundary point of the annulus. -/
theorem rotation_apply_of_mem_boundary {φ : C(ℝ, ℝ)} (h0 : Circle.exp (φ 0) = 1)
    (h1 : Circle.exp (φ 1) = 1) {p : Circle × Icc (0 : ℝ) 1}
    (hp : p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) : rotation φ p = p := by
  rw [boundary_product] at hp
  obtain ⟨-, h⟩ := hp
  rw [rotation_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp _ = p.1
  rcases h with h | h
  · rw [h, Set.Icc.coe_bot, h0, mul_one]
  · rw [h, Set.Icc.coe_top, h1, mul_one]

/-- Along an isotopy from a fibrewise rotation to the identity whose stages all fix the two
points `(1, a)` and `(1, b)`, the total angle swept by the circle coordinate along the arc from
`(1, a)` to `(1, b)` cannot change: it is `φ b - φ a` for the rotation and `0` for the identity.
So the angle function takes the same value at the heights `a` and `b`. -/
theorem angle_eq_of_isotopy {φ : C(ℝ, ℝ)}
    {F : ℝ → (Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1)}
    (hc : Continuous fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => F p.1 p.2)
    (h0 : F 0 = rotation φ) (h1 : F 1 = 1) {a b : Icc (0 : ℝ) 1}
    (ha : ∀ r, F r (1, a) = (1, a)) (hb : ∀ r, F r (1, b) = (1, b)) : φ b = φ a := by
  let H : C(ℝ × ℝ, Circle) :=
    ⟨fun q => (F q.1 (1, projIcc 0 1 zero_le_one q.2)).1,
      continuous_fst.comp (hc.comp (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_projIcc.comp continuous_snd))))⟩
  have hH : ∀ q : ℝ × ℝ, H q = (F q.1 (1, projIcc 0 1 zero_le_one q.2)).1 := fun _ => rfl
  have hpa : projIcc (0 : ℝ) 1 zero_le_one a = a := projIcc_val zero_le_one a
  have hpb : projIcc (0 : ℝ) 1 zero_le_one b = b := projIcc_val zero_le_one b
  have hHa : ∀ r : ℝ, H (r, a) = 1 := by
    intro r
    rw [hH, hpa, ha r]
  have hHb : ∀ r : ℝ, H (r, b) = 1 := by
    intro r
    rw [hH, hpb, hb r]
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = H q := fun q => congrFun hL q
  have hLc : Continuous L := L.continuous
  have hra : (fun r : ℝ => L (r, a)) = fun _ => L (0, a) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', hHa, hHa]) 0 rfl
  have hrb : (fun r : ℝ => L (r, b)) = fun _ => L (0, b) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', hHb, hHb]) 0 rfl
  have hφa : Circle.exp (φ a) = 1 := by
    have h := hHa 0
    rw [hH, hpa, h0, rotation_apply, one_mul] at h
    exact h
  have h0' : (fun t : ℝ => L (0, t)) =
      fun t => L (0, a) - φ a + φ (projIcc 0 1 zero_le_one t) := by
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun t => ?_) a ?_
    · rw [hL', Circle.exp_add, Circle.exp_sub, hL', hHa, hφa, div_one, one_mul, hH, h0,
        rotation_apply, one_mul]
    · rw [hpa]
      exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)
  have h1' : (fun t : ℝ => L (1, t)) = fun _ => L (1, a) := by
    refine Circle.eq_of_exp_eq (by fun_prop) continuous_const (fun t => ?_) a rfl
    rw [hL', hL', hHa, hH, h1, Homeomorph.one_apply]
  have e1 : L (0, b) = L (0, a) - φ a + φ b := by
    have h := congrFun h0' b
    change L (0, b) = L (0, a) - φ a + φ (projIcc (0 : ℝ) 1 zero_le_one b) at h
    rwa [hpb] at h
  have e2 : L (1, b) = L (1, a) := congrFun h1' b
  have e3 : L (1, a) = L (0, a) := congrFun hra 1
  have e4 : L (1, b) = L (0, b) := congrFun hrb 1
  linarith

/-- The bump profile: a smooth function of the height `t` that vanishes for `t ≤ 1 / 6` and for
`t ≥ 5 / 6`, and is `1` for `1 / 3 ≤ t ≤ 2 / 3`. -/
noncomputable def bump (t : ℝ) : ℝ :=
  Real.smoothTransition (6 * t - 1) * Real.smoothTransition (5 - 6 * t)

/-- The bump profile vanishes up to height `1 / 6`. -/
theorem bump_of_le {t : ℝ} (h : t ≤ 1 / 6) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The bump profile vanishes from height `5 / 6` on. -/
theorem bump_of_ge {t : ℝ} (h : 5 / 6 ≤ t) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := 5 - 6 * t) (by linarith), mul_zero]

/-- The bump profile is `1` at height `1 / 2`. -/
theorem bump_half : bump (1 / 2) = 1 := by
  rw [bump, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

/-- The bump profile is a smooth function. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The spin of the closed annulus `Circle × [0, 1]` by `s` turns: the circle at height `t` is
rotated by the angle `2π s` times the bump profile, so a band around the middle circle is
rotated by `s` full turns while both boundary circles stay fixed. -/
noncomputable def spin (s : ℝ) : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
  rotation ⟨fun t => 2 * Real.pi * s * bump t, continuous_const.mul contDiff_bump.continuous⟩

/-- The formula for the spin. -/
theorem spin_apply (s : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    spin s p = (p.1 * Circle.exp (2 * Real.pi * s * bump p.2), p.2) := rfl

/-- The `k`-th power of the spin by `s` turns is the spin by `k * s` turns. -/
theorem spin_pow (s : ℝ) (k : ℕ) : spin s ^ k = spin (k * s) := by
  rw [spin, rotation_pow]
  congr 1
  ext t
  change k • (2 * Real.pi * s * bump t) = 2 * Real.pi * (k * s) * bump t
  rw [nsmul_eq_mul]
  ring

/-- The points of the middle circle of the annulus whose circle coordinate is an `n`-th root of
unity: `n` marked points, evenly spaced on the circle at height `1 / 2`. -/
def marked (n : ℕ) : Set (Circle × Icc (0 : ℝ) 1) :=
  {p | p.1 ^ n = 1 ∧ (p.2 : ℝ) = 1 / 2}

/-- For `n ≠ 0` the set of marked points is finite. -/
theorem finite_marked {n : ℕ} (hn : n ≠ 0) : (marked n).Finite := by
  have h1 : {w : ℂ | w ^ n = 1}.Finite := by
    refine (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun w hw => ?_
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hw
  have h2 : {z : Circle | z ^ n = 1}.Finite := by
    refine (h1.preimage Circle.coe_injective.injOn).subset fun z hz => ?_
    have h := congrArg (fun w : Circle => (w : ℂ)) (show z ^ n = 1 from hz)
    simpa using h
  refine (h2.image fun z => (z, (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))).subset ?_
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  exact ⟨z, hz, Prod.ext rfl (Subtype.ext ht.symm)⟩

/-- The spin by `s` turns maps the marked points into themselves when `s * n` is a whole
number. -/
theorem spin_mem_marked {n : ℕ} {s : ℝ} {m : ℤ} (hs : s * n = m) {p : Circle × Icc (0 : ℝ) 1}
    (hp : p ∈ marked n) : spin s p ∈ marked n := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, h2⟩
  change (p.1 * Circle.exp (2 * Real.pi * s * bump p.2)) ^ n = 1
  rw [mul_pow, h1, one_mul, h2, bump_half, mul_one, ← Circle.exp_nsmul, nsmul_eq_mul]
  have e : (n : ℝ) * (2 * Real.pi * s) = m * (2 * Real.pi) := by
    rw [← hs]
    ring
  rw [e, Circle.exp_int_mul_two_pi]

/-- The spin by `s` turns belongs to the diffeomorphism group of the annulus with `n` marked
points on the middle circle when `s * n` is a whole number: it fixes both boundary circles and
permutes the marked points. -/
theorem spin_mem_diffeoGroup
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) {n : ℕ} {s : ℝ}
    {m : ℤ} (hs : s * n = m) : spin s ∈ diffeoGroup o (marked n) := by
  refine ⟨⟨rotation_mem_orientationPreserving o (contDiff_const.mul contDiff_bump), fun _ hp =>
    rotation_apply_of_mem_boundary ?_ ?_ hp⟩, ?_⟩
  · change Circle.exp (2 * Real.pi * s * bump 0) = 1
    rw [bump_of_le (by norm_num), mul_zero, Circle.exp_zero]
  · change Circle.exp (2 * Real.pi * s * bump 1) = 1
    rw [bump_of_ge (by norm_num), mul_zero, Circle.exp_zero]
  · refine Set.Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact spin_mem_marked hs hp
    · have hs' : -s * n = (-m : ℤ) := by
        rw [neg_mul, hs, Int.cast_neg]
      refine ⟨spin (-s) p, spin_mem_marked hs' hp, ?_⟩
      rw [spin_apply, spin_apply]
      refine Prod.ext ?_ rfl
      change p.1 * Circle.exp (2 * Real.pi * -s * bump p.2) *
        Circle.exp (2 * Real.pi * s * bump p.2) = p.1
      rw [mul_assoc, ← Circle.exp_add]
      have e : 2 * Real.pi * -s * bump p.2 + 2 * Real.pi * s * bump p.2 = 0 := by ring
      rw [e, Circle.exp_zero, mul_one]

/-- A spin by a whole number of turns is smoothly isotopic to the identity through
orientation-preserving diffeomorphisms that fix every marked point: the stages rotate the parts
of the annulus below and above the middle band until they have caught up with it, so they
rotate both boundary circles. -/
theorem smoothIsotopicThrough_spin_intCast
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) (n : ℕ) (m : ℤ) :
    SmoothIsotopicThrough ((𝓡 1).prod (𝓡∂ 1))
      (orientationPreserving o ⊓ Homeomorph.preserving (marked n)) (spin m) 1 := by
  let Φ : ℝ → C(ℝ, ℝ) := fun r => ⟨fun t => 2 * Real.pi * m * ((1 - r) * bump t + r),
    continuous_const.mul ((continuous_const.mul contDiff_bump.continuous).add continuous_const)⟩
  have hΦ : ∀ r t, Φ r t = 2 * Real.pi * m * ((1 - r) * bump t + r) := fun _ _ => rfl
  refine ⟨fun r => rotation (Φ r), fun r => ⟨rotation_mem_orientationPreserving o
    (contDiff_const.mul ((contDiff_const.mul contDiff_bump).add contDiff_const)), ?_⟩,
    contMDiff_rotation_joint (Φ := Φ) (contDiff_const.mul
      (((contDiff_const.sub contDiff_fst).mul (contDiff_bump.comp contDiff_snd)).add
        contDiff_fst)), ?_, ?_⟩
  · have hfix : ∀ p ∈ marked n, rotation (Φ r) p = p := by
      rintro p ⟨-, h2⟩
      rw [rotation_apply]
      refine Prod.ext ?_ rfl
      have e : Φ r p.2 = m * (2 * Real.pi) := by
        rw [hΦ, h2, bump_half]
        ring
      change p.1 * Circle.exp (Φ r p.2) = p.1
      rw [e, Circle.exp_int_mul_two_pi, mul_one]
    change (rotation (Φ r) : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1) '' marked n =
      marked n
    refine Set.Subset.antisymm ?_ fun p hp => ⟨p, hp, hfix p hp⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [hfix p hp]
    exact hp
  · change rotation (Φ 0) = spin m
    rw [spin]
    congr 1
    ext t
    change 2 * Real.pi * m * ((1 - 0) * bump t + 0) = 2 * Real.pi * m * bump t
    ring
  · refine rotation_eq_one fun t => ?_
    have e : Φ 1 t = m * (2 * Real.pi) := by
      rw [hΦ]
      ring
    rw [e, Circle.exp_int_mul_two_pi]

/-- With `n ≥ 1` marked points on the middle circle, a spin by a non-zero number of turns is not
isotopic to the identity through homeomorphisms that fix the boundary pointwise and preserve the
marked points.  Such an isotopy moves neither the boundary point `(1, 0)` nor the marked point
`(1, 1 / 2)`, so the angle swept along the arc joining them cannot change; it is `2π s` for the
spin and `0` for the identity. -/
theorem not_smoothIsotopicThrough_spin {n : ℕ} (hn : n ≠ 0)
    {G : Subgroup (Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1)}
    (hG : G ≤ Homeomorph.fixing (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) ⊓
      Homeomorph.preserving (marked n)) {s : ℝ} (hs : s ≠ 0) :
    ¬ SmoothIsotopicThrough ((𝓡 1).prod (𝓡∂ 1)) G (spin s) 1 := by
  rintro ⟨F, hF, hsm, h0, h1⟩
  have hc : Continuous fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => F p.1 p.2 := hsm.continuous
  let b : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hb : ((1 : Circle), b) ∈ marked n := ⟨one_pow n, rfl⟩
  have hfixb : ∀ r : ℝ, F r (1, b) = (1, b) := by
    intro r
    have hcr : Continuous fun r : ℝ => F r (1, b) :=
      hc.comp (continuous_id.prodMk continuous_const)
    have hsub : range (fun r : ℝ => F r (1, b)) ⊆ marked n := by
      rintro _ ⟨r, rfl⟩
      have h2 : (F r : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1) '' marked n =
        marked n := (hG (hF r)).2
      rw [← h2]
      exact mem_image_of_mem _ hb
    have h3 := (finite_marked hn).countable.isTotallyDisconnected _ hsub
      (isPreconnected_range hcr) (mem_range_self r) (mem_range_self 1)
    rw [h3, h1, Homeomorph.one_apply]
  have hfixa : ∀ r : ℝ, F r (1, ⊥) = (1, ⊥) := fun r =>
    (hG (hF r)).1 _ (by rw [boundary_product]; exact ⟨mem_univ _, Or.inl rfl⟩)
  have h := angle_eq_of_isotopy hc h0 h1 hfixa hfixb
  change 2 * Real.pi * s * bump (1 / 2) = 2 * Real.pi * s * bump ((⊥ : Icc (0 : ℝ) 1) : ℝ) at h
  rw [Set.Icc.coe_bot, bump_half, bump_of_le (by norm_num), mul_one, mul_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (by positivity)
  · exact hs h

/-- The spin by one `n`-th of a turn belongs to the diffeomorphism group of the annulus with `n`
marked points on the middle circle, which it permutes cyclically. -/
theorem spin_one_div_mem_diffeoGroup
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) {n : ℕ}
    (hn : n ≠ 0) : spin (1 / n) ∈ diffeoGroup o (marked n) :=
  spin_mem_diffeoGroup o (m := 1) (by
    rw [Int.cast_one, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)])

/-- The `n`-th power of the spin by one `n`-th of a turn is isotopic to the identity through
orientation-preserving diffeomorphisms preserving the `n` marked points, the boundary being
free to rotate. -/
theorem smoothIsotopicThrough_spin_one_div_pow
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) {n : ℕ}
    (hn : n ≠ 0) :
    SmoothIsotopicThrough ((𝓡 1).prod (𝓡∂ 1))
      (orientationPreserving o ⊓ Homeomorph.preserving (marked n)) (spin (1 / n) ^ n) 1 := by
  have e : spin (1 / (n : ℝ)) ^ n = spin ((1 : ℤ) : ℝ) := by
    rw [spin_pow, Int.cast_one, mul_one_div, div_self (Nat.cast_ne_zero.2 hn)]
  rw [e]
  exact smoothIsotopicThrough_spin_intCast o n 1

/-- The class of the spin by one `n`-th of a turn has infinite order in the mapping class group
of the annulus with `n ≥ 1` marked points on the middle circle: its `n`-th power is the spin by
one turn, a product of twists along the two boundary circles. -/
theorem not_isOfFinOrder_mk_spin
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) {n : ℕ}
    (hn : n ≠ 0) :
    ¬ IsOfFinOrder (QuotientGroup.mk ⟨spin (1 / n), spin_one_div_mem_diffeoGroup o hn⟩ :
      Mod o (marked n)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_smoothIsotopicToOne] at h
  have e : ((⟨spin (1 / n), spin_one_div_mem_diffeoGroup o hn⟩ ^ k : diffeoGroup o (marked n)) :
      Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) = spin (k * (1 / n)) := by
    rw [SubgroupClass.coe_pow, spin_pow]
  rw [e] at h
  refine not_smoothIsotopicThrough_spin hn (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    ?_ h
  exact mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (one_div_ne_zero (Nat.cast_ne_zero.2 hn))

end Surface.AnnulusSpin

end MappingClasses

section EssentialCurves

open scoped Manifold
open Topology Set

namespace Surface.EssentialCurve

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Transfer along embeddings and homeomorphisms -/

/-- Simple closed curves correspond along an embedding: the image of a set is a simple closed
curve exactly when the set is. -/
theorem isSimpleClosedCurve_image_iff {ι : X → Y} (hι : IsEmbedding ι) (C : Set X) :
    IsSimpleClosedCurve (ι '' C) ↔ IsSimpleClosedCurve C := by
  constructor
  · rintro ⟨γ, hγ, hr⟩
    have hmem : ∀ z, γ z ∈ ι '' C := fun z => hr ▸ mem_range_self z
    choose δ hδC hδ using hmem
    have hcomp : ι ∘ δ = γ := funext hδ
    refine ⟨δ, (IsEmbedding.of_comp_iff hι).1 (hcomp ▸ hγ), ?_⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact hδC z
    · intro hx
      have hx' : ι x ∈ range γ := hr ▸ mem_image_of_mem ι hx
      obtain ⟨z, hz⟩ := hx'
      exact ⟨z, hι.injective ((hδ z).trans hz)⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨ι ∘ γ, hι.comp hγ, range_comp ι γ⟩

/-- A simple closed curve of a subspace is the same as a simple closed curve of the ambient
space that lies in the subspace. -/
theorem isSimpleClosedCurve_image_val_iff {U : Set X} (c : Set ↥U) :
    IsSimpleClosedCurve (Subtype.val '' c) ↔ IsSimpleClosedCurve c :=
  isSimpleClosedCurve_image_iff IsEmbedding.subtypeVal c

/-- Peripheral loops correspond along a homeomorphism. -/
theorem isPeripheralLoop_image_homeomorph_iff (e : X ≃ₜ Y) (C : Set X) :
    IsPeripheralLoop (e '' C) ↔ IsPeripheralLoop C := by
  constructor
  · rintro ⟨φ, hφ, hφC⟩
    refine ⟨e.symm ∘ φ, e.symm.isClosedEmbedding.comp hφ, ?_⟩
    rw [image_comp, hφC, ← image_comp, e.symm_comp_self, image_id]
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨e ∘ φ, e.isClosedEmbedding.comp hφ, image_comp e φ _⟩

/-- A compact space has no peripheral loops: the punctured closed disc is not compact. -/
theorem not_isPeripheralLoop_of_compactSpace [CompactSpace X] (C : Set X) :
    ¬ IsPeripheralLoop C := by
  rintro ⟨f, hf, -⟩
  exact PuncturedDisc.not_compactSpace hf.compactSpace

/-- In a contractible space every simple closed curve is contractible. -/
theorem isContractibleCurve_of_contractibleSpace [ContractibleSpace X] {C : Set X}
    (h : IsSimpleClosedCurve C) : IsContractibleCurve C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨⟨γ, hγ.continuous⟩, hγ, rfl, Circle.nullhomotopic_of_contractibleSpace _⟩

/-- A subset which is the whole space is homeomorphic to the space, by the inclusion. -/
def univHomeomorph {U : Set X} (hU : U = univ) : ↥U ≃ₜ X :=
  (Homeomorph.setCongr hU).trans (Homeomorph.Set.univ X)

/-- The homeomorphism `univHomeomorph` is the inclusion. -/
theorem univHomeomorph_image {U : Set X} (hU : U = univ) (c : Set ↥U) :
    univHomeomorph hU '' c = Subtype.val '' c :=
  rfl

/-- In a subset which is the whole space, contractible curves are those of the space. -/
theorem isContractibleCurve_image_val_iff {U : Set X} (hU : U = univ) (c : Set ↥U) :
    IsContractibleCurve (Subtype.val '' c) ↔ IsContractibleCurve c := by
  rw [← univHomeomorph_image hU, CurveSystem.isContractibleCurve_image_homeomorph_iff]

/-- In a subset which is the whole space, peripheral loops are those of the space. -/
theorem isPeripheralLoop_image_val_iff {U : Set X} (hU : U = univ) (c : Set ↥U) :
    IsPeripheralLoop (Subtype.val '' c) ↔ IsPeripheralLoop c := by
  rw [← univHomeomorph_image hU, isPeripheralLoop_image_homeomorph_iff]

/-- A subset which is the whole compact space is compact as a subspace. -/
theorem compactSpace_of_eq_univ [CompactSpace X] {U : Set X} (hU : U = univ) :
    CompactSpace ↥U :=
  (univHomeomorph hU).symm.compactSpace

/-- A subset which is the whole contractible space is contractible as a subspace. -/
theorem contractibleSpace_of_eq_univ [ContractibleSpace X] {U : Set X} (hU : U = univ) :
    ContractibleSpace ↥U :=
  (univHomeomorph hU).toHomotopyEquiv.contractibleSpace

omit [TopologicalSpace X] in
/-- The image of the preimage of a set under the inclusion of a subset containing it. -/
theorem image_val_preimage {U : Set X} {C : Set X} (hC : C ⊆ U) :
    Subtype.val '' (Subtype.val ⁻¹' C : Set ↥U) = C := by
  rw [Subtype.image_preimage_coe]
  exact inter_eq_right.2 hC

/-- In a compact Hausdorff space, a loop which is peripheral in the complement of a point `p` is
contractible in the whole space: the punctured disc that it bounds closes up at `p`. -/
theorem isContractibleCurve_image_val_of_isPeripheralLoop [CompactSpace X] [T2Space X] {p : X}
    {U : Set X} (hU : U = {p}ᶜ) {c : Set ↥U} (hc : IsPeripheralLoop c) :
    IsContractibleCurve (Subtype.val '' c) := by
  classical
  obtain ⟨f, hf, rfl⟩ := hc
  let F : Metric.closedBall (0 : ℂ) 1 → X := fun z =>
    if h : (z : ℂ) = 0 then p else (f ⟨z, z.2, h⟩ : X)
  have hF0 : ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = 0 → F z = p := fun z h => dif_pos h
  have hF1 : ∀ (z : Metric.closedBall (0 : ℂ) 1) (h : (z : ℂ) ≠ 0),
      F z = (f ⟨z, z.2, h⟩ : X) := fun z h => dif_neg h
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : (z : ℂ) = 0
    · rw [ContinuousAt, hF0 z hz]
      intro V hV
      rw [Filter.mem_map]
      obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.1 hV
      have hK : IsCompact Wᶜ := hWo.isClosed_compl.isCompact
      have hKU : Wᶜ ⊆ U := by
        rw [hU]
        intro x hx hxp
        exact hx (mem_singleton_iff.1 hxp ▸ hpW)
      have hK' : IsCompact (Subtype.val ⁻¹' Wᶜ : Set ↥U) := by
        rw [Subtype.isCompact_iff, image_val_preimage hKU]
        exact hK
      have hT : IsCompact (Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Wᶜ)) : Set ℂ) :=
        (hf.isCompact_preimage hK').image continuous_subtype_val
      have h0 : (0 : ℂ) ∉ Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Wᶜ)) := by
        rintro ⟨w, -, hw⟩
        exact w.2.2 hw
      have hpre : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ⁻¹'
          (Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Wᶜ)))ᶜ ∈ 𝓝 z := by
        apply continuous_subtype_val.continuousAt.preimage_mem_nhds
        rw [hz]
        exact hT.isClosed.isOpen_compl.mem_nhds h0
      refine Filter.mem_of_superset hpre ?_
      intro w hw
      by_cases hw0 : (w : ℂ) = 0
      · rw [mem_preimage, hF0 w hw0]
        exact hWV hpW
      · rw [mem_preimage, hF1 w hw0]
        apply hWV
        by_contra hnot
        exact hw ⟨⟨w, w.2, hw0⟩, hnot, rfl⟩
    · have hopen : IsOpen {w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} :=
        isOpen_ne_fun continuous_subtype_val continuous_const
      have hcont : ContinuousOn F {w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hres : Set.domRestrict {w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} F =
            fun w => (f ⟨w.1, w.1.2, w.2⟩ : X) := by
          funext w
          exact hF1 w.1 w.2
        rw [hres]
        exact continuous_subtype_val.comp (hf.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
      exact hcont.continuousAt (hopen.mem_nhds hz)
  let ψ : Circle → ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) := fun w =>
    ⟨w, (Circle.toClosedBall w).2, w.coe_ne_zero⟩
  have hψ : IsEmbedding ψ :=
    IsEmbedding.of_comp (Continuous.subtype_mk Circle.isEmbedding_coe.continuous _)
      continuous_subtype_val Circle.isEmbedding_coe
  have hcomp : ⇑((⟨F, hF⟩ : C(Metric.closedBall (0 : ℂ) 1, X)).comp Circle.toClosedBall) =
      Subtype.val ∘ f ∘ ψ := funext fun w => hF1 _ w.coe_ne_zero
  refine ⟨(⟨F, hF⟩ : C(Metric.closedBall (0 : ℂ) 1, X)).comp Circle.toClosedBall, ?_, ?_,
    Circle.nullhomotopic_of_extends_closedBall _⟩
  · rw [hcomp]
    exact IsEmbedding.subtypeVal.comp (hf.isEmbedding.comp hψ)
  · rw [hcomp, range_comp, range_comp]
    congr 2
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact Circle.norm_coe w
    · intro hz
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext rfl⟩

/-- A contractible curve of a subspace is a contractible curve of the whole space. -/
theorem _root_.Surface.IsContractibleCurve.image_val {U : Set X} {c : Set ↥U}
    (h : IsContractibleCurve c) : IsContractibleCurve (Subtype.val '' c) := by
  obtain ⟨γ, hγ, rfl, hnull⟩ := h
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)).comp γ,
    IsEmbedding.subtypeVal.comp hγ, ?_, hnull.comp_right _⟩
  rw [ContinuousMap.coe_comp, range_comp]
  rfl

/-! ### Unions of disjoint simple closed curves -/

/-- A connected set which is a finite union of pairwise disjoint simple closed curves of a
Hausdorff space is a simple closed curve: it is one of the curves. -/
theorem isSimpleClosedCurve_of_isPreconnected_iUnion [T2Space X] {n : ℕ} {c : Fin n → Set X}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : Pairwise (Function.onFun Disjoint c))
    (hconn : IsPreconnected (⋃ i, c i)) (hne : (⋃ i, c i).Nonempty) :
    IsSimpleClosedCurve (⋃ i, c i) := by
  have hclosed : ∀ i, IsClosed (c i) := by
    intro i
    obtain ⟨γ, hγ, hr⟩ := hc i
    rw [← hr]
    exact (isCompact_range hγ.continuous).isClosed
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hv : IsClosed (⋃ j ∈ {j | j ≠ i}, c j) :=
    (Set.toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hclosed j
  have hcover : (⋃ j, c j) ⊆ c i ∪ ⋃ j ∈ {j | j ≠ i}, c j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    by_cases hji : j = i
    · left
      exact hji ▸ hj
    · right
      exact mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj
  have hdisj : (⋃ j, c j) ∩ (c i ∩ ⋃ j ∈ {j | j ≠ i}, c j) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨-, hyi, hyj⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyj
    exact (Set.disjoint_left.1 (hd hj) hyj) hyi
  have hsub : (⋃ j, c j) ⊆ c i := by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hconn) _ _ (hclosed i) hv hcover
      hdisj with h | h
    · exact h
    · exfalso
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h hx)
      exact (Set.disjoint_left.1 (hd hj) hxj) hi
  have heq : (⋃ j, c j) = c i := Subset.antisymm hsub (subset_iUnion c i)
  rw [heq]
  exact hc i

/-! ### Manifolds without boundary and without marked points -/

section Boundaryless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

/-- On a manifold without boundary and without marked points, the open part is everything. -/
theorem interior_diff_empty [BoundarylessManifold I S] :
    I.interior S \ (∅ : Set S) = univ := by
  rw [sdiff_empty, ModelWithCorners.interior_eq_univ]

end Boundaryless

/-! ### The torus -/

/-- The open part of the torus without marked points is the whole torus. -/
theorem torus_interior_diff_empty :
    ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)) = univ :=
  interior_diff_empty _ _

/-- A simple closed curve of the torus, seen in the open part of the torus without marked
points, is a simple closed curve which is not peripheral. -/
theorem torus_isSimpleClosedCurve_and_not_isPeripheralLoop {C : Set (Circle × Circle)}
    (hC : IsSimpleClosedCurve C) :
    IsSimpleClosedCurve (Subtype.val ⁻¹' C :
        Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) ∧
      ¬ IsPeripheralLoop (Subtype.val ⁻¹' C :
        Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) := by
  have hU := torus_interior_diff_empty
  have hCU : C ⊆ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)) :=
    hU ▸ subset_univ C
  have := compactSpace_of_eq_univ hU
  refine ⟨?_, not_isPeripheralLoop_of_compactSpace _⟩
  rw [← isSimpleClosedCurve_image_val_iff, image_val_preimage hCU]
  exact hC

/-- Contractibility of a curve of the torus may be read in the open part of the torus without
marked points. -/
theorem torus_isContractibleCurve_preimage_iff (C : Set (Circle × Circle)) :
    IsContractibleCurve (Subtype.val ⁻¹' C :
        Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) ↔
      IsContractibleCurve C := by
  have hU := torus_interior_diff_empty
  have hCU : C ⊆ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)) :=
    hU ▸ subset_univ C
  rw [← isContractibleCurve_image_val_iff hU, image_val_preimage hCU]

/-- Every subset of the torus lies in the open part of the torus without marked points. -/
theorem torus_subset_interior_diff_empty (C : Set (Circle × Circle)) :
    C ⊆ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)) :=
  torus_interior_diff_empty ▸ subset_univ C

/-- A simple closed curve of the torus which is not contractible is an essential curve of the
open part of the torus without marked points: a simple closed curve there, neither contractible
nor peripheral. -/
theorem torus_essential {C : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C)
    (hn : ¬ IsContractibleCurve C) :
    IsSimpleClosedCurve (Subtype.val ⁻¹' C :
        Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) ∧
      ¬ IsContractibleCurve (Subtype.val ⁻¹' C :
        Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) ∧
      ¬ IsPeripheralLoop (Subtype.val ⁻¹' C :
        Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) :=
  ⟨(torus_isSimpleClosedCurve_and_not_isPeripheralLoop hC).1,
    fun h => hn ((torus_isContractibleCurve_preimage_iff C).1 h),
    (torus_isSimpleClosedCurve_and_not_isPeripheralLoop hC).2⟩

/-- The small round circle of the coordinate disc of the torus around `(1, 1)`: the points
`(exp (i s), exp (i t))` with `s² + t² = 1`. -/
def smallCircle : Set (Circle × Circle) :=
  range fun z : Circle => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)

/-- The small circle is the image of the unit circle under the coordinate disc of the torus. -/
theorem smallCircle_eq :
    smallCircle = range (Circle.discToTorus.comp Circle.toClosedBall) :=
  rfl

/-- The small circle of the torus is a simple closed curve. -/
theorem isSimpleClosedCurve_smallCircle : IsSimpleClosedCurve smallCircle :=
  ⟨_, Circle.isEmbedding_discToTorus.comp Circle.isEmbedding_toClosedBall, rfl⟩

/-- The small circle of the torus is contractible: it bounds the coordinate disc. -/
theorem isContractibleCurve_smallCircle : IsContractibleCurve smallCircle :=
  ⟨Circle.discToTorus.comp Circle.toClosedBall,
    Circle.isEmbedding_discToTorus.comp Circle.isEmbedding_toClosedBall, rfl,
    Circle.nullhomotopic_of_extends_closedBall _⟩

/-- The quarter turn `(z, w) ↦ (w⁻¹, z)` of the torus maps the small circle onto itself. -/
theorem image_smallCircle_of_quarterTurn {f : Circle × Circle → Circle × Circle}
    (hf : ∀ x, f x = (x.2⁻¹, x.1)) : f '' smallCircle = smallCircle := by
  have hI : ∀ z : Circle, ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ) = Complex.I * z := by
    intro z
    rw [Circle.coe_mul, Circle.coe_exp]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  have hI' : ∀ z : Circle, ((Circle.exp (-(Real.pi / 2)) * z : Circle) : ℂ) = -Complex.I * z := by
    intro z
    rw [Circle.coe_mul, Circle.coe_exp]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ext y
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    have hre : ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ).re = -(z : ℂ).im := by
      rw [hI]
      simp
    have him : ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ).im = (z : ℂ).re := by
      rw [hI]
      simp
    refine ⟨Circle.exp (Real.pi / 2) * z, ?_⟩
    rw [hf]
    dsimp only
    rw [hre, him, Circle.exp_neg]
  · rintro ⟨z, rfl⟩
    have hre : ((Circle.exp (-(Real.pi / 2)) * z : Circle) : ℂ).re = (z : ℂ).im := by
      rw [hI']
      simp
    have him : ((Circle.exp (-(Real.pi / 2)) * z : Circle) : ℂ).im = -(z : ℂ).re := by
      rw [hI']
      simp
    refine ⟨_, ⟨Circle.exp (-(Real.pi / 2)) * z, rfl⟩, ?_⟩
    rw [hf]
    dsimp only
    rw [hre, him, Circle.exp_neg, inv_inv]

/-- The quarter turn `(z, w) ↦ (w⁻¹, z)` of the torus maps the union of the meridian and the
longitude onto itself, exchanging the two circles. -/
theorem image_meridian_union_longitude_of_quarterTurn {f : Circle × Circle → Circle × Circle}
    (hf : ∀ x, f x = (x.2⁻¹, x.1)) :
    f '' ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = 1}) =
      {x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = 1} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨z, w⟩, h, hzw⟩
    rw [hf, Prod.mk.injEq] at hzw
    obtain ⟨rfl, rfl⟩ := hzw
    rcases h with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  · intro h
    refine ⟨(b, a⁻¹), ?_, by rw [hf, inv_inv]⟩
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (by simpa using h)

/-- The union of the meridian `Circle × {1}` and the longitude `{1} × Circle` of the torus is
connected. -/
theorem isPreconnected_meridian_union_longitude :
    IsPreconnected ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = 1}) := by
  have h1 : IsPreconnected {x : Circle × Circle | x.2 = 1} := by
    have : {x : Circle × Circle | x.2 = 1} = range fun z : Circle => (z, (1 : Circle)) := by
      ext ⟨z, w⟩
      simp [eq_comm]
    rw [this]
    exact (isConnected_range (by fun_prop)).isPreconnected
  have h2 : IsPreconnected {x : Circle × Circle | x.1 = 1} := by
    have : {x : Circle × Circle | x.1 = 1} = range fun w : Circle => ((1 : Circle), w) := by
      ext ⟨z, w⟩
      simp [eq_comm]
    rw [this]
    exact (isConnected_range (by fun_prop)).isPreconnected
  exact h1.union (1, 1) rfl rfl h2

/-- The union of the meridian and the longitude of the torus is not a simple closed curve: it
contains the meridian properly. -/
theorem not_isSimpleClosedCurve_meridian_union_longitude :
    ¬ IsSimpleClosedCurve ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = 1}) := by
  intro h
  have h1 := Annulus.eq_of_subset h (CurveSystem.isSimpleClosedCurve_torus_snd_eq 1)
    subset_union_left
  have h2 : ((1 : Circle), (-1 : Circle)) ∈ {x : Circle × Circle | x.2 = 1} := by
    rw [h1]
    exact Or.inr rfl
  exact Circle.neg_ne_self 1 h2

/-! ### The torus with one marked point -/

/-- The open part of the torus with the point `(1, 1)` marked is the complement of that
point. -/
theorem markedTorus_interior_diff :
    ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ ({(1, 1)} : Set (Circle × Circle)) =
      {((1 : Circle), (1 : Circle))}ᶜ := by
  rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff]

/-- A simple closed curve of the torus which is not contractible and misses the point `(1, 1)`
is an essential curve of the torus with that point marked: in the complement of the point it is
a simple closed curve, neither contractible nor peripheral.  A peripheral loop would bound a
disc around the marked point, and so be contractible in the torus. -/
theorem markedTorus_essential {C : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C)
    (hn : ¬ IsContractibleCurve C) (h1 : ((1 : Circle), (1 : Circle)) ∉ C) :
    IsSimpleClosedCurve (Subtype.val ⁻¹' C : Set ↥(((𝓡 1).prod (𝓡 1)).interior
        (Circle × Circle) \ ({(1, 1)} : Set (Circle × Circle)))) ∧
      ¬ IsContractibleCurve (Subtype.val ⁻¹' C : Set ↥(((𝓡 1).prod (𝓡 1)).interior
        (Circle × Circle) \ ({(1, 1)} : Set (Circle × Circle)))) ∧
      ¬ IsPeripheralLoop (Subtype.val ⁻¹' C : Set ↥(((𝓡 1).prod (𝓡 1)).interior
        (Circle × Circle) \ ({(1, 1)} : Set (Circle × Circle)))) := by
  have hCU : C ⊆ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \
      ({(1, 1)} : Set (Circle × Circle)) := by
    rw [markedTorus_interior_diff]
    intro x hx hx1
    exact h1 (mem_singleton_iff.1 hx1 ▸ hx)
  refine ⟨?_, fun h => hn ?_, fun h => hn ?_⟩
  · rw [← isSimpleClosedCurve_image_val_iff, image_val_preimage hCU]
    exact hC
  · have h2 := h.image_val
    rwa [image_val_preimage hCU] at h2
  · have h2 := isContractibleCurve_image_val_of_isPeripheralLoop markedTorus_interior_diff h
    rwa [image_val_preimage hCU] at h2

/-- In the torus with the point `(1, 1)` marked, the small circle about that point is
peripheral: it bounds a punctured disc of the complement of the point. -/
theorem isPeripheralLoop_markedTorus_smallCircle :
    IsPeripheralLoop (Subtype.val ⁻¹' smallCircle : Set ↥(((𝓡 1).prod (𝓡 1)).interior
      (Circle × Circle) \ ({(1, 1)} : Set (Circle × Circle)))) := by
  have hU : {x : Circle × Circle | x ≠ 1} = ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \
      ({(1, 1)} : Set (Circle × Circle)) := by
    rw [markedTorus_interior_diff]
    rfl
  refine ⟨Homeomorph.setCongr hU ∘ Torus.puncturedDiscMap,
    (Homeomorph.setCongr hU).isClosedEmbedding.comp Torus.isClosedEmbedding_puncturedDiscMap, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  · rintro ⟨w, hw⟩
    refine ⟨⟨w, (Circle.toClosedBall w).2, w.coe_ne_zero⟩, Circle.norm_coe w, Subtype.ext hw⟩

/-! ### The punctured plane -/

/-- In a subset of the plane that contains the unit circle, the unit circle is a simple closed
curve. -/
theorem isSimpleClosedCurve_unit_circle {U : Set ℂ} (hU : Metric.sphere (0 : ℂ) 1 ⊆ U) :
    IsSimpleClosedCurve {z : ↥U | ‖(z : ℂ)‖ = 1} := by
  rw [← isSimpleClosedCurve_image_val_iff]
  have e : Subtype.val '' {z : ↥U | ‖(z : ℂ)‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_sphere_zero_iff_norm.2 hw
    · intro hz
      exact ⟨⟨z, hU hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  rw [e]
  exact ⟨_, Circle.isEmbedding_coe, Circle.range_coe⟩

/-- In a subset of the plane that misses the origin, the unit circle is not a contractible
curve: the radial projection onto the circle restricts to a bijection of it. -/
theorem not_isContractibleCurve_unit_circle {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) :
    ¬ IsContractibleCurve {z : ↥U | ‖(z : ℂ)‖ = 1} := by
  rintro ⟨γ, hγ, hr, hn⟩
  have hne : ∀ z : ↥U, (z : ℂ) ≠ 0 := fun z hz => h0 (hz ▸ z.2)
  let r : C(↥U, Circle) := Circle.ofNonzero.comp ⟨fun z => ⟨(z : ℂ), hne z⟩, by fun_prop⟩
  have hnorm : ∀ w : Circle, ‖((γ w : ↥U) : ℂ)‖ = 1 := by
    intro w
    have : γ w ∈ {z : ↥U | ‖(z : ℂ)‖ = 1} := hr ▸ mem_range_self w
    exact this
  have hrγ : ∀ w : Circle, ((r (γ w) : Circle) : ℂ) = ((γ w : ↥U) : ℂ) := by
    intro w
    show ((γ w : ↥U) : ℂ) / ‖((γ w : ↥U) : ℂ)‖ = _
    rw [hnorm w]
    simp
  have hinj : Function.Injective (r.comp γ) := by
    intro w w' h
    apply hγ.injective
    apply Subtype.ext
    have h' : ((r (γ w) : Circle) : ℂ) = ((r (γ w') : Circle) : ℂ) := congrArg _ h
    rwa [hrγ, hrγ] at h'
  have hsurj : Function.Surjective (r.comp γ) :=
    Circle.surjective_of_continuous_of_injective (r.comp γ).continuous hinj
  exact Disc.not_nullhomotopic_of_bijective (r.comp γ) ⟨hinj, hsurj⟩ (hn.comp_right r)

/-- In the plane without the origin, the unit circle is a peripheral loop: it bounds the closed
unit disc without its centre. -/
theorem isPeripheralLoop_unit_circle {U : Set ℂ} (hU : U = {0}ᶜ) :
    IsPeripheralLoop {z : ↥U | ‖(z : ℂ)‖ = 1} := by
  subst hU
  refine ⟨fun z => ⟨z, by simpa using z.2.2⟩, ⟨?_, ?_⟩, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  · have : range (fun z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) =>
        (⟨z, by simpa using z.2.2⟩ : ↥({0}ᶜ : Set ℂ))) =
        {x : ↥({0}ᶜ : Set ℂ) | ‖(x : ℂ)‖ ≤ 1} := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        simpa using z.2.1
      · intro hx
        exact ⟨⟨x, by simpa using hx, x.2⟩, rfl⟩
    rw [this]
    exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      have hx1 : ‖(x : ℂ)‖ = 1 := hx
      exact ⟨⟨x, by simp [hx1], x.2⟩, hx1, rfl⟩

/-- The open part of the plane with the origin marked is the plane without the origin. -/
theorem plane_interior_diff_zero : 𝓘(ℝ, ℂ).interior ℂ \ ({0} : Set ℂ) = {0}ᶜ := by
  rw [ModelWithCorners.interior_eq_univ]
  exact (compl_eq_univ_sdiff _).symm

/-- The open part of the plane without marked points is the whole plane. -/
theorem plane_interior_diff_empty : 𝓘(ℝ, ℂ).interior ℂ \ (∅ : Set ℂ) = univ :=
  interior_diff_empty _ _

/-! ### The closed annulus -/

/-- The open part of the closed annulus `Circle × [0, 1]` without marked points consists of the
points at heights strictly between `0` and `1`. -/
theorem annulus_mem_interior_diff_empty_iff (p : Circle × Icc (0 : ℝ) 1) :
    p ∈ ((𝓡 1).prod (𝓡∂ 1)).interior (Circle × Icc (0 : ℝ) 1) \
        (∅ : Set (Circle × Icc (0 : ℝ) 1)) ↔ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := by
  rw [sdiff_empty, ← ModelWithCorners.compl_boundary, mem_compl_iff, boundary_product]
  constructor
  · intro h
    have h0 : p.2 ≠ ⊥ := fun e => h ⟨mem_univ _, Or.inl e⟩
    have h1 : p.2 ≠ ⊤ := fun e => h ⟨mem_univ _, Or.inr e⟩
    exact ⟨lt_of_le_of_ne p.2.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne p.2.2.2 fun e => h1 (Subtype.ext e)⟩
  · rintro ⟨h0, h1⟩ ⟨-, h | h⟩
    · rw [h, Set.Icc.coe_bot] at h0
      exact lt_irrefl _ h0
    · rw [h, Set.Icc.coe_top] at h1
      exact lt_irrefl _ h1

/-- In the part of the annulus `Circle × [0, 1]` at heights strictly between `0` and `1`, the
core circle at height `1 / 2` is a peripheral loop: with the part of the annulus below it, it
forms a closed copy of the unit disc without its centre.  So a curve parallel to a boundary
circle is peripheral in the open part of the surface. -/
theorem isPeripheralLoop_annulus_core {U : Set (Circle × Icc (0 : ℝ) 1)}
    (hU : ∀ p : Circle × Icc (0 : ℝ) 1, p ∈ U ↔ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) :
    IsPeripheralLoop {p : ↥U | ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ) = 1 / 2} := by
  have hn : ∀ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), 0 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1 :=
    fun z => ⟨norm_pos_iff.2 z.2.2, mem_closedBall_zero_iff.1 z.2.1⟩
  let f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → ↥U := fun z =>
    ⟨(Circle.ofNonzero ⟨(z : ℂ), z.2.2⟩,
      ⟨‖(z : ℂ)‖ / 2, by constructor <;> linarith [(hn z).1, (hn z).2]⟩),
      (hU _).2 ⟨by show 0 < ‖(z : ℂ)‖ / 2; exact div_pos (hn z).1 zero_lt_two,
        by show ‖(z : ℂ)‖ / 2 < 1; linarith [(hn z).2]⟩⟩
  have hpos : ∀ p : ↥U, 0 < ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ) := fun p => ((hU _).1 p.2).1
  let r : ↥U → ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) := fun p =>
    ⟨(min (2 * ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ)) 1 : ℝ) •
        (((p : Circle × Icc (0 : ℝ) 1).1 : Circle) : ℂ), by
      have hm : 0 < min (2 * ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ)) 1 :=
        lt_min (mul_pos zero_lt_two (hpos p)) one_pos
      constructor
      · rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hm.le]
        exact min_le_right _ _
      · rw [mem_singleton_iff, smul_eq_zero]
        rintro (h | h)
        · exact hm.ne' h
        · exact Circle.coe_ne_zero _ h⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Circle.ofNonzero.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    · exact Continuous.subtype_mk (by fun_prop) _
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : ↥U => ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have h2 : Continuous fun p : ↥U => (((p : Circle × Icc (0 : ℝ) 1).1 : Circle) : ℂ) :=
      Circle.isEmbedding_coe.continuous.comp (continuous_fst.comp continuous_subtype_val)
    exact ((continuous_const.mul h1).min continuous_const).smul h2
  have hrf : Function.LeftInverse r f := by
    intro z
    apply Subtype.ext
    show (min (2 * (‖(z : ℂ)‖ / 2)) 1 : ℝ) • ((z : ℂ) / ‖(z : ℂ)‖) = (z : ℂ)
    have h1 : 2 * (‖(z : ℂ)‖ / 2) = ‖(z : ℂ)‖ := by ring
    rw [h1, min_eq_left (hn z).2, Complex.real_smul, mul_div_cancel₀]
    exact_mod_cast (hn z).1.ne'
  refine ⟨f, hrf.isClosedEmbedding hr hf, ?_⟩
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    show ‖(z : ℂ)‖ / 2 = 1 / 2
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    rw [hz']
  · intro hp
    have hp' : ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ) = 1 / 2 := hp
    refine ⟨r p, ?_, ?_⟩
    · show ‖(min (2 * ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ)) 1 : ℝ) •
        (((p : Circle × Icc (0 : ℝ) 1).1 : Circle) : ℂ)‖ = 1
      rw [hp']
      norm_num [Circle.norm_coe]
    · apply Subtype.ext
      refine Prod.ext ?_ ?_
      · apply Circle.ext
        show (min (2 * ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ)) 1 : ℝ) •
          (((p : Circle × Icc (0 : ℝ) 1).1 : Circle) : ℂ) /
            ‖(min (2 * ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ)) 1 : ℝ) •
              (((p : Circle × Icc (0 : ℝ) 1).1 : Circle) : ℂ)‖ = _
        rw [hp']
        norm_num [Circle.norm_coe]
      · apply Subtype.ext
        show ‖(min (2 * ((p : Circle × Icc (0 : ℝ) 1).2 : ℝ)) 1 : ℝ) •
          (((p : Circle × Icc (0 : ℝ) 1).1 : Circle) : ℂ)‖ / 2 = _
        rw [hp']
        norm_num [Circle.norm_coe]

/-- The core circle at height `1 / 2` of the annulus `Circle × [0, 1]` is a simple closed
curve. -/
theorem isSimpleClosedCurve_annulus_core :
    IsSimpleClosedCurve {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} := by
  refine ⟨fun z => (z, ⟨1 / 2, by norm_num⟩), isEmbedding_prodMkLeft _, ?_⟩
  ext ⟨z, s⟩
  simp [Subtype.ext_iff, eq_comm]

end Surface.EssentialCurve

end EssentialCurves
