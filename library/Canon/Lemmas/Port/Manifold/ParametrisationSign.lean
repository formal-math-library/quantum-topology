import Canon.Lemmas.Port.Manifold.HalfSpace.Double
import Canon.Lemmas.Port.Manifold.InvarianceOfDomain
import Canon.Lemmas.Port.Manifold.LinearSphereClass
import Canon.Lemmas.Port.Manifold.TopologicalOrientability

/-!
# Signs of parametrisations of an orientable manifold

In an orientable `n`-manifold every injective continuous map of an open set of `ℝⁿ` gets a sign at
each point of that set: it depends on the germ alone, is constant on connected open sets and is
kept or exchanged by an affine change of parameters according to its determinant. The class of
small spheres read in an oriented chart decides it; from each pair of classes that differ by a
reflection one is chosen.
-/

noncomputable section

open Filter Topology Metric Set

namespace Port

variable {n : ℕ} [NeZero n]

/-- The maps of the unit sphere to the punctured space. -/
abbrev SphereToPuncturedMap (n : ℕ) :=
  C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})

/-- The homotopy classes of maps of the sphere to the punctured space. -/
def sphereClassSetoid (n : ℕ) : Setoid (SphereToPuncturedMap n) :=
  ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

/-- A class after a reflection of the parameters. -/
def reflectClass : Quotient (sphereClassSetoid n) → Quotient (sphereClassSetoid n) :=
  Quotient.map (sphereClassComp · (linearSphereClass (coordReflection n)))
    fun _ _ h ↦ sphereClassComp_homotopic h (.refl _)

omit [NeZero n] in
/-- The class of an invertible linear map followed by itself is that of the identity. -/
theorem sphereClassComp_linearSphereClass_self
    (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (sphereClassComp (linearSphereClass R) (linearSphereClass R)).Homotopic
      (sphereToPunctured n) := by
  refine (sphereClassComp_linearSphereClass R R).trans ((linearSphereClass_homotopic_iff _).2 ?_)
  show 0 < LinearMap.det (R.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' R.toLinearEquiv).ne_zero

/-- Two reflections give back the class. -/
theorem reflectClass_reflectClass (c : Quotient (sphereClassSetoid n)) :
    reflectClass (reflectClass c) = c := by
  induction c using Quotient.inductionOn with | h F => ?_
  refine Quotient.sound (show (sphereClassComp (sphereClassComp F _) _).Homotopic F from ?_)
  rw [sphereClassComp_assoc]
  refine (sphereClassComp_homotopic (.refl F) (sphereClassComp_linearSphereClass_self _)).trans ?_
  rw [sphereClassComp_sphereToPunctured]

open scoped Classical in
/-- From each pair of classes that differ by a reflection, the chosen one. -/
def IsChosenClass (c : Quotient (sphereClassSetoid n)) : Prop :=
  letI := linearOrderOfSTO (α := Quotient (sphereClassSetoid n)) WellOrderingRel
  c < reflectClass c

/-- Of two classes that differ by a reflection exactly one is chosen. -/
theorem isChosenClass_reflectClass {c : Quotient (sphereClassSetoid n)} (h : reflectClass c ≠ c) :
    IsChosenClass (reflectClass c) ↔ ¬ IsChosenClass c := by
  classical
  let := linearOrderOfSTO (α := Quotient (sphereClassSetoid n)) WellOrderingRel
  show reflectClass c < reflectClass (reflectClass c) ↔ ¬ c < reflectClass c
  rw [reflectClass_reflectClass, not_lt]
  exact ⟨le_of_lt, fun h' ↦ lt_of_le_of_ne h' h⟩

/-- The class of a local homeomorphism of `ℝⁿ` differs from its reflection. -/
theorem reflectClass_ne {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hg : ContinuousOn g U) (hi : InjOn g U)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) {F : SphereToPuncturedMap n}
      (hF : HasLocalClass g p F) :
    reflectClass (⟦F⟧ : Quotient (sphereClassSetoid n)) ≠ ⟦F⟧ := by
  intro h
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv g U) hg
    (fun V hV ↦ by
      rw [Set.domRestrict_eq, image_comp]
      exact isOpen_image_of_continuousOn_injOn (hU.isOpenMap_subtype_val V hV)
        (hg.mono (Subtype.coe_image_subset _ _)) (hi.mono (Subtype.coe_image_subset _ _))) hU
  obtain ⟨K, hK⟩ := exists_left_inverse_class G (p := p) hp hF
  exact det_coordReflection.not_gt
    (det_pos_of_sphereClassComp_homotopic hK (Quotient.exact h))

variable {M : Type*} [TopologicalSpace M]
  {A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))}
  {φ ψ : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))}
  {z : EuclideanSpace ℝ (Fin n)}

/-- A parametrisation is positive at a point when some chart of the atlas reads it there with a
chosen class. -/
def IsPositivelyRead (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))))
    (φ : EuclideanSpace ℝ (Fin n) → M) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ e ∈ A, φ z ∈ e.source ∧
    ∃ F : SphereToPuncturedMap n, HasLocalClass (e ∘ φ) z F ∧ IsChosenClass ⟦F⟧

omit [NeZero n] in
/-- In an oriented atlas the class does not depend on the chart. -/
theorem hasLocalClass_chart_change
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      IsOrientationPreservingAt (e' ∘ e.symm) (e x))
    (hφ : ContinuousAt φ z) {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ A) (he' : e' ∈ A) (hz : φ z ∈ e.source) (hz' : φ z ∈ e'.source)
      {F : SphereToPuncturedMap n}
    (hF : HasLocalClass (e ∘ φ) z F) : HasLocalClass (e' ∘ φ) z F := by
  have hh : e (φ z) ∈ (e.symm.trans e').source :=
    ⟨e.map_source hz, by simpa [e.left_inv hz] using hz'⟩
  have hcomp : HasLocalClass ((e.symm.trans e') ∘ (e ∘ φ)) z
      (sphereClassComp (sphereToPunctured n) F) := by
    refine HasLocalClass.comp (hA e he e' he' (φ z) ⟨hz, hz'⟩) hF ((e.continuousAt hz).comp hφ)
      (OpenPartialHomeomorph.eventually_continuousAt _ hh) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.symm.trans e').open_source.mem_nhds hh),
      self_mem_nhdsWithin] with y hy hne h
    exact hne ((e.symm.trans e').injOn hy hh h)
  refine (hcomp.of_homotopic (sphereClassComp_left_homotopic F)).congr ?_
  filter_upwards [hφ.preimage_mem_nhds (e.open_source.mem_nhds hz)] with q hq
  simp [e.left_inv hq]

end Port
