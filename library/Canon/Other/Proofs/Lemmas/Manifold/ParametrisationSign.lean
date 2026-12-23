import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.LinearSphereClass
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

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

namespace Canon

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
/-- A parametrisation read in a chart has a class. -/
theorem exists_hasLocalClass_chart (hU : IsOpen U) (hφ : ContinuousOn φ U) (hi : InjOn φ U)
    (hz : z ∈ U) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (he : φ z ∈ e.source) :
    ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ ContinuousOn (e ∘ φ) V ∧ InjOn (e ∘ φ) V ∧
      (∀ v ∈ V, φ v ∈ e.source) ∧ ∃ F : SphereToPuncturedMap n, HasLocalClass (e ∘ φ) z F := by
  have hV := hφ.isOpen_inter_preimage hU e.open_source
  have hc : ContinuousOn (e ∘ φ) (U ∩ φ ⁻¹' e.source) :=
    e.continuousOn.comp (hφ.mono inter_subset_left) fun v hv ↦ hv.2
  have hinj : InjOn (e ∘ φ) (U ∩ φ ⁻¹' e.source) := fun a ha b hb h ↦
    hi ha.1 hb.1 (e.injOn ha.2 hb.2 h)
  exact ⟨_, inter_subset_left, hV, ⟨hz, he⟩, hc, hinj, fun v hv ↦ hv.2,
    exists_hasLocalClass hc hinj (hV.mem_nhds ⟨hz, he⟩)⟩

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

/-- In an orientable manifold there is a sign for parametrisations which depends on the germ
alone, is constant on connected open sets, and changes with the sign of the determinant under
affine changes of parameters. -/
theorem exists_parametrisationSign (hM : IsOrientableManifold n M) :
    ∃ Pos : (EuclideanSpace ℝ (Fin n) → M) → EuclideanSpace ℝ (Fin n) → Prop,
      (∀ {φ ψ z}, φ =ᶠ[𝓝 z] ψ → (Pos φ z ↔ Pos ψ z)) ∧
      (∀ {φ U}, IsOpen U → IsPreconnected U → ContinuousOn φ U → InjOn φ U →
        ∀ z ∈ U, ∀ z' ∈ U, Pos φ z ↔ Pos φ z') ∧
      ∀ {φ U}, IsOpen U → ContinuousOn φ U → InjOn φ U →
        ∀ (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (c z),
          L z + c ∈ U →
          (Pos (fun v ↦ φ (L v + c)) z ↔
            (0 < (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ↔
              Pos φ (L z + c))) := by
  obtain ⟨hMb, A, hcov, hA⟩ := hM
  have hread : ∀ {φ U z}, IsOpen U → ContinuousOn φ U → InjOn φ U → z ∈ U →
      ∃ e ∈ A, φ z ∈ e.source := fun {φ U z} hU hφ hi hz ↦
    hcov _ ((isOpen_image_and_subset_manifoldInterior hMb hU hφ hi).2 (mem_image_of_mem φ hz))
  -- the sign in terms of the class in any chart
  have hiff : ∀ {φ U z e}, IsOpen U → ContinuousOn φ U → z ∈ U → e ∈ A → φ z ∈ e.source →
      ∀ {F : SphereToPuncturedMap n}, HasLocalClass (e ∘ φ) z F →
        (IsPositivelyRead A φ z ↔ IsChosenClass ⟦F⟧) := by
    intro φ U z e hU hφ hz he hze F hF
    refine ⟨fun ⟨e', he', hze', F', hF', hc⟩ ↦ ?_, fun h ↦ ⟨e, he, hze, F, hF, h⟩⟩
    have := hasLocalClass_chart_change hA (hφ.continuousAt (hU.mem_nhds hz)) he' he hze' hze hF'
    rwa [Quotient.sound (this.homotopic hF : F'.Homotopic F)] at hc
  refine ⟨IsPositivelyRead A, fun {φ ψ z} h ↦ ?_, fun {φ U} hU hU' hφ hi z hz z' hz' ↦ ?_,
    fun {φ U} hU hφ hi L c z hz ↦ ?_⟩
  · have : ∀ {φ ψ}, φ =ᶠ[𝓝 z] ψ → IsPositivelyRead A φ z →
        IsPositivelyRead A ψ z := fun {φ ψ} h ⟨e, he, hze, F, hF, hc⟩ ↦
      ⟨e, he, h.self_of_nhds ▸ hze, F, hF.congr (h.fun_comp e), hc⟩
    exact ⟨this h, this h.symm⟩
  · refine hU'.induction₂
      (fun a b ↦ IsPositivelyRead A φ a ↔ IsPositivelyRead A φ b)
      (fun a ha ↦ ?_) (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) hz hz'
    obtain ⟨e, he, hae⟩ := hread hU hφ hi ha
    obtain ⟨V, hVU, hV, haV, hVc, hVi, hVs, F, hF⟩ := exists_hasLocalClass_chart hU hφ hi ha hae
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (hV.mem_nhds haV)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb
    rw [hiff hU hφ ha he hae hF, hiff hU hφ (hVU (hsub hb)) he (hVs b (hsub hb))
      ((hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball a r).isPreconnected
        (hVc.mono hsub) (hVi.mono hsub) (mem_ball_self hr) hb).1 hF)]
  · set q := L z + c
    obtain ⟨e, he, hqe⟩ := hread hU hφ hi hz
    obtain ⟨V, hVU, hV, hqV, hVc, hVi, hVs, F, hF⟩ := exists_hasLocalClass_chart hU hφ hi hz hqe
    have ht : Continuous fun v ↦ L v + c := L.continuous.add continuous_const
    have haff : HasLocalClass (fun v ↦ L v + c) z (linearSphereClass L) :=
      hasLocalClass_of_hasFDerivAt (L.hasFDerivAt.add_const c)
        (Eventually.of_forall fun _ ↦ ht.continuousAt)
    have hcomp : HasLocalClass (e ∘ fun v ↦ φ (L v + c)) z
        (sphereClassComp F (linearSphereClass L)) := by
      refine HasLocalClass.comp (g := e ∘ φ) (f := fun v ↦ L v + c) hF haff ht.continuousAt ?_ ?_
      · exact (hV.eventually_mem hqV).mono fun y hy ↦ hVc.continuousAt (hV.mem_nhds hy)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hqV), self_mem_nhdsWithin]
          with y hy hne h using hne (hVi hy hqV h)
    have h1 : IsPositivelyRead A (fun v ↦ φ (L v + c)) z ↔
        IsChosenClass ⟦sphereClassComp F (linearSphereClass L)⟧ :=
      hiff (hU.preimage ht) (hφ.comp ht.continuousOn fun v hv ↦ hv) hz he hqe hcomp
    rw [h1, hiff hU hφ hz he hqe hF]
    have hne := reflectClass_ne hV hVc hVi hqV hF
    by_cases hd : 0 < (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det
    · rw [iff_true_left hd, Quotient.sound ((sphereClassComp_homotopic (.refl F)
        ((linearSphereClass_homotopic_iff L).2 hd)).trans
        (by rw [sphereClassComp_sphereToPunctured]) :
          (sphereClassComp F (linearSphereClass L)).Homotopic F)]
    · have hd0 : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ≠ 0 :=
        (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
      rw [show (⟦sphereClassComp F (linearSphereClass L)⟧ : Quotient (sphereClassSetoid n)) =
        reflectClass ⟦F⟧ from Quotient.sound (sphereClassComp_homotopic (.refl F)
          (linearSphereClass_homotopic_of_det_mul_pos
            (mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 hd) hd0) det_coordReflection))),
        isChosenClass_reflectClass hne, iff_false_left hd]

end Canon
