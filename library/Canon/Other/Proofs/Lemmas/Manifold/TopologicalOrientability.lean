import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Orientability of topological manifolds

A smooth orientation yields an oriented topological atlas, and a manifold covered by `ℝⁿ` through
a local homeomorphism with an orientation-reversing deck transformation is not orientable.
-/

noncomputable section

namespace Canon

open Filter Topology Set Metric
open scoped Manifold

variable {n : ℕ}

theorem OpenPartialHomeomorph.eventually_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    ∀ᶠ y in 𝓝 x, ContinuousAt e y :=
  (e.open_source.eventually_mem hx).mono fun _ hy ↦ e.continuousAt hy

/-- The identity preserves orientation. -/
theorem isOrientationPreservingAt_id (p : EuclideanSpace ℝ (Fin n)) :
    IsOrientationPreservingAt id p :=
  hasLocalClass_id p

theorem isOrientableManifold_euclideanSpace [NeZero n] :
    IsOrientableManifold n (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace, {OpenPartialHomeomorph.refl _},
    fun x _ ↦ ⟨_, rfl, mem_univ x⟩, ?_⟩
  rintro e rfl e' rfl x -
  exact HasLocalClass.congr (isOrientationPreservingAt_id x) (Eventually.of_forall fun _ ↦ rfl)

/-- The class composed with the inclusion on the left is the class itself. -/
theorem sphereClassComp_left_homotopic
    (F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})) :
    (sphereClassComp (sphereToPunctured n) F).Homotopic F := by
  refine (homotopic_smul_of_pos F _ (fun u ↦ ‖(F u).val‖⁻¹)
    (fun u ↦ inv_pos.2 (norm_pos_iff.2 (F u).2)) fun u ↦ ?_).symm
  simp [sphereClassComp, sphereToPunctured, coe_unitSphereRetraction]

/-- Composition of classes is associative. -/
theorem sphereClassComp_assoc
    (K F L : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})) :
    sphereClassComp (sphereClassComp K F) L = sphereClassComp K (sphereClassComp F L) :=
  (ContinuousMap.comp_assoc K _ _).trans (congrArg K.comp (ContinuousMap.comp_assoc _ F _))

/-- The class of an open partial homeomorphism between open sets of `ℝⁿ` has a left inverse. -/
theorem exists_left_inverse_class
    (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ g.source)
    {F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (hF : HasLocalClass g p F) :
    ∃ K, (sphereClassComp K F).Homotopic (sphereToPunctured n) := by
  obtain ⟨K, hK⟩ := exists_hasLocalClass g.continuousOn_symm g.symm.injOn
    (g.open_target.mem_nhds (g.map_source hp))
  refine ⟨K, HasLocalClass.homotopic (hK.comp hF (g.continuousAt hp)
    (OpenPartialHomeomorph.eventually_continuousAt g.symm (g.map_source hp)) ?_)
    (HasLocalClass.congr (isOrientationPreservingAt_id p) ?_)⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_target.mem_nhds (g.map_source hp)),
      self_mem_nhdsWithin] with y hy hne h
    exact hne (g.symm.injOn hy (g.map_source hp) h)
  · exact (g.open_source.eventually_mem hp).mono fun y hy ↦ (g.left_inv hy).symm

/-- A space with a local homeomorphism from a connected open set of `ℝⁿ` that is unchanged near
a point by a map whose local class there is that of a reflection is not orientable. -/
theorem not_isOrientableManifold_of_reversing_map [NeZero n] {M : Type*} [TopologicalSpace M]
    {φ : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hφ : IsLocalHomeomorphOn φ U)
    (hint : ∀ v ∈ U, φ v ∈ manifoldInterior n M)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ U) (hTp : T p ∈ U) (hTc : ContinuousAt T p)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det < 0)
    (hT : HasLocalClass T p (linearSphereClass L)) (hdeck : ∀ᶠ v in 𝓝 p, φ (T v) = φ v) :
    ¬ IsOrientableManifold n M := by
  rintro ⟨-, A, hA, hAA⟩
  have hdp : φ (T p) = φ p := hdeck.self_of_nhds
  have hcov (q : EuclideanSpace ℝ (Fin n)) (hq : q ∈ U) : ∃ e ∈ A, φ q ∈ e.source :=
    hA _ (hint q hq)
  let Q : EuclideanSpace ℝ (Fin n) →
      C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) → Prop :=
    fun p F ↦ ∃ e ∈ A, φ p ∈ e.source ∧ HasLocalClass (e ∘ φ) p F
  -- a chart of `ℝⁿ` reading `e ∘ φ` near a point
  have hread (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U)
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (he : φ p ∈ e.source) :
      ∃ g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        p ∈ g.source ∧ (∀ q, g q = e (φ q)) ∧ ∀ q ∈ g.source, φ q ∈ e.source := by
    obtain ⟨c, hc, rfl⟩ := hφ p hp
    exact ⟨c.trans e, ⟨hc, he⟩, fun q ↦ rfl, fun q hq ↦ hq.2⟩
  have hany {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) {F} (h : Q p F)
    {e' : OpenPartialHomeomorph M _}
      (he' : e' ∈ A) (hpe' : φ p ∈ e'.source) : HasLocalClass (e' ∘ φ) p F := by
    obtain ⟨e, he, hpe, hF⟩ := h
    obtain ⟨g, hg, hge, -⟩ := hread p hp e hpe
    have hh : e (φ p) ∈ (e.symm.trans e').source :=
      ⟨e.map_source hpe, by simpa [e.left_inv hpe] using hpe'⟩
    have hcomp : HasLocalClass ((e.symm.trans e') ∘ (e ∘ φ)) p
        (sphereClassComp (sphereToPunctured n) F) := by
      refine HasLocalClass.comp (hAA e he e' he' (φ p) ⟨hpe, hpe'⟩) hF ?_
        (OpenPartialHomeomorph.eventually_continuousAt _ hh) ?_
      · exact (e.continuousAt hpe).comp (hφ.continuousAt hp)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.symm.trans e').open_source.mem_nhds hh),
          self_mem_nhdsWithin] with y hy hne h
        exact hne ((e.symm.trans e').injOn hy hh h)
    refine (hcomp.of_homotopic (sphereClassComp_left_homotopic F)).congr ?_
    filter_upwards [(hφ.continuousAt hp).preimage_mem_nhds (e.open_source.mem_nhds hpe)] with q hq
    simp [e.left_inv hq]
  have hloc (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U) :
      ∀ᶠ q in 𝓝 p, ∀ F, Q p F ↔ Q q F := by
    obtain ⟨e, he, hpe⟩ := hcov p hp
    obtain ⟨g, hg, hge, hgs⟩ := hread p hp e hpe
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (g.open_source.mem_nhds hg)
    filter_upwards [ball_mem_nhds p hR, hU.mem_nhds hp] with q hq hqU F
    have hcls : HasLocalClass g p F ↔ HasLocalClass g q F :=
      hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball p R).isPreconnected
        (g.continuousOn.mono hsub) (g.injOn.mono hsub) (mem_ball_self hR) hq
    have heq : (g : EuclideanSpace ℝ (Fin n) → _) = e ∘ φ := funext hge
    rw [heq] at hcls
    exact ⟨fun h ↦ ⟨e, he, hgs q (hsub hq), hcls.1 (hany hp h he hpe)⟩,
      fun h ↦ ⟨e, he, hpe, hcls.2 (hany hqU h he (hgs q (hsub hq)))⟩⟩
  have hconst : ∀ F, Q (T p) F ↔ Q p F :=
    hU'.induction₂ (fun x y ↦ ∀ F, Q x F ↔ Q y F)
      (fun x hx ↦ mem_nhdsWithin_of_mem_nhds (hloc x hx))
      (fun _ _ _ _ _ _ h h' F ↦ (h F).trans (h' F))
      (fun _ _ _ _ h F ↦ (h F).symm) hTp hp
  obtain ⟨e, he, hpe⟩ := hcov (T p) hTp
  obtain ⟨g, hg, hge, -⟩ := hread (T p) hTp e hpe
  obtain ⟨F, hF⟩ := exists_hasLocalClass g.continuousOn g.injOn (g.open_source.mem_nhds hg)
  obtain ⟨K, hK⟩ := exists_left_inverse_class g hg hF
  have heq : (g : EuclideanSpace ℝ (Fin n) → _) = e ∘ φ := funext hge
  have hQ : Q (T p) F := ⟨e, he, hpe, heq ▸ hF⟩
  have hQ0 := hany hp ((hconst F).1 hQ) he (by rwa [← hdp])
  have hF' : HasLocalClass (e ∘ φ) p (sphereClassComp F (linearSphereClass L)) := by
    refine (HasLocalClass.comp (g := fun v ↦ g v) (f := T) (p := p) hF hT hTc
      (OpenPartialHomeomorph.eventually_continuousAt g hg) ?_).congr
      (hdeck.mono fun v hv ↦ by simp [hge, hv])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_source.mem_nhds hg), self_mem_nhdsWithin]
      with y hy hne h
    exact hne (g.injOn hy hg h)
  have hKL := sphereClassComp_homotopic hK.symm (.refl (linearSphereClass L))
  rw [sphereClassComp_assoc] at hKL
  have key : (linearSphereClass L).Homotopic (sphereToPunctured n) :=
    ((sphereClassComp_left_homotopic _).symm.trans hKL).trans <|
      (sphereClassComp_homotopic (.refl K) (hQ0.homotopic hF').symm).trans hK
  exact hL.not_gt ((linearSphereClass_homotopic_iff L).1 key)

/-- A space covered by `ℝⁿ` through a local homeomorphism which commutes with a linear reflection
followed by a translation is not orientable. -/
theorem not_isOrientableManifold_of_reversing_deck [NeZero n] {M : Type*} [TopologicalSpace M]
    {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : IsLocalHomeomorph φ)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det < 0)
    (a : EuclideanSpace ℝ (Fin n)) (hdeck : ∀ v, φ (L v + a) = φ v) :
    ¬ IsOrientableManifold n M := by
  refine not_isOrientableManifold_of_reversing_map isOpen_univ isPreconnected_univ
    (fun p _ ↦ hφ p) (fun p _ ↦ ?_) (p := 0) (mem_univ _) (mem_univ _)
    (L.continuous.add continuous_const).continuousAt L hL
    (hasLocalClass_of_hasFDerivAt (L.hasFDerivAt.add_const a)
      (Eventually.of_forall fun v ↦ (L.continuous.add continuous_const).continuousAt))
    (Eventually.of_forall hdeck)
  obtain ⟨c, hc, hceq⟩ := hφ p
  exact ⟨c.symm, hceq ▸ c.map_source hc⟩

/-- Linear automorphisms realise both orientations of `ℝⁿ`. -/
theorem exists_preservesOrientation [NeZero n]
    (o o' : Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      PreservesOrientation L.toLinearEquiv.toLinearMap o o' := by
  rcases preservesOrientation_or_neg (A := LinearMap.id) Function.bijective_id o o' with h | h
  · exact ⟨ContinuousLinearEquiv.refl ℝ _, h⟩
  · let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    let R := Submodule.reflection (ℝ ∙ v)ᗮ
    refine ⟨R.toContinuousLinearEquiv, ?_⟩
    have hdet : LinearMap.det R.toLinearEquiv.toLinearMap < 0 := by
      have hv : v ≠ 0 := by simp [v]
      simp only [R]
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv]
      norm_num
    rcases preservesOrientation_or_neg (A := R.toLinearEquiv.toLinearMap)
      R.toLinearEquiv.bijective o o' with h' | h'
    · exact h'
    · have := (preservesOrientation_self_iff_det_pos _ _).1
        (h.of_comp_right (B := R.toLinearEquiv.toLinearMap) (p := -o') (by simpa using h'))
      exact absurd this hdet.not_gt

/-- A smooth orientation gives an oriented topological atlas. -/
theorem isOrientableManifold_of_manifoldOrientation [NeZero n] {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) 1 M] (o : ManifoldOrientation (𝓡 n) M) : IsOrientableManifold n M := by
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace, ?_⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨∅, fun x _ ↦ isEmptyElim x, by simp⟩
  let std := o.orient (Classical.arbitrary M)
  choose L hL using fun x ↦ exists_preservesOrientation (o.orient x) std
  have hW (x : M) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      W ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∧ ∀ y ∈ W, PreservesOrientation
        (tangentCoordChange (𝓡 n) y x y).toLinearMap (o.orient y) (o.orient x) := by
    obtain ⟨W, hWsub, hWo, hxW⟩ := _root_.mem_nhds_iff.1 (o.eventually_preserves x)
    exact ⟨W ∩ (chartAt _ x).source, hWo.inter (chartAt _ x).open_source,
      ⟨hxW, mem_chart_source _ x⟩, inter_subset_right, fun y hy ↦ hWsub hy.1⟩
  choose W hWo hxW hWc hWp using hW
  let c := fun x : M ↦ ((chartAt (EuclideanSpace ℝ (Fin n)) x).restrOpen (W x) (hWo x)).trans
    (L x).toHomeomorph.toOpenPartialHomeomorph
  refine ⟨range c, fun x _ ↦ ⟨c x, mem_range_self x, by simp [c, hxW x]⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ z ⟨hz, hz'⟩
  replace hz : z ∈ W x := by simp [c] at hz; exact hz.2
  replace hz' : z ∈ W x' := by simp [c] at hz'; exact hz'.2
  have hsx : z ∈ (extChartAt (𝓡 n) x).source := by simpa using hWc x hz
  have hsx' : z ∈ (extChartAt (𝓡 n) x').source := by simpa using hWc x' hz'
  have hT : HasFDerivAt ((extChartAt (𝓡 n) x') ∘ (extChartAt (𝓡 n) x).symm)
      (tangentCoordChange (𝓡 n) x x' z) (extChartAt (𝓡 n) x z) := by
    have := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) ⟨hsx, hsx'⟩
    rwa [show range (𝓡 n) = univ from range_id, hasFDerivWithinAt_univ] at this
  have hTo : PreservesOrientation (tangentCoordChange (𝓡 n) x x' z).toLinearMap
      (o.orient x) (o.orient x') := by
    refine (hWp x z hz).of_comp_right ?_
    convert hWp x' z hz' using 1
    refine LinearMap.ext fun v ↦ ?_
    exact tangentCoordChange_comp (I := 𝓡 n) (w := z) (x := x) (y := x') (z := z) (v := v)
      ⟨⟨mem_extChartAt_source z, hsx⟩, hsx'⟩
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((L x' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (tangentCoordChange (𝓡 n) x x' z)).comp
      ((L x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hD : PreservesOrientation D.toLinearMap std std :=
    ((hL x).symm (B := (L x).symm.toLinearEquiv.toLinearMap)
      fun y ↦ (L x).apply_symm_apply y).comp (hTo.comp (hL x'))
  let D' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective D.toLinearMap hD.bijective).toContinuousLinearEquiv
  have hDD : (D' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = D := by
    ext v; rfl
  have hpt : extChartAt (𝓡 n) x z = (L x).symm (c x z) := by simp [c]
  have hsrc : c x z ∈ ((c x).symm.trans (c x')).source := by
    refine ⟨(c x).map_source ?_, ?_⟩
    · simp [c, hz, hWc x hz]
    · change (c x).symm (c x z) ∈ (c x').source
      rw [(c x).left_inv (by simp [c, hz, hWc x hz])]
      simp [c, hz', hWc x' hz']
  refine (isOrientationPreservingAt_iff_det_pos (L := D') ?_
    (OpenPartialHomeomorph.eventually_continuousAt _ hsrc)).2
    (hDD.symm ▸ (preservesOrientation_self_iff_det_pos _ _).1 hD)
  rw [hDD]
  have h1 : HasFDerivAt (L x' ∘ (extChartAt (𝓡 n) x' ∘ (extChartAt (𝓡 n) x).symm))
      ((L x' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (tangentCoordChange (𝓡 n) x x' z)) ((L x).symm (c x z)) :=
    hpt ▸ (L x').hasFDerivAt.comp _ hT
  refine (h1.comp (c x z) (L x).symm.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ ?_)
  simp [c]

end Canon
