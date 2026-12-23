import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientOrientation

/-!
# Orientation of a holonomy

Two isometries that a local homeomorphism of hyperbolic space intertwines keep orientation or
reverse it together: one is a Poincaré extension exactly when the other is.

## Main results

* `Canon.UpperHalfSpace3.mem_range_iff_of_semiconj`
* `Canon.UpperHalfSpace3.exists_toIsometryEquiv_of_semiconj`
-/

noncomputable section

open Set Topology Filter Metric
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

/-- Isometries that a local homeomorphism intertwines are Poincaré extensions together. -/
theorem mem_range_iff_of_semiconj {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : IsLocalHomeomorph f) {γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (h : ∀ x, f (γ x) = δ (f x)) :
    γ ∈ toIsometryEquiv.range ↔ δ ∈ toIsometryEquiv.range := by
  let R := Submodule.reflection (ℝ ∙ EuclideanSpace.single (1 : Fin 3) (1 : ℝ))ᗮ
  have hR : ∀ p : UpperHalfSpace3, R p.toEuclidean = (conjugation p).toEuclidean := fun p => by
    ext i
    simp [R, Submodule.reflection_orthogonal, Submodule.reflection_singleton_apply]
    fin_cases i <;> simp [toEuclidean, conjugation, EuclideanSpace.inner_single_left]
    ring
  set L := linearSphereClass R.toContinuousLinearEquiv
  have hL : ¬L.Homotopic (sphereToPunctured 3) := fun hLid => by
    have hdet : LinearMap.det R.toLinearEquiv.toLinearMap < 0 := by
      simp only [R]
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simp)]
      norm_num
    exact hdet.not_gt ((linearSphereClass_homotopic_iff _).1 hLid)
  -- the isometries in the chart
  let S : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun e v => (e (euclideanChart.symm v)).toEuclidean
  have hSc : ∀ (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (q : UpperHalfSpace3),
      ∀ᶠ w in 𝓝 q.toEuclidean, ContinuousAt (S e) w := fun e q => by
    filter_upwards [euclideanChart.open_target.mem_nhds (toEuclidean_mem_target q)] with w hw
    exact continuous_toEuclidean.continuousAt.comp
      (e.continuous.continuousAt.comp (euclideanChart.symm.continuousAt hw))
  have hSne : ∀ (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (q : UpperHalfSpace3),
      ∀ᶠ y in 𝓝[≠] q.toEuclidean, S e y ≠ S e q.toEuclidean := fun e q => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (euclideanChart.open_target.mem_nhds
      (toEuclidean_mem_target q)), self_mem_nhdsWithin] with y hy hne he
    exact hne (euclideanChart.symm.injOn hy (toEuclidean_mem_target q)
      (e.injective (toEuclidean_injective he)))
  have hpres : ∀ e ∈ toIsometryEquiv.range, ∀ q : UpperHalfSpace3,
      HasLocalClass (S e) q.toEuclidean (sphereToPunctured 3) := by
    rintro _ ⟨A, rfl⟩ q
    exact isOrientationPreservingAt_iff.1 (isOrientationPreservingAt_smul A q)
  have hrev : ∀ e ∉ toIsometryEquiv.range, ∀ q : UpperHalfSpace3,
      HasLocalClass (S e) q.toEuclidean L := fun e he q => by
    obtain ⟨B, hB | hB⟩ := exists_eq_smul_or_eq_smul_conjugation e.isometry
    · exact absurd ⟨B, IsometryEquiv.ext fun p => (hB p).symm⟩ he
    refine (HasLocalClass.of_homotopic (HasLocalClass.comp (g := S (toIsometryEquiv B))
      (G := sphereToPunctured 3) ?_ (hasLocalClass_linear _ _) R.continuous.continuousAt ?_ ?_)
      (sphereClassComp_left_homotopic L)).congr ?_
    · simpa [hR] using hpres _ ⟨B, rfl⟩ (conjugation q)
    · simpa [hR] using hSc (toIsometryEquiv B) (conjugation q)
    · simpa [hR] using hSne (toIsometryEquiv B) (conjugation q)
    · filter_upwards [euclideanChart.open_target.mem_nhds (toEuclidean_mem_target q)] with v hv
      obtain ⟨r, rfl⟩ : ∃ r : UpperHalfSpace3, r.toEuclidean = v :=
        ⟨_, euclideanChart.right_inv hv⟩
      simp [S, hR, hB, euclideanChart_symm_toEuclidean, toIsometryEquiv_apply]
  -- the map in the chart
  set U := euclideanChart.target
  set F := fun v => (f (euclideanChart.symm v)).toEuclidean with hFdef
  have hchart : ∀ v ∈ U, ∃ c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), v ∈ c.source ∧ F = c := fun v hv => by
    obtain ⟨c, hc, hfc⟩ := hf (euclideanChart.symm v)
    exact ⟨(euclideanChart.symm.trans c).trans euclideanChart,
      ⟨⟨hv, hc⟩, by simp [euclideanChart]⟩, funext fun w => by simp [F, hfc, euclideanChart]⟩
  have hUc : IsPreconnected U := by
    rw [show U = range toEuclidean by simp [U, euclideanChart]]
    exact convex_range_toEuclidean.isPreconnected
  have hconst : ∀ v ∈ U, ∀ w ∈ U, ∀ K, HasLocalClass F v K ↔ HasLocalClass F w K :=
    fun v hv w hw => hUc.induction₂ (fun x y => ∀ K, HasLocalClass F x K ↔ HasLocalClass F y K)
      (fun x hx => by
        obtain ⟨c, hc, hFc⟩ := hchart x hx
        obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (c.open_source.mem_nhds hc)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy K
        rw [hFc]
        exact hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball x r).isPreconnected
          (c.continuousOn.mono hsub) (c.injOn.mono hsub) (mem_ball_self hr) hy)
      (fun _ _ _ _ _ _ h h' K => (h K).trans (h' K)) (fun _ _ _ _ h K => (h K).symm) hv hw
  set p := (default : UpperHalfSpace3).toEuclidean
  obtain ⟨c, hc, hFc⟩ := hchart p (toEuclidean_mem_target _)
  obtain ⟨K, hK'⟩ := exists_hasLocalClass c.continuousOn c.injOn (c.open_source.mem_nhds hc)
  obtain ⟨J, hJ⟩ := exists_hasLocalClass c.continuousOn_symm c.symm.injOn
    (c.open_target.mem_nhds (c.map_source hc))
  have hK : HasLocalClass F p K := hFc ▸ hK'
  have hne : ∀ v ∈ U, ∀ᶠ y in 𝓝[≠] v, F y ≠ F v := fun v hv => by
    obtain ⟨c', hc', hFc'⟩ := hchart v hv
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c'.open_source.mem_nhds hc'),
      self_mem_nhdsWithin] with y hy hne he
    exact hne (c'.injOn hy hc' (by rwa [hFc'] at he))
  have hcont : ∀ v ∈ U, ∀ᶠ y in 𝓝 v, ContinuousAt F y := fun v hv => by
    obtain ⟨c', hc', hFc'⟩ := hchart v hv
    rw [hFc']
    exact OpenPartialHomeomorph.eventually_continuousAt c' hc'
  have hKJ : (sphereClassComp K J).Homotopic (sphereToPunctured 3) := by
    refine HasLocalClass.homotopic ((HasLocalClass.comp (f := c.symm) (g := c) ?_ hJ
      (c.symm.continuousAt (c.map_source hc)) ?_ ?_).congr ?_) (hasLocalClass_id (c p))
    · rwa [c.left_inv hc]
    · rw [c.left_inv hc]
      exact OpenPartialHomeomorph.eventually_continuousAt c hc
    · rw [c.left_inv hc, ← hFc]
      exact hne p (toEuclidean_mem_target _)
    · filter_upwards [c.open_target.mem_nhds (c.map_source hc)] with y hy
      exact c.right_inv hy
  have hJK : (sphereClassComp J K).Homotopic (sphereToPunctured 3) := by
    refine HasLocalClass.homotopic ((HasLocalClass.comp (f := c) (g := c.symm) hJ hK'
      (c.continuousAt hc) (OpenPartialHomeomorph.eventually_continuousAt c.symm (c.map_source hc))
      ?_).congr ?_) (hasLocalClass_id p)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds (c.map_source hc)),
        self_mem_nhdsWithin] with y hy hne he
      exact hne (c.symm.injOn hy (c.map_source hc) he)
    · filter_upwards [c.open_source.mem_nhds hc] with y hy
      exact c.left_inv hy
  -- the two composites
  have key : ∀ Lγ Lδ, HasLocalClass (S γ) p Lγ →
      HasLocalClass (S δ) (f default).toEuclidean Lδ →
      (sphereClassComp K Lγ).Homotopic (sphereClassComp Lδ K) := by
    intro Lγ Lδ hγ hδ
    have hSp : S γ p = (γ default).toEuclidean := by simp [S, p, euclideanChart_symm_toEuclidean]
    have hmem : S γ p ∈ U := hSp ▸ toEuclidean_mem_target _
    have hFp : F p = (f default).toEuclidean := by simp [F, p, euclideanChart_symm_toEuclidean]
    refine HasLocalClass.homotopic (f := S δ ∘ F) (p := p)
      ((HasLocalClass.comp ((hconst p (toEuclidean_mem_target _) _ hmem K).1 hK) hγ
        (hSc γ default).self_of_nhds (hcont _ hmem) (hne _ hmem)).congr ?_)
      (HasLocalClass.comp (hFp ▸ hδ) hK (hcont p (toEuclidean_mem_target _)).self_of_nhds
        (hFp ▸ hSc δ _) (hFp ▸ hSne δ _))
    exact Eventually.of_forall fun v => by simp [S, F, h, euclideanChart_symm_toEuclidean]
  by_cases hγ : γ ∈ toIsometryEquiv.range <;> by_cases hδ : δ ∈ toIsometryEquiv.range <;>
    simp only [hγ, hδ, iff_true, iff_false, not_true]
  · -- the class of the map is cancelled on the right
    have e := key _ _ (hpres γ hγ default) (hrev δ hδ _)
    rw [sphereClassComp_sphereToPunctured] at e
    have e' := sphereClassComp_homotopic (.refl L) hKJ
    rw [sphereClassComp_sphereToPunctured] at e'
    exact hL (e'.symm.trans ((sphereClassComp_homotopic e.symm (.refl J)).trans hKJ))
  · -- and on the left
    have e := (key _ _ (hrev γ hγ default) (hpres δ hδ _)).trans (sphereClassComp_left_homotopic K)
    exact hL ((sphereClassComp_left_homotopic L).symm.trans
      ((sphereClassComp_homotopic hJK.symm (.refl L)).trans
        ((sphereClassComp_homotopic (.refl J) e).trans hJK)))

/-- An isometry conjugate to a Poincaré extension by a local homeomorphism is a Poincaré
extension. -/
theorem exists_toIsometryEquiv_of_semiconj {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : IsLocalHomeomorph f) (A : SL(2, ℂ)) (δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (h : ∀ x, f (A • x) = δ (f x)) : ∃ B : SL(2, ℂ), toIsometryEquiv B = δ :=
  (mem_range_iff_of_semiconj hf (γ := toIsometryEquiv A) h).1 ⟨A, rfl⟩

end Canon.UpperHalfSpace3

end
