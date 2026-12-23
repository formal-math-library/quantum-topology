import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Composites and inverses of orientation-preserving homeomorphisms

On manifolds without boundary composites and inverses of homeomorphisms of local degree one have
local degree one, so being orientation-preservingly homeomorphic is an equivalence relation.
-/

noncomputable section
namespace Canon
open Filter Topology Set
open scoped Manifold ContDiff

variable {n : ℕ}

/-- Preserving orientation does not depend on the linear coordinates. -/
theorem IsOrientationPreservingAt.conj {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n)} (K : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hF : IsOrientationPreservingAt F (K p)) (hc : ∀ᶠ y in 𝓝 (K p), ContinuousAt F y)
    (hne : ∀ᶠ y in 𝓝[≠] (K p), F y ≠ F (K p)) :
    IsOrientationPreservingAt (K.symm ∘ F ∘ K) p := by
  have hK : ContinuousAt K p := K.continuous.continuousAt
  have hKne : ∀ q, ∀ᶠ y in 𝓝[≠] q, K.symm y ≠ K.symm q := fun q =>
    eventually_mem_nhdsWithin.mono fun y hy e => hy (K.symm.injective e)
  have h1 : HasLocalClass (F ∘ K) p (linearSphereClass K) :=
    (HasLocalClass.comp hF (hasLocalClass_linear K p) hK hc hne).of_homotopic
      (sphereClassComp_left_homotopic _)
  have h2 : HasLocalClass (K.symm ∘ F ∘ K) p
      (sphereClassComp (linearSphereClass K.symm) (linearSphereClass K)) :=
    HasLocalClass.comp (hasLocalClass_linear K.symm _) h1 (hc.self_of_nhds.comp hK)
      (Eventually.of_forall fun _ => K.symm.continuous.continuousAt) (hKne _)
  have h3 : HasLocalClass (K.symm ∘ K) p
      (sphereClassComp (linearSphereClass K.symm) (linearSphereClass K)) :=
    HasLocalClass.comp (hasLocalClass_linear K.symm _) (hasLocalClass_linear K p) hK
      (Eventually.of_forall fun _ => K.symm.continuous.continuousAt) (hKne _)
  exact h2.of_homotopic (h3.homotopic (HasLocalClass.congr (isOrientationPreservingAt_id p)
    (Eventually.of_forall fun y => (K.symm_apply_apply y).symm)))

/-- Two corrected expressions compose to one corrected by the product. -/
theorem IsOrientationPreservingAt.comp_corrected
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p q : EuclideanSpace ℝ (Fin n)}
    (hpq : A (F p) = q) (hF : IsOrientationPreservingAt F p) (hFc : ContinuousAt F p)
    (hG : IsOrientationPreservingAt G q) (hGc : ∀ᶠ y in 𝓝 q, ContinuousAt G y)
    (hGne : ∀ᶠ y in 𝓝[≠] q, G y ≠ G q) :
    IsOrientationPreservingAt (A.symm ∘ G ∘ A ∘ F) p := by
  subst hpq
  have hA : ContinuousAt A (F p) := A.continuous.continuousAt
  refine IsOrientationPreservingAt.comp (g := A.symm ∘ G ∘ A) (hG.conj A hGc hGne) hF hFc ?_ ?_
  · filter_upwards [hA.preimage_mem_nhds hGc] with y hy
    exact A.symm.continuous.continuousAt.comp
      (ContinuousAt.comp (g := G) hy A.continuous.continuousAt)
  · refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [hA.preimage_mem_nhds (eventually_nhdsWithin_iff.1 hGne)] with y hy hne h
    exact hy (fun e => hne (A.injective e)) (A.symm.injective h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) 1 P] {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N}
  {o'' : ManifoldOrientation (𝓡 n) P}


/-- An orientation-preserving map followed by an orientation-preserving homeomorphism preserves
orientation. -/
theorem IsTopologicallyOrientationPreserving.homeomorph_comp {f : M → N} {g : N ≃ₜ P}
    (hg : IsTopologicallyOrientationPreserving o' o'' g)
    (hf : IsTopologicallyOrientationPreserving o o' f) :
    IsTopologicallyOrientationPreserving o o'' (g ∘ f) := by
  refine ⟨g.continuous.comp hf.1, fun x hx => ?_⟩
  obtain ⟨A, hA, hAd⟩ := hf.2 x hx
  obtain ⟨B, hB, hBd⟩ := hg.2 (f x) BoundarylessManifold.isInteriorPoint
  refine ⟨A.trans B, hA.comp hB, ?_⟩
  let c := extChartAt (𝓡 n) x
  let d := extChartAt (𝓡 n) (f x)
  let e := extChartAt (𝓡 n) (g (f x))
  let F := fun v => A.symm (d (f (c.symm v)))
  let G := fun v => B.symm (e (g (d.symm v)))
  have hFp : A (F (c x)) = d (f x) := by simp [F, c, d]
  have hGc := eventually_continuousAt_chartExpression g.continuous B (f x)
  have hGne : ∀ᶠ y in 𝓝[≠] (d (f x)), G y ≠ G (d (f x)) := by
    have hdt : d.target ∈ 𝓝 (d (f x)) := extChartAt_target_mem_nhds _
    have hsrc : ∀ᶠ y in 𝓝 (d (f x)), g (d.symm y) ∈ e.source := by
      refine (g.continuous.continuousAt.comp (continuousAt_extChartAt_symm _)).preimage_mem_nhds ?_
      simp only [Function.comp, extChartAt_to_inv]
      exact extChartAt_source_mem_nhds _
    filter_upwards [mem_nhdsWithin_of_mem_nhds hdt, mem_nhdsWithin_of_mem_nhds hsrc,
      self_mem_nhdsWithin] with y hy hy' hne h
    apply hne
    have h' := e.injOn hy' (by simp [d, e]) (B.symm.injective h)
    exact d.symm.injOn hy (d.map_source (mem_extChartAt_source _)) (g.injective h')
  have hcomp : IsOrientationPreservingAt (A.symm ∘ G ∘ A ∘ F) (c x) :=
    IsOrientationPreservingAt.comp_corrected A hFp hAd
      (eventually_continuousAt_chartExpression hf.1 A x).self_of_nhds hBd hGc hGne
  rw [isOrientationPreservingAt_iff] at hcomp ⊢
  refine hcomp.congr ?_
  have hsrc : ∀ᶠ v in 𝓝 (c x), f (c.symm v) ∈ d.source := by
    refine (hf.1.continuousAt.comp (continuousAt_extChartAt_symm _)).preimage_mem_nhds ?_
    simp only [Function.comp, extChartAt_to_inv]
    exact extChartAt_source_mem_nhds _
  filter_upwards [hsrc] with v hv
  simp only [F, G, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, d.left_inv hv]
  rfl

/-- A composite of orientation-preserving homeomorphisms preserves orientation. -/
theorem IsTopologicallyOrientationPreserving.homeomorph_trans {f : M ≃ₜ N} {g : N ≃ₜ P}
    (hg : IsTopologicallyOrientationPreserving o' o'' g)
    (hf : IsTopologicallyOrientationPreserving o o' f) :
    IsTopologicallyOrientationPreserving o o'' (f.trans g) :=
  hg.homeomorph_comp hf

/-- The inverse of an orientation-preserving homeomorphism preserves orientation. -/
theorem IsTopologicallyOrientationPreserving.homeomorph_symm {f : M ≃ₜ N}
    (hf : IsTopologicallyOrientationPreserving o o' f) :
    IsTopologicallyOrientationPreserving o' o f.symm := by
  refine ⟨f.symm.continuous, fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨A, hA, hAd⟩ := hf.2 x BoundarylessManifold.isInteriorPoint
  rw [f.symm_apply_apply]
  refine ⟨A.symm, hA.symm fun z => A.apply_symm_apply z, ?_⟩
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let d := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  -- the inverse in the charts, before it is corrected
  let P := A.toHomeomorph.toOpenPartialHomeomorph.trans
    (d.symm.trans (f.symm.toOpenPartialHomeomorph.trans c))
  have hP : A.symm (d (f x)) ∈ P.source := by
    simp [P, d, c]
  obtain ⟨β, hβ⟩ := exists_hasLocalClass P.continuousOn P.injOn (P.open_source.mem_nhds hP)
  let F := fun v => A.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v)))
  have hFp : F (extChartAt (𝓡 n) x x) = A.symm (d (f x)) := by simp [F, d]
  have hAd' : HasLocalClass F (extChartAt (𝓡 n) x x) (sphereToPunctured n) := hAd
  rw [← hFp] at hβ
  have hPc : ∀ᶠ v in 𝓝 (A.symm (d (f x))), ContinuousAt P v :=
    OpenPartialHomeomorph.eventually_continuousAt P hP
  have hPne : ∀ᶠ v in 𝓝[≠] (A.symm (d (f x))), P v ≠ P (A.symm (d (f x))) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (P.open_source.mem_nhds hP), self_mem_nhdsWithin]
      with v hv hne h
    exact hne (P.injOn hv hP h)
  have hcomp := hβ.comp (f := F) hAd'
    (eventually_continuousAt_chartExpression f.continuous A x).self_of_nhds
    (by rwa [hFp]) (by rwa [hFp])
  rw [sphereClassComp_sphereToPunctured] at hcomp
  have hid : HasLocalClass id (extChartAt (𝓡 n) x x) β := by
    refine hcomp.congr ?_
    have hs : ∀ᶠ v in 𝓝 (extChartAt (𝓡 n) x x),
        v ∈ c.target ∧ f (c.symm v) ∈ d.source := by
      have hx : extChartAt (𝓡 n) x x = c x := by simp [c]
      rw [hx]
      refine (c.open_target.eventually_mem (c.map_source (mem_chart_source _ x))).and ?_
      exact (f.continuous.continuousAt.comp (c.continuousAt_symm (c.map_source
        (mem_chart_source _ x)))).preimage_mem_nhds (d.open_source.mem_nhds (by
          simp [d, c, c.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)]))
    filter_upwards [hs] with v hv
    simp [P, F, c, d, d.left_inv hv.2, c.right_inv hv.1]
  have hP' : IsOrientationPreservingAt P (A.symm (d (f x))) :=
    hFp ▸ hβ.of_homotopic (hid.homotopic (isOrientationPreservingAt_id _))
  have hy : extChartAt (𝓡 n) (f x) (f x) = d (f x) := by simp [d]
  rw [hy]
  rw [isOrientationPreservingAt_iff]
  refine (isOrientationPreservingAt_iff.1 (hP'.conj A.symm hPc hPne)).congr
    (Eventually.of_forall fun v => ?_)
  simp [P, c, d]

/-- Being orientation-preservingly homeomorphic is symmetric. -/
theorem AreOrientedHomeomorphic.symm {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
    (h : AreOrientedHomeomorphic o o') : AreOrientedHomeomorphic o' o :=
  h.elim fun f hf => ⟨f.symm, hf.homeomorph_symm⟩

/-- Being orientation-preservingly homeomorphic is reflexive. -/
theorem AreOrientedHomeomorphic.refl {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) : AreOrientedHomeomorphic o o :=
  ⟨Homeomorph.refl M, isTopologicallyOrientationPreserving_of_mdifferentiable
    mdifferentiable_id (isOrientationPreserving_id o)⟩

/-- Being orientation-preservingly homeomorphic is transitive. -/
theorem AreOrientedHomeomorphic.trans {M N P : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
    {o'' : ManifoldOrientation (𝓡 3) P} (h : AreOrientedHomeomorphic o o')
    (h' : AreOrientedHomeomorphic o' o'') : AreOrientedHomeomorphic o o'' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.trans g, hg.homeomorph_trans hf⟩

end Canon
