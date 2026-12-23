import Canon.Other.Proofs.Lemmas.Manifold.Casson.SpatialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.RegluingTwist

/-!
# Oriented tubes away from a compact set, and tubes in the sphere read about a link

A link has oriented tubes with given framings away from any closed set that it misses, and
disjoint oriented tubes in the sphere whose cores are the curves of a link in space are tubes of
that link.

## Main results

* `Canon.Link.exists_orientedTubes_disjoint`
* `Canon.Link.exists_tubeFramings_of_sphereTubes`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace Canon

open Link.IsOpenTubeFamily (sphereTube)
open SphereThree (northPole)

/-- An oriented tube with squeezed discs is an oriented tube. -/
theorem IsOrientedTube.comp_squeeze {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {Φ : Circle × ℂ → M}
    (hΦ : IsOrientedTube o K Φ) {δ : ℝ} (hδ : 0 < δ) :
    IsOrientedTube o K fun p => Φ (p.1, squeeze δ p.2) := by
  have e : ∀ z : ℂ, BorromeanTubes.squeeze δ z = squeeze δ z := fun z => by
    rw [squeeze_eq hδ, BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply]
    simp [mul_assoc]
  have hK : coreCircle (Φ ∘ fun p : Circle × ℂ => (p.1, squeeze δ p.2)) = K := by
    rw [hΦ.range_core.symm]
    simp [coreCircle, squeeze_zero]
  have h := SlamDunk.isOrientedTube_comp hΦ
    (G := fun p : Circle × ℂ => (p.1, squeeze δ p.2))
    (L := BorromeanTubes.squeezeCoord δ) (L' := BorromeanTubes.diagonal δ)
    (fun p => ?_) (fun p q h => ?_) (fun v => ?_) (BorromeanTubes.hasFDerivAt_squeezeCoord δ)
    (by rw [BorromeanTubes.det_diagonal]; positivity)
  · rwa [hK] at h
  · exact SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (by simpa only [funext e] using BorromeanTubes.isLocalDiffeomorph_squeeze hδ.ne' p.2)
  · exact Prod.ext (congrArg Prod.fst h :) (squeeze_injective (congrArg Prod.snd h :))
  · simp only [← e, solidTorusCoord, BorromeanTubes.squeezeCoord, BorromeanTubes.squeeze,
      OpenPartialHomeomorph.univUnitBall_apply]
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;>
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] <;> simp [sq]

namespace Link

variable (L : Link)

/-- A link has oriented tubes with any framings away from a closed set that it misses. -/
theorem exists_orientedTubes_disjoint (f : Fin L.numComponents → ℤ) {Q : Set SphereThree}
    (hQ : IsClosed Q) (hd : Disjoint L.sphereImage Q) :
    ∃ T, L.HasTubeFramings T f ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T) ∧
      ∀ i, Disjoint (range (sphereTube T i)) Q := by
  obtain ⟨T, hT, hl⟩ := L.exists_orientedTubes f
  obtain ⟨δ, hδ, hin⟩ := hT.1.isTubeSystem_toSphereThree.exists_shrink_subset hQ.isOpen_compl
    (hT.1.tubeCores_toSphereThree ▸ fun x hx => disjoint_left.1 hd hx)
  set T' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => T i (p.1, squeeze δ p.2)
  have e : ∀ i, sphereTube T' i = fun p => sphereTube T i (p.1, squeeze δ p.2) := fun i =>
    funext fun p => by simp only [sphereTube, comp_apply, onSolidTorus, T']
  refine ⟨T', hT.shrink fun _ => hδ, ⟨fun i => ?_, fun i j hij => ?_, hl.finite⟩, fun i => ?_⟩
  · have h := (hl.tube i).comp_squeeze hδ
    rw [← e] at h
    have hc : coreCircle (sphereTube T' i) = coreCircle (sphereTube T i) := by
      simp [e, coreCircle, squeeze_zero]
    rwa [hc]
  · show Disjoint (range (sphereTube T' i)) (range (sphereTube T' j))
    rw [e, e]
    exact (hl.disjoint hij).mono (range_comp_subset_range _ (sphereTube T i))
      (range_comp_subset_range _ (sphereTube T j))
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_tubeCover q
    show toSphereThree (onSolidTorus (T' i) (tubeCover x)) ∉ Q
    rw [onSolidTorus_tubeCover ((hT.shrink fun _ => hδ).1.periodic i)]
    exact hin i x

/-- Disjoint oriented tubes in the sphere with the curves of a link in space as cores, which miss
the north pole, are the tubes of that link with some framings. -/
theorem exists_tubeFramings_of_sphereTubes {τ : Fin L.numComponents → Circle × ℂ → SphereThree}
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) τ)
    (hav : ∀ i q, τ i q ≠ northPole)
    (hcore : ∀ i t, τ i (tubeCover (t, 0)) = toSphereThree (L.curve i t)) :
    ∃ T n, L.HasTubeFramings T n ∧ ∀ i, sphereTube T i = τ i := by
  have hsys : IsTubeSystem fun i => τ i ∘ tubeCover :=
    isTubeSystem_comp_tubeCover (fun i => (hl.tube i).isLocalDiffeomorph)
      (fun i => (hl.tube i).isOpenEmbedding.injective) fun i j p q h => by
        by_contra hij
        exact disjoint_left.1 (hl.disjoint hij) (mem_range_self p) ⟨q, h.symm⟩
  have hav' : ∀ i p, (τ i ∘ tubeCover) p ≠ northPole := fun i p => hav i _
  have h := hsys.ofSphereThree hav'
  set T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => ofSphereThree ((τ i ∘ tubeCover) p)
  have hT : L.IsOpenTubeFamily T :=
    { smooth := h.contDiff
      periodic := h.periodic
      deriv_bijective := h.bijective_fderiv
      eq_imp := h.eq_imp
      core := fun i t => toSphereThree_injective
        ((toSphereThree_ofSphereThree (hav' i (t, 0))).trans (hcore i t)) }
  have hloops : ∀ i, AreDisjointLoops (L.curve i) fun t => T i (t, 1) := fun i => by
    simpa using hT.areDisjointLoops i one_ne_zero
  refine ⟨T, fun i => Canon.linkingNumber (hloops i), ⟨hT, fun i => ⟨hloops i, rfl⟩⟩,
    fun i => funext fun q => ?_⟩
  obtain ⟨x, rfl⟩ := surjective_tubeCover q
  exact (congrArg toSphereThree (onSolidTorus_tubeCover (hT.periodic i) x)).trans
    (toSphereThree_ofSphereThree (hav' i x))

end Link

end Canon

end
