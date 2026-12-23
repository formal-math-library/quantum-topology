import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingStep

/-!
# The map between the exteriors of two gluings

When the exterior of one gluing goes into the exterior of another one onto the same manifold, and
the two agree at the pole, the exteriors in space are related by an open embedding.

## Main results

* `Canon.SpatialFramedLink.IsGluedBy.exists_exteriorMap`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.SpatialFramedLink

open CircleSurgery (isLocalDiffeomorphAt_toSphereThree)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {A B : SpatialFramedLink}
  {ψA ψB : SphereThree → M}

/-- If the exterior of `A` goes into that of `B` and both gluings agree at the pole, then one
exterior map is the other composed with an open embedding of the exteriors in space. -/
theorem IsGluedBy.exists_exteriorMap (gA : A.IsGluedBy o ψA) (gB : B.IsGluedBy o ψB)
    (hN : ψA SphereThree.northPole = ψB SphereThree.northPole)
    (hsub : ∀ q ∉ A.toLink.sphereImage, ∃ q' ∉ B.toLink.sphereImage, ψB q' = ψA q) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ F A.toLink.imageᶜ ∧ InjOn F A.toLink.imageᶜ ∧
      ∀ x ∉ A.toLink.image, Bijective (fderiv ℝ F x) ∧ F x ∉ B.toLink.image ∧
        ψB (toSphereThree (F x)) = ψA (toSphereThree x) := by
  obtain ⟨τ, σ, -, g⟩ := gA
  obtain ⟨τ', σ', -, g'⟩ := gB
  have hout : ∀ (L : Link) (x : EuclideanSpace ℝ (Fin 3)), x ∉ L.image →
      toSphereThree x ∉ L.sphereImage := fun L x hx h =>
    hx (toSphereThree_injective.mem_set_image.1 h)
  set U := B.toLink.imageᶜ
  have hU : IsOpen U := B.toLink.isCompact_image.isClosed.isOpen_compl
  set G := ψB ∘ toSphereThree
  have hG : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G y := fun y hy =>
    (isLocalDiffeomorphAt_toSphereThree y).comp (hg := g'.exterior_localDiffeomorph _ (hout _ y hy))
  have hGs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G U := fun y hy => (hG y hy).contMDiffAt.contMDiffWithinAt
  have hGi : InjOn G U := fun y hy z hz e =>
    toSphereThree_injective (g'.exterior_injective (hout _ y hy) (hout _ z hz) e)
  have hex : ∀ x ∉ A.toLink.image, ∃ y ∈ U, G y = ψA (toSphereThree x) := fun x hx => by
    obtain ⟨q, hq, hqe⟩ := hsub _ (hout _ x hx)
    obtain rfl | ⟨y, rfl⟩ : q = SphereThree.northPole ∨ q ∈ range toSphereThree := by
      by_cases h : q = SphereThree.northPole
      · exact .inl h
      · exact .inr ⟨_, toSphereThree_ofSphereThree h⟩
    · rw [← hN] at hqe
      exact absurd (g.exterior_injective (A.toLink.northPole_notMem_sphereImage) (hout _ x hx) hqe)
        (toSphereThree_ne_northPole x).symm
    · exact ⟨y, fun hy => hq (mem_image_of_mem _ hy), hqe⟩
  set F := fun x => invFunOn G U (ψA (toSphereThree x))
  have hF : ∀ x ∉ A.toLink.image, F x ∈ U ∧ G (F x) = ψA (toSphereThree x) := fun x hx =>
    invFunOn_pos (hex x hx)
  have hloc : ∀ x ∉ A.toLink.image, ContDiffAt ℝ ∞ F x ∧ Bijective (fderiv ℝ F x) :=
    fun x hx => by
      obtain ⟨hy, hGy⟩ := hF x hx
      have hfs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψA ∘ toSphereThree) x :=
        ((isLocalDiffeomorphAt_toSphereThree x).comp
          (hg := g.exterior_localDiffeomorph _ (hout _ x hx))).contMDiffAt
      have hbG : Bijective (differential (𝓡 3) (𝓡 3) G (F x)) :=
        bijective_differential (hG _ hy) (by simp)
      have hinv := (map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hU hGs hGi hy hbG).2
      rw [hGy] at hinv
      have hFs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x := hinv.comp x hfs
      refine ⟨contMDiffAt_iff_contDiffAt.1 hFs, ?_⟩
      have hev : G ∘ F =ᶠ[𝓝 x] ψA ∘ toSphereThree :=
        (A.toLink.isCompact_image.isClosed.isOpen_compl.eventually_mem hx).mono fun z hz =>
          (hF z hz).2
      have hchain : mfderiv (𝓡 3) (𝓡 3) (ψA ∘ toSphereThree) x =
          (mfderiv (𝓡 3) (𝓡 3) G (F x)).comp (mfderiv (𝓡 3) (𝓡 3) F x) := by
        rw [← hev.mfderiv_eq]
        exact mfderiv_comp x ((hG _ hy).mdifferentiableAt (by simp))
          (hFs.mdifferentiableAt (by simp))
      have hbA := bijective_differential ((isLocalDiffeomorphAt_toSphereThree x).comp
        (hg := g.exterior_localDiffeomorph _ (hout _ x hx))) (by simp)
      rw [differential, hchain] at hbA
      have hinj : Injective (fderiv ℝ F x) := by
        rw [← mfderiv_eq_fderiv]
        exact hbA.1.of_comp (f := mfderiv (𝓡 3) (𝓡 3) G (F x))
      exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ F x).toLinearMap) hinj⟩
  refine ⟨F, fun x hx => (hloc x hx).1.contDiffWithinAt, fun x hx z hz e => ?_,
    fun x hx => ⟨(hloc x hx).2, (hF x hx).1, (hF x hx).2⟩⟩
  refine toSphereThree_injective (g.exterior_injective (hout _ x hx) (hout _ z hz) ?_)
  rw [← (hF x hx).2, ← (hF z hz).2, e]

end Canon.SpatialFramedLink

end
