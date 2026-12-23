import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Collar
import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Edges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FacePiece

/-!
# Surfaces homeomorphic to the disc are marked discs

A marked surface homeomorphic to the closed disc, with at least one marked point and all of them
on the boundary, is a closed disc with marked points on the circle: a homeomorphism from the disc
carries the marked points onto one another and is an orientation preserving diffeomorphism of the
punctured surfaces. No smoothness is claimed at the marked points.

## Main results

* `Canon.MarkedSurface.exists_discModel`
-/

noncomputable section

open Set Filter Metric Function Module
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open SmoothDisc

variable {S : MarkedSurface}

/-- The open unit disc is a Jordan domain. -/
lemma isJordanDomain_ball : IsJordanDomain (ball (0 : ℂ) 1) where
  isOpen := isOpen_ball
  isConnected := (convex_ball _ _).isConnected (nonempty_ball.2 one_pos)
  isBounded := isBounded_ball
  hasLogOn f hf h0 := hasLogOn_of_convex (convex_ball _ _) hf.continuousOn h0
  exists_curve := ⟨fun z => (z : ℂ), continuous_subtype_val, Subtype.val_injective, by
    rw [frontier_ball _ one_ne_zero]
    exact Subtype.range_coe.symm⟩

/-- **The disc model.** A marked surface homeomorphic to the closed disc with marked points, all on
the boundary, is a marked disc, by a homeomorphism that restricts to an orientation preserving
diffeomorphism of the punctured surfaces. -/
theorem exists_discModel (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) (hM : S.BoundaryMarked)
    (hne : S.marked.Nonempty) :
    ∃ (P : Finset SmoothDisc) (φ : SmoothDisc ≃ₜ S.carrier)
      (d : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (discSurface P).punctured S.punctured (⊤ : ℕ∞)),
      (∀ z, φ z ∈ S.marked ↔ z ∈ P) ∧ (∀ z ∈ P, ‖z.val‖ = 1) ∧ (∀ z, (d z).1 = φ z.1) ∧
      IsOrientationPreserving (discSurface P).puncturedOrientation S.puncturedOrientation d := by
  classical
  obtain ⟨H, hc, hbij, hb, hd, hpos⟩ := exists_discParametrisation e
  obtain ⟨n, a, ha, hdisj, hcov⟩ := exists_boundaryArcs hc hbij hb hM hne
  choose C b hbs hbd hCb harc hlc hlm hrc hrm using fun i =>
    (a i).exists_collar hc hbij hb hd (ha i)
  have hd' : Pairwise fun i j => Disjoint (C i).arc (C j).closedArc := fun i j hij => by
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro w hw hw'
    have hwi : H w ∈ (a i).inner := harc i ▸ mem_image_of_mem H hw
    rcases hw' with hw' | rfl | rfl
    · exact (hdisj hij).notMem_of_mem_left hwi (harc j ▸ mem_image_of_mem H hw')
    · obtain ⟨t, ht, e'⟩ := hwi
      exact (a i).notMem_marked t ht (e' ▸ hlm j)
    · obtain ⟨t, ht, e'⟩ := hwi
      exact (a i).notMem_marked t ht (e' ▸ hrm j)
  obtain ⟨F, hFc, hFi, hFb, hFs, hFcl, hFd, hFdet, hFG⟩ :=
    BoundaryCollar.exists_straightening C isJordanDomain_ball hd'
  rw [frontier_ball _ one_ne_zero] at hFs
  rw [closure_ball _ one_ne_zero] at hFcl
  set ι : SmoothDisc → ℂ := fun z => planeToComplex (SmoothDisc.val z)
  have hιc : Continuous ι := planeToComplex.continuous.comp SmoothDisc.continuous_val
  have hιn : ∀ z, ‖ι z‖ = ‖z.val‖ := fun z => norm_planeToComplex _
  have hιcb : ∀ z, ι z ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 ((hιn z).trans_le (SmoothDisc.norm_val_le z))
  have hιs : SurjOn ι univ (closedBall 0 1) := fun ζ hζ => by
    have hn : ‖planeToComplex.symm ζ‖ ≤ 1 := by
      rw [← norm_planeToComplex, planeToComplex.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hζ
    exact ⟨clamp (planeToComplex.symm ζ), mem_univ _, by
      simp only [ι]; rw [val_clamp hn, planeToComplex.apply_symm_apply]⟩
  have hFcb : ∀ z, F (ι z) ∈ closedBall (0 : ℂ) 1 := fun z =>
    hFcl ▸ mem_image_of_mem F (hιcb z)
  set π : SmoothDisc → S.carrier := fun z => H (F (ι z))
  have hπc : Continuous π :=
    hc.comp_continuous (hFc.comp_continuous hιc hιcb) hFcb
  have hπbij : Bijective π := by
    refine ⟨fun z w h => SmoothDisc.val_injective (planeToComplex.injective
      (hFi (hιcb z) (hιcb w) (hbij.injOn (hFcb z) (hFcb w) h))), fun x => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn (mem_univ x)
    obtain ⟨ζ, hζ, rfl⟩ := hFcl.superset hy
    obtain ⟨z, -, rfl⟩ := hιs hζ
    exact ⟨z, rfl⟩
  let φ : SmoothDisc ≃ₜ S.carrier :=
    (Equiv.ofBijective π hπbij).toHomeomorphOfContinuousClosed hπc hπc.isClosedMap
  have hbd' : ∀ z, π z ∈ S.boundary ↔ ‖z.val‖ = 1 := fun z => by
    rw [hb _ (hFcb z), ← hιn]
    constructor <;> intro h
    · obtain ⟨ζ, hζ, e'⟩ := hFs.superset (mem_sphere_zero_iff_norm.2 h)
      rw [← hFi (sphere_subset_closedBall hζ) (hιcb z) e']
      exact mem_sphere_zero_iff_norm.1 hζ
    · exact mem_sphere_zero_iff_norm.1
        (hFs ▸ mem_image_of_mem F (mem_sphere_zero_iff_norm.2 h))
  set P : Finset SmoothDisc := S.marked.image φ.symm with hP
  have hmk : ∀ z, π z ∈ S.marked ↔ z ∈ P := fun z => by
    rw [hP, Finset.mem_image]
    exact ⟨fun h => ⟨_, h, φ.symm_apply_apply z⟩,
      fun ⟨p, hp, e'⟩ => by
        subst e'
        show φ (φ.symm p) ∈ _
        rwa [φ.apply_symm_apply]⟩
  -- inside
  have hinside : ∀ z : SmoothDisc, ‖z.val‖ < 1 →
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π z ∧
        PreservesOrientationAt (discSurface P).orientation S.orientation π z := by
    intro z hz
    set v := SmoothDisc.val z
    have hzb : planeToComplex v ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((norm_planeToComplex v).trans_lt hz)
    have hy : F (planeToComplex v) ∈ ball (0 : ℂ) 1 := hFb ▸ mem_image_of_mem F hzb
    have hFat : ContDiffAt ℝ ∞ F (planeToComplex v) := hFd.contDiffAt (isOpen_ball.mem_nhds hzb)
    have hFs' : ContDiffAt ℝ ∞ (fun w => F (planeToComplex w)) v :=
      hFat.comp v planeToComplex.contDiff.contDiffAt
    refine preservesOrientationAt_of_plane_map (P := P) hz
      (h := fun w => H (F (planeToComplex w))) ((hd _ hy).contMDiffAt.comp v hFs'.contMDiffAt) ?_
    set D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (F (planeToComplex v))
    set A : ℂ →L[ℝ] ℂ := fderiv ℝ F (planeToComplex v)
    set L : EuclideanPlane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (fun w => H (F (planeToComplex w))) v
    have hL : L = D.comp (A.comp (planeToComplex : EuclideanPlane →L[ℝ] ℂ)) :=
      (((hd _ hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
        ((hFat.differentiableAt (by simp)).hasFDerivAt.comp v
          planeToComplex.hasFDerivAt).hasMFDerivAt).mfderiv
    have hD : ∀ u : ℂ, D u = u.re • D 1 + u.im • D Complex.I := fun u => by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg D (Complex.ext (by simp) (by simp))
    have he : planeToComplex (planePoint 1 0) = 1 ∧
        planeToComplex (planePoint 0 1) = Complex.I := by
      simp [planeToComplex_apply]
    show IsPositiveFrame _ (L (planePoint 1 0)) (L (planePoint 0 1))
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he.1, he.2,
      hD (A 1), hD (A Complex.I)]
    obtain ⟨κ, -, hiff⟩ := exists_isPositiveFrame_iff (H (F (planeToComplex v)))
    refine (hiff _ _).2 ?_
    have h₀ := (hiff _ _).1 (hpos _ hy)
    have hw := hFdet _ hzb
    simp only [planeWedge, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hw
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination mul_pos hw h₀
  -- along the edges
  have hrim : ∀ z : SmoothDisc, ‖z.val‖ = 1 → z ∉ P →
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π z ∧
        PreservesOrientationAt (discSurface P).orientation S.orientation π z := by
    intro z hz hzP
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨(hbd' z).2 hz, fun h => hzP ((hmk z).1 h)⟩)
    rw [← harc i] at hi
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hi
    have hFl : F (ι z) = C i (s, 0) := hbij.injOn (hFcb z) (hCb i _).1 hs.symm
    obtain ⟨G, hGs, -, hGb, hev⟩ := hFG i (ι z) s ((hιn z).trans hz) hFl
    refine preservesOrientationAt_of_halfPlane_map hz (hbs i) (hbd i) hGs.self_of_nhds hGb.1 ?_
      fun w hw => (hinside w hw).2
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hιc.tendsto z,
      Eventually.of_forall hιcb⟩).eventually hev] with w ⟨hw, hl⟩
    exact ⟨hw.1, by show H (F (ι w)) = _; rw [← hl]; exact (hCb i _).2⟩
  set π' : (discSurface P).carrier → S.carrier := π
  have hmk' : ∀ z, π' z ∈ S.marked ↔ z ∈ (discSurface P).marked := hmk
  have hsmooth : ∀ z, z ∉ (discSurface P).marked → ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π' z ∧
      PreservesOrientationAt (discSurface P).orientation S.orientation π' z := fun z hz =>
    (SmoothDisc.norm_val_le z).lt_or_eq.elim (hinside z) fun h => hrim z h hz
  have hcd := contMDiff_puncturedMap hmk' fun z hz => (hsmooth z hz).1
  have hpres := isOrientationPreserving_puncturedMap hmk' (fun z hz => (hsmooth z hz).1)
    fun z hz => (hsmooth z hz).2
  have hbij' : Bijective (puncturedMap hmk') :=
    ⟨fun z w h => Subtype.ext (hπbij.1 (congrArg Subtype.val h)), fun y => by
      obtain ⟨z, hz⟩ := hπbij.2 y.1
      exact ⟨⟨z, fun hm => y.2 (hz ▸ (hmk z).2 hm)⟩, Subtype.ext hz⟩⟩
  let ψ : (discSurface P).punctured ≃ₜ S.punctured :=
    (Equiv.ofBijective _ hbij').toHomeomorphOfContinuousClosed hcd.continuous
      (isClosedMap_puncturedMap hmk' hπc)
  refine ⟨P, φ, { toEquiv := ψ.toEquiv
                  contMDiff_toFun := hcd
                  contMDiff_invFun := contMDiff_symm_of_bijective_mfderiv ψ hcd
                    fun x => (hpres x).bijective },
    hmk, fun z hz => (hbd' z).1 (hM ((hmk z).2 hz)), fun _ => rfl, hpres⟩

end Canon.MarkedSurface

end
