import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Integral surgery on a link in the three-sphere is surgery on a framed link

A surgery gluing along open tubes around a link, given through universal covers, is a surgery
gluing along the same tubes read as maps of the open solid torus into the sphere.

## Main results

* `Canon.Link.IsSurgeryGluing.isFramedSurgeryGluing`
* `Canon.Link.IsSurgeryGluing.isFramedSurgery`
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- The universal cover of the open solid torus is a local diffeomorphism. -/
theorem SolidTorus.isLocalDiffeomorph_cover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ SolidTorus.cover := fun x => by
  refine isLocalDiffeomorphAt_of_injOn (U := Prod.fst ⁻¹' Ioo (x.1 - Real.pi) (x.1 + Real.pi))
    (isOpen_Ioo.preimage continuous_fst) SolidTorus.contMDiff_cover.contMDiffOn ?_
    (fun y _ => SolidTorus.bijective_differential_cover y)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rintro ⟨s, z⟩ ⟨hs₁, hs₂⟩ ⟨t, w⟩ ⟨ht₁, ht₂⟩ e
  simp only [SolidTorus.cover, Prod.mk.injEq] at e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.1
  have hp := Real.two_pi_pos
  have h₁ : (m : ℝ) < 1 := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    linarith
  have h₂ : (-1 : ℝ) < m := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    linarith
  norm_cast at h₁ h₂
  obtain rfl : m = 0 := by omega
  exact Prod.ext (by simpa using hm) e.2

namespace Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

open IsOpenTubeFamily

/-- A periodic local diffeomorphism of `ℝ × ℂ` read on the solid torus is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_onSolidTorus {f : ℝ × ℂ → M} (hf : ∀ t z, f (t + 1, z) = f (t, z))
    (h : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (onSolidTorus f) := fun q => by
  obtain ⟨x, rfl⟩ := SolidTorus.surjective_cover q
  let a : ℝˣ := Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')
  let c : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) a).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)
  have hc : onSolidTorus f ∘ SolidTorus.cover = f ∘ c := funext fun y => by
    have e : SolidTorus.cover y = tubeCover (c y) := Prod.ext
      (congrArg Circle.exp (mul_inv_cancel_left₀ Real.two_pi_pos.ne' y.1).symm) rfl
    exact (congrArg (onSolidTorus f) e).trans (onSolidTorus_tubeCover hf (c y))
  refine (SolidTorus.isLocalDiffeomorph_cover x).of_comp_right ?_
  rw [hc]
  exact (c.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (h (c x))

namespace IsSurgeryGluing

variable {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Off the link, the exterior map preserves orientation, at infinity too. -/
theorem preservesOrientationAt_exterior (g : L.IsSurgeryGluing o τ ψ σ) {q : SphereThree}
    (hq : q ∉ L.sphereImage) (hL : IsClosed L.sphereImage) :
    PreservesOrientationAt (ManifoldOrientation.sphere 3) o ψ q := by
  have hsmooth : ∀ p ∉ L.sphereImage, ContMDiffAt (𝓡 3) (𝓡 3) 1 ψ p := fun p hp =>
    (g.exterior_localDiffeomorph p hp).contMDiffAt.of_le (by simp)
  have hbij : ∀ p ∉ L.sphereImage, Function.Bijective (differential (𝓡 3) (𝓡 3) ψ p) :=
    fun p hp => ((g.exterior_localDiffeomorph p hp).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  have hfin : ∀ x ∉ L.image,
      PreservesOrientationAt (ManifoldOrientation.sphere 3) o ψ (toSphereThree x) := fun x hx => by
    have hx' : toSphereThree x ∉ L.sphereImage := fun h =>
      hx (toSphereThree_injective.mem_set_image.1 h)
    refine (preservesOrientationAt_or_neg (hbij _ hx')).resolve_right fun hn => ?_
    exact (g.exterior_oriented x hx).not_neg (isPositiveFrame_differential_single
      (o := -o) (hn.comp (preservesOrientationAt_toSphereThree x)
        ((hsmooth _ hx').mdifferentiableAt (by simp))
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))))
  by_cases hN : q = SphereThree.northPole
  · refine PreservesOrientationAt.of_frequently (hsmooth q hq) (hbij q hq) ?_
    have hpref : ConnectedSpace SphereThree := Subtype.connectedSpace
      (isConnected_sphere (by simp [← finrank_eq_rank]) 0 zero_le_one)
    have hne : (𝓝[≠] q).NeBot := by
      refine ⟨fun hbot => ?_⟩
      rcases isClopen_iff.1 ⟨isClosed_singleton, isOpen_singleton_iff_punctured_nhds q |>.2 hbot⟩
        with he | he
      · exact (singleton_ne_empty q) he
      · have := he.symm ▸ mem_univ (toSphereThree 0)
        exact toSphereThree_ne_northPole 0 ((mem_singleton_iff.1 this).trans hN)
    refine (Filter.Frequently.of_forall (fun _ => trivial) : ∃ᶠ _ in 𝓝[≠] q, True).filter_mono
      le_rfl |>.and_eventually (eventually_nhdsWithin_of_eventually_nhds
        (hL.isOpen_compl.mem_nhds hq) |>.and self_mem_nhdsWithin) |>.filter_mono nhdsWithin_le_nhds
      |>.mono ?_
    rintro p ⟨-, hp, hpq⟩
    have hpN : p ≠ SphereThree.northPole := fun h => hpq (h.trans hN.symm)
    have e := toSphereThree_ofSphereThree hpN
    exact e ▸ hfin _ fun h => hp (e ▸ mem_image_of_mem toSphereThree h)
  · have e := toSphereThree_ofSphereThree hN
    exact e ▸ hfin _ fun h => hq (e ▸ mem_image_of_mem toSphereThree h)

/-- A surgery gluing along tubes that are oriented tubes in the sphere is a gluing for surgery on
the framed link which they form. -/
theorem isFramedSurgeryGluing (g : L.IsSurgeryGluing o τ ψ σ)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ)) :
    IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o (sphereTube τ)
      (fun i => onSolidTorus (σ i)) ψ := by
  have hcore : (⋃ i, coreCircle (sphereTube τ i)) = L.sphereImage := by
    ext q
    simp [coreCircle, g.tubes.mem_sphereImage_iff]
  have hclosed : IsClosed L.sphereImage := hcore ▸ isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((g.tubes.isOpenEmbedding_sphereTube i).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hσ : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (onSolidTorus (σ i)) :=
    fun i => isLocalDiffeomorph_onSolidTorus (g.solid_periodic i) (g.solid_localDiffeomorph i)
  refine
    { link := hl
      newTube_isOpenEmbedding := fun i => .of_continuous_injective_isOpenMap
        (hσ i).contMDiff.continuous (fun p p' e => by
          obtain ⟨-, h₁, h₂⟩ := g.onSolidTorus_injective e
          exact Prod.ext h₁ h₂) (hσ i).isOpenMap
      newTube_isLocalDiffeomorph := hσ
      newTube_disjoint := fun i j hij => disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hp'⟩ =>
        hij (g.onSolidTorus_injective (hp.trans hp'.symm)).1
      contMDiffOn := hcore ▸ fun p hp =>
        (g.exterior_localDiffeomorph p hp).contMDiffAt.contMDiffWithinAt
      injOn := hcore ▸ g.exterior_injective
      image_compl := ?_
      orientation := fun p hp => g.preservesOrientationAt_exterior
        (hcore ▸ fun h => (mem_iUnion.1 h).elim hp) hclosed
      gluing := fun i z x hx => ?_ }
  · rw [hcore]
    ext y
    simp only [mem_compl_iff, mem_iUnion, coreCircle, mem_range, not_exists]
    constructor
    · rintro hy i a rfl
      exact g.core_notMem i _ hy
    · intro hy
      refine (g.cover y).resolve_right ?_
      rintro ⟨i, t, rfl⟩
      exact hy i (tubeCover (t, 0)).1 (onSolidTorus_tubeCover (g.solid_periodic i) (t, 0))
  · rw [exchangeCircles, g.onSolidTorus_eq i _ z (norm_pos_iff.2 hx)]
    exact congrArg (fun w => ψ (sphereTube τ i (z, w)))
      (by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I])

/-- Integral surgery along tubes that are oriented tubes in the sphere is surgery on the framed
link which they form. -/
theorem isFramedSurgery (g : L.IsSurgeryGluing o τ ψ σ)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ)) :
    IsFramedSurgery (ManifoldOrientation.sphere 3) o (sphereTube τ) :=
  ⟨_, _, g.isFramedSurgeryGluing hl⟩

end IsSurgeryGluing

end Link

end Canon
