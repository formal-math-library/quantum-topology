import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Marks
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# The planar piece as a parametrised surface, and moves of a surgery sphere

The trace of a surgery sphere in the complement of the knot is the smooth injective image of the
sphere off the new core; carrying the data along a diffeomorphism of the 3-sphere carries it along,
and both tubes may be squeezed alike without changing the trace.

## Main definitions

* `Canon.PropertyR.SurgerySphere.domain`, `Canon.PropertyR.SurgerySphere.param`
* `Canon.PropertyR.SurgerySphere.squeezed`

## Main results

* `Canon.PropertyR.SurgerySphere.range_param`, `Canon.PropertyR.SurgerySphere.param_transport`,
  `Canon.PropertyR.SurgerySphere.planar_squeezed`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

local instance : Nonempty SphereThree := ⟨toSphereThree 0⟩

open BorromeanTubes (squeeze)

variable {K : Knot} (S : SurgerySphere K)

/-- The core of the tube is the knot. -/
theorem coreCircle_tube : coreCircle S.tube = K.1.sphereImage :=
  S.seifert.1.range_core

private theorem iUnion_core {M : Type*} (f : Circle × ℂ → M) :
    (⋃ _ : Unit, coreCircle f) = coreCircle f :=
  iUnion_const _

theorem injOn_map : InjOn S.map (coreCircle S.tube)ᶜ := by
  simpa only [iUnion_core] using S.gluing.injOn

theorem isLocalDiffeomorphAt_map {p : SphereThree} (hp : p ∉ coreCircle S.tube) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ S.map p :=
  S.gluing.isLocalDiffeomorphAt fun h => hp (by simpa only [iUnion_core] using h)

theorem contMDiff_section : ContMDiff (𝓡 2) (𝓡 3) ∞ fun x => S.collar (x, 0) :=
  S.collar_isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The sphere off the new core. -/
def domain : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨{x | S.collar (x, 0) ∉ coreCircle S.newTube},
    ((isCompact_range ((S.gluing.newTube_isOpenEmbedding ()).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.preimage
        S.contMDiff_section.continuous).isOpen_compl⟩

theorem mem_domain {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ S.domain ↔ S.collar (x, 0) ∉ coreCircle S.newTube :=
  Iff.rfl

/-- The planar piece, parametrised by the sphere off the new core. -/
def param (x : S.domain) : SphereThree :=
  invFunOn S.map (coreCircle S.tube)ᶜ (S.collar (x.1, 0))

theorem param_notMem (x : S.domain) : S.param x ∉ coreCircle S.tube :=
  invFunOn_mem (S.image_map.symm.subset x.2)

theorem map_param (x : S.domain) : S.map (S.param x) = S.collar (x.1, 0) :=
  invFunOn_eq (S.image_map.symm.subset x.2)

theorem range_param : range S.param = S.planar := by
  refine Subset.antisymm (range_subset_iff.2 fun x =>
    ⟨S.param_notMem x, show S.map _ ∈ S.carrier from ⟨x.1, (S.map_param x).symm⟩⟩) ?_
  rintro p ⟨hp, x, hx : S.collar (x, 0) = S.map p⟩
  have hxd : x ∈ S.domain := S.mem_domain.2 fun h =>
    S.image_map.subset (mem_image_of_mem _ hp) (hx ▸ h)
  exact ⟨⟨x, hxd⟩, S.injOn_map (S.param_notMem _) hp ((S.map_param _).trans hx)⟩

theorem injective_param : Injective S.param := fun x y h =>
  Subtype.ext (congrArg Prod.fst (S.collar_isOpenEmbedding.injective
    (a₁ := (x.1, (0 : ℝ))) (a₂ := (y.1, (0 : ℝ))) (by rw [← S.map_param, ← S.map_param, h])))

theorem contMDiff_param : ContMDiff (𝓡 2) (𝓡 3) ∞ S.param := fun x => by
  have h := (contMDiffAt_invFunOn_of_injOn S.isOpen_compl_core S.injOn_map (S.param_notMem x)
    (S.isLocalDiffeomorphAt_map (S.param_notMem x))).1
  rw [S.map_param x] at h
  exact h.comp x (S.contMDiff_section.comp contMDiff_subtype_val).contMDiffAt

theorem injective_mfderiv_param (x : S.domain) :
    Injective (mfderiv (𝓡 2) (𝓡 3) S.param x) := by
  have hsec : Injective (mfderiv (𝓡 2) (𝓡 3) (fun y : S.domain => S.collar (y.1, 0)) x) := by
    have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : S.domain → _) x :=
      contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hin : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun y : S.domain => (y.1, (0 : ℝ))) x
        ((mfderiv (𝓡 2) (𝓡 2) (Subtype.val : S.domain → _) x).prod 0) :=
      hval.hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℝ) x)
    have hcomp := ((S.collar_isLocalDiffeomorph (x.1, 0)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x hin
    rw [show (fun y : S.domain => S.collar (y.1, 0)) = S.collar ∘ fun y => (y.1, (0 : ℝ)) from rfl,
      hcomp.mfderiv]
    refine (bijective_differential (S.collar_isLocalDiffeomorph (x.1, 0)) (by simp)).1.comp ?_
    intro v w h
    exact (bijective_differential (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) (S.domain.isLocalDiffeomorph_val (n := ∞) x) (by simp)).1
      (congrArg (fun p => p.1) h)
  intro v w h
  refine hsec ?_
  have hcomp := ((S.isLocalDiffeomorphAt_map (S.param_notMem x)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x
      (S.contMDiff_param.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have heq : (fun y : S.domain => S.collar (y.1, 0)) = S.map ∘ S.param :=
    funext fun y => (S.map_param y).symm
  rw [heq, hcomp.mfderiv]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) S.map (S.param x)) h

/-- A point of the sphere in the new torus comes from the old tube. -/
theorem param_eq_tube {x : S.domain} {z : Circle} {w : ℂ} (hw : w ≠ 0)
    (h : S.collar (x.1, 0) = S.newTube (z, w)) :
    S.param x = S.tube (exchangeCircles (z, w)) :=
  S.injOn_map (S.param_notMem x)
    (fun hm => S.seifert.1.notMem (exchangeCircles_snd_ne_zero (p := (z, w)) hw)
      (S.coreCircle_tube ▸ hm))
    (by rw [S.map_param, h]; exact S.gluing.newTube_eq () (q := (z, w)) hw)

theorem param_transport {K' : Knot} {D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    {hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D}
    {hK : D '' K.1.sphereImage = K'.1.sphereImage} (x : S.domain) :
    (S.transport D hD hK).param x = D (S.param x) := by
  refine (S.transport D hD hK).injOn_map ((S.transport D hD hK).param_notMem x) ?_ ?_
  · rw [coreCircle_tube, mem_compl_iff, ← hK]
    rintro ⟨p, hp, e⟩
    exact S.param_notMem x (S.coreCircle_tube.symm ▸ D.injective e ▸ hp)
  · refine ((S.transport D hD hK).map_param x).trans ?_
    show S.collar (x.1, 0) = S.map (D.symm (D (S.param x)))
    rw [D.symm_apply_apply, S.map_param]

/-- The data with both tubes squeezed alike into thinner ones. -/
def squeezed {ρ : ℝ} (hρ : 0 < ρ) : SurgerySphere K where
  surgered := S.surgered
  tube := S.tube ∘ fun q => (q.1, squeeze ρ q.2)
  newTube := S.newTube ∘ fun q => (q.1, squeeze ρ q.2)
  map := S.map
  seifert := S.seifert.comp_squeeze hρ
  gluing := by
    refine S.gluing.comp_squeeze (fun _ => hρ) ⟨fun _ => ?_, fun i j h => absurd rfl h,
      inferInstance⟩
    obtain ⟨h, -⟩ := S.seifert.comp_squeeze hρ
    rwa [← h.range_core] at h
  collar := S.collar
  collar_isOpenEmbedding := S.collar_isOpenEmbedding
  collar_isLocalDiffeomorph := S.collar_isLocalDiffeomorph
  marks := S.marks
  newTube_mem_iff := fun z w => S.newTube_mem_iff z (squeeze ρ w)

theorem planar_squeezed {ρ : ℝ} (hρ : 0 < ρ) : (S.squeezed hρ).planar = S.planar := by
  simp only [planar, coreCircle_tube]
  rfl

end Canon.PropertyR.SurgerySphere
