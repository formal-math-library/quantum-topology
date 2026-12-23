import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A function pulled back to a collared sphere

A function on an open set of a three-manifold is pulled back to a collared sphere and extended to a
cone in space, constant along the rays. Where it is transverse to the sphere its zeros there are
regular. A map of an open set into the range of a second collar gives a map of the spheres.

## Main definitions

* `Canon.PropertyR.pulledDom`, `Canon.PropertyR.pulledFun`
* `Canon.PropertyR.sphereTransfer`: the map of the spheres given by a map of the manifolds.

## Main results

* `Canon.PropertyR.fderiv_pulledFun_ne`
* `Canon.PropertyR.contMDiffAt_sphereTransfer`
* `Canon.PropertyR.contDiff_sphereTransfer_comp`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff
open Canon.Manifold.RadialCollar (direction coe_direction contMDiffOn_direction)

local instance pulledLevel_fact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance pulledLevel_nonempty : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

namespace Canon.PropertyR

variable {N : Type*} {c : Sphere2 × ℝ → N} {U : Set N} {G : N → ℝ}

/-- The cone over the points of the sphere in a set. -/
def pulledDom (c : Sphere2 × ℝ → N) (U : Set N) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v ≠ 0 ∧ c (direction v, 0) ∈ U}

/-- A function pulled back to the sphere, constant along the rays. -/
def pulledFun (c : Sphere2 × ℝ → N) (G : N → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  G (c (direction v, 0))

theorem direction_coe_sphere (y : Sphere2) : direction y.1 = y :=
  Subtype.ext (by rw [coe_direction (ne_zero_of_mem_unit_sphere y), norm_eq_of_mem_sphere y,
    inv_one, one_smul])

theorem pulledFun_coe (y : Sphere2) : pulledFun c G y.1 = G (c (y, 0)) := by
  rw [pulledFun, direction_coe_sphere]

theorem coe_mem_pulledDom_iff (y : Sphere2) : y.1 ∈ pulledDom c U ↔ c (y, 0) ∈ U := by
  simp [pulledDom, direction_coe_sphere, ne_zero_of_mem_unit_sphere y]

theorem direction_smul_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) {s : ℝ} (hs : 0 < s) :
    direction (s • v) = direction v := Subtype.ext (by
  rw [coe_direction (smul_ne_zero hs.ne' hv), coe_direction hv, norm_smul,
    Real.norm_of_nonneg hs.le, mul_inv, smul_smul, mul_comm s⁻¹, mul_assoc,
    inv_mul_cancel₀ hs.ne', mul_one])

theorem smul_mem_pulledDom {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ pulledDom c U) {s : ℝ}
    (hs : 0 < s) : s • v ∈ pulledDom c U :=
  ⟨smul_ne_zero hs.ne' hv.1, by rw [direction_smul_eq hv.1 hs]; exact hv.2⟩

theorem pulledFun_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ pulledDom c U) {s : ℝ}
    (hs : 0 < s) : pulledFun c G (s • v) = pulledFun c G v := by
  rw [pulledFun, direction_smul_eq hv.1 hs, pulledFun]

variable [TopologicalSpace N]

theorem isOpen_pulledDom (hc : Continuous c) (hU : IsOpen U) : IsOpen (pulledDom c U) :=
  contMDiffOn_direction.continuousOn.isOpen_inter_preimage isOpen_compl_singleton
    ((hU.preimage (hc.comp (Continuous.prodMk_left 0)) :
      IsOpen ((fun y : Sphere2 => c (y, 0)) ⁻¹' U)))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c)
include hcd

theorem contDiffOn_pulledFun (hG : ∀ x ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ G x) :
    ContDiffOn ℝ ∞ (pulledFun c G) (pulledDom c U) := fun v hv => by
  have hd : ContMDiffAt (𝓡 3) (𝓡 2) ∞ direction v :=
    contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds hv.1)
  exact (contMDiffAt_iff_contDiffAt.1 ((hG _ hv.2).comp v
    ((hcd.contMDiff _).comp v (hd.prodMk contMDiffAt_const)))).contDiffWithinAt

/-- Where the function is transverse to the sphere, a zero set of `F`, it is regular there. -/
theorem fderiv_pulledFun_ne (hc : Continuous c) (hU : IsOpen U)
    (hG : ∀ x ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ G x) {F : N → ℝ} {y : Sphere2}
    (hy : c (y, 0) ∈ U) (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ) F (c (y, 0)))
    (hF0 : ∀ z, F (c (z, 0)) = 0)
    (htr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (F x, G x)) (c (y, 0)))) :
    fderiv ℝ (pulledFun c G) y.1 ≠ 0 := by
  intro hzero
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set j : Sphere2 → Sphere2 × ℝ := fun z => (z, (0 : ℝ))
  set x := c (y, 0) with hx
  set P : N → ℝ × ℝ := fun q => (F q, G q)
  have hP : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P x :=
    hF.prodMk_space ((hG x hy).mdifferentiableAt hne)
  have hcol : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (y, 0) :=
    (hcd.contMDiff _).mdifferentiableAt hne
  have hj : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) j y :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  -- along the sphere both functions stand still to first order
  have hflat : mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (P ∘ c ∘ j) y = 0 := by
    have heq : P ∘ c ∘ j = (fun w : ℝ => ((0 : ℝ), w)) ∘ (pulledFun c G ∘ Subtype.val) := by
      funext z
      simp [P, j, pulledFun_coe, hF0]
    have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (pulledFun c G) y.1 :=
      (((contDiffOn_pulledFun hcd hG).differentiableOn hne).differentiableAt
        ((isOpen_pulledDom hc hU).mem_nhds
          ((coe_mem_pulledDom_iff y).2 hy))).mdifferentiableAt
    have hval : MDifferentiableAt (𝓡 2) (𝓡 3) ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) y :=
      (contMDiff_coe_sphere y).mdifferentiableAt one_ne_zero
    have hw : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun w : ℝ => ((0 : ℝ), w))
        ((pulledFun c G ∘ Subtype.val) y) :=
      (differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id |>.mdifferentiableAt
    have hzero₃ : mfderiv (𝓡 3) 𝓘(ℝ) (pulledFun c G) y.1 = 0 := by
      rw [mfderiv_eq_fderiv]; exact hzero
    rw [heq, mfderiv_comp y hw (hGd.comp y hval), mfderiv_comp y hGd hval, hzero₃,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have hsurj : Surjective ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P x).comp
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (y, 0))) :=
    htr.comp ((hcd (y, 0)).mfderivToContinuousLinearEquiv hne).surjective
  set T : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P x).comp
    (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (y, 0)) with hT
  have hzero' : ∀ v : EuclideanSpace ℝ (Fin 2), T (v, (0 : ℝ)) = 0 := fun v => by
    have h1 : mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) j y v = (v, (0 : ℝ)) :=
      DFunLike.congr_fun ((hasMFDerivAt_id y).prodMk (hasMFDerivAt_const (0 : ℝ) y)).mfderiv v
    have h2 := DFunLike.congr_fun hflat v
    rw [mfderiv_comp y (g := P) hP (hcol.comp y hj), mfderiv_comp y hcol hj] at h2
    rw [hT, ← h1]
    exact h2
  -- so the image of the differential is a line
  have hline : ∀ p : ℝ × ℝ, ∃ t : ℝ, p = t • T ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :=
    fun p => by
      obtain ⟨⟨v, t⟩, rfl⟩ := hsurj p
      refine ⟨t, ?_⟩
      have hsplit : ((v, t) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          (v, 0) + t • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by simp
      change T (v, t) = _
      rw [hsplit, map_add, map_smul, hzero', zero_add]
  obtain ⟨s, hs⟩ := hline (1, 0)
  obtain ⟨t, ht⟩ := hline (0, 1)
  set q := T ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
  have h1 : (1 : ℝ) = s * q.1 := congrArg Prod.fst hs
  have h2 : (0 : ℝ) = s * q.2 := congrArg Prod.snd hs
  have h3 : (1 : ℝ) = t * q.2 := congrArg Prod.snd ht
  have hq : q.2 = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · simp [h] at h1
    · exact h
  simp [hq] at h3

omit hcd

section Transfer

variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  {c' : Sphere2 × ℝ → N'} {g : N → N'}

/-- The map of the spheres given by a map of the manifolds, where that lands in the second collar;
arbitrary elsewhere. -/
def sphereTransfer (c : Sphere2 × ℝ → N) (c' : Sphere2 × ℝ → N') (g : N → N') (y : Sphere2) :
    Sphere2 :=
  (invFun c' (g (c (y, 0)))).1

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] in
theorem sphereTransfer_of_eq (hc' : IsOpenEmbedding c') {y y' : Sphere2}
    (h : g (c (y, 0)) = c' (y', 0)) : sphereTransfer c c' g y = y' := by
  rw [sphereTransfer, h, leftInverse_invFun hc'.injective]

/-- The transfer is smooth where the map lands in the collar. -/
theorem contMDiffAt_sphereTransfer (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c)
    (hc' : IsOpenEmbedding c') (hcd' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c')
    {y : Sphere2} (hg : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (c (y, 0)))
    (hy : g (c (y, 0)) ∈ range c') :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (sphereTransfer c c' g) y := by
  have hf : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun z => g (c (z, 0))) y :=
    hg.comp y ((hcd.contMDiff _).comp y (contMDiffAt_id.prodMk contMDiffAt_const))
  have hev : c' ∘ (fun z => invFun c' (g (c (z, 0)))) =ᶠ[𝓝 y] fun z => g (c (z, 0)) :=
    eventually_of_mem (hf.continuousAt.preimage_mem_nhds (hc'.isOpen_range.mem_nhds hy))
      fun z hz => invFun_eq (f := c') hz
  exact contMDiffAt_fst.comp y ((hcd' _).contMDiffAt_of_comp_o
    (hc'.isEmbedding.isInducing.continuousAt_iff.2 (hf.continuousAt.congr hev.symm))
    (hf.congr_of_eventuallyEq hev))

/-- A smooth regular curve is transferred to one, if a second map brings it back. -/
theorem contDiff_sphereTransfer_comp (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) (hc' : IsOpenEmbedding c')
    (hcd' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c') {g' : N' → N} {α : ℝ → Sphere2}
    (hα : ContDiff ℝ ∞ fun t => (α t).1) (hne : ∀ t, deriv (fun s => (α s).1) t ≠ 0)
    (hg : ∀ t, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (c (α t, 0)))
    (hg' : ∀ t, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g' (g (c (α t, 0))))
    (hinv : ∀ t, g' (g (c (α t, 0))) = c (α t, 0))
    (hmem : ∀ t, g (c (α t, 0)) ∈ range fun y => c' (y, 0)) :
    ContDiff ℝ ∞ (fun t => (sphereTransfer c c' g (α t)).1) ∧
      ∀ t, deriv (fun s => (sphereTransfer c c' g (α s)).1) t ≠ 0 := by
  set T := sphereTransfer c c' g with hT
  have hTc : ∀ t, c' (T (α t), 0) = g (c (α t, 0)) := fun t => by
    obtain ⟨y, hy⟩ := hmem t
    rw [hT, sphereTransfer_of_eq hc' hy.symm]
    exact hy
  have hA : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ α :=
    ContMDiff.codRestrict_sphere (n := 2) (contMDiff_iff_contDiff.2 hα) fun t => (α t).2
  have hTA : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (T ∘ α) := fun t =>
    (contMDiffAt_sphereTransfer hcd hc' hcd' (hg t) ⟨_, hTc t⟩).comp t (hA t)
  have hsm : ContDiff ℝ ∞ fun t => (T (α t)).1 :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hTA)
  refine ⟨hsm, fun t ht => hne t ?_⟩
  -- the transfer back, extended along the rays
  set R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    (sphereTransfer c' c g' (direction v)).1
  have hback : (fun s => (α s).1) = fun s => R (T (α s)).1 := funext fun s => by
    have h : g' (c' (T (α s), 0)) = c (α s, 0) := by rw [hTc s, hinv s]
    simp only [R, direction_coe_sphere, sphereTransfer_of_eq hc h]
  have hR : ContDiffAt ℝ ∞ R (T (α t)).1 := by
    have hd : ContMDiffAt (𝓡 3) (𝓡 2) ∞ direction (T (α t)).1 :=
      contMDiffOn_direction.contMDiffAt
        (isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere _))
    have hS : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (sphereTransfer c' c g') (T (α t)) :=
      contMDiffAt_sphereTransfer hcd' hc hcd (by rw [hTc t]; exact hg' t)
        ⟨_, by rw [hTc t, hinv t]⟩
    rw [← direction_coe_sphere (T (α t))] at hS
    exact contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp _ (contMDiff_coe_sphere _) (hS.comp (T (α t)).1 hd))
  have h := (hR.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hsm.differentiable (by simp)) t).hasDerivAt
  rw [hback]
  exact h.deriv.trans (by rw [ht, map_zero])

end Transfer

end Canon.PropertyR

end
