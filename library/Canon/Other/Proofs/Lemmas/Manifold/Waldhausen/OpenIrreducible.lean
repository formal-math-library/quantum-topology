import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothSphere

/-!
# Open sets in which smooth spheres bound balls

An open set of an oriented smooth 3-manifold in which every regular level sphere bounds a smooth
ball is irreducible: a tame sphere bounding no ball would have near it a smooth one with the same
property, and that one is a regular level of the height of its collar.

## Main results

* `Canon.Chartwise.SpheresBoundBalls.isIrreducible`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- An open set of an oriented smooth 3-manifold in which smooth spheres bound smooth balls is
irreducible. -/
theorem SpheresBoundBalls.isIrreducible (o : ManifoldOrientation (𝓡 3) N) {O : Set N}
    (hO : IsOpen O) (h : SpheresBoundBalls O) : IsIrreducible O := by
  let U : TopologicalSpace.Opens N := ⟨O, hO⟩
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    (manifoldInterior_eq_univ_of_chartedSpace (M := U)), fun S ⟨φ⟩ h2 => ?_⟩
  by_contra hS
  obtain ⟨c, hc, hcl, hcb⟩ :=
    exists_smooth_sphere_of_not_boundsBall (o.restrict U) φ h2 hS
  -- the collar in the ambient manifold
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N := fun p => (c p : N)
  have he : Injective e := Subtype.val_injective.comp hc.injective
  have hel : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ e := fun p =>
    (hcl p).comp (K := 𝓡 3) (P := N) (U.isLocalDiffeomorph_val _)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set Φ := hel.toPartialDiffeomorphOfInjective he
  have hΦ : ∀ p, Φ.invFun (e p) = p := fun p => Φ.left_inv' (mem_univ p)
  have hfd : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (Φ.invFun x).2) (range e) :=
    (contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun).mono
      (range_subset_iff.2 fun p => Φ.map_source' (mem_univ p))
  have hro : IsOpen (range e) := hO.isOpenMap_subtype_val.comp hc.isOpenMap |>.isOpen_range
  have hreg : ∀ x ∈ range e, (Φ.invFun x).2 = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (Φ.invFun x).2) x ≠ 0 := by
    rintro _ ⟨p, rfl⟩ - h0
    have hcomp := mfderiv_comp p
      ((hfd.contMDiffAt (hro.mem_nhds (mem_range_self p))).mdifferentiableAt (by simp))
      (hel.contMDiff.mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.zero_comp,
      show (fun x => (Φ.invFun x).2) ∘ e = Prod.snd from funext fun q => congrArg Prod.snd (hΦ q),
      mfderiv_snd] at hcomp
    exact one_ne_zero (α := ℝ) (congrArg (fun L => L (0, (1 : ℝ))) hcomp)
  have hset : {x | x ∈ range e ∧ (Φ.invFun x).2 = 0} = Subtype.val '' range fun u => c (u, 0) := by
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      rw [hΦ] at hp
      exact ⟨c p, ⟨p.1, by rw [← hp]⟩, rfl⟩
    · rintro ⟨-, ⟨u, rfl⟩, rfl⟩
      exact ⟨mem_range_self (u, (0 : ℝ)), by
        simpa [e] using congrArg Prod.snd (hΦ (u, (0 : ℝ)))⟩
  have hl : IsEmbedding fun u => c (u, (0 : ℝ)) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨Ψ, -, -, htgt, hZ, hball⟩ := h _ _ hro hfd hreg
    (by rw [hset]; rintro - ⟨x, -, rfl⟩; exact x.2)
    (hset ▸ ⟨((IsEmbedding.subtypeVal.homeomorphImage _).symm).trans hl.toHomeomorph.symm⟩)
  -- the smooth ball gives a ball in the open set
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → U := fun y =>
    ⟨Ψ.symm y, hball (mem_image_of_mem _ y.2)⟩
  have hΨc : Continuous fun y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => Ψ.symm y :=
    Ψ.continuousOn_symm.comp_continuous continuous_subtype_val fun y => htgt ▸ mem_univ _
  have hfi : Injective f := fun a b hab => Subtype.ext <|
    Ψ.symm.injOn (by simp [htgt]) (by simp [htgt]) (congrArg Subtype.val hab)
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine hcb ⟨f, ((hΨc.subtype_mk _).isClosedEmbedding hfi).isEmbedding, ?_⟩
  apply (image_eq_image Subtype.val_injective).1
  rw [← hset, hZ, image_image]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, sphere_subset_closedBall hy⟩, mem_sphere_zero_iff_norm.1 hy, rfl⟩

end Canon.Chartwise

end
