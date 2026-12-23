import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Crossing
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.TubeIntersection.Sign
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The crossings of a knot with a sphere

The proof gives each crossing of the core of a tube with a collared sphere the sign of the
derivative of the height over the sphere along the core.  The sum of these signs is the official
intersection number of the core with the sphere.
-/

noncomputable section

open Set Filter Topology Module Canon.SpherePair
open scoped Manifold ContDiff

namespace Published3.Links.CoreCrossings

theorem preserves_coord (a : ℝ) : (Manifold.Orientation.euclidean 1).Preserves
    Manifold.lineOrientation (fun u : EuclideanSpace ℝ (Fin 1) => a + u 0) := fun x => by
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun u : EuclideanSpace ℝ (Fin 1) => a + u 0) x =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.const_add a).fderiv
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    (finrank_self ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ)
    ?_ rfl ?_
  · exact ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation_reindex _).symm
  · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rw [hd]
    exact hdet.symm ▸ one_pos

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {f : Circle × ℂ → M} (L : SphereLevel f)

/-- The sphere has an orientation for which its collar preserves orientations. -/
theorem exists_orientation (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ oS : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (oS.prod Manifold.lineOrientation).Preserves oM L.collar := by
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) _ _)
  rcases ((Manifold.sphereOrientation 2).prod
    Manifold.lineOrientation).forall_preservesAt_or_forall_neg oM (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => L.collar_isLocalDiffeomorph x) with h | h
  · exact ⟨_, fun x => h x (mem_univ _)⟩
  · refine ⟨-Manifold.sphereOrientation 2, fun x => ?_⟩
    rw [Manifold.Orientation.neg_prod]
    exact (h x (mem_univ _)).of_neg_right

variable {oS : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  {oM : Manifold.Orientation (𝓡 3) M}

/-- The sign of a crossing of the core with the sphere. -/
theorem intersectionSign_eq (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hL : (oS.prod Manifold.lineOrientation).Preserves oM L.collar) {z : Circle}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : f (z, 0) = L.collar (y, 0)) :
    Manifold.intersectionSign Surface.circleOrientation oS oM (fun z => f (z, 0))
      (fun y => L.collar (y, 0)) z y = L.crossingSign z := by
  have hz : z ∈ L.points := (L.tube_mem_middle_iff z 0 (by simp)).1 ⟨y, h.symm⟩
  have hd := L.crossing hf hz
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  let ψ : EuclideanSpace ℝ (Fin 1) → Circle := Circle.exp ∘ fun u => a + u 0
  obtain rfl : ψ 0 = z := by simp [ψ, ha]
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have he (u) : e u = u 0 := rfl
  have hc := L.collar_isLocalDiffeomorph (y, 0)
  let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 1) → M :=
    L.collar ∘ Prod.map id (fun u => 0 + u 0)
  let s : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 1) :=
    Prod.map id e.symm ∘ hc.localInverse
  have hG0 : G (y, 0) = L.collar (y, 0) := by simp [G]
  have hcoord (c : ℝ) : MDifferentiable (𝓡 1) 𝓘(ℝ, ℝ)
      (fun u : EuclideanSpace ℝ (Fin 1) => c + u 0) := by
    refine Differentiable.mdifferentiable ?_
    fun_prop
  have hexp : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  have hs0 : s (f (ψ 0, 0)) = (y, 0) := by
    simp only [s, Function.comp_apply, h, hc.localInverse_left_inv hc.localInverse_mem_target]
    simp
  have hcr : ∀ᶠ x in 𝓝 (f (ψ 0, 0)), L.collar (hc.localInverse x) = x := by
    rw [h]
    exact hc.localInverse_eventuallyEq_right
  have hGs : (fun x => G (s x)) =ᶠ[𝓝 (f (ψ 0, 0))] id := by
    filter_upwards [hcr] with x hx
    have hex : (0 : ℝ) + e.symm (hc.localInverse x).2 0 = (hc.localInverse x).2 := by
      rw [zero_add, ← he, e.apply_symm_apply]
    show L.collar ((hc.localInverse x).1, 0 + e.symm (hc.localInverse x).2 0) = x
    rw [hex]
    exact hx
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hLd := L.collar_isLocalDiffeomorph.contMDiff.mdifferentiable hn
  have hid : MDifferentiable (𝓡 2) (𝓡 2)
      (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) := mdifferentiable_id
  have hGd : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) G (y, 0) :=
    (hLd _).comp _ ((hid _).prodMap (hcoord 0 _))
  have hsd : MDifferentiableAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) s (f (ψ 0, 0)) := by
    refine MDifferentiableAt.comp _ ((hid _).prodMap
      (e.symm.differentiable.mdifferentiable _)) ?_
    rw [h]
    exact hc.localInverse_contMDiffAt.mdifferentiableAt hn
  have hfd : MDifferentiableAt (𝓡 1) (𝓡 3) (fun z : Circle => f (z, 0)) (ψ 0) :=
    (hf.contMDiff.mdifferentiable hn _).comp _ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hψd : MDifferentiableAt (𝓡 1) (𝓡 1) ψ 0 := (hexp _).comp _ (hcoord a _)
  have hGo : (oS.prod (Manifold.Orientation.euclidean 1)).PreservesAt oM G (y, 0) :=
    (hL _).comp ((oS.preservesAt_id _).prodMap (preserves_coord 0 _) (hid _) (hcoord 0 _)) (hLd _)
      ((hid _).prodMap (hcoord 0 _))
  have hψo : (Manifold.Orientation.euclidean 1).PreservesAt Surface.circleOrientation ψ 0 :=
    (Surface.preserves_circleExp _).comp (preserves_coord a 0) (hexp _) (hcoord a _)
  have key := Manifold.intersectionSign_pushoff (f := fun z : Circle => f (z, 0)) (b := y)
    (h.trans hG0.symm) hs0 hGs hGd hsd hfd rfl hψd hGo hψo
  have hG1 : (fun b => G (b, 0)) = fun y => L.collar (y, 0) := by
    funext y
    simp [G]
  rw [hG1] at key
  set g : ℝ → ℝ := fun t => L.side (f (ψ 0 * Circle.exp t, 0)) with hg
  have hev : (fun u => (s (f (ψ u, 0))).2) =ᶠ[𝓝 0] fun u => e.symm (g (e u)) := by
    have hψc : ContinuousAt (fun u => f (ψ u, 0)) 0 :=
      (hfd.continuousAt.comp (f := ψ) hψd.continuousAt :)
    filter_upwards [hψc.eventually hcr] with u hu
    have hu' : ψ 0 * Circle.exp (e u) = ψ u := by simp [ψ, he, Circle.exp_add]
    simp only [hg, hu']
    conv_rhs => rw [← hu, L.side_collar]
    rfl
  have hder : fderiv ℝ (fun u => (s (f (ψ u, 0))).2) 0 =
      deriv g 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    have h1 := e.symm.hasFDerivAt.comp 0 ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt
      |>.comp_hasFDerivAt_of_eq 0 e.hasFDerivAt (map_zero e).symm)
    rw [hev.fderiv_eq]
    refine h1.fderiv.trans (ContinuousLinearMap.ext fun u => ?_)
    simp
  have hdet :
      (deriv g 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).det = deriv g 0 := by
    have := LinearMap.det_smul (deriv g 0) (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)
    rw [LinearMap.det_id, finrank_euclideanSpace_fin, pow_one, mul_one] at this
    exact this
  rw [key, hder, hdet, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [sign_neg hd, SphereLevel.crossingSign, if_neg hd.not_gt]
    simp
  · rw [sign_pos hd, SphereLevel.crossingSign, if_pos hd]
    simp

/-- The intersection number of the core of the tube with the sphere is the sum of the signs that the
proof gives to the crossings. -/
theorem intersectionNumber_eq (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hL : (oS.prod Manifold.lineOrientation).Preserves oM L.collar) :
    Manifold.intersectionNumber Surface.circleOrientation oS oM (fun z => f (z, 0))
      (fun y => L.collar (y, 0)) = ∑ z ∈ L.points, (L.crossingSign z : ℤ) := by
  classical
  have hmem (z : Circle) : z ∈ L.points ↔ ∃ y, L.collar (y, 0) = f (z, 0) := by
    rw [← L.tube_mem_middle_iff z 0 (by simp)]
    rfl
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  choose! y hy using fun z => (hmem z).1
  rw [Manifold.intersectionNumber_eq_sum _ _ _ _ _ (L.points.image fun z => (z, y z)),
    Finset.sum_image fun z _ z' _ h => congrArg Prod.fst h]
  · exact Finset.sum_congr rfl fun z hz => intersectionSign_eq L hf hL (hy z hz).symm
  · rintro ⟨z, x⟩ hzx
    refine Manifold.intersectionSign_of_ne fun h => hzx ?_
    have hz := (hmem z).2 ⟨x, h.symm⟩
    have hx : x = y z := congrArg Prod.fst
      (L.collar_isOpenEmbedding.injective (h.symm.trans (hy z hz).symm))
    exact Finset.mem_image.2 ⟨z, hz, by rw [hx]⟩

end Published3.Links.CoreCrossings
