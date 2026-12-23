/-
Skein algebras in which homotopic systems of curves have the same class.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.ClosedDomain.RigidCurves
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Homotopic systems of curves have the same class

Let `F` be an oriented surface charted on the plane and let `C`, `C'` be subsets of `F` over
which the vertical bands are framed links, so that both are systems of disjoint smooth simple
closed curves.  If `C` is deformed inside `F` by a homotopy which ends with an injective map
onto `C'`, then the two framed links have the same class in the skein algebra
(`Skein.HomotopyInvariant`).  This file derives it, for every ring and every parameter, from the
fact that free homotopy determines the curve systems of a surface up to isotopy; it passes to a
diffeomorphic surface charted on the half-plane.

## Main definitions and results

* `Skein.HomotopyInvariant`: the class of the vertical band over a system of curves only depends
  on the homotopy class of the system.
* `Skein.homotopyInvariant_of_forall`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

universe v

variable {F : Type v} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- **Homotopic systems of curves have the same class.**  If a homotopy inside the surface moves
`C` to `C'` and ends with an injective map, the vertical bands over `C` and over `C'` have the
same class in the skein algebra. -/
def HomotopyInvariant (o : Manifold.Orientation (𝓡 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    Prop :=
  ∀ ⦃C C' : Set F⦄ ⦃L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)⦄,
    (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 → (L' : Set (F × ℝ)) = C' ×ˢ Icc (-1 : ℝ) 1 →
    ∀ ⦃φ : ℝ × F → F⦄, ContinuousOn φ (Icc 0 1 ×ˢ C) → (∀ x ∈ C, φ (0, x) = x) →
      InjOn (fun x => φ (1, x)) C → (fun x => φ (1, x)) '' C = C' →
        SkeinModule.mk (thickenedOrientation o) R A L =
          SkeinModule.mk (thickenedOrientation o) R A L'

variable [T2Space F]

/-- The curves under a vertical band, carried to a surface charted on the half-plane, form a
curve system. -/
theorem exists_isCurveSystem_comp_diffeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M) {C : Set F} {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M),
      Surface.IsCurveSystem γ ∧ Φ '' C = ⋃ i, range (γ i) := by
  obtain ⟨n, b, hb, hset⟩ := L.exists_bands
  obtain ⟨γ, hγ, hγp, hγd, hγi, hC⟩ :=
    exists_curves_of_prod_Icc_eq_bandSet hb (hL.symm.trans hset) one_ne_zero
  refine ⟨n, fun i => Φ ∘ γ i, ⟨fun i => Φ.contMDiff.comp (hγ i), fun i t => ?_, fun i t h => ?_,
    fun i j t t' h => ?_, fun i t => ?_⟩, ?_⟩
  · exact congrArg Φ (hγp i t)
  · rw [mfderiv_comp t (Φ.mdifferentiable (by simp) _) ((hγ i).mdifferentiable (by simp) t)] at h
    have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) Φ (γ i t)) :=
      ((Φ.isLocalDiffeomorph (γ i t)).mfderivToContinuousLinearEquiv (by simp)).injective
    exact hγd i t (ContinuousLinearMap.ext fun v => hinj (by
      simpa using DFunLike.congr_fun h v))
  · obtain ⟨hij, k, hk⟩ := hγi i j t t' (Φ.injective h)
    exact ⟨hij, k, by simpa using hk⟩
  · have h : γ i t ∈ Φ ⁻¹' ((𝓡∂ 2).interior M) := by
      rw [Φ.preimage_interior (by simp)]
      exact BoundarylessManifold.isInteriorPoint
    exact h
  · rw [hC, image_iUnion]
    simp only [range_comp]

/-- If free homotopy determines the curve systems of the surfaces charted on the half-plane,
homotopic systems of curves have the same class. -/
theorem homotopyInvariant_of_forall (h : ∀ (M : Type v) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M],
      Manifold.Orientation (𝓡∂ 2) M → Surface.HomotopyDeterminesCurves M)
    (o : Manifold.Orientation (𝓡 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    HomotopyInvariant o R A := by
  intro C C' L L' hL hL' φ hφ h0 h1 hC'
  obtain ⟨M, _, _, _, o', Φ, hΦ⟩ :=
    Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin o
  have : T2Space M := Φ.toHomeomorph.t2Space
  obtain ⟨n, γ, hγ, hγC⟩ := exists_isCurveSystem_comp_diffeomorph Φ hL
  obtain ⟨n', γ', hγ', hγC'⟩ := exists_isCurveSystem_comp_diffeomorph Φ hL'
  -- the map at the end of the homotopy matches the curves
  have hmem : ∀ i t, Φ.symm (γ i t) ∈ C := fun i t => by
    obtain ⟨x, hx, hxt⟩ : γ i t ∈ Φ '' C := hγC ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩
    rwa [← hxt, Φ.symm_apply_apply]
  have hsub : ∀ y ∈ ⋃ i, range (γ i), Φ.symm y ∈ C := by
    rintro y hy
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact hmem i t
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic_comp hγ'
    (φ := fun y => Φ (φ (1, Φ.symm y)))
    (Φ.continuous.comp_continuousOn (hφ.comp
      (continuous_const.prodMk Φ.symm.continuous).continuousOn fun y hy =>
        ⟨right_mem_Icc.2 zero_le_one, hsub y hy⟩))
    (fun y hy y' hy' h => Φ.symm.injective (h1 (hsub y hy) (hsub y' hy') (Φ.injective h)))
    (by
      rw [← hγC, ← hγC', ← hC', image_image, image_image]
      exact image_congr fun x _ => by simp)
  -- each curve is homotopic to its image
  have hH' : ∀ i, Surface.LoopHomotopic (γ i) fun s => γ' (σ i) (ε i * s) := fun i => by
    refine Surface.LoopHomotopic.trans ?_ (hH i)
    let c : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
    have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
    refine ⟨fun q => Φ (φ (c q.1, Φ.symm (γ i q.2))), ?_, fun t => ?_, fun t => ?_,
      fun u t => ?_⟩
    · exact Φ.continuous.comp (hφ.comp_continuous ((hc.comp continuous_fst).prodMk
        (Φ.symm.continuous.comp ((hγ.contMDiff i).continuous.comp continuous_snd)))
        fun q => ⟨(projIcc 0 1 zero_le_one q.1).2, hmem i q.2⟩)
    · simp only [c, projIcc_left]
      rw [h0 _ (hmem i t), Φ.apply_symm_apply]
    · simp [c]
    · simp only [hγ.periodic i t]
  -- the classes agree on the surface over the half-plane, and are carried back
  have key := (h M o').curveClass_eq_of_equiv o' R A hγ hγ' σ hε hH'
  rw [← hγC, ← hγC'] at key
  have hsymm : o'.Preserves o Φ.symm := hΦ.diffeomorph_symm
  have back : ∀ {D : Set F} {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)},
      (K : Set (F × ℝ)) = D ×ˢ Icc (-1 : ℝ) 1 →
      SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A (Prod.map Φ.symm id)
        (curveClass o' R A (Φ '' D)) = SkeinModule.mk (thickenedOrientation o) R A K := by
    intro D K hK
    obtain ⟨m, δ, hδ, hδD⟩ := exists_isCurveSystem_comp_diffeomorph Φ hK
    obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc (γ := δ)
      (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ)) (fun _ => by norm_num) hδ.contMDiff
      hδ.periodic hδ.mfderiv_ne_zero (fun i t t' e => (hδ.eq_imp i i t t' e).2)
      (fun i j hij ⟨t, t', e⟩ => (hij (hδ.eq_imp i j t t' e).1).elim) hδ.isInteriorPoint
    let K' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (M × ℝ) := ⟨bandSet β, k, β, hβ, rfl⟩
    have hK' : (K' : Set (M × ℝ)) = (Φ '' D) ×ˢ Icc (-1 : ℝ) 1 := by
      rw [hδD, iUnion_prod_const]
      exact hset.symm
    have himg : Φ.symm '' (Φ '' D) = D := by rw [image_image]; simp
    rw [curveClass_eq_mk_of_coe_eq o' R A hK', ← FramedLink.ofSet_coe K', hK',
      SkeinAlgebra.map_mk_ofSet_prod o' o R A Φ.symm.contMDiff Φ.symm.injective hsymm ⟨K', hK'⟩,
      himg, ← hK, FramedLink.ofSet_coe]
  rw [← back hL, ← back hL', key]

end Skein
