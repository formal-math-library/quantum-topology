import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# π₁-injective surfaces have no compressing disc

In a surface with boundary a simple closed curve that spans a singular disc bounds an embedded
one: the surface is extended by an open collar, and a disc there whose rim avoids the collar cannot
enter it, as it would hold an unbounded ray of the collar. So a π₁-injective surface has no
compressing disc, as the rim of such a disc is null-homotopic in the surface.

## Main results

* `Canon.boundsDiscIn_univ_of_injOn_sphere`
* `Canon.IsPi1Injective.not_isCompressingDisc`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- In a surface with boundary a simple closed curve that spans a singular disc bounds an embedded
disc. -/
theorem boundsDiscIn_univ_of_injOn_sphere {S : Type*} [TopologicalSpace S]
    (hS : IsTopologicalManifoldWithBoundary 2 S) {F : ℂ → S}
    (hF : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (sphere 0 1)) :
    BoundsDiscIn univ (F '' sphere 0 1) := by
  have := hS.t2Space
  let _ := OpenCollarExtension.chartedSpace hS
  have hX : HasPlaneCharts (OpenCollarExtension 2 S) :=
    hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
  have hincl : Function.Injective (OpenCollarExtension.incl 2 S) := fun a b h ↦
    congrArg (fun p : OpenCollarExtension 2 S ↦ p.1.1) h
  obtain ⟨G, hG, hGim⟩ := exists_isDiscMap_of_injOn_sphere hX
    (F := OpenCollarExtension.incl 2 S ∘ F)
    ((OpenCollarExtension.incl 2 S).continuous.comp_continuousOn hF)
    (hincl.comp_injOn hi)
  have hzero : ∀ z ∈ sphere (0 : ℂ) 1, (G z).1.2 = 0 := fun z hz ↦ by
    obtain ⟨w, -, hw⟩ := hGim.subset ⟨z, hz, rfl⟩
    rw [← hw]
    rfl
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, (G z).1.2 = 0 := by
    intro z hz
    by_contra ht
    have hb := (G z).2.resolve_left ht
    let γ : Ioi (0 : ℝ) → OpenCollarExtension 2 S := fun s ↦
      ⟨((G z).1.1, s), Or.inr ⟨hb.1, le_of_lt s.2⟩⟩
    have hγ : Continuous γ :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have hmiss : γ ⁻¹' (G '' closedBall 0 1) = γ ⁻¹' (G '' ball 0 1) := by
      refine (preimage_mono (image_mono ball_subset_closedBall)).antisymm' ?_
      rintro s ⟨w, hw, hws⟩
      rw [← ball_union_sphere] at hw
      refine hw.elim (fun h ↦ ⟨w, h, hws⟩) fun h ↦ absurd (hzero w h) ?_
      rw [hws]
      exact s.2.ne'
    have hclopen : IsClopen (γ ⁻¹' (G '' closedBall 0 1)) :=
      ⟨hG.isCompact_image.isClosed.preimage hγ,
        hmiss ▸ (hG.isOpen_image_ball hX).preimage hγ⟩
    have hne : (γ ⁻¹' (G '' closedBall 0 1)).Nonempty :=
      ⟨⟨(G z).1.2, lt_of_le_of_ne hb.2 (Ne.symm ht)⟩, z, hz, rfl⟩
    have : PreconnectedSpace (Ioi (0 : ℝ)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
    obtain ⟨C, hC⟩ := (hG.isCompact_image.image
      (continuous_snd.comp continuous_subtype_val)).bddAbove
    have hmem : γ ⟨max C 0 + 1, by
        show (0 : ℝ) < max C 0 + 1
        positivity⟩ ∈ G '' closedBall 0 1 :=
      (hclopen.eq_univ hne).ge (mem_univ _)
    linarith [le_max_left C 0, show max C 0 + 1 ≤ C from hC ⟨_, hmem, rfl⟩]
  have himage : (fun z ↦ (G z).1.1) '' sphere 0 1 = F '' sphere 0 1 := by
    rw [show (fun z ↦ (G z).1.1) = (fun p : OpenCollarExtension 2 S ↦ p.1.1) ∘ G from rfl,
      image_comp, hGim, ← image_comp]
    rfl
  rw [← himage]
  exact boundsDiscIn_image_sphere
    ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hG.continuousOn)
    fun z hz w hw h ↦ hG.injOn hz hw
      (Subtype.ext (Prod.ext h ((hball z hz).trans (hball w hw).symm)))

/-- A π₁-injective properly embedded surface has no compressing disc. -/
theorem IsPi1Injective.not_isCompressingDisc {M : Type*} [TopologicalSpace M] {S : Set M}
    (hinj : IsPi1Injective S) (hS : IsTopologicalManifoldWithBoundary 2 S)
    (f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M) : ¬ IsCompressingDisc S f := by
  rintro ⟨hf, hpre, hno⟩
  have hrim : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 → f v ∈ S := fun v hv ↦ hpre.ge hv
  let ι : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
    ⟨fun v ↦ ⟨f (ι v), hrim _ (mem_sphere_zero_iff_norm.1 v.2)⟩,
      (hf.continuous.comp ι.continuous).subtype_mk _⟩
  let j : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have hjR : (j.comp R).Nullhomotopic :=
    ((id_nullhomotopic _).comp_left ι).comp_right ⟨f, hf.continuous⟩
  have hγ : (rimLoop.map R.continuous).Homotopic (Path.refl _) := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    refine (fundamentalGroup_map_injective_iff _ _).1 (hinj _)
      (Path.Homotopic.Quotient.mk (rimLoop.map R.continuous)) ?_
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.eq]
    exact homotopic_refl_of_rim_nullhomotopic hjR fun θ ↦ rfl
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let c : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun u ↦ ⟨e u, by simp [Circle.norm_coe]⟩, by fun_prop⟩
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic
    ((nullhomotopic_of_rim_homotopic_refl hγ).comp_left c)
  let G : ℂ → S := Function.extend
    (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ e.symm v) F fun _ ↦ R (c 1)
  have hG : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, G (e.symm v) = F v :=
    (e.symm.injective.comp Subtype.val_injective).extend_apply _ _
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz ↦ by simpa using hz
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (F.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk
      fun z : closedBall (0 : ℂ) 1 ↦ hmem z z.2)).congr fun z ↦ ?_
    exact (hG ⟨e z, hmem z z.2⟩).symm.trans (congrArg G (e.symm_apply_apply _))
  have hGs : ∀ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1),
      (G z : M) = f ⟨e z, hmem z (sphere_subset_closedBall hz)⟩ := fun z hz ↦ by
    have h := hG ⟨e z, hmem z (sphere_subset_closedBall hz)⟩
    simp only [e.symm_apply_apply] at h
    rw [h, show F ⟨e z, _⟩ = R (c ⟨z, hz⟩) from hF ⟨z, hz⟩ _]
    rfl
  obtain ⟨d, hd, -, hd'⟩ := boundsDiscIn_univ_of_injOn_sphere hS hGc fun z hz w hw h ↦ by
    have := hf.injective ((hGs z hz).symm.trans ((congrArg Subtype.val h).trans (hGs w hw)))
    exact e.injective (congrArg Subtype.val this)
  refine hno ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd,
    range_subset_iff.2 fun v ↦ (d v).2, ?_⟩
  rw [image_comp, hd', ← image_comp]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, by simpa using hz, (hGs z hz).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.symm v, by simpa using hv,
      (hGs _ (by simpa using hv)).trans (congrArg f (Subtype.ext (e.apply_symm_apply _)))⟩

end Canon
