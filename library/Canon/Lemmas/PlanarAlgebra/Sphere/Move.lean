import Canon.Lemmas.BordismPresentation.Model.PlaneSmale
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.PlanarAlgebra.Sphere.Plane
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.DisjointSupports
import Canon.Lemmas.FurtherNotions.KirbySlide.MovedPiece
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.AllTangles

/-!
# Isotopies of the sphere
-/

open Set Metric Filter Topology FurtherNotions.PlanarIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace PlanarAlgebra

/-- An end of a smooth isotopy of the sphere. -/
abbrev IsIsotopyEnd (g : TwoSphere → TwoSphere) : Prop :=
  FurtherNotions.KirbyIsotopy.IsIsotopyEnd (𝓡 2) univ g

/-- The end of an isotopy of the sphere is the last stage of a smooth ambient isotopy. -/
theorem IsIsotopyEnd.exists_stage_eq {g : TwoSphere → TwoSphere} (hg : IsIsotopyEnd g) :
    ∃ F : Published2.AmbientIsotopy (𝓡 2) TwoSphere, ⇑(F.stage 1) = g := by
  obtain ⟨Φ, h1, h0, -, hΦ⟩ := hg
  exact ⟨⟨Φ, h1, h0⟩, funext fun x => congrArg Prod.snd (hΦ x)⟩

/-- The ends of isotopies of the sphere are closed under composition. -/
theorem IsIsotopyEnd.comp {f g : TwoSphere → TwoSphere} (hf : IsIsotopyEnd f)
    (hg : IsIsotopyEnd g) : IsIsotopyEnd (f ∘ g) :=
  (FurtherNotions.KirbyIsotopy.IsIsotopyEnd.comp hf hg).mono (subset_univ _)

/-- A diffeomorphism of the plane that fixes all points far away. -/
theorem exists_isIsotopyEnd_of_plane {f : ℂ ≃ₜ ℂ} (hf : PlaneDiffeo.IsOrientedDiffeo f) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → f z = z) :
    ∃ g, IsIsotopyEnd g ∧ (∀ z, g (toSphere z) = toSphere (f z)) ∧ g infinity = infinity := by
  obtain ⟨G, Gi, hG, hGi, h1, h2, h3, h4, L, hL, h5⟩ :=
    BordismPresentation.PlaneSmale.exists_isotopy_to_compactlySupported hf.contDiff
      hf.contDiff_symm f.symm_apply_apply (isCompact_closedBall (0 : ℂ) R) fun z hz =>
        hR z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
  obtain ⟨g, hg, hgf⟩ := FurtherNotions.KirbyIsotopy.exists_isIsotopyEnd_of_isSupportedFamily
    (I := 𝓡 2) isOpen_univ (fun z _ => isLocalDiffeomorph_toSphere z) toSphere_injective.injOn
    (Θ := G) ⟨hG, h3, ⟨Gi, hGi, fun t z => ⟨h1 t z, h2 t z⟩⟩, L, hL, subset_univ _, h5⟩
  refine ⟨g, hg.mono (subset_univ _), fun z => (hgf z trivial).trans (by rw [h4]),
    hg.eq_of_notMem ?_⟩
  rintro ⟨z, -, hz⟩
  exact toSphere_ne_infinity z hz

/-- Points far away in the plane are near the point at infinity. -/
theorem tendsto_toSphere : Tendsto toSphere (cocompact ℂ) (𝓝 infinity) := by
  rw [← coclosedCompact_eq_cocompact]
  exact (sphereEquiv.continuous.tendsto _).comp OnePoint.tendsto_coe_infty

section Discs

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {Y : ShadedPlanar.Colour}
  {T : ShadedPlanar.Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ} {S : Set ℂ}

/-- The plane stays connected without the discs of a picture. -/
theorem isPreconnected_compl_discs (h : IsRoundDrawing T v ρ S) [Finite ι] :
    IsPreconnected (⋃ i, closedBall (v i) (ρ i))ᶜ := by
  have h1 : IsPreconnected (punctured v ρ ∪ sphere 0 1) :=
    h.isPreconnected_punctured.subset_closure subset_union_left
      (union_subset subset_closure h.sphere_zero_subset_closure)
  have h2 : IsPreconnected (ball (0 : ℂ) 1)ᶜ := by
    refine (Jordan.isPreconnected_compl_closedBall 0 1).subset_closure
      (compl_subset_compl.2 ball_subset_closedBall) ?_
    rw [closure_compl, interior_closedBall _ one_ne_zero]
  have h3 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have h4 : (1 : ℂ) ∈ (ball (0 : ℂ) 1)ᶜ := fun h4 => (mem_ball.1 h4).ne (mem_sphere.1 h3)
  convert IsPreconnected.union (1 : ℂ) (Or.inr h3) h4 h1 h2 using 1
  ext z
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_union, punctured, Set.mem_sdiff]
  constructor
  · intro hz
    by_cases hz1 : z ∈ ball (0 : ℂ) 1
    · exact Or.inl (Or.inl ⟨hz1, hz⟩)
    · exact Or.inr hz1
  · rintro ((hz | hz) | hz) i hi
    · exact hz.2 i hi
    · exact (h.norm_lt_one hi).ne (mem_sphere_zero_iff_norm.1 hz)
    · exact hz (mem_ball_zero_iff.2 (h.norm_lt_one hi))

/-- A point outside the discs is moved to infinity. -/
theorem exists_isIsotopyEnd_infinity (h : IsRoundDrawing T v ρ S) [Finite ι] {p : ℂ}
    (hp : ∀ i, p ∉ closedBall (v i) (ρ i)) :
    ∃ g, IsIsotopyEnd g ∧ g (toSphere p) = infinity ∧
      ∀ i, ∀ z ∈ closedBall (v i) (ρ i), g (toSphere z) = toSphere z := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set U : Set TwoSphere := (⋃ i, toSphere '' closedBall (v i) (ρ i))ᶜ with hU
  have h1 : toSphere '' (⋃ i, closedBall (v i) (ρ i))ᶜ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩ h2
    obtain ⟨i, w, hw, hwz⟩ := mem_iUnion.1 h2
    exact hz (mem_iUnion_of_mem i (toSphere_injective hwz ▸ hw))
  have h2 : U ⊆ closure (toSphere '' (⋃ i, closedBall (v i) (ρ i))ᶜ) := by
    intro x hx
    by_cases h3 : x = infinity
    · rw [h3]
      refine mem_closure_of_tendsto tendsto_toSphere (mem_of_superset
        (isCompact_iUnion fun i => isCompact_closedBall (v i) (ρ i)).compl_mem_cocompact
          fun z hz => mem_image_of_mem _ hz)
    · obtain ⟨z, rfl⟩ : x ∈ range toSphere := range_toSphere ▸ h3
      refine subset_closure (mem_image_of_mem _ fun hz => hx ?_)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact mem_iUnion_of_mem i (mem_image_of_mem _ hi)
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image contMDiff_toSphere.continuous).isClosed).isOpen_compl
  have hpU : toSphere p ∈ U := h1 (mem_image_of_mem _ (by simpa using hp))
  have hUc : IsConnected U := ⟨⟨_, hpU⟩, ((isPreconnected_compl_discs h).image _
    contMDiff_toSphere.continuous.continuousOn).subset_closure h1 h2⟩
  have := ChartedSpace.locPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) TwoSphere
  obtain ⟨q, hq⟩ := (hUo.isConnected_iff_isPathConnected.1 hUc).joinedIn _ hpU infinity (by
    rw [hU, mem_compl_iff, mem_iUnion]
    rintro ⟨i, z, -, hz⟩
    exact toSphere_ne_infinity z hz)
  obtain ⟨Δ⟩ := FloerAnalysis.Isotopy.exists_drag (I := 𝓡 2) hUo q hq
  obtain ⟨F, hF⟩ := Published2.AmbientIsotopy.exists_stage_eq_of_symm Δ.map Δ.contMDiff_map
    Δ.contMDiff_symm Δ.map_zero
  refine ⟨Δ.map 1, ⟨F.track, F.fst_track, F.track_zero, ⟨univ, subset_univ _, isCompact_univ,
    fun _ x hx => (hx (mem_univ x)).elim⟩, fun x => by rw [F.track_apply, hF]⟩, Δ.map_one,
    fun i z hz => Δ.map_of_notMem _ _ fun h3 => h3 (mem_iUnion_of_mem i (mem_image_of_mem _ hz))⟩

end Discs

end PlanarAlgebra
