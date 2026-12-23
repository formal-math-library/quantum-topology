import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies

/-!
# The other disc of a circle on the sphere

The outside of a closed disc of the 2-sphere is the inside of another disc with the same rim.

## Main results

* `Canon.IsDiscMap.exists_compl`
-/

noncomputable section

open Set Metric Function Complex

namespace Canon

/-- The outside of a disc of the sphere is the inside of a disc with the same rim. -/
theorem IsDiscMap.exists_compl {g : ℂ → TwoSphere} (hg : IsDiscMap g) :
    ∃ G : ℂ → TwoSphere, IsDiscMap G ∧ G '' sphere 0 1 = g '' sphere 0 1 ∧
      G '' ball 0 1 = (g '' closedBall 0 1)ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set q := g 0
  set σ : OpenPartialHomeomorph TwoSphere ℂ := (stereographic' 2 q).trans
    orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : σ.source = {q}ᶜ := by simp [σ]
  have htgt : σ.target = univ := by simp [σ]
  have hσt : ∀ z, z ∈ σ.target := fun z => htgt ▸ mem_univ z
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, g z ∈ σ.source := fun z hz => by
    rw [hsrc]
    intro e
    rw [hg.injOn (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one) e] at hz
    simp at hz
  set γ : Circle → ℂ := fun z => σ (g z)
  have hsph : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  have hγ : Continuous γ := (σ.continuousOn.comp (hg.continuousOn.mono sphere_subset_closedBall)
    fun z hz => hne z hz).comp_continuous continuous_subtype_val hsph
  have hγi : Injective γ := fun z w e => Subtype.ext (hg.injOn (sphere_subset_closedBall (hsph z))
    (sphere_subset_closedBall (hsph w)) (σ.injOn (hne _ (hsph z)) (hne _ (hsph w)) e))
  obtain ⟨F, hFc, hFi, hFs, -⟩ := exists_jordan_disc hγ hγi
  have hG : IsDiscMap (σ.symm ∘ F) := ⟨σ.continuousOn_symm.comp hFc fun z _ => hσt _,
    σ.symm.injOn.comp hFi fun z _ => hσt _⟩
  have hrim : (σ.symm ∘ F) '' sphere 0 1 = g '' sphere 0 1 := by
    rw [image_comp, hFs]
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, hsph z, (σ.left_inv (hne _ (hsph z))).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, σ.left_inv (hne z hz)⟩
  have hq : q ∉ (σ.symm ∘ F) '' closedBall 0 1 := by
    rintro ⟨z, -, e⟩
    have h := σ.map_target (hσt (F z))
    rw [show σ.symm (F z) = q from e, hsrc] at h
    exact h rfl
  -- both circles separate into an inside and a connected outside
  have hpc : ∀ {G : ℂ → TwoSphere}, IsDiscMap G → IsPreconnected (G '' closedBall 0 1)ᶜ :=
    fun {G} hG => by
      have h := isPreconnected_compl_discs (ι := Unit) (g := fun _ => G) (fun _ => hG)
        fun i j hij => absurd rfl hij
      rwa [iUnion_const] at h
  have hin : ∀ {G : ℂ → TwoSphere}, IsDiscMap G →
      IsOpen (G '' ball 0 1) ∧ IsPreconnected (G '' ball 0 1) := fun {G} hG =>
    ⟨hG.isOpen_image_ball hasPlaneCharts_sphere,
      (convex_ball (0 : ℂ) 1).isPreconnected.image G (hG.continuousOn.mono ball_subset_closedBall)⟩
  have hsplit : ∀ {G : ℂ → TwoSphere}, IsDiscMap G → ∀ y,
      y ∈ G '' ball 0 1 ∨ y ∈ G '' sphere 0 1 ∨ y ∈ (G '' closedBall 0 1)ᶜ := fun {G} _ y => by
    by_cases hy : y ∈ G '' closedBall 0 1
    · rw [← ball_union_sphere, image_union] at hy
      exact hy.imp id Or.inl
    · exact Or.inr (Or.inr hy)
  have hoff : ∀ {G : ℂ → TwoSphere}, IsDiscMap G → Disjoint (G '' ball 0 1) (G '' sphere 0 1) :=
    fun {G} hG => disjoint_left.2 fun y ⟨u, hu, e⟩ ⟨v, hv, e'⟩ => by
      rw [hG.injOn (ball_subset_closedBall hu) (sphere_subset_closedBall hv) (e.trans e'.symm),
        mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hu
      exact lt_irrefl _ hu
  set G := σ.symm ∘ F
  have hd : ∀ {K : ℂ → TwoSphere}, Disjoint (K '' ball 0 1) (K '' closedBall 0 1)ᶜ := fun {K} =>
    disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  have hqg : q ∈ g '' ball 0 1 := mem_image_of_mem g (mem_ball_self zero_lt_one)
  have h1 : g '' ball 0 1 ⊆ (G '' closedBall 0 1)ᶜ :=
    (hin hg).2.subset_left_of_subset_union hG.isCompact_image.isClosed.isOpen_compl
      (hin hG).1 hd.symm (fun y hy => by
        rcases hsplit hG y with h | h | h
        exacts [Or.inr h, absurd (hrim ▸ h) (disjoint_left.1 (hoff hg) hy), Or.inl h])
      ⟨q, hqg, hq⟩
  have h2 : (G '' closedBall 0 1)ᶜ ⊆ g '' ball 0 1 :=
    (hpc hG).subset_left_of_subset_union (hin hg).1 hg.isCompact_image.isClosed.isOpen_compl
      hd (fun y hy => by
        rcases hsplit hg y with h | h | h
        exacts [Or.inl h, absurd (image_mono sphere_subset_closedBall (hrim.symm ▸ h)) hy,
          Or.inr h])
      ⟨q, hq, hqg⟩
  refine ⟨G, hG, hrim, Subset.antisymm (fun y hy hyg => ?_) fun y hy => ?_⟩
  · rcases hsplit hg y with h | h | h
    exacts [h1 h (image_mono ball_subset_closedBall hy),
      disjoint_left.1 (hoff hG) hy (hrim.symm ▸ h), h hyg]
  · rcases hsplit hG y with h | h | h
    exacts [h, absurd (image_mono sphere_subset_closedBall (hrim ▸ h)) hy,
      absurd (image_mono ball_subset_closedBall (h2 h)) hy]

end Canon

end
