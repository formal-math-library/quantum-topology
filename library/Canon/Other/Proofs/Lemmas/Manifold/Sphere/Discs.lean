import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation

/-!
# A circle cuts a sphere into two discs

By the Jordan–Schoenflies theorem on both of its sides an embedded circle in the 2-sphere bounds
two closed discs with disjoint insides; by invariance of domain they fill the sphere.

## Main results

* `Canon.exists_two_sphere_discs`
* `Canon.exists_discs_of_homeomorph_sphere`: the same in a topological sphere inside a space.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

open Sphere2

/-- An embedded circle in the sphere bounds a closed disc avoiding a given point off it, and the
inside of the disc is open. -/
theorem exists_sphere_disc_avoiding {γ : Circle → Sphere2} (hγ : Continuous γ) (hi : Injective γ)
    {v : Sphere2} (hv : v ∉ range γ) :
    ∃ G : ℂ → Sphere2, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' sphere 0 1 = range γ ∧ IsOpen (G '' ball 0 1) ∧ v ∉ G '' closedBall 0 1 := by
  set σ := complexChart v
  have hsrc : σ.source = {v}ᶜ := complexChart_source v
  have htgt : σ.target = univ := complexChart_target v
  have hmem : ∀ u, γ u ∈ σ.source := fun u => by
    rw [hsrc]
    exact fun h => hv ⟨u, h⟩
  obtain ⟨F, hFc, hFi, hFS, hFo, -, -, -⟩ := exists_jordan_disc (γ := σ ∘ γ)
    (σ.continuousOn.comp_continuous hγ hmem) fun a b hab => hi (σ.injOn (hmem a) (hmem b) hab)
  have hin : ∀ z, F z ∈ σ.target := fun z => htgt ▸ mem_univ _
  refine ⟨σ.symm ∘ F, σ.continuousOn_symm.comp hFc fun z _ => hin z,
    fun a ha b hb hab => hFi ha hb (σ.symm.injOn (hin a) (hin b) hab), ?_, ?_, ?_⟩
  · rw [image_comp, hFS, ← range_comp]
    exact congrArg range (funext fun u => σ.left_inv (hmem u))
  · rw [image_comp]
    exact σ.isOpen_image_symm_of_subset_target hFo (htgt ▸ subset_univ _)
  · rintro ⟨z, -, hz⟩
    have := σ.map_target (hin z)
    rw [hsrc] at this
    exact this hz

/-- An embedded circle in the sphere bounds two closed discs with disjoint insides. -/
theorem exists_two_sphere_discs {γ : Circle → Sphere2} (hγ : Continuous γ) (hi : Injective γ) :
    ∃ G G' : ℂ → Sphere2, (ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
        G '' sphere 0 1 = range γ) ∧ (ContinuousOn G' (closedBall 0 1) ∧
        InjOn G' (closedBall 0 1) ∧ G' '' sphere 0 1 = range γ) ∧
      Disjoint (G '' ball 0 1) (G' '' ball 0 1) := by
  have hcpt : IsCompact (range γ) := isCompact_range hγ
  obtain ⟨v, hv⟩ : ∃ v, v ∉ range γ := by
    by_contra! hs
    obtain ⟨f, hf, -, hfS⟩ := boundsDiscIn_univ_sphere hγ hi
    have hall : ∀ p, ∃ q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ f q = f p := fun p =>
      ((Set.ext_iff.1 hfS (f p)).2 (hs _))
    obtain ⟨q, hq, hqf⟩ := hall ⟨0, by simp⟩
    simp [hf.injective hqf] at hq
  obtain ⟨G, hGc, hGi, hGS, hGo, -⟩ := exists_sphere_disc_avoiding hγ hi hv
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hoff : ∀ {K : ℂ → Sphere2}, InjOn K (closedBall 0 1) → K '' sphere 0 1 = range γ →
      Disjoint (K '' ball 0 1) (range γ) := fun {K} hK hKS => by
    rw [← hKS, disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl := hK (sphere_subset_closedBall hb) (ball_subset_closedBall ha) hab
    exact sphere_disjoint_ball.le_bot ⟨hb, ha⟩
  obtain ⟨G', hG'c, hG'i, hG'S, hG'o, hG'v⟩ := exists_sphere_disc_avoiding hγ hi
    (disjoint_left.1 (hoff hGi hGS) (mem_image_of_mem G h0b))
  refine ⟨G, G', ⟨hGc, hGi, hGS⟩, ⟨hG'c, hG'i, hG'S⟩, ?_⟩
  -- the inside of the second disc is closed off the circle
  have hcl : IsClosed (G' '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hG'c).isClosed
  have hsub : G '' ball 0 1 ⊆ (G' '' closedBall 0 1)ᶜ := by
    refine ((isPreconnected_ball (x := (0 : ℂ))).image G
      (hGc.mono ball_subset_closedBall)).subset_left_of_subset_union hcl.isOpen_compl hG'o
      (disjoint_left.2 fun x hx hx' => hx (image_mono ball_subset_closedBall hx')) ?_
      ⟨G 0, mem_image_of_mem G h0b, hG'v⟩
    intro x hx
    by_cases h : x ∈ G' '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := h
      rw [← ball_union_sphere] at hz
      refine hz.elim (fun h' => Or.inr (mem_image_of_mem G' h')) fun h' => ?_
      exact absurd (hG'S ▸ mem_image_of_mem G' h') (disjoint_left.1 (hoff hGi hGS) hx)
    · exact Or.inl h
  exact disjoint_left.2 fun x hx hx' => hsub hx (image_mono ball_subset_closedBall hx')

/-- An injective continuous self-map of the sphere is onto. -/
theorem surjective_of_injective_sphere2 {j : Sphere2 → Sphere2} (hj : Continuous j)
    (hi : Injective j) : Surjective j := by
  intro v
  by_contra! hv
  set σ := complexChart v
  have hsrc : ∀ x, j x ∈ σ.source := fun x => by
    rw [complexChart_source]
    exact hv x
  set q : Sphere2 → ℂ := fun x => σ (j x)
  have hqc : Continuous q := σ.continuousOn.comp_continuous hj hsrc
  have hopen : IsOpen (range q) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Sphere2, u ≠ x :=
      ⟨-x, fun h => ne_neg_of_mem_unit_sphere ℝ x h.symm⟩
    set τ := complexChart u
    have hxt : x ∈ τ.source := by rw [complexChart_source]; exact hu.symm
    have hsurj : ∀ z, z ∈ τ.target := fun z => (complexChart_target u).symm ▸ mem_univ z
    have ho : IsOpen ((q ∘ τ.symm) '' univ) :=
      isOpen_image_of_continuousOn_injOn isOpen_univ
        (hqc.comp_continuousOn (τ.continuousOn_symm.mono fun z _ => hsurj z))
        fun a _ b _ h => τ.symm.injOn (hsurj a) (hsurj b) (hi (σ.injOn (hsrc _) (hsrc _) h))
    refine Filter.mem_of_superset (ho.mem_nhds ⟨τ x, mem_univ _, ?_⟩)
      (image_subset_iff.2 fun z _ => mem_range_self _)
    simp [τ.left_inv hxt]
  have hne : (range q).Nonempty := ⟨_, mem_range_self v⟩
  exact noncompact_univ ℂ
    (IsClopen.eq_univ ⟨(isCompact_range hqc).isClosed, hopen⟩ hne ▸ isCompact_range hqc)

/-- A circle in a topological sphere cuts it into two embedded discs with the circle as rim. -/
theorem exists_discs_of_homeomorph_sphere {M : Type*} [TopologicalSpace M] [T2Space M] {Z : Set M}
    (e : Z ≃ₜ Sphere2) {γ : Circle → M} (hγ : Continuous γ) (hi : Injective γ)
    (hZ : range γ ⊆ Z) :
    ∃ f g : planeDisc → M, IsEmbedding f ∧ IsEmbedding g ∧
      f '' {p | ‖p.1‖ = 1} = range γ ∧ g '' {p | ‖p.1‖ = 1} = range γ ∧
      range f ∩ range g ⊆ range γ ∧ range f ∪ range g = Z := by
  let γ₀ : Circle → Sphere2 := fun z => e ⟨γ z, hZ (mem_range_self z)⟩
  have hγ₀ : Continuous γ₀ := e.continuous.comp (hγ.subtype_mk _)
  have hγ₀i : Injective γ₀ := fun a b h => hi (congrArg Subtype.val (e.injective h))
  obtain ⟨G, G', hG, hG', hdisj⟩ := exists_two_sphere_discs hγ₀ hγ₀i
  let ι := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ p : planeDisc, ι.symm p.1 ∈ closedBall (0 : ℂ) 1 := fun p =>
    mem_closedBall_zero_iff.2 (by rw [ι.symm.norm_map]; exact mem_closedBall_zero_iff.1 p.2)
  let mk : (ℂ → Sphere2) → planeDisc → M := fun K p => (e.symm (K (ι.symm p.1)) : M)
  have hemb : ∀ {K : ℂ → Sphere2}, ContinuousOn K (closedBall 0 1) ∧ InjOn K (closedBall 0 1) ∧
      K '' sphere 0 1 = range γ₀ → IsEmbedding (mk K) ∧ mk K '' {p | ‖p.1‖ = 1} = range γ := by
    rintro K ⟨hc, hin, hs⟩
    refine ⟨((continuous_subtype_val.comp (e.symm.continuous.comp (hc.comp_continuous
      (ι.symm.continuous.comp continuous_subtype_val) hmem))).isClosedEmbedding
      fun a b h => ?_).isEmbedding, ?_⟩
    · exact Subtype.ext (ι.symm.injective
        (hin (hmem a) (hmem b) (e.symm.injective (Subtype.ext h))))
    · ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, hz⟩ := hs.subset (mem_image_of_mem K (mem_sphere_zero_iff_norm.2
          ((ι.symm.norm_map p.1).trans hp)))
        exact ⟨z, by simp [mk, ← hz, γ₀]⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨w, hw, hwz⟩ := hs.superset (mem_range_self z)
        have hn : ‖ι w‖ = 1 := (ι.norm_map w).trans (mem_sphere_zero_iff_norm.1 hw)
        exact ⟨⟨ι w, mem_closedBall_zero_iff.2 hn.le⟩, hn, by simp [mk, hwz, γ₀]⟩
  obtain ⟨hfe, hfr⟩ := hemb hG
  obtain ⟨hge, hgr⟩ := hemb hG'
  have hint : range (mk G) ∩ range (mk G') ⊆ range γ := by
    rintro _ ⟨⟨p, rfl⟩, q, hq⟩
    have h : G' (ι.symm q.1) = G (ι.symm p.1) := e.symm.injective (Subtype.ext hq)
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hp | hp
    · rcases (mem_closedBall_zero_iff.1 q.2).lt_or_eq with hq' | hq'
      · exact absurd
          (mem_image_of_mem G' (mem_ball_zero_iff.2 ((ι.symm.norm_map q.1).trans_lt hq')))
          (h ▸ disjoint_left.1 hdisj
            (mem_image_of_mem G (mem_ball_zero_iff.2 ((ι.symm.norm_map p.1).trans_lt hp))))
      · exact hgr ▸ ⟨q, hq', hq⟩
    · exact hfr ▸ ⟨p, hp, rfl⟩
  refine ⟨mk G, mk G', hfe, hge, hfr, hgr, hint, ?_⟩
  have hsub : range (mk G) ∪ range (mk G') ⊆ Z := by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> exact Subtype.coe_prop _
  obtain ⟨s⟩ := nonempty_homeomorph_sphere_of_discs hfe hge (hfr.trans hgr.symm) (hfr.symm ▸ hint)
  refine hsub.antisymm fun y hy => ?_
  let j : Sphere2 → Sphere2 := fun x => e ⟨(s.symm x : M), hsub (Subtype.coe_prop _)⟩
  obtain ⟨x, hx⟩ := surjective_of_injective_sphere2 (j := j)
    (e.continuous.comp ((continuous_subtype_val.comp s.symm.continuous).subtype_mk _))
    (fun a b h => s.symm.injective (Subtype.ext
      (congrArg (fun z : Z => (z : M)) (e.injective h))))
    (e ⟨y, hy⟩)
  have hyx : (s.symm x : M) = y := congrArg Subtype.val (e.injective hx)
  exact hyx ▸ Subtype.coe_prop _

end Canon

end
