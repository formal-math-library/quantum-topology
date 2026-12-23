import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallSphere
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# The rims of a carving are essential in the paint

The paint is a surface without boundary. The part of it in a ball is a sphere less open discs, so
is connected, and the two faces of a slab are in one ball; so the two sides of a middle rim are
joined off the rim, which therefore bounds no disc and is not null-homotopic.

## Main results

* `Canon.Carving.isPreconnected_ball_inter_paint`
* `Canon.Carving.not_nullhomotopic_rim`
-/

noncomputable section

open Set Filter Metric Function Topology

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

omit [T2Space W] in
/-- The paint is a surface without boundary. -/
theorem hasPlaneCharts_paint : HasPlaneCharts K.paint := by
  have hX := hasPlaneCharts_of_manifoldInterior_eq_univ
    (K.slabsInBody'.isManifold.manifoldInterior_boundary_eq_univ (m := 1))
  have hj : IsEmbedding fun x : manifoldBoundary 3 K.body => ((x : K.body) : W) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : range (fun x : manifoldBoundary 3 K.body => ((x : K.body) : W)) = K.paint := by
    rw [← K.slabsInBody'.boundary_eq, image_eq_range]
  let φ : manifoldBoundary 3 K.body ≃ₜ K.paint := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  intro x
  obtain ⟨e, he⟩ := hX (φ.symm x)
  exact ⟨φ.symm.toOpenPartialHomeomorph.trans e, by simpa using he⟩

omit [T2Space W] in
/-- A slab meets the paint in its rims. -/
theorem slab_mem_paint_iff (i : Fin K.numSlabs) (u : closedBall (0 : E2) 1)
    (t : Icc (-1 : ℝ) 1) : K.slab i (u, t) ∈ K.paint ↔ ‖(u : E2)‖ = 1 :=
  K.slabsInBody'.mem_iff i (u, t)

/-- The part of the paint in a ball is connected. -/
theorem isPreconnected_ball_inter_paint {z : W} (hz : z ∈ K.balls) :
    IsPreconnected (connectedComponentIn K.balls z ∩ K.paint) := by
  classical
  set C := connectedComponentIn K.balls z
  set G : Fin K.numSlabs × Bool → Set W := fun p =>
    slabFace K.slab p '' {w : closedBall (0 : E2) 1 | ‖(w : E2)‖ = 1}
  have hG : ∀ p, IsPreconnected (G p) := fun p => by
    refine IsPreconnected.image ?_ _ ((K.slabsInBody.isEmbedding p.1).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have hi : Subtype.val '' {w : closedBall (0 : E2) 1 | ‖(w : E2)‖ = 1} = sphere 0 1 := by
      ext v
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_sphere_zero_iff_norm.2 hw,
        fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩
    rw [hi]
    exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ _
  have hcl : ∀ p, IsClosed (range (slabFace K.slab p)) := fun p =>
    (isCompact_range ((K.slabsInBody.isEmbedding p.1).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hGC : ∀ p, range (slabFace K.slab p) ⊆ C → G p ⊆ C ∩ K.paint := by
    rintro p hp _ ⟨w, hw, rfl⟩
    exact ⟨hp (mem_range_self w), (slab_mem_paint_iff p.1 w _).2 hw⟩
  have hS : IsPreconnected (K.ballSphere z) := by
    obtain ⟨χ⟩ := K.exists_homeomorph_ballSphere hz
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.preconnectedSpace
        (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ _)
    have := isPreconnected_range (continuous_subtype_val.comp χ.symm.continuous)
    rwa [range_comp, χ.symm.surjective.range_eq, image_univ, Subtype.range_coe] at this
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hnt hnt'
  by_contra hempty
  have hno : ∀ x ∈ C ∩ K.paint, x ∈ t → x ∈ t' → False :=
    fun x hx h1 h2 => hempty ⟨x, hx, h1, h2⟩
  -- each face goes to the side of its rim
  set T : Set W → Set W := fun s => s ∩ (C ∩ K.paint) ∪
    ⋃ p ∈ {p | range (slabFace K.slab p) ⊆ C ∧ G p ⊆ s}, range (slabFace K.slab p)
  have hT : ∀ s, IsClosed s → IsClosed (T s) := fun s hs =>
    (hs.inter ((K.isCompact_ball z).isClosed.inter K.slabsInBody'.isClosed_surface)).union
      ((Set.toFinite _).isClosed_biUnion fun p _ => hcl p)
  have hcovT : K.ballSphere z ⊆ T t ∪ T t' := by
    rintro x ⟨hxC, hx | hx⟩
    · exact (hcov ⟨hxC, hx⟩).imp (fun h => Or.inl ⟨h, hxC, hx⟩) fun h => Or.inl ⟨h, hxC, hx⟩
    · obtain ⟨p, w, rfl⟩ := mem_iUnion.1 hx
      have hpC := K.range_slabFace_subset_ball hxC
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1 (hG p) t t' ht ht'
        ((hGC p hpC).trans hcov) (eq_empty_of_forall_notMem fun y hy => hno y (hGC p hpC hy.1)
          hy.2.1 hy.2.2)).imp ?_ ?_)
      all_goals exact fun h => Or.inr (mem_biUnion (show p ∈ {p | _ ∧ _} from ⟨hpC, h⟩) ⟨w, rfl⟩)
  have hsub : C ∩ K.paint ⊆ K.ballSphere z := fun x hx => ⟨hx.1, Or.inl hx.2⟩
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hS (T t) (T t') (hT t ht) (hT t' ht')
    hcovT (hnt.imp fun x hx => ⟨hsub hx.1, Or.inl ⟨hx.2, hx.1⟩⟩)
    (hnt'.imp fun x hx => ⟨hsub hx.1, Or.inl ⟨hx.2, hx.1⟩⟩)
  have hin : ∀ s, y ∈ T s → y ∈ s ∩ (C ∩ K.paint) ∨
      ∃ p w, range (slabFace K.slab p) ⊆ C ∧ G p ⊆ s ∧ slabFace K.slab p w = y := fun s hs =>
    hs.imp id fun h => by
      obtain ⟨p, hp, w, hw⟩ := mem_iUnion₂.1 h
      exact ⟨p, w, hp.1, hp.2, hw⟩
  have hrim : ∀ p w, slabFace K.slab p w = y → y ∈ K.paint → y ∈ G p := fun p w hw hy0 =>
    ⟨w, (slab_mem_paint_iff p.1 w (faceLevel p.2)).1
      (show slabFace K.slab p w ∈ K.paint from hw.symm ▸ hy0), hw⟩
  rcases hin t hy with h1 | ⟨p, w, hpC, hp, hw⟩ <;>
    rcases hin t' hy' with h2 | ⟨q, v, hqC, hq, hv⟩
  · exact hno y h1.2 h1.1 h2.1
  · exact hno y h1.2 h1.1 (hq (hrim q v hv h1.2.2))
  · exact hno y h2.2 (hp (hrim p w hw h2.2.2)) h2.1
  · obtain ⟨rfl, -⟩ := slabFace_injective K.slabsInBody.isEmbedding K.slabsInBody.disjoint
      (hw.trans hv.symm)
    obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
    have hy0 : slabFace K.slab p ⟨θ, sphere_subset_closedBall hθ⟩ ∈ G p :=
      ⟨⟨θ, sphere_subset_closedBall hθ⟩, (mem_sphere_zero_iff_norm (E := E2)).1 hθ, rfl⟩
    exact hno _ (hGC p hpC hy0) (hp hy0) (hq hy0)

/-- The middle rims are not null-homotopic in the paint. -/
theorem not_nullhomotopic_rim {j : Fin K.numSlabs} {γ : C(Circle, K.paint)} (hi : Injective γ)
    (hr : range (fun z => (γ z : W)) = K.rim j ⟨0, by norm_num⟩) : ¬ γ.Nullhomotopic := by
  classical
  intro hnull
  obtain ⟨F₀, hF₀⟩ := exists_disc_extension_of_nullhomotopic hnull
  set L := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, L z ∈ closedBall (0 : E2) 1 := fun z hz => by
    simpa [L] using hz
  let F : ℂ → K.paint := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then F₀ ⟨L z, hmem z hz⟩ else γ 1
  have hFc : ∀ z : Circle, F z = γ z := fun z => by
    simp only [F, dif_pos (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)]
    exact hF₀ z _
  have hFcont : ContinuousOn F (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((F₀.continuous.comp ((L.continuous.comp continuous_subtype_val).subtype_mk fun z =>
      hmem z.1 z.2)).congr fun z => by
        simp only [F, Set.domRestrict_apply, Function.comp_apply, dif_pos z.2])
  have hFi : InjOn F (sphere 0 1) := fun a ha b hb h => by
    have := hi ((hFc ⟨a, ha⟩).symm.trans (h.trans (hFc ⟨b, hb⟩)))
    exact congrArg (fun z : Circle => (z : ℂ)) this
  obtain ⟨g, hg, hgs⟩ := exists_isDiscMap_of_injOn_sphere hasPlaneCharts_paint hFcont hFi
  set c : Set K.paint := Subtype.val ⁻¹' K.rim j ⟨0, by norm_num⟩
  have hgc : g '' sphere 0 1 = c := by
    rw [hgs]
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ => ?_, fun hx => ?_⟩
    · rw [← hax, hFc ⟨a, ha⟩]
      exact hr.subset ⟨_, rfl⟩
    · obtain ⟨z, hz⟩ := hr.symm.subset hx
      exact ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z),
        (hFc z).trans (Subtype.ext hz)⟩
  set D := g '' closedBall 0 1
  set U := g '' ball 0 1
  have hDc : IsClosed D := hg.isCompact_image.isClosed
  have hUo : IsOpen U := hg.isOpen_image_ball hasPlaneCharts_paint
  have hDU : D = U ∪ c := by
    rw [← hgc, ← image_union, ball_union_sphere]
  have hUc : Disjoint U c := by
    rw [← hgc, disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl := hg.injOn (sphere_subset_closedBall hb) (ball_subset_closedBall ha) hab
    exact (mem_sphere_zero_iff_norm.1 hb).not_lt (mem_ball_zero_iff.1 ha)
  -- connected sets off the rim lie in the disc or outside
  have hdich : ∀ s : Set W, IsPreconnected s → s ⊆ K.paint →
      Disjoint s (K.rim j ⟨0, by norm_num⟩) →
      Subtype.val ⁻¹' s ⊆ U ∨ Disjoint (Subtype.val ⁻¹' s) D := fun s hs hsp hsd => by
    have hs' : IsPreconnected (Subtype.val ⁻¹' s : Set K.paint) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hsp]
      exact hs
    refine (isPreconnected_iff_subset_of_disjoint.1 hs' U Dᶜ hUo hDc.isOpen_compl (fun x hx => ?_)
      (eq_empty_of_forall_notMem fun x hx => hx.2.2 (hDU ▸ Or.inl hx.2.1))).imp id
      fun h => disjoint_left.2 fun x hx hxD => h hx hxD
    by_cases hxD : x ∈ D
    · exact Or.inl ((hDU.subset hxD).resolve_right fun h => disjoint_left.1 hsd hx h)
    · exact Or.inr hxD
  set half : Bool → Set W := fun b => sideRim K.slab (j, b)
  have hhd : ∀ b, Disjoint (half b) (K.rim j ⟨0, by norm_num⟩) := fun b => by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    obtain ⟨-, rfl⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint he
    have h0 := hw.2
    rw [congrArg Subtype.val hw'.2, mul_zero] at h0
    exact lt_irrefl _ h0
  -- the band round the rim
  set band : Set K.paint := Subtype.val ⁻¹' slabInterior K.slab j
  have hband : IsOpen band := by
    obtain ⟨O, hO, hOeq⟩ := K.slabsInBody'.exists_isOpen_slabInterior j
    convert hO.preimage (continuous_subtype_val : Continuous (Subtype.val : K.paint → W)) using 1
    ext x
    show (x : W) ∈ slabInterior K.slab j ↔ (x : W) ∈ O
    rw [hOeq]
    exact and_iff_left (K.slabsInBody'.subset x.2)
  have hsplit : band ⊆ c ∪ (Subtype.val ⁻¹' half true ∪ Subtype.val ⁻¹' half false) := by
    rintro ⟨x, hx⟩ ⟨w, hw, hwx⟩
    subst hwx
    have hw1 := (slab_mem_paint_iff j w.1 w.2).1 hx
    rcases lt_trichotomy (w.2 : ℝ) 0 with h | h | h
    · exact Or.inr (Or.inr ⟨w, ⟨hw1, by simpa [faceLevel] using h⟩, rfl⟩)
    · exact Or.inl ⟨w, ⟨hw1, Subtype.ext h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨w, ⟨hw1, by simpa [faceLevel] using h⟩, rfl⟩)
  obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  set u : closedBall (0 : E2) 1 := ⟨θ, sphere_subset_closedBall hθ⟩
  have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.1 hθ
  have hface : ∀ b, slabFace K.slab (j, b) u ∈ K.paint := fun b =>
    (slab_mem_paint_iff _ u _).2 hu
  have hfaceh : ∀ b, slabFace K.slab (j, b) u ∈ half b := fun b =>
    slabFace_mem_sideRim K.slab (j, b) hu
  set P := connectedComponentIn K.balls (slabFace K.slab (j, true) u) ∩ K.paint
  have hPd : Disjoint P (K.rim j ⟨0, by norm_num⟩) := disjoint_left.2 fun x hx ⟨w, hw, he⟩ => by
    obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff K.slabsInBody.isEmbedding
      K.slabsInBody.range_subset K.slabsInBody.disjoint).1
      (show K.slab j w ∈ K.balls from he ▸ connectedComponentIn_subset _ _ hx.1)
    have h1 := abs_faceLevel b
    rw [← hb, congrArg Subtype.val hw.2] at h1
    simp at h1
  have hPf : ∀ b, slabFace K.slab (j, b) u ∈ P := fun b =>
    ⟨K.slabFace_mem_ball j true b u u, hface b⟩
  let mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  set x₀ : K.paint := ⟨K.slab j (u, mid), (slab_mem_paint_iff j u mid).2 hu⟩
  have hx₀b : x₀ ∈ band := ⟨(u, mid), show |(0 : ℝ)| < 1 by simp, rfl⟩
  have hx₀c : x₀ ∈ c := ⟨(u, mid), ⟨hu, rfl⟩, rfl⟩
  -- both halves lie in the disc, so the rim is in its interior
  have hin : ∀ b, Subtype.val ⁻¹' half b ⊆ U := by
    obtain ⟨y, hyU, hyb⟩ : (U ∩ band).Nonempty := by
      obtain ⟨a, ha, hax⟩ := hgc.symm.subset hx₀c
      obtain ⟨z, h1, h2⟩ := mem_closure_iff.1
        (hax ▸ hg.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 ha).le) band hband hx₀b
      exact ⟨z, h2, h1⟩
    have hb0 : ∀ b, (Subtype.val ⁻¹' half b ∩ U).Nonempty → Subtype.val ⁻¹' half b ⊆ U :=
      fun b ⟨x, hx, hxU⟩ => (hdich _ (K.slabsInBody'.isPreconnected_sideRim (j, b))
        (K.slabsInBody'.sideRim_subset_surface (j, b)) (hhd b)).resolve_right
          fun h => disjoint_left.1 h hx (hDU ▸ Or.inl hxU)
    obtain ⟨b₀, hb₀⟩ : ∃ b, y ∈ Subtype.val ⁻¹' half b := by
      rcases hsplit hyb with h | h | h
      · exact absurd h (disjoint_left.1 hUc hyU)
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have hP : Subtype.val ⁻¹' P ⊆ U :=
      (hdich P (isPreconnected_ball_inter_paint (K.slabFace_mem_balls _ _)) inter_subset_right
        hPd).resolve_right fun h => disjoint_left.1 h
          (show (⟨_, hface b₀⟩ : K.paint) ∈ Subtype.val ⁻¹' P from hPf b₀)
          (hDU ▸ Or.inl (hb0 b₀ ⟨y, hb₀, hyU⟩ (hfaceh b₀)))
    exact fun b => hb0 b ⟨⟨_, hface b⟩, hfaceh b, hP (hPf b)⟩
  obtain ⟨a, ha, hax⟩ := hgc.symm.subset hx₀c
  refine hg.notMem_interior hasPlaneCharts_paint (mem_sphere_zero_iff_norm.1 ha) ?_
  rw [hax]
  refine interior_maximal (fun x hx => ?_) hband hx₀b
  rcases hsplit hx with h | h | h
  · exact hDU.symm.subset (Or.inr h)
  · exact hDU.symm.subset (Or.inl (hin true h))
  · exact hDU.symm.subset (Or.inl (hin false h))

end Canon.Carving

end
