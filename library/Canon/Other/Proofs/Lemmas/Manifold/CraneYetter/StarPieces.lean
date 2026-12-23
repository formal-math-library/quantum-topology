import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Squeeze
import Canon.Other.Proofs.Lemmas.Topology.MovePoint
import Canon.Other.Proofs.Lemmas.Topology.Plane.RadialHomeomorph

/-!
# Surgery joins a pictured space to one sphere

For a space pictured in stars along an arch system, surgery on the link gives the space less a
ball in each region and the sphere less the stars, glued along the boundary spheres. The balls may
be put into a dense open set by moving the caps of the regions within their charts.

## Main results

* `Canon.CraneYetter.StarPicture.exists_pieceMaps`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter

open Link Link.IsOpenTubeFamily

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism of compact support carries the ball of radius two into an open set which
meets the open unit ball. -/
theorem exists_homeomorph_mapsTo_open {U : Set E} (hU : IsOpen U) {v₀ : E} (hv₀ : v₀ ∈ U)
    (hn : ‖v₀‖ < 1) :
    ∃ (K : E ≃ₜ E) (C : Set E), IsCompact C ∧ (∀ v ∉ C, K v = v) ∧
      MapsTo K (closedBall 0 2) U := by
  obtain ⟨r, hr0, hr⟩ := exists_homeomorph_move_zero hn
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1
    ((hU.preimage r.continuous).mem_nhds (show (0 : E) ∈ r ⁻¹' U by simpa [hr0] using hv₀))
  obtain ⟨h, -, hfar, hnear⟩ := exists_squeeze (0 : E) (ρ := min δ 1) (M := 2)
    (lt_min hδ one_pos) ((min_le_right _ _).trans_lt one_lt_two)
  refine ⟨h.trans r, closedBall 0 4, isCompact_closedBall 0 4, fun v hv => ?_, fun v hv => ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hv
    show r (h v) = v
    rw [hfar v (by rw [sub_zero]; linarith), hr v (by simp; linarith)]
  · exact hδU (closedBall_subset_closedBall (min_le_left _ _) (hnear v hv))

namespace StarPicture

variable {L : Link} {κ ι τ Y : Type} [TopologicalSpace Y] {A : ArchSystem L κ}
  (P : StarPicture A ι τ Y) {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N} {ψ : SphereThree → N}
  {σ : Fin L.numComponents → ℝ × ℂ → N} {χ : SphereThree → N}

omit [T2Space N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N] in
/-- The cut map is injective outside the open stars. -/
theorem injOn_cutMap (hχ : IsCutMap A χ ψ σ) : InjOn χ (⋃ i, P.star i '' ball 0 1)ᶜ := by
  intro q hq q' hq' e
  refine ((hχ.eq_iff _ (P.mem_cutExterior_of_notMem_stars hq) _
    (P.mem_cutExterior_of_notMem_stars hq')).1 e).resolve_right ?_
  rintro ⟨t, b, x, hx, rfl, -⟩
  exact hq (mem_iUnion.2 ⟨_, P.cone_subset_ball t b (.inr (mem_image_of_mem _ hx))⟩)

variable [T2Space Y] [Finite ι] [Finite τ]

omit [T2Space Y] [Finite ι] [Finite τ] in
/-- A point off the open caps is in a body or inside a solid torus. -/
theorem mem_body_or_torus {y : Y} (hy : y ∈ (⋃ i, P.cap i '' ball 0 1)ᶜ) :
    (∃ i, y ∈ P.body i) ∨ ∃ Δ, ∃ p ∈ solidSet, P.torus Δ p = y ∧ ∀ i, y ∉ P.region i := by
  by_cases h : ∃ i, y ∈ P.region i
  · obtain ⟨i, hi⟩ := h
    refine .inl ⟨i, hi, fun ⟨v, hv, e⟩ => hy (mem_iUnion.2 ⟨i, v, hv, P.cap_eq hi e.symm⟩)⟩
  · rcases P.cover y with h' | ⟨Δ, p, hp, e⟩
    · exact absurd h' h
    · exact .inr ⟨Δ, p, hp, e, fun i hi => h ⟨i, hi⟩⟩

omit [T2Space Y] [Finite ι] [Finite τ] in
/-- Bodies lie off the open caps. -/
theorem body_subset {i : ι} : P.body i ⊆ (⋃ i, P.cap i '' ball 0 1)ᶜ := fun y hy h => by
  obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 h
  obtain rfl := P.eq_of_cap_mem hy.1
  exact hy.2 ⟨v, hv, (P.picture_cap j v).symm⟩

/-- The pictured space less the open caps maps injectively to the result of surgery, onto all but
the image of what is outside the stars, meeting that in the spheres of the stars. -/
theorem exists_gluedMap (g : L.IsSurgeryGluing o A.tube ψ σ) (hχ : IsCutMap A χ ψ σ) :
    ∃ F : Y → N, ContinuousOn F (⋃ i, P.cap i '' ball 0 1)ᶜ ∧
      InjOn F (⋃ i, P.cap i '' ball 0 1)ᶜ ∧
      F '' (⋃ i, P.cap i '' ball 0 1)ᶜ ∪ χ '' (⋃ i, P.star i '' ball 0 1)ᶜ = univ ∧
      ∀ y ∈ (⋃ i, P.cap i '' ball 0 1)ᶜ, ∀ q ∈ (⋃ i, P.star i '' ball 0 1)ᶜ,
        F y = χ q ↔ ∃ i, ∃ v ∈ sphere (0 : E) 1, y = P.cap i v ∧ q = P.star i v := by
  classical
  have : Nonempty N := ⟨ψ (toSphereThree 0)⟩
  obtain ⟨F₁, hF₁c, hF₁i, hF₁⟩ := P.exists_regionMap hχ
  choose T hTc hTi hTb hTin hTmem hTsur using P.exists_torusMap g hχ hF₁c hF₁i hF₁
  let F : Y → N := fun y => if ∃ i, y ∈ P.region i then F₁ y
    else if h : ∃ x : τ × (Circle × ℂ), x.2 ∈ solidSet ∧ P.torus x.1 x.2 = y then
      T h.choose.1 h.choose.2 else F₁ y
  have hFR : ∀ i, ∀ y ∈ P.region i, F y = χ (P.picture i y) := fun i y hy => by
    simp only [F, if_pos (⟨i, hy⟩ : ∃ i, y ∈ P.region i)]
    exact hF₁ i y hy
  have hFT : ∀ Δ, ∀ p ∈ solidSet, F (P.torus Δ p) = T Δ p := fun Δ p hp => by
    by_cases h : ∃ i, P.torus Δ p ∈ P.region i
    · simp only [F, if_pos h]
      obtain ⟨i, hi⟩ := h
      exact (hTb Δ p (P.picture_torus i Δ p hp hi).1).symm
    · have hx : ∃ x : τ × (Circle × ℂ), x.2 ∈ solidSet ∧ P.torus x.1 x.2 = P.torus Δ p :=
        ⟨(Δ, p), hp, rfl⟩
      simp only [F, if_neg h, dif_pos hx]
      obtain ⟨e1, e2⟩ := P.torus_eq_imp _ _ _ hx.choose_spec.1 p hp hx.choose_spec.2
      rw [e1, e2]
  have hin : ∀ Δ, ∀ p ∈ solidSet, (∀ i, P.torus Δ p ∉ P.region i) →
      F (P.torus Δ p) ∉ A.cutImage ψ σ := fun Δ p hp h => by
    rw [hFT Δ p hp]
    refine hTin Δ p (lt_of_le_of_ne hp fun e => ?_)
    obtain ⟨i, hi⟩ := P.exists_region Δ p e
    exact h i hi
  have hbody : ∀ i, ∀ y ∈ P.body i, F y ∈ A.cutImage ψ σ := fun i y hy => by
    rw [hFR i y hy.1, ← hχ.image_eq]
    exact mem_image_of_mem _ (P.picture_mem_of_mem_body hy)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have hb : IsClosed (⋃ i, P.body i) := isClosed_iUnion_of_finite fun i =>
      (P.continuousOn_picture i).preimage_isClosed_of_isClosed (P.isCompact_region i).isClosed
        ((P.isOpenEmbedding_outer i).isOpenMap _ isOpen_ball).isClosed_compl
    have ht : ∀ Δ, IsClosed (P.torus Δ '' solidSet) := fun Δ =>
      (isCompact_solidSet.image_of_continuousOn (P.continuousOn_torus Δ)).isClosed
    refine ContinuousOn.mono (s := (⋃ i, P.body i) ∪ ⋃ Δ, P.torus Δ '' solidSet) ?_ fun y hy => ?_
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hb (isClosed_iUnion_of_finite ht)
      · exact hF₁c.congr fun y hy => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          rw [hFR i y hi.1, hF₁ i y hi.1]
      · exact LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) ht fun Δ =>
          continuousOn_image_of_isCompact isCompact_solidSet (P.continuousOn_torus Δ)
            ((hTc Δ).congr fun p hp => hFT Δ p hp)
    · rcases P.mem_body_or_torus hy with ⟨i, hi⟩ | ⟨Δ, p, hp, e, -⟩
      exacts [.inl (mem_iUnion.2 ⟨i, hi⟩), .inr (mem_iUnion.2 ⟨Δ, p, hp, e⟩)]
  · intro y hy y' hy' e
    rcases P.mem_body_or_torus hy with ⟨i, hi⟩ | ⟨Δ, p, hp, rfl, hn⟩ <;>
      rcases P.mem_body_or_torus hy' with ⟨i', hi'⟩ | ⟨Δ', p', hp', rfl, hn'⟩
    · rw [hFR i y hi.1, hFR i' y' hi'.1, ← hF₁ i y hi.1, ← hF₁ i' y' hi'.1] at e
      exact hF₁i (mem_iUnion.2 ⟨i, hi⟩) (mem_iUnion.2 ⟨i', hi'⟩) e
    · exact absurd (e ▸ hbody i y hi) (hin Δ' p' hp' hn')
    · exact absurd (e.symm ▸ hbody i' y' hi') (hin Δ p hp hn)
    · rw [hFT Δ p hp, hFT Δ' p' hp'] at e
      obtain ⟨w, hw, ew⟩ := hTmem Δ p hp
      obtain ⟨w', hw', ew'⟩ := hTmem Δ' p' hp'
      obtain rfl := P.injective_strand
        (g.onSolidTorus_injective (ew.symm.trans (e.trans ew'))).1
      rw [hTi Δ hp hp' e]
  · refine eq_univ_of_forall fun n => ?_
    by_cases hn : n ∈ A.cutImage ψ σ
    · rw [← hχ.image_eq] at hn
      obtain ⟨q, hq, rfl⟩ := hn
      by_cases h : q ∈ (⋃ i, P.star i '' ball 0 1)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        obtain ⟨y, hy, rfl⟩ := P.mem_cutExterior_iff.1 hq i
        have hb : y ∈ P.body i := ⟨hy, fun h' => by
          rw [P.image_outer i] at h'
          exact h' (image_mono ball_subset_closedBall hi)⟩
        exact .inl ⟨y, P.body_subset hb, hFR i y hy⟩
      · exact .inr ⟨q, h, rfl⟩
    · obtain ⟨j, hj, p, hp, rfl⟩ := A.exists_strand_of_notMem_cutImage g hn
      obtain ⟨Δ, rfl⟩ : j ∈ range P.strand := by rw [P.range_strand]; exact hj
      obtain ⟨p', hp', e⟩ := hTsur Δ p hp.le
      refine .inl ⟨P.torus Δ p', fun h => ?_, (hFT Δ p' hp').trans e⟩
      obtain ⟨i, v, -, e'⟩ := mem_iUnion.1 h
      exact P.cap_ne_torus hp' e'
  · intro y hy q hq
    have hqC := P.mem_cutExterior_of_notMem_stars hq
    constructor
    · intro e
      have he : F y ∈ A.cutImage ψ σ := e ▸ hχ.image_eq ▸ mem_image_of_mem _ hqC
      rcases P.mem_body_or_torus hy with ⟨i, hi⟩ | ⟨Δ, p, hp, rfl, hn⟩
      · rw [hFR i y hi.1, hχ.eq_iff _ (P.picture_mem_of_mem_body hi) _ hqC] at e
        rcases e with rfl | ⟨t, b, x, hx, -, rfl⟩
        · obtain ⟨v, hv, e⟩ := P.exists_sphere_of_notMem (P.mem_star_of_notMem_outer hi.2)
            fun h => hq (mem_iUnion.2 ⟨i, h⟩)
          exact ⟨i, v, hv, (P.cap_eq hi.1 (e.symm.trans (P.outer_eq_star i v hv).symm)).symm,
            e.symm⟩
        · exact (hq (mem_iUnion.2 ⟨_, P.cone_subset_ball t (!b)
            (.inr (mem_image_of_mem _ (ArchSystem.archReflection_mem hx)))⟩)).elim
      · exact absurd he (hin Δ p hp hn)
    · rintro ⟨i, v, hv, rfl, rfl⟩
      rw [hFR i _ (P.cap_mem i v), P.picture_cap, P.outer_eq_star i v hv]

/-- **Surgery joins the pictured space to one sphere.** Given a dense open set, the result of
surgery is that space less a ball for each region, with centre in the set, and the sphere less the
stars, glued along the boundary spheres with the same parameters. -/
theorem exists_pieceMaps [Finite κ] (g : L.IsSurgeryGluing o A.tube ψ σ) {G : Set Y}
    (hG : IsOpen G) (hGd : Dense G) :
    ∃ (disc : ι → E → Y) (fY : Y → N) (fO : SphereThree → N),
      (∀ i, IsOpenEmbedding (disc i) ∧ range (disc i) ⊆ G ∩ P.region i) ∧
      (Pairwise fun i i' => Disjoint (disc i '' closedBall 0 1) (disc i' '' closedBall 0 1)) ∧
      ContinuousOn fY (⋃ i, disc i '' ball 0 1)ᶜ ∧
      ContinuousOn fO (⋃ i, P.star i '' ball 0 1)ᶜ ∧
      fY '' (⋃ i, disc i '' ball 0 1)ᶜ ∪ fO '' (⋃ i, P.star i '' ball 0 1)ᶜ = univ ∧
      InjOn fY (⋃ i, disc i '' ball 0 1)ᶜ ∧ InjOn fO (⋃ i, P.star i '' ball 0 1)ᶜ ∧
      ∀ y ∈ (⋃ i, disc i '' ball 0 1)ᶜ, ∀ q ∈ (⋃ i, P.star i '' ball 0 1)ᶜ,
        fY y = fO q ↔ ∃ i, ∃ v ∈ sphere (0 : E) 1, y = disc i v ∧ q = P.star i v := by
  classical
  obtain ⟨χ, hc, himg, heq, hang⟩ := A.exists_cutMap g
  have hχ : IsCutMap A χ ψ σ := ⟨hc, himg, heq, hang⟩
  obtain ⟨F, hFc, hFi, hcov, hFeq⟩ := P.exists_gluedMap g hχ
  -- move the caps into the dense set
  have hv : ∀ i, ∃ v : E, ‖v‖ < 1 ∧ P.cap i v ∈ G := fun i => by
    obtain ⟨y, hyG, v, hv, rfl⟩ := hGd.inter_open_nonempty _
      ((P.isOpenEmbedding_cap i).isOpenMap _ isOpen_ball)
      ⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩ |>.imp fun y h => And.intro h.2 h.1
    exact ⟨v, mem_ball_zero_iff.1 hv, hyG⟩
  choose v₀ hv₀ hv₀G using hv
  choose K C hC hK hKG using fun i => exists_homeomorph_mapsTo_open
    (hG.preimage (P.continuous_cap i)) (hv₀G i) (hv₀ i)
  choose Φ hΦ hΦfix using fun i => exists_homeomorph_extend (P.isOpenEmbedding_cap i) (K i) (hC i)
    (hK i)
  obtain ⟨H, hH, -⟩ := exists_homeomorph_of_disjoint_supports Φ (fun i => range (P.cap i))
    (fun i j hij => disjoint_left.2 fun y ⟨v, hv⟩ ⟨w, hw⟩ => hij
      (P.eq_of_cap_mem (i := i) (v := v) (j := j) (hv.trans hw.symm ▸ P.cap_mem j w)))
    fun i y hy => hΦfix i y fun h => hy (image_subset_range _ _ h)
  obtain ⟨s, hs, hsfix, hslt, -⟩ := exists_isOpenEmbedding_squeeze (n := 3) (ε := 1) one_pos
  let disc : ι → E → Y := fun i => P.cap i ∘ K i ∘ s
  have hdisc : ∀ i v, ‖v‖ ≤ 1 → disc i v = H (P.cap i v) := fun i v hv => by
    rw [hH i _ (mem_range_self v), hΦ i v]
    exact congrArg (fun w => P.cap i (K i w)) (hsfix v hv)
  have hmoved : (⋃ i, disc i '' ball 0 1) = H '' ⋃ i, P.cap i '' ball 0 1 := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image]
    exact image_congr fun v hv => hdisc i v (mem_ball_zero_iff.1 hv).le
  have hD : (⋃ i, disc i '' ball 0 1)ᶜ = H '' (⋃ i, P.cap i '' ball 0 1)ᶜ := by
    rw [hmoved, image_compl_eq H.bijective]
  refine ⟨disc, F ∘ H.symm, χ, fun i => ⟨(P.isOpenEmbedding_cap i).comp
    ((K i).isOpenEmbedding.comp hs), ?_⟩, fun i j hij => ?_, ?_, ?_, ?_, ?_,
    P.injOn_cutMap hχ, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨hKG i (mem_closedBall_zero_iff.2 (by linarith [hslt v])), P.cap_mem i _⟩
  · refine disjoint_left.2 fun y ⟨v, _, hv⟩ ⟨w, _, hw⟩ => hij ?_
    exact P.eq_of_cap_mem (i := i) (v := K i (s v)) (j := j)
      ((hw.trans hv.symm : P.cap j (K j (s w)) = P.cap i (K i (s v))) ▸ P.cap_mem j _)
  · rw [hD]
    exact hFc.comp H.symm.continuous.continuousOn fun y ⟨x, hx, e⟩ => by
      rwa [← e, H.symm_apply_apply]
  · exact hχ.continuousOn.mono fun q hq => P.mem_cutExterior_of_notMem_stars hq
  · rw [hD, ← image_comp, comp_assoc, H.symm_comp_self, comp_id]
    exact hcov
  · rw [hD]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
    simp only [comp_apply, H.symm_apply_apply] at e
    rw [hFi hx hx' e]
  · intro y hy q hq
    rw [hD] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [comp_apply, H.symm_apply_apply, hFeq x hx q hq]
    refine exists_congr fun i => exists_congr fun v => and_congr_right fun hv => and_congr_left'
      ⟨fun e => ?_, fun e => H.injective ?_⟩
    · rw [e, hdisc i v (mem_sphere_zero_iff_norm.1 hv).le]
    · rw [e, hdisc i v (mem_sphere_zero_iff_norm.1 hv).le]

end StarPicture

end Canon.CraneYetter

end
