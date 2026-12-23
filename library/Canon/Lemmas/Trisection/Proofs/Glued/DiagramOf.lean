/-
A manifold glued from a trisection diagram has the diagram.
-/
import Canon.Lemmas.FloerAnalysis.SURG.StandardMeridians
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Corner.SectorTube
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.CircleCurves
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Prod.Basic
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Trisection.Proofs.Glued.Face
import Canon.Lemmas.Trisection.Proofs.Glued.OfGlued
import Canon.Lemmas.Trisection.Proofs.Glued.Push
import Canon.Lemmas.Trisection.Proofs.Glued.Shrink

/-!
# The diagram of a glued manifold

The pushes carry the pieces of a glued manifold onto its 1-handlebodies, and the faces are the
handlebodies, in which the curves bound discs.

## Main results

* `HandleCalculus.IsGluedFrom.isDiagramOf`.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection (polar sector halfDisc model)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {piece : Fin 3 → Set X.carrier} {ρ : ℝ}

/-- For a diagram it suffices that the pieces are the sectors in a small tube. -/
theorem isDiagramOf_of_small_tube (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hΦ : IsOpenEmbedding Φ)
    (hΦl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ)
    (hΦo : (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves
      X.orientation Φ)
    (hcover : ⋃ c, piece c = univ)
    (hsector : ∀ c x w, ‖w‖ < ρ → (Φ (x, w) ∈ piece c ↔ w ∈ sector c))
    (hinter : piece 0 ∩ piece 1 ∩ piece 2 = Φ '' (univ ×ˢ {0}))
    (hpiece : ∀ c, ∃ (f : E4 → X.carrier) (e : T.surface.carrier × E2 → E4),
      ContinuousOn f (model (T.k c)) ∧ InjOn f (model (T.k c)) ∧ f '' model (T.k c) = piece c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (model (T.k c) \ e '' (univ ×ˢ {0})) ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ halfDisc) ∧
      InjOn e (univ ×ˢ halfDisc) ∧
      (∀ x w, w ∈ halfDisc → e (x, w) ∈ model (T.k c) ∧
        (e (x, w) ∈ frontier (model (T.k c)) ↔ w 1 = 0)) ∧
      ∀ x r θ, 0 ≤ r → r < ρ → 0 ≤ θ → θ ≤ π →
        f (e (x, polar r θ)) = Φ (x, polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)))
    (hface : ∀ c, ∃ h : ↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody T.genus,
      ∀ x : ↥(piece (c + 2) ∩ piece c), (x : X.carrier) ∈ piece (c + 1) ↔
        (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody T.genus))
    (hdisc : ∀ c i, ∃ F : closedBall (0 : ℂ) 1 → X.carrier, IsEmbedding F ∧
      range F ⊆ piece (c + 2) ∩ piece c ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ piece (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = Φ (T.curve c i u, 0)) :
    Trisection.IsDiagramOf T X := by
  set σ : T.surface.carrier × E2 → T.surface.carrier × E2 := Prod.map id (shrink ρ) with hσ
  have hσ0 : σ '' (univ ×ˢ {0}) = univ ×ˢ {0} := by
    rw [hσ, prodMap_image_prod, image_id, image_singleton, shrink, smul_zero]
  have hσl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ σ :=
    (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrink hρ)
  have hσe : IsOpenEmbedding σ := IsOpenEmbedding.id.prodMap (isOpenEmbedding_shrink hρ)
  have hσh : ∀ x w, w ∈ halfDisc → σ (x, w) ∈ (univ : Set T.surface.carrier) ×ˢ halfDisc :=
    fun x w hw => ⟨mem_univ _, shrink_mem_halfDisc hρ hρ1 hw⟩
  refine ⟨Φ ∘ σ, piece, hΦ.comp hσe, fun p => (hσl p).comp _ _ (hΦl _), ?_, hcover, fun c => ?_,
    ?_, fun c => ⟨?_, hface c, fun i => ?_⟩⟩
  · refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun p =>
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hΦo _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 ?_ p)
        ((hΦl _).mdifferentiableAt (by simp)) ((hσl _).mdifferentiableAt (by simp))
    exact Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
      (preserves_shrink hρ) mdifferentiable_id
      fun w => (isLocalDiffeomorph_shrink hρ w).mdifferentiableAt (by simp)
  · ext ⟨x, w⟩
    refine (hsector c x _ (norm_shrink_lt hρ w)).trans ?_
    rw [shrink, smul_mem_sector_iff (by positivity)]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  · rw [hinter, image_comp, hσ0]
  · obtain ⟨f, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpiece c
    refine ⟨f, e ∘ σ, h1, h2, h3, by rwa [image_comp, hσ0], ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨x, w⟩, -, hw⟩
      exact (hσl _).comp _ _ (h5 ⟨_, hσh x w hw⟩)
    · exact h6.comp hσe.injective.injOn fun p hp => hσh p.1 p.2 hp.2
    · refine fun x w hw => ⟨(h7 x _ (shrink_mem_halfDisc hρ hρ1 hw)).1,
        (h7 x _ (shrink_mem_halfDisc hρ hρ1 hw)).2.trans ?_⟩
      rw [shrink, PiLp.smul_apply, smul_eq_zero, or_iff_right (by positivity)]
    · intro x r θ hr _ hθ0 hθ1
      have h0 : 0 ≤ ρ * (√(1 + r ^ 2))⁻¹ * r := by positivity
      have h9 := h8 x _ θ h0 (by
        rw [← norm_polar h0 θ, ← shrink_polar hr]
        exact norm_shrink_lt hρ _) hθ0 hθ1
      rwa [← shrink_polar hr, ← shrink_polar hr] at h9
  · obtain ⟨F, h1, h2, h3, h4⟩ := hdisc c i
    refine ⟨F, h1, h2, h3, fun z u hu => (h4 z u hu).trans ?_⟩
    simp [hσ, shrink]

variable {h : Fin 3 → E3 × ℝ → X.carrier} {f : Fin 3 → E4 → X.carrier}
  {κ : Fin 3 → T.surface.carrier × ℝ → E3} {e : Fin 3 → T.surface.carrier × E2 → E4} {ρ₀ : ℝ}

/-- The push undone carries the 1-handlebodies onto the pieces. -/
theorem IsGluedFrom.exists_pieceMap [CompactSpace X.carrier] (hg : IsGluedFrom T X Φ h f κ e)
    (hs : IsSpread T X Φ h κ piece ρ₀) (hsub : ∀ c, f c '' model (T.k c) ⊆ piece c)
    (hsup : ∀ c, piece c ⊆ f c '' model (T.k c) ∪ (Φ '' (univ ×ˢ triangle) ∪
      ⋃ d, h d '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1))) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ c, ∃ f' : E4 → X.carrier, ContinuousOn f' (model (T.k c)) ∧
      InjOn f' (model (T.k c)) ∧ f' '' model (T.k c) = piece c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f' (model (T.k c) \ e c '' (univ ×ˢ {0})) ∧
      ∀ x r θ, 0 ≤ r → r < ρ → 0 ≤ θ → θ ≤ π →
        f' (e c (x, polar r θ)) = Φ (x, polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  obtain ⟨r₀, hr₀, hcorner⟩ := hg.apply_corner
  choose F δ hδ hF _ hFΦ using hs.exists_push
  have himage : ∀ c, F c '' piece c = f c '' model (T.k c) := fun c => by
    rw [hF c, ← hg.image_frontier, ← hg.inter_rest]
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro (⟨hx, hx'⟩ | hx)
      exacts [(hsup c hx).resolve_right hx', hx.1]
    · by_cases hx' : x ∈ Φ '' (univ ×ˢ triangle) ∪
          ⋃ d, h d '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)
      exacts [Or.inr ⟨hx, hx'⟩, Or.inl ⟨hsub c hx, hx'⟩]
  refine ⟨min (min 1 r₀) (min (δ 0) (min (δ 1) (δ 2))), ?_, ?_, fun c => ⟨(F c).symm ∘ f c, ?_, ?_,
    ?_, ?_, ?_⟩⟩
  · exact lt_min (lt_min one_pos hr₀) (lt_min (hδ 0) (lt_min (hδ 1) (hδ 2)))
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (F c).symm.continuous.comp_continuousOn (hg.continuousOn_model c)
  · exact (F c).symm.injective.comp_injOn (hg.injOn_model c)
  · rw [image_comp, ← himage, image_image]
    simp
  · exact fun x => (hg.isLocalDiffeomorphOn_model c x).comp _ _ ((F c).symm.isLocalDiffeomorph _)
  · intro x r θ hr hrρ hθ0 hθ1
    have h1 : r < r₀ := hrρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : r < δ c := hrρ.trans_le ((min_le_right _ _).trans (by fin_cases c <;> simp))
    rw [comp_apply, hcorner c x r θ hr h1 hθ0 hθ1, ← hFΦ c x _ ?_ (by rwa [norm_polar hr])]
    · exact (F c).symm_apply_apply _
    · exact ⟨r, _, hr, by linarith, by linarith, rfl⟩

section Face

open Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {θ : E3 → M} {A B : Set M}

/-- A face parametrised by the smooth handlebody is a handlebody. -/
theorem exists_homeomorph_of_faceMap (hθ : ContinuousOn θ (smoothHandlebody g))
    (hθi : InjOn θ (smoothHandlebody g)) (hA : θ '' smoothHandlebody g = A)
    (hB : ∀ q ∈ smoothHandlebody g, θ q ∈ B ↔ q ∈ frontier (smoothHandlebody g)) :
    ∃ e : A ≃ₜ handlebody g, ∀ x : A, (x : M) ∈ B ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  subst hA
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  let e := (continuousOn_iff_continuous_domRestrict.1 hθ).subtype_mk
    (fun q => mem_image_of_mem θ q.2) |>.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hθi.bijOn_image.bijective)
  refine ⟨e.symm.trans e₀, fun x => ?_⟩
  obtain ⟨q, rfl⟩ := e.surjective x
  rw [Homeomorph.trans_apply, e.symm_apply_apply, ← he₀]
  exact hB q q.2

open FloerAnalysis.Surgery in
/-- A curve which the parametrisation of a face takes to a belt circle bounds a disc in the face. -/
theorem exists_disc_of_faceMap (hθ : ContinuousOn θ (smoothHandlebody g))
    (hθi : InjOn θ (smoothHandlebody g)) (hA : θ '' smoothHandlebody g = A)
    (hB : ∀ q ∈ smoothHandlebody g, θ q ∈ B ↔ q ∈ frontier (smoothHandlebody g))
    {a : Circle → M} (ha : Continuous a) (hai : Injective a) {i : Fin g}
    (hi : range a = θ '' range (standardMeridian i)) :
    ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a u := by
  have hmem : MapsTo (meridianPoint i) (closedBall 0 1) (smoothHandlebody g) := fun v hv =>
    (meridianPoint_mem i (mem_closedBall_zero_iff.1 hv)).1
  have hrim : range (standardMeridian i) = meridianPoint i '' sphere 0 1 := by
    ext q
    exact ⟨fun ⟨u, hu⟩ => ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, hu⟩,
      fun ⟨v, hv, hq⟩ => ⟨⟨v, hv⟩, hq⟩⟩
  obtain ⟨F, hF, hFr, hFa, hFu⟩ := exists_embedding_eqOn_circle
    (hθ.comp (continuous_meridianPoint i).continuousOn hmem)
    (hθi.comp (meridianPoint_injOn i) hmem) ha hai (by rw [hi, hrim, image_comp])
  refine ⟨F, hF, ?_, fun z => ?_, hFu⟩
  · rw [hFr, image_comp, ← hA]
    exact image_mono hmem.image_subset
  · obtain ⟨v, hv, hz⟩ := hFr.le (mem_range_self z)
    have hv' := mem_closedBall_zero_iff.1 hv
    rw [← hFa z, hi, hrim, ← image_comp, ← hz, comp_apply, hB _ (hmem hv),
      frontier_smoothHandlebody, (meridianPoint_mem i hv').2]
    refine ⟨fun h => ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩, fun ⟨w, hw, h⟩ => ?_⟩
    rw [← (hθi.comp (meridianPoint_injOn i) hmem) (sphere_subset_closedBall hw) hv h]
    exact mem_sphere_zero_iff_norm.1 hw

end Face

/-- A manifold glued from a diagram has the diagram, when the pieces have thickened faces. -/
theorem IsGluedFrom.isDiagramOf_of_isSpread [CompactSpace X.carrier]
    (hg : IsGluedFrom T X Φ h f κ e) (hs : IsSpread T X Φ h κ piece ρ₀)
    (hsub : ∀ c, f c '' model (T.k c) ⊆ piece c)
    (hsup : ∀ c, piece c ⊆ f c '' model (T.k c) ∪ (Φ '' (univ ×ˢ triangle) ∪
      ⋃ d, h d '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1))) :
    Trisection.IsDiagramOf T X := by
  obtain ⟨ρ, hρ, hρ1, hpiece⟩ := hg.exists_pieceMap hs hsub hsup
  have := hs.compactSpace
  choose θ hθ hθi hθp hθS hθb using hs.exists_faceMap
  have hnear : ∀ w : E2, ‖w‖ < ρ → w ∈ nearTriangle ρ₀ := fun w hw => Or.inl fun c => by
    have := real_inner_le_norm w (polar 1 (2 * π * (c : ℝ) / 3))
    rw [norm_polar zero_le_one, mul_one] at this
    exact this.trans (hw.le.trans hρ1)
  refine isDiagramOf_of_small_tube hρ hρ1 hg.isOpenEmbedding hg.isLocalDiffeomorph hg.preserves
    hs.iUnion_piece (fun c x w hw => hs.mem_piece_iff c x w (hnear w hw)) ?_ (fun c => ?_)
    (fun c => exists_homeomorph_of_faceMap (hθ c) (hθi c) (hθp c) (hθb c)) fun c i => ?_
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨⟨h0, h1⟩, h2⟩
      rcases hs.inter_piece 0 ⟨h2, h0⟩ with ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩ | ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩
      · exact ((hs.handle_mem_piece 0 q hq t ht).2.2 h1).elim
      · have a0 := (mem_sector_iff_along 0 w).1 ((hs.mem_piece_iff 0 x w (Or.inl hw)).1 h0)
        have a1 := (mem_sector_iff_along 1 w).1 ((hs.mem_piece_iff 1 x w (Or.inl hw)).1 h1)
        have a2 := (mem_sector_iff_along 2 w).1 ((hs.mem_piece_iff 2 x w (Or.inl hw)).1 h2)
        have hz : ∀ c, along c 0 = 0 := fun c => by simp [along]
        refine ⟨(x, w), ⟨mem_univ _, eq_of_along_eq (c := 0) ?_ ?_⟩, rfl⟩
        · rw [hz]
          exact le_antisymm a2.2 a0.1
        · rw [hz]
          exact le_antisymm a0.2 a1.1
    · rintro _ ⟨⟨x, w⟩, ⟨-, rfl⟩, rfl⟩
      have hm : ∀ c, Φ (x, 0) ∈ piece c := fun c =>
        (hs.mem_piece_iff c x 0 (hnear 0 (by rwa [norm_zero]))).2
          ((mem_sector_iff_along c 0).2 (by simp [along]))
      exact ⟨⟨hm 0, hm 1⟩, hm 2⟩
  · obtain ⟨f', h1, h2, h3, h4, h5⟩ := hpiece c
    exact ⟨f', e c, h1, h2, h3, h4, hg.isLocalDiffeomorphOn_corner c, hg.injOn_corner c,
      hg.corner_mem c, h5⟩
  · obtain ⟨σ, hσ⟩ := hg.belt c
    have he := (T.isSmoothEmbedding c i).isEmbedding
    refine exists_disc_of_faceMap (hθ c) (hθi c) (hθp c) (hθb c) (i := σ i)
      (hg.isOpenEmbedding.continuous.comp (he.continuous.prodMk continuous_const))
      (fun u v huv => he.injective (congrArg Prod.fst (hg.isOpenEmbedding.injective huv))) ?_
    rw [FloerAnalysis.Surgery.range_standardMeridian, ← Manifold3.frontier_smoothHandlebody]
    refine Eq.trans ?_ (congrArg (θ c '' ·) (hσ i))
    rw [← range_comp]
    exact congrArg range (funext fun u => (hθS c _).symm)

/-- **A manifold glued from a diagram has the diagram.** -/
theorem IsGluedFrom.isDiagramOf (hg : IsGluedFrom T X Φ h f κ e) : Trisection.IsDiagramOf T X := by
  obtain ⟨ρ, hs⟩ := hg.exists_isSpread
  have : CompactSpace X.carrier :=
    isCompact_univ_iff.1 (hs.iUnion_piece ▸ isCompact_iUnion hg.isCompact_gluedPiece)
  refine hg.isDiagramOf_of_isSpread hs (fun c p hp => Or.inl (Or.inl (Or.inl hp))) fun c p hp => ?_
  rcases hp with ((hp | hp) | hp) | hp
  · exact Or.inl hp
  · exact Or.inr (Or.inr (mem_iUnion.2 ⟨c, image_mono (prod_mono_right
      (Icc_subset_Icc_left (by norm_num))) hp⟩))
  · exact Or.inr (Or.inr (mem_iUnion.2 ⟨c + 1, image_mono (prod_mono_right
      (Icc_subset_Icc_right (by norm_num))) hp⟩))
  · exact Or.inr (Or.inl (image_mono (prod_mono_right inter_subset_left) hp))

end HandleCalculus

end
