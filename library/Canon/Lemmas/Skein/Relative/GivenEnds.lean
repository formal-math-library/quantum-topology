/-
Rectangles of relative framed links with given ends.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Junction
import Canon.Lemmas.Skein.Relative.Subbands

/-!
# Given ends of rectangles

A relative framed link is a set, and its rectangles may be parametrised in many ways.  If near an
end of a rectangle the points of the link are those of another embedded rectangle which starts at
the same framed point, then the parameters can be changed so that near the end the first rectangle
*is* the second.

## Main definitions

* `Skein.IsEndOf I N r e G`: the rectangle `G` runs along the end `e` of the rectangle `r`.

## Main results

* `Skein.IsRelLinkParam.exists_givenEnds`: rectangles with given ends.
-/

open Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The rectangle `G` **runs along the end `e`** of the rectangle `r`: it is embedded, it starts at
that end, at small positive depths it avoids the boundary of the region `N`, and near the end the
two rectangles have the same points. -/
structure IsEndOf (I : ModelWithCorners ℝ E H) (N : Set W) (r : ℝ × ℝ → W) (e : Bool)
    (G : ℝ × ℝ → W) : Prop where
  /-- The rectangle is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G bandRect
  /-- The rectangle is injective. -/
  injOn : InjOn G bandRect
  /-- The rectangle is immersed. -/
  injective_mfderivWithin :
    ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G bandRect p)
  /-- The rectangle leaves the boundary of the region. -/
  notMem : ∀ p ∈ bandRect, 0 < p.1 → p.1 ≤ 1 / 2 → G p ∉ regionBoundary I N
  /-- The rectangle starts at the end. -/
  zero_eq : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm r e (0, t) = G (0, t)
  /-- Near the end the two rectangles have the same points. -/
  exists_isOpen : ∃ U, IsOpen U ∧ (∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) ∈ U) ∧
    r '' bandRect ∩ U = G '' bandRect ∩ U

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- A connected part of a relative framed link which meets a rectangle lies in it. -/
theorem IsRelLinkParam.subset_of_isPreconnected (h : IsRelLinkParam I N ξ b a) {C : Set W}
    (hC : IsPreconnected C) (hCL : C ⊆ bandSet b ∪ arcSet a) {j : Fin m} {x : W} (hx : x ∈ C)
    (hxj : x ∈ a j '' bandRect) : C ⊆ a j '' bandRect := by
  obtain ⟨R, hR, hd, hcov⟩ := h.exists_isClosed_rest j
  exact (isPreconnected_iff_subset_of_disjoint_closed.1 hC _ _
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.2.2.1 j).continuousOn).isClosed
    hR (hCL.trans hcov) (by rw [hd.inter_eq, inter_empty])).resolve_right
      fun hR' => disjoint_left.1 hd hxj (hR' hx)

/-- The change of the parameters of one rectangle at one of its ends. -/
private theorem IsRelLinkParam.exists_rectMap (h : IsRelLinkParam I N ξ b a) {j : Fin m} {e : Bool}
    {G : ℝ × ℝ → W} (hG : IsEndOf I N (a j) e G) :
    ∃ (ρ : ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ ρ ∧ ρ '' bandRect = bandRect ∧
      InjOn ρ bandRect ∧ (∀ p ∈ bandRect, Injective (fderiv ℝ ρ p)) ∧
      (∀ p ∈ bandRect, p.1 = 0 ∨ 1 / 4 ≤ p.1 → ρ p = p) ∧
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (ρ (s, t)) = G (s, t) := by
  obtain ⟨U, hU, hU0, hGU⟩ := hG.exists_isOpen
  obtain ⟨η, Θ, hη, hΘ, hΘ0, htop, hbot, hder, hΘR⟩ :=
    exists_transition_germ_of_notMem (h.contMDiffOn_endGerm j e) hG.contMDiffOn
      (h.injOn_endGerm j e) hG.injOn (fun p hp => h.injective_mfderivWithin_endGerm j e hp)
      hG.injective_mfderivWithin (fun p hp => h.endGerm_mem_regionBoundary_iff j e hp) hG.notMem
      hG.zero_eq hU (fun t ht => hG.zero_eq t ht ▸ hU0 t ht) ((image_endGerm (a j) e).symm ▸ hGU)
  obtain ⟨δ, Φ, hδ, -, hδη, hδ1, hsm, -, hone, hall⟩ :=
    RelKauffmanCylinder.exists_rect_isotopy hη hΘ hΘ0 htop hbot hder
      (fun s hs t ht => (hΘR s hs t ht).1.1.1) (η₀ := 1 / 4) (by norm_num)
  obtain ⟨himg, hinj, hd, h0, hfix⟩ := hall 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨ρ, hρ, hρΦ⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn (Φ 1)
    (hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩)
  refine ⟨ρ, δ, hδ, hρ, (image_congr hρΦ).trans himg, (hinj.congr fun p hp => (hρΦ p hp).symm),
    fun p hp => ?_, fun p hp hp' => ?_, fun s hs t ht => ?_⟩
  · rw [← ((hρ.differentiable (by simp)) p).fderivWithin (uniqueDiffOn_bandRect p hp),
      fderivWithin_congr (s := bandRect) hρΦ (hρΦ p hp)]
    exact hd p hp
  · rw [hρΦ p hp]
    rcases hp' with e | e
    · obtain ⟨s, t⟩ := p
      obtain rfl : s = 0 := e
      exact h0 t hp.2
    · exact hfix p.1 hp.1 p.2 hp.2 (.inl e)
  · rw [hρΦ _ ⟨⟨hs.1, by linarith [hs.2]⟩, ht⟩, hone s hs t ht]
    exact (hΘR s ⟨hs.1, hs.2.trans hδη⟩ t ht).2

/-- Given ends on one side of the rectangles. -/
private theorem IsRelLinkParam.exists_givenEnds_side (h : IsRelLinkParam I N ξ b a) {e : Bool}
    {G : Fin m → ℝ × ℝ → W} (hG : ∀ j, IsEndOf I N (a j) e (G j)) :
    ∃ (a' : Fin m → ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧ IsRelLinkParam I N ξ b a' ∧
      (∀ j, a' j '' bandRect = a j '' bandRect) ∧
      (∀ j, ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a' j) (!e) (s, t) = endGerm (a j) (!e) (s, t)) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j) e (s, t) = G j (s, t) := by
  choose ρ δ hδ hρ himg hinj hd hfix hend using fun j => h.exists_rectMap (hG j)
  obtain ⟨δ', hδj, hδ'⟩ : ∃ δ', (∀ j, δ' ∈ Ioc 0 (δ j)) ∧ 0 < δ' :=
    ((Filter.eventually_all.2 fun j => Ioc_mem_nhdsGT (hδ j)).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hmaps : ∀ j, MapsTo (ρ j) bandRect bandRect := fun j p hp => himg j ▸ mem_image_of_mem _ hp
  have hflip : endFlip e '' bandRect = bandRect := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => endFlip_mem hp) fun p hp => ?_
    exact ⟨_, endFlip_mem hp, endFlip_endFlip e p⟩
  have hflipd : ∀ p, DifferentiableAt ℝ (endFlip e) p :=
    (contDiff_endFlip e).differentiable (by simp)
  have hflipi : ∀ p, Injective (fderiv ℝ (endFlip e) p) := fun p => by
    rw [← fderivWithin_univ]
    exact injective_fderivWithin_endFlip e uniqueDiffWithinAt_univ
  have hgerm : ∀ j p, endGerm (a j ∘ endFlip e ∘ ρ j ∘ endFlip e) e p = endGerm (a j) e (ρ j p) :=
    fun j p => by simp only [endGerm_eq_comp_endFlip, comp_apply, endFlip_endFlip]
  refine ⟨fun j => a j ∘ endFlip e ∘ ρ j ∘ endFlip e, δ', hδ', ?_, fun j => ?_,
    fun j s hs t ht => ?_, fun j s hs t ht => ?_⟩
  · refine ArcUnit.isRelLinkParam_of_rectMaps h (ρ := fun j => endFlip e ∘ ρ j ∘ endFlip e)
      (fun j => (contDiff_endFlip e).comp ((hρ j).comp (contDiff_endFlip e)))
      (fun j p hp => endFlip_mem (hmaps j (endFlip_mem hp))) (fun j p hp q hq hpq => ?_)
      (fun j p hp => ?_) (fun j p hp hp' => ?_) fun _ _ _ => rfl
    · have hf := LeftInverse.injective (endFlip_endFlip e)
      exact hf (hinj j (endFlip_mem hp) (endFlip_mem hq) (hf hpq))
    · have h1 := ((hρ j).differentiable (by simp)) (endFlip e p)
      rw [fderiv_comp p (hflipd _) (h1.comp p (hflipd p)), fderiv_comp p h1 (hflipd p)]
      exact (hflipi _).comp ((hd j _ (endFlip_mem hp)).comp (hflipi p))
    · change endFlip e (ρ j (endFlip e p)) = p
      rw [hfix j _ (endFlip_mem hp) ?_, endFlip_endFlip]
      exact ((endFlip_fst_eq_iff e p).2 hp').imp_right fun e => by rw [e]; norm_num
  · rw [image_comp, image_comp, image_comp, hflip, himg, hflip]
  · have hst : endFlip e (endFlip (!e) (s, t)) = (1 - s, -t) := by cases e <;> rfl
    have hmem : ((1 - s, -t) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by linarith [ht.2], by linarith [ht.1]⟩
    simp only [endGerm_eq_comp_endFlip, comp_apply, hst]
    rw [hfix j _ hmem (.inr (by linarith [hs.2])), ← hst, endFlip_endFlip]
  · rw [hgerm, hend j s ⟨hs.1, hs.2.trans (hδj j).2⟩ t ht]

/-- **Rectangles with given ends.**  The rectangles of a relative framed link can be parametrised so
that they end in given rectangles which run along their ends. -/
theorem IsRelLinkParam.exists_givenEnds (h : IsRelLinkParam I N ξ b a)
    {G : Fin m → Bool → ℝ × ℝ → W} (hG : ∀ j e, IsEndOf I N (a j) e (G j e)) :
    ∃ (a' : Fin m → ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧ IsRelLinkParam I N ξ b a' ∧
      (∀ j, a' j '' bandRect = a j '' bandRect) ∧
      ∀ j e, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a' j) e (s, t) = G j e (s, t) := by
  obtain ⟨a₁, δ₁, hδ₁, h₁, himg₁, hoth₁, hend₁⟩ := h.exists_givenEnds_side fun j => hG j false
  obtain ⟨a₂, δ₂, hδ₂, h₂, himg₂, hoth₂, hend₂⟩ :=
    h₁.exists_givenEnds_side (e := true) (G := fun j => G j true) fun j =>
      { hG j true with
        zero_eq := fun t ht =>
          (hoth₁ j 0 ⟨le_rfl, by norm_num⟩ t ht).trans ((hG j true).zero_eq t ht)
        exists_isOpen := (himg₁ j).symm ▸ (hG j true).exists_isOpen }
  refine ⟨a₂, min (1 / 4) (min δ₁ δ₂), by positivity, h₂,
    fun j => (himg₂ j).trans (himg₁ j), fun j e s hs t ht => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 hs.2
  obtain ⟨h2, h3⟩ := le_min_iff.1 h2
  cases e
  · exact (hoth₂ j s ⟨hs.1, h1⟩ t ht).trans (hend₁ j s ⟨hs.1, h2⟩ t ht)
  · exact hend₂ j s ⟨hs.1, h3⟩ t ht

end Skein
